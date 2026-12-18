{
  description = "GAWAIN — specification weakening against a model by genetic search";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs {
          inherit system;
          # nuXmv is free for non-commercial use but not redistributable.
          config.allowUnfreePredicate = p: nixpkgs.lib.getName p == "nuxmv";
        };

        # Spot (ltlfilt, ltl2tgba, autfilt, ltlgrind, randltl) is not in
        # nixpkgs. The oracle's batching and its workaround for the
        # `ltlfilt --imply` bug are measured against 2.15.1, so pin it.
        # The Python bindings are not used.
        spot = pkgs.stdenv.mkDerivation (finalAttrs: {
          pname = "spot";
          version = "2.15.1";
          src = pkgs.fetchurl {
            url = "https://www.lrde.epita.fr/dload/spot/spot-${finalAttrs.version}.tar.gz";
            hash = "sha256-ZQE6Lt8/MUhU12GYiBRfUsjdNr/SeJTZ25snLZoWzks=";
          };
          configureFlags = [ "--disable-python" "--disable-static" ];
          enableParallelBuilding = true;
          # `<tool>-forkserver` beside each tool that GAWAIN calls, which
          # src/oracle/forkserver.rs uses in place of an exec per call. They
          # need the tools' object files, so they build here. Linux only, for
          # memfd, pidfd and the parent-death signal.
          postInstall = pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
            for tool in ltlfilt ltl2tgba ltlf2dfa; do
              $CXX -std=c++17 -O2 -Wall -Wextra -Wl,--wrap=main \
                -I. -Ibuddy/src ${./tools/spot-forkserver.cpp} bin/$tool.o \
                bin/libcommon.a lib/.libs/libgnu.a \
                -L$out/lib -lspot -lbddx -lpthread -o $out/bin/$tool-forkserver
            done
          '';
        });

        # Ganak, the model counter behind the model-counting objective, is
        # not in nixpkgs. PEREDUR (cmake/ganak.cmake) uses the upstream
        # release binary, so this does too, at the same version. The binary
        # is statically linked, so it needs no patchelf. Only x86_64 Linux
        # is pinned; elsewhere the shell has no ganak and its tests skip.
        ganak = pkgs.stdenvNoCC.mkDerivation (finalAttrs: {
          pname = "ganak";
          version = "2.5.3";
          src = pkgs.fetchurl {
            url = "https://github.com/meelgroup/ganak/releases/download/release/${finalAttrs.version}/ganak-linux-amd64.zip";
            hash = "sha256-IpCDUV5X/k4lxcf2v7Cw6E+LdMJ2Rk1eLy3dDKHvcUA=";
          };
          nativeBuildInputs = [ pkgs.unzip ];
          unpackPhase = "unzip $src ganak";
          installPhase = "install -Dm755 ganak $out/bin/ganak";
          dontStrip = true;
          meta.platforms = [ "x86_64-linux" ];
        });

        # TAPAAL's verifypn, the MCC back end (src/oracle/tapaal.rs), is not
        # in nixpkgs, and its source build needs gcc 16 and its own Spot.
        # The TAPAAL 4.0.4 bundle ships it as a static x86-64 binary
        # (verifypn 4.4.2, GPL-3.0-or-later); install that as `verifypn`.
        verifypn = pkgs.stdenvNoCC.mkDerivation {
          pname = "verifypn";
          version = "4.4.2";
          src = pkgs.fetchurl {
            url = "https://download.tapaal.net/tapaal/tapaal-4.0/tapaal-4.0.4-linux64.zip";
            hash = "sha256-gVqruXofCVyXwnktxEpWlwJLUHbVomuDqRo+kUdB2PM=";
          };
          nativeBuildInputs = [ pkgs.unzip ];
          installPhase = ''
            install -Dm755 bin/verifypn64 $out/bin/verifypn
          '';
          meta.platforms = [ "x86_64-linux" ];
        };
      in {
        packages.spot = spot;
        packages.ganak = ganak;
        packages.verifypn = verifypn;

        # `nix build .#docs`: the rustdoc site, which benmandrew.com copies
        # into /docs/gawain/ as it does PEREDUR's. The source holds only what
        # rustdoc reads, so a commit that leaves the crate alone gives the
        # same store path and the site's rebuild is a cache hit.
        packages.docs = pkgs.rustPlatform.buildRustPackage {
          pname = "gawain-docs";
          version = "0.1.0";
          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [ ./Cargo.toml ./Cargo.lock ./src ];
          };
          cargoLock.lockFile = ./Cargo.lock;
          buildPhase = ''
            runHook preBuild
            RUSTDOCFLAGS="-D warnings" cargo doc --lib --no-deps --offline
            runHook postBuild
          '';
          doCheck = false;
          installPhase = ''
            runHook preInstall
            cp -r target/doc $out
            # rustdoc writes no landing page at the root, so /docs/gawain/
            # would 404 without this redirect to the library crate.
            cat > $out/index.html <<'EOF'
            <!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
            <meta http-equiv="refresh" content="0; url=gawain/index.html">
            <title>GAWAIN docs</title></head>
            <body><p><a href="gawain/index.html">gawain</a></p></body></html>
            EOF
            runHook postInstall
          '';
        };

        devShells.default = pkgs.mkShell {
          packages = with pkgs; [
            # Rust toolchain; CI's check job needs rustfmt and clippy.
            cargo
            rustc
            rustfmt
            clippy

            # Model checkers and LTL tools the oracle runs as processes.
            # nixpkgs builds SPIN from upstream source, whose makefile sets
            # -DNXT, so it accepts X (Ubuntu's package does not).
            spot
            spin
            nuxmv
          ] ++ pkgs.lib.optionals (system == "x86_64-linux") [ ganak verifypn ] ++ (with pkgs; [

            # SPIN's pan.c is compiled with gcc on every query.
            gcc

            # bench/*.py use the standard library only.
            python3
          ]);
        };

        # `nix develop '.#proofs'`, for the Lean proofs in proofs/. A shell
        # of its own, as in PEREDUR, because lean4 is a large download that
        # no build, test or benchmark needs. Spot is the pinned build, for
        # bench/check_lean_orders.py.
        devShells.proofs = pkgs.mkShell {
          packages = [ pkgs.lean4 spot pkgs.python3 ];
        };
      });
}
