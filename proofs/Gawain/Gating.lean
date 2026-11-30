import Gawain.Rules

/-!
# The model-checking facts behind gated search

A model is a set of traces, each a valuation of the atoms, and `M ⊨ φ` holds
when every trace satisfies `φ` at position 0. A *weakening repair* of `φ` is a
formula that `φ` implies and that `M` satisfies, the output gate of weakening
mode less maximality. A *repair* is a formula that `M` satisfies and that the
invariant `I` does not make valid, the output gate of `docs/dev/search.md`
less maximality and closeness; `I` stands for the encoding invariant or for
its conjunction with the initial-state predicate.

`fails_down` and `cex_down` say that strengthening a failing candidate keeps it
failing, and that the failing candidate's counterexample refutes the
strengthened one too, so no back-end call is needed. `holds_up` is the dual
for weakening a holder. `and_repair` gives the join crossover: the conjunction
of two weakening repairs is one. `or_repair` says that `φ ∨ ψ` is a weakening
repair of `φ` whenever `M ⊨ ψ`.

`climb_keeps_phi` and `climb_repair` justify the output climb's rule: a
strengthening `c` of a repair `r` with `φ ∧ r ⇒ c` keeps `φ ∧ c ≡ φ ∧ r`, and
is a repair once `M ⊨ c`.
-/

namespace Gawain

/-- A model: the traces it allows. -/
abbrev Model := (Nat → Pred) → Prop

def Sat (M : Model) (a : Fm) : Prop := ∀ ρ, M ρ → a.eval ρ 0

def Weakening (M : Model) (φ ψ : Fm) : Prop := φ.Le ψ ∧ Sat M ψ

/-- `I → ψ` holds at position 0 of every trace: `ψ` is valid modulo `I`. -/
def ValidUnder (I ψ : Fm) : Prop := ∀ ρ, I.eval ρ 0 → ψ.eval ρ 0

def Repair (M : Model) (I ψ : Fm) : Prop := Sat M ψ ∧ ¬ ValidUnder I ψ

/-- `a` and `b` agree at every position of every trace. -/
def Fm.Equiv (a b : Fm) : Prop := a.Le b ∧ b.Le a

theorem holds_up {M : Model} {a b : Fm} (h : Sat M a) (hab : a.Le b) : Sat M b :=
  fun ρ hρ => hab ρ 0 (h ρ hρ)

theorem cex_down {ρ : Nat → Pred} {a b : Fm} (hc : ¬ a.eval ρ 0) (hba : b.Le a) :
    ¬ b.eval ρ 0 :=
  fun hb => hc (hba ρ 0 hb)

theorem fails_down {M : Model} {a b : Fm} (h : ¬ Sat M a) (hba : b.Le a) : ¬ Sat M b :=
  fun hb => h (holds_up hb hba)

theorem and_repair {M : Model} {φ a b : Fm} (ha : Weakening M φ a) (hb : Weakening M φ b) :
    Weakening M φ (.and a b) :=
  ⟨fun ρ t h => ⟨ha.1 ρ t h, hb.1 ρ t h⟩, fun ρ hρ => ⟨ha.2 ρ hρ, hb.2 ρ hρ⟩⟩

theorem or_repair {M : Model} {φ ψ : Fm} (h : Sat M ψ) : Weakening M φ (.or φ ψ) :=
  ⟨Fm.le_orL, fun ρ hρ => .inr (h ρ hρ)⟩

/-- A climb step `c` of `r`, with `c ⇒ r` and `φ ∧ r ⇒ c`, removes only
behaviours that `φ` forbids too: `φ ∧ c ≡ φ ∧ r`. -/
theorem climb_keeps_phi {φ r c : Fm} (hcr : c.Le r) (hrc : (Fm.and φ r).Le c) :
    (Fm.and φ c).Equiv (.and φ r) :=
  ⟨fun ρ t h => ⟨h.1, hcr ρ t h.2⟩, fun ρ t h => ⟨h.1, hrc ρ t h⟩⟩

/-- A strengthening `c` of a repair `r` that `M` satisfies is a repair: it is
not valid modulo `I`, since `r` would be. -/
theorem climb_repair {M : Model} {I r c : Fm} (hr : Repair M I r) (hcr : c.Le r)
    (hc : Sat M c) : Repair M I c :=
  ⟨hc, fun hv => hr.2 (fun ρ h => hcr ρ 0 (hv ρ h))⟩

end Gawain
