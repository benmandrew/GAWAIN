import Gawain.Gating

/-!
# Closest and strongest repairs

A repair of `φ` is a formula that holds on `M` and is not trivial. It need not
be implied by `φ`. This file says why the exact solver orders repairs by edit
cost first, and what its answer then means.

**Closeness in meaning only ever weakens.** `or_closer` shows that for any `ψ`
that holds on `M`, `φ ∨ ψ` holds on `M` too and differs from `φ` on no trace
where `ψ` does not. So a measure of distance that counts differing traces ranks
a weakening of `φ` at least as close as every other repair, the intended one
included. The edit cost counts changes to the text instead.

**Strength alone has no best.** `no_strongest` shows that a formula that holds
on `M` and allows some ultimately periodic trace outside `M` can be
strengthened and still hold. Strength is therefore only compared within one
edit cost.

**What the answer means.** `Gawain/Edits.lean` shows that it is global over all
formulas.
-/

namespace Gawain

open Classical

abbrev Val := Nat → Pred

/-! ## Closeness in meaning only ever weakens -/

/-- Where `ψ` differs from `φ`. -/
def Differs (φ ψ : Fm) (ρ : Val) : Prop := ¬ (φ.eval ρ 0 ↔ ψ.eval ρ 0)

/-- For any `ψ` that holds on `M`, the weakening `φ ∨ ψ` holds on `M` and
differs from `φ` only where `ψ` does. -/
theorem or_closer {M : Model} {φ ψ : Fm} (h : Sat M ψ) :
    Weakening M φ (.or φ ψ) ∧ ∀ ρ, Differs φ (.or φ ψ) ρ → Differs φ ψ ρ := by
  refine ⟨or_repair h, fun ρ hd hiff => hd ?_⟩
  exact ⟨.inl, fun ho => ho.elim id hiff.2⟩

def conj : List Fm → Fm
  | [] => .tt
  | a :: S => .and a (conj S)

theorem eval_conj (S : List Fm) (ρ : Val) (t : Nat) :
    (conj S).eval ρ t ↔ ∀ a ∈ S, a.eval ρ t := by
  induction S with
  | nil => simp [conj, Fm.eval]
  | cons a S ih => simp [conj, Fm.eval, ih]

/-! ## Strength alone has no best -/

/-- `ρ` and `σ` agree on the atoms below `n`. -/
def Agree (n : Nat) (ρ σ : Val) : Prop := ∀ a, a < n → ∀ t, (ρ a t ↔ σ a t)

/-- `ρ` repeats every `p` positions from `s` on, on the atoms below `n`. -/
def Lasso (n s p : Nat) (ρ : Val) : Prop :=
  0 < p ∧ ∀ a, a < n → ∀ t, s ≤ t → (ρ a (t + p) ↔ ρ a t)

/-- `X` applied `k` times. -/
def nextN : Nat → Fm → Fm
  | 0, a => a
  | k + 1, a => .X (nextN k a)

theorem eval_nextN (k : Nat) (a : Fm) (ρ : Val) (t : Nat) :
    (nextN k a).eval ρ t ↔ a.eval ρ (t + k) := by
  induction k generalizing t with
  | zero => simp [nextN]
  | succ k ih =>
    simp only [nextN, Fm.eval, X, ih]
    rw [show t + 1 + k = t + (k + 1) by omega]

/-- The value of atom `a` at position `i` of `ρ`, as a formula. -/
noncomputable def letter (ρ : Val) (a i : Nat) : Fm :=
  nextN i (if ρ a i then .atom a else .not (.atom a))

theorem eval_letter (ρ σ : Val) (a i : Nat) :
    (letter ρ a i).eval σ 0 ↔ (σ a i ↔ ρ a i) := by
  unfold letter
  rw [eval_nextN]
  by_cases h : ρ a i <;> simp [h, Fm.eval, neg]

/-- The conjunction of `f 0`, …, `f (n - 1)`. -/
def all (n : Nat) (f : Nat → Fm) : Fm := conj ((List.range n).map f)

theorem eval_all (n : Nat) (f : Nat → Fm) (ρ : Val) (t : Nat) :
    (all n f).eval ρ t ↔ ∀ i, i < n → (f i).eval ρ t := by
  simp [all, eval_conj]

/-- The formula of one lasso: its first `s + p` letters, then the period. -/
noncomputable def only (n s p : Nat) (ρ : Val) : Fm :=
  all n fun a => .and (all (s + p) (letter ρ a))
    (nextN s (.G (.iff (nextN p (.atom a)) (.atom a))))

theorem lasso_definable {n s p : Nat} {ρ : Val} (h : Lasso n s p ρ) (σ : Val) :
    (only n s p ρ).eval σ 0 ↔ Agree n σ ρ := by
  have hper : ∀ a, (nextN s (.G (.iff (nextN p (.atom a)) (.atom a)))).eval σ 0 ↔
      ∀ j, (σ a (s + j + p) ↔ σ a (s + j)) := by
    intro a
    rw [eval_nextN]
    simp only [Fm.eval, G, eval_nextN, Nat.zero_add]
  simp only [only, eval_all]
  constructor
  · intro hall a ha t
    have ⟨hl, hp⟩ := hall a ha
    rw [eval_all] at hl
    rw [hper] at hp
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t < s + p
      · exact (eval_letter ρ σ a t).1 (hl t ht)
      · have h1 := hp (t - p - s)
        have h2 := h.2 a ha (t - p) (by omega)
        have h3 := ih (t - p) (by have := h.1; omega)
        rw [show s + (t - p - s) + p = t by omega, show s + (t - p - s) = t - p by omega] at h1
        rw [show t - p + p = t by omega] at h2
        exact h1.trans (h3.trans h2.symm)
  · intro hag a ha
    refine ⟨?_, ?_⟩
    · rw [eval_all]
      exact fun i _ => (eval_letter ρ σ a i).2 (hag a ha i)
    · rw [hper]
      intro j
      rw [hag a ha, hag a ha]
      exact h.2 a ha (s + j) (by omega)

/-- A formula that holds on `M` and allows a lasso outside `M` has a strictly
stronger one that still holds. `hsat` says that `M` reads only the atoms below
`n`. -/
theorem no_strongest {M : Model} {ψ : Fm} {n s p : Nat} {ρ : Val}
    (hsat : ∀ σ τ, Agree n σ τ → M σ → M τ)
    (hψ : Sat M ψ) (hl : Lasso n s p ρ) (hin : ψ.eval ρ 0) (hout : ¬ M ρ) :
    ∃ χ, Sat M χ ∧ χ.Le ψ ∧ ¬ ψ.Le χ := by
  refine ⟨.and ψ (.not (only n s p ρ)), ?_, fun _ _ h => h.1, ?_⟩
  · intro σ hσ
    exact ⟨hψ σ hσ, fun ho => hout (hsat σ ρ ((lasso_definable hl σ).1 ho) hσ)⟩
  · intro hle
    exact (hle ρ 0 hin).2 ((lasso_definable hl ρ).2 fun _ _ _ => Iff.rfl)

/-! ## The edit cost -/

/-- A one-operand operator that a move can add, take away, or replace. -/
inductive Un
  | X | F | G

/-- A two-operand operator. -/
inductive Bin
  | and | or | imp | iff | U | W | R

def Un.mk : Un → Fm → Fm
  | .X => .X
  | .F => .F
  | .G => .G

def Bin.mk : Bin → Fm → Fm → Fm
  | .and => .and
  | .or => .or
  | .imp => .imp
  | .iff => .iff
  | .U => .U
  | .W => .W
  | .R => .R

/-- A set of numbers with an element has a least one. -/
theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  have ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ p m
    · have ⟨m, hm, hp⟩ := hlt
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_lt fun hm => hlt ⟨m, hm, hp⟩⟩

end Gawain
