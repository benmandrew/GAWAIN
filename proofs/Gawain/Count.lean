import Gawain.Rules

/-!
# The semantic similarity respects implication

The semantic objective scores a candidate `ψ` by the share of sampled words on
which `ψ` and `φ` agree. `docs/dev/search.md` asks that this share fall as `ψ`
moves away from `φ` along implication: if `φ ⇒ a ⇒ b`, then `b` agrees with `φ`
on no more words than `a` does. Otherwise the search is rewarded for weakening
further than it needs to.

`agree_mono` proves this for any list of words and any semantics in which
implication is pointwise, so it covers the lasso count over infinite words and
the count over finite words alike. The list may repeat a word, as the lasso
count does when two pairs `(u, v)` give the same word. `agree_mono_down` is the
dual for strengthening, since a repair need not be a weakening of `φ`. Both
follow from `agree_le_of`. `sim_mono` and `sim_mono_down` instantiate them for
`Fm` over infinite traces, read at position 0.
-/

namespace Gawain

open Classical

/-- The number of words in `S` on which `p` and `q` agree. -/
noncomputable def agree {W : Type} : List W → (W → Prop) → (W → Prop) → Nat
  | [], _, _ => 0
  | w :: S, p, q => (if (p w ↔ q w) then 1 else 0) + agree S p q

theorem agree_le_length {W : Type} (S : List W) (p q : W → Prop) :
    agree S p q ≤ S.length := by
  induction S with
  | nil => simp [agree]
  | cons w S ih => simp only [agree, List.length_cons]; split <;> omega

/-- If every word where `p` and `r` agree is one where `p` and `q` agree, then
`r` agrees with `p` on no more words of `S` than `q` does. -/
theorem agree_le_of {W : Type} (S : List W) {p q r : W → Prop}
    (key : ∀ w, (p w ↔ r w) → (p w ↔ q w)) :
    agree S p r ≤ agree S p q := by
  induction S with
  | nil => simp [agree]
  | cons w S ih =>
    simp only [agree]
    by_cases hr : (p w ↔ r w)
    · rw [ite_eq_left hr, ite_eq_left (key w hr)]; omega
    · rw [ite_eq_right hr]; split <;> omega

/-- Weakening: if `p ⇒ q ⇒ r` on every word, `r` agrees with `p` on no more
words than `q`. -/
theorem agree_mono {W : Type} (S : List W) {p q r : W → Prop}
    (hpq : ∀ w, p w → q w) (hqr : ∀ w, q w → r w) :
    agree S p r ≤ agree S p q :=
  agree_le_of S fun w h => ⟨hpq w, fun hq => h.mpr (hqr w hq)⟩

/-- Strengthening: if `r ⇒ q ⇒ p` on every word, `r` agrees with `p` on no
more words than `q`. -/
theorem agree_mono_down {W : Type} (S : List W) {p q r : W → Prop}
    (hrq : ∀ w, r w → q w) (hqp : ∀ w, q w → p w) :
    agree S p r ≤ agree S p q :=
  agree_le_of S fun w h => ⟨fun hp => hrq w (h.mp hp), hqp w⟩

/-- The objective's form: candidates read at position 0 of each sampled trace. -/
theorem sim_mono (S : List (Nat → Pred)) {φ a b : Fm}
    (hφa : φ.Le a) (hab : a.Le b) :
    agree S (fun ρ => φ.eval ρ 0) (fun ρ => b.eval ρ 0)
      ≤ agree S (fun ρ => φ.eval ρ 0) (fun ρ => a.eval ρ 0) :=
  agree_mono S (fun ρ => hφa ρ 0) (fun ρ => hab ρ 0)

/-- The same for strengthenings: a candidate further below `φ` along
implication agrees with `φ` on no more traces. Repairs may lie on either side
of `φ`, so the objective needs both directions. -/
theorem sim_mono_down (S : List (Nat → Pred)) {φ a b : Fm}
    (hba : b.Le a) (haφ : a.Le φ) :
    agree S (fun ρ => φ.eval ρ 0) (fun ρ => b.eval ρ 0)
      ≤ agree S (fun ρ => φ.eval ρ 0) (fun ρ => a.eval ρ 0) :=
  agree_mono_down S (fun ρ => hba ρ 0) (fun ρ => haφ ρ 0)

end Gawain
