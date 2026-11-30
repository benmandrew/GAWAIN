/-!
# The output gate's front

The gate's maximality step (`maximal_set` in `src/search/mod.rs`) keeps the
repairs that no other repair *dominates*. A repair `s` dominates `r` when `s`
implies `r` and either `r` does not imply `s` and `s` drops no more of `φ`
(its share is at most `r`'s), or the two are equivalent and `s` comes first in
the gate's order (its rank is lower). `le` stands for implication, so it is
reflexive and transitive, and the shares of equivalent repairs are equal, as
their counts are.

`dom_irrefl` and `dom_trans` prove that dominance is a strict partial order.
`front_exact` proves that the gate's incremental construction, which discards a
candidate that a member dominates and otherwise adds it and evicts the members
it dominates, keeps exactly the elements of its input that no element
dominates, for any irreflexive and transitive relation. `gate_front` puts the
two together.
-/

namespace Gawain.Front

variable {α : Type}

/-- `s` dominates `r`: `s` implies `r`, and either strictly with a share at most
`r`'s, or equivalently with a lower rank. -/
def Dom (le : α → α → Prop) (share rank : α → Nat) (s r : α) : Prop :=
  le s r ∧ ((¬ le r s ∧ share s ≤ share r) ∨ (le r s ∧ rank s < rank r))

theorem dom_irrefl {le : α → α → Prop} (hrefl : ∀ a, le a a) (share rank : α → Nat)
    (a : α) : ¬ Dom le share rank a a := by
  intro ⟨_, h⟩
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · exact h (hrefl a)
  · exact Nat.lt_irrefl _ h

theorem dom_trans {le : α → α → Prop} (htrans : ∀ a b c, le a b → le b c → le a c)
    {share rank : α → Nat} (hsh : ∀ a b, le a b → le b a → share a = share b) {a b c : α} :
    Dom le share rank a b → Dom le share rank b c → Dom le share rank a c := by
  intro ⟨hab, h1⟩ ⟨hbc, h2⟩
  refine ⟨htrans _ _ _ hab hbc, ?_⟩
  rcases h1 with ⟨nba, sab⟩ | ⟨hba, rab⟩ <;> rcases h2 with ⟨ncb, sbc⟩ | ⟨hcb, rbc⟩
  · exact .inl ⟨fun hca => nba (htrans _ _ _ hbc hca), Nat.le_trans sab sbc⟩
  · refine .inl ⟨fun hca => nba (htrans _ _ _ hbc hca), ?_⟩
    rw [← hsh _ _ hbc hcb]
    exact sab
  · refine .inl ⟨fun hca => ncb (htrans _ _ _ hca hab), ?_⟩
    rw [hsh _ _ hab hba]
    exact sbc
  · exact .inr ⟨htrans _ _ _ hcb hba, Nat.lt_trans rab rbc⟩

variable (dom : α → α → Prop) [DecidableRel dom]

/-- One candidate `c` meets the members `ms`: it drops if a member dominates it,
and otherwise joins and evicts the members it dominates. -/
def join (ms : List α) (c : α) : List α :=
  if ms.any (fun m => decide (dom m c)) then ms
  else ms.filter (fun m => !decide (dom c m)) ++ [c]

/-- The incremental construction over a whole list. -/
def front (xs : List α) : List α := xs.foldl (join dom) []

/-- After the prefix `l`, the members `ms` are the elements of `l` that no
element of `l` dominates, and each element of `l` is a member or dominated by
one. -/
def Inv (l ms : List α) : Prop :=
  (∀ x, x ∈ ms ↔ x ∈ l ∧ ∀ y ∈ l, ¬ dom y x) ∧ (∀ y ∈ l, ∃ m ∈ ms, m = y ∨ dom m y)

theorem join_of_dom {ms : List α} {c : α} (h : ∃ m ∈ ms, dom m c) : join dom ms c = ms := by
  unfold join
  split
  · rfl
  · next hn =>
    obtain ⟨m, hm, hd⟩ := h
    exact absurd (List.any_eq_true.mpr ⟨m, hm, decide_eq_true hd⟩) hn

theorem join_of_not_dom {ms : List α} {c : α} (h : ¬ ∃ m ∈ ms, dom m c) :
    join dom ms c = ms.filter (fun m => !decide (dom c m)) ++ [c] := by
  unfold join
  split
  · next ha =>
    obtain ⟨m, hm, hd⟩ := List.any_eq_true.mp ha
    exact absurd ⟨m, hm, of_decide_eq_true hd⟩ h
  · rfl

theorem join_inv (hirr : ∀ a, ¬ dom a a) (htr : ∀ a b c, dom a b → dom b c → dom a c)
    {l ms : List α} {c : α} (h : Inv dom l ms) : Inv dom (l ++ [c]) (join dom ms c) := by
  obtain ⟨hmem, hcov⟩ := h
  have mem' : ∀ {x}, x ∈ l ++ [c] ↔ x ∈ l ∨ x = c := by simp
  by_cases hd : ∃ m ∈ ms, dom m c
  · rw [join_of_dom dom hd]
    obtain ⟨m, hm, hmc⟩ := hd
    have hml := (hmem m).1 hm
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨hx, hxu⟩ => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨hxl, hxu⟩ := (hmem x).1 hx
      refine ⟨mem'.2 (.inl hxl), fun y hy hyx => ?_⟩
      rcases mem'.1 hy with hy | rfl
      · exact hxu y hy hyx
      · exact hxu m hml.1 (htr _ _ _ hmc hyx)
    · rcases mem'.1 hx with hx | rfl
      · exact (hmem x).2 ⟨hx, fun y hy => hxu y (mem'.2 (.inl hy))⟩
      · exact absurd hmc (hxu m (mem'.2 (.inl hml.1)))
    · rcases mem'.1 hy with hy | rfl
      · exact hcov y hy
      · exact ⟨m, hm, .inr hmc⟩
  · rw [join_of_not_dom dom hd]
    have hcu : ∀ y ∈ l, ¬ dom y c := by
      intro y hy hyc
      obtain ⟨m, hm, hmy⟩ := hcov y hy
      rcases hmy with rfl | hmy
      · exact hd ⟨m, hm, hyc⟩
      · exact hd ⟨m, hm, htr _ _ _ hmy hyc⟩
    have memf : ∀ {x}, x ∈ ms.filter (fun m => !decide (dom c m)) ++ [c] ↔
        (x ∈ ms ∧ ¬ dom c x) ∨ x = c := by
      intro x
      simp [List.mem_filter]
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨hx, hxu⟩ => ?_⟩, fun y hy => ?_⟩
    · rcases memf.1 hx with ⟨hx, hcx⟩ | rfl
      · obtain ⟨hxl, hxu⟩ := (hmem x).1 hx
        refine ⟨mem'.2 (.inl hxl), fun y hy => ?_⟩
        rcases mem'.1 hy with hy | rfl
        · exact hxu y hy
        · exact hcx
      · refine ⟨mem'.2 (.inr rfl), fun y hy => ?_⟩
        rcases mem'.1 hy with hy | rfl
        · exact hcu y hy
        · exact hirr _
    · rcases mem'.1 hx with hx' | rfl
      · exact memf.2 (.inl ⟨(hmem x).2 ⟨hx', fun y hy => hxu y (mem'.2 (.inl hy))⟩,
          hxu c (mem'.2 (.inr rfl))⟩)
      · exact memf.2 (.inr rfl)
    · rcases mem'.1 hy with hy | rfl
      · obtain ⟨m, hm, hmy⟩ := hcov y hy
        by_cases hcm : dom c m
        · refine ⟨c, memf.2 (.inr rfl), .inr ?_⟩
          rcases hmy with rfl | hmy
          · exact hcm
          · exact htr _ _ _ hcm hmy
        · exact ⟨m, memf.2 (.inl ⟨hm, hcm⟩), hmy⟩
      · exact ⟨y, memf.2 (.inr rfl), .inl rfl⟩

theorem fold_inv (hirr : ∀ a, ¬ dom a a) (htr : ∀ a b c, dom a b → dom b c → dom a c) :
    ∀ (xs l ms : List α), Inv dom l ms → Inv dom (l ++ xs) (xs.foldl (join dom) ms)
  | [], l, ms, h => by simpa using h
  | c :: t, l, ms, h => by
    have := fold_inv hirr htr t (l ++ [c]) (join dom ms c) (join_inv dom hirr htr h)
    simpa using this

/-- The incremental construction keeps exactly the elements that no element of
the input dominates. -/
theorem front_exact (hirr : ∀ a, ¬ dom a a) (htr : ∀ a b c, dom a b → dom b c → dom a c)
    (xs : List α) (x : α) : x ∈ front dom xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ dom y x := by
  have h := (fold_inv dom hirr htr xs [] [] ⟨by simp, by simp⟩).1 x
  simpa [front] using h

/-- The gate's front: over an implication preorder, with shares equal on
equivalents, the incremental construction keeps exactly the undominated
repairs. -/
theorem gate_front {le : α → α → Prop} {share rank : α → Nat}
    [DecidableRel (Dom le share rank)] (hrefl : ∀ a, le a a)
    (htrans : ∀ a b c, le a b → le b c → le a c)
    (hsh : ∀ a b, le a b → le b a → share a = share b) (xs : List α) (x : α) :
    x ∈ front (Dom le share rank) xs ↔ x ∈ xs ∧ ∀ y ∈ xs, ¬ Dom le share rank y x :=
  front_exact _ (dom_irrefl hrefl share rank) (fun _ _ _ => dom_trans htrans hsh) xs x

end Gawain.Front
