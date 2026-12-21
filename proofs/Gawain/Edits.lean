import Gawain.Optimal

/-!
# The solver lists every formula at each cost

`src/exact/edits.rs` lists the formulas at each edit cost from `φ` by a grammar:
an edit of a formula is an edit of each operand, with the operator kept,
replaced, or taken away, or something put above it. This file says what that
list leaves out, which is nothing.

**Formulas are trees with signs.** `Tr` keeps a negation as a sign on what it
negates, as the solver does, so `!!a` is `a`. The sign matters for the cost: the
step from `a` to `!X !a` takes three moves, as it does in the solver.

**The cost.** `TMove` is one change at one place with its cost, as in
`src/exact/ball.rs`, and `TChain n a b` a chain of them that costs `n` at most.

**The listing.** `Ed S p n a b` has a rule for each way that `edits.rs` makes an
edit, with atoms from `S`. `TChain.ed` shows that what moves reach, the edits
reach at no greater cost. The proof shows that an edit that is moved is an edit
(`Ed.move`), by induction on the total cost. One case needs more than the rules
of the place that moved: a move can take away an operator under a negation that
was written later (`put_for_root`). `Ed.chain` is the converse.

**Constants.** Moves can put `x` in the place of a constant of `φ`, for 4 and
the cost of `x`. The solver has no such edit. `Ed.no_put` shows that it lists
`true & x` or `false | x`, which mean the same, at no greater cost.

**Every formula has a cost.** `plain_form` shows that every formula is
equivalent to one without constants over the same atoms, and `exists_tcost` that
each of those has a least cost from any `φ`. `chain_over` shows that atoms
outside `S` would make none cheaper.

**The answer is global.** `answer_is_global` puts these together. When no edit
over the atoms `S` of a cost below `c` is a repair, and the members `A` imply
every edit of cost `c` that is one, then every repair over `S`, of any size,
costs at least `c`, and one that costs `c` is implied by a member. What a repair
is stays open, and so is the equivalence, so the theorem covers finite words.

Two things are not modelled. The solver keeps one edit per meaning and cost,
which loses nothing because every operator keeps an equivalence (`Cong`). And it
reads the facts that `answer_is_global` starts from off its checks of `M`.
-/

namespace Gawain

open Classical

/-! ## Formulas as the solver holds them -/

inductive Tr
  | tt (s : Bool)
  | lit (s : Bool) (i : Nat)
  | un (s : Bool) (o : Un) (a : Tr)
  | bin (s : Bool) (o : Bin) (a b : Tr)

namespace Tr

/-- Whether a negation is written above. -/
def sign : Tr → Bool
  | tt s | lit s _ | un s _ _ | bin s _ _ _ => s

/-- `a`, with one negation more or less when `f`. -/
def x : Tr → Bool → Tr
  | tt s, f => tt (s ^^ f)
  | lit s i, f => lit (s ^^ f) i
  | un s o a, f => un (s ^^ f) o a
  | bin s o a b, f => bin (s ^^ f) o a b

@[simp] theorem x_false (a : Tr) : a.x false = a := by cases a <;> simp [x]
@[simp] theorem x_x (a : Tr) (f g : Bool) : (a.x f).x g = a.x (f ^^ g) := by
  cases a <;> simp [x]
@[simp] theorem sign_x (a : Tr) (f : Bool) : (a.x f).sign = (a.sign ^^ f) := by
  cases a <;> rfl

@[simp] theorem tt_x (s f) : (tt s).x f = tt (s ^^ f) := rfl
@[simp] theorem lit_x (s i f) : (lit s i).x f = lit (s ^^ f) i := rfl
@[simp] theorem bin_x (s o a b f) : (bin s o a b).x f = bin (s ^^ f) o a b := rfl
@[simp] theorem un_x (s o a f) : (un s o a).x f = un (s ^^ f) o a := rfl

/-- `o` over `a` and `b`, in the other order when `d`. -/
def mk (d s : Bool) (o : Bin) (a b : Tr) : Tr := if d then bin s o b a else bin s o a b

@[simp] theorem mk_x (d s o a b f) : (mk d s o a b).x f = mk d (s ^^ f) o a b := by
  cases d <;> rfl
@[simp] theorem mk_sign (d s o a b) : (mk d s o a b).sign = s := by cases d <;> rfl

end Tr

open Tr

def Bin.comm : Bin → Prop
  | .and | .or | .iff => True
  | _ => False

/-- What can go together with the operator above it. -/
def Leaf (z : Tr) : Prop := (∃ i, z = .lit false i) ∨ ∃ s, z = .tt s

/-- One change at one place with its cost, writing atoms of `S` only. -/
inductive TMove (S : Nat → Prop) : Nat → Tr → Tr → Prop
  | swap (s o a b) : Bin.comm o → TMove S 0 (.bin s o a b) (.bin s o b a)
  | neg (a : Tr) : TMove S 1 a (a.x true)
  | lit (s i j) : S j → TMove S 1 (.lit s i) (.lit s j)
  | up (s o) (a : Tr) : (s = true → a.sign = true) → TMove S 1 a (.un s o (a.x s))
  | dropUn (s o) (a : Tr) : TMove S 1 (.un s o a) (a.x s)
  | un (s o o' a) : TMove S 1 (.un s o a) (.un s o' a)
  | bin (s o o' a b) : TMove S 1 (.bin s o a b) (.bin s o' a b)
  | add (d s o) (a : Tr) (i) : (s = true → a.sign = true) → S i →
      TMove S 2 a (mk d s o (a.x s) (.lit false i))
  | drop (d s o) (a z : Tr) : Leaf z → TMove S 2 (mk d s o a z) (a.x s)
  | inUn (s o) {k a b} : TMove S k a b → TMove S k (.un s o a) (.un s o b)
  | inL (s o c) {k a b} : TMove S k a b → TMove S k (.bin s o a c) (.bin s o b c)
  | inR (s o c) {k a b} : TMove S k a b → TMove S k (.bin s o c a) (.bin s o c b)

/-- A chain of moves whose costs sum to `n` at most. -/
inductive TChain (S : Nat → Prop) : Nat → Tr → Tr → Prop
  | refl (a) : TChain S 0 a a
  | step {n k a b c} : TChain S n a b → TMove S k b c → TChain S (n + k) a c
  | weak {n a b} : TChain S n a b → TChain S (n + 1) a b

/-- The cost of turning a tree, with one more negation when `f`, into a leaf. -/
def red : Tr → Bool → Nat
  | .tt _, _ => 0
  | .lit s _, f => (s ^^ f).toNat
  | .un s _ a, f => 1 + red a (s ^^ f)
  | .bin s _ a b, f => min (red a (s ^^ f) + (red b false + 2)) (red b (s ^^ f) + (red a false + 2))

/-- Putting `o'` for `o`, with the operands in the other order when `d`. -/
inductive Sw : Nat → Bin → Bin → Bool → Prop
  | refl (o) : Sw 0 o o false
  | op {c o o' d} (o'') : Sw c o o' d → Sw (c + 1) o o'' d
  | turn {c o o' d} : Sw c o o' d → Bin.comm o' → Sw c o o' (!d)

/-- The edits that the solver lists, within a cost. With `p` a constant can
also be put for something else. -/
inductive Ed (S : Nat → Prop) (p : Bool) : Nat → Tr → Tr → Prop
  | weak {n a b} : Ed S p n a b → Ed S p (n + 1) a b
  | tt (s) : Ed S p 0 (.tt s) (.tt s)
  | lit (s i) : Ed S p 0 (.lit s i) (.lit s i)
  | atom (s i j) : S j → Ed S p 1 (.lit s i) (.lit s j)
  | unK (s o) {n a b} : Ed S p n a b → Ed S p n (.un s o a) (.un s o b)
  | unO (s o o') {n a b} : Ed S p n a b → Ed S p (n + 1) (.un s o a) (.un s o' b)
  | unD (s o) {n a b} : Ed S p n a b → Ed S p (n + 1) (.un s o a) (b.x s)
  | binK (s) {i j c o o' d a b a' b'} : Ed S p i a a' → Ed S p j b b' → Sw c o o' d →
      Ed S p (i + j + c) (.bin s o a b) (mk d s o' a' b')
  | binD (d s o) {n a a'} (b) : Ed S p n a a' →
      Ed S p (n + (red b false + 2)) (mk d s o a b) (a'.x s)
  | neg {n a b} : Ed S p n a b → Ed S p (n + 1) a (b.x true)
  | up (s o) {n a b} : Ed S p n a b → (s = true → b.sign = true) →
      Ed S p (n + 1) a (.un s o (b.x s))
  | grow (d s o) {n j i a b y} : Ed S p n a b → (s = true → b.sign = true) → S i →
      Ed S p j (.lit false i) y → Ed S p (n + j + 2) a (mk d s o (b.x s) y)
  | put (s f) {n i y} : p = true → S i → Ed S p n (.lit false i) y →
      Ed S p (n + 4) (.tt s) (y.x f)

variable {S : Nat → Prop} {p : Bool}

theorem Ed.le {m n a b} (h : Ed S p m a b) (hmn : m ≤ n) : Ed S p n a b := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.weak

theorem Ed.refl (a) : Ed S p 0 a a := by
  induction a with
  | tt s => exact .tt s
  | lit s i => exact .lit s i
  | un s o a ih => exact .unK s o ih
  | bin s o a b iha ihb => exact .binK s iha ihb (.refl o)

/-! ## Reaching a leaf -/

theorem red_x (a : Tr) (f g : Bool) : red (a.x f) g = red a (f ^^ g) := by
  cases a <;> simp [red, Tr.x]

theorem red_flip (a : Tr) : ∀ f g, red a f ≤ red a g + 1 := by
  induction a with
  | tt s => intros; simp [red]
  | lit s i => intro f g; cases s <;> cases f <;> cases g <;> simp [red]
  | un s o a ih => intro f g; have := ih (s ^^ f) (s ^^ g); simp only [red]; omega
  | bin s o a b iha ihb =>
    intro f g
    have := iha (s ^^ f) (s ^^ g); have := ihb (s ^^ f) (s ^^ g)
    simp only [red]; omega

theorem red_mk (d s o a b f) : red (mk d s o a b) f =
    min (red a (s ^^ f) + (red b false + 2)) (red b (s ^^ f) + (red a false + 2)) := by
  cases d <;> simp [mk, red, Nat.min_comm]

theorem red_ed {n a b} (h : Ed S p n a b) : ∀ f, red a f ≤ n + red b f := by
  induction h with
  | weak _ ih => intro f; have := ih f; omega
  | tt | lit => intros; simp
  | atom s i j => intro f; simp [red]
  | unK s o _ ih => intro f; have := ih (s ^^ f); simp only [red]; omega
  | unO s o o' _ ih => intro f; have := ih (s ^^ f); simp only [red]; omega
  | unD s o _ ih => intro f; have := ih (s ^^ f); simp only [red, red_x]; omega
  | binK s _ _ _ iha ihb =>
    intro f
    have := iha (s ^^ f); have := ihb (s ^^ f); have := iha false; have := ihb false
    simp only [red, red_mk]; omega
  | binD d s o b _ ih =>
    intro f; have := ih (s ^^ f); simp only [red_mk, red_x]; omega
  | neg _ ih =>
    intro f; rename_i b _; have := ih f; have := red_flip b f (true ^^ f)
    simp only [red_x]; omega
  | up s o _ _ ih =>
    intro f; have := ih f; simp [red, red_x]; omega
  | grow d s o _ _ _ _ ih _ =>
    intro f; rename_i b y _ _ _ _ _; have := ih f; have := red_flip b f s
    simp [red_mk, red_x]; omega
  | put s f _ _ _ _ => intro g; simp [red]

theorem red_leaf {n a z} (h : Ed S p n a z) (hz : Leaf z) : red a false ≤ n := by
  have := red_ed h false
  rcases hz with ⟨i, rfl⟩ | ⟨s, rfl⟩ <;> simpa [red] using this

/-! ## From one leaf to what another becomes -/

theorem fresh {j i g} (h : Ed S p j (.lit false i) g) (hi : S i) (s i') :
    Ed S p (j + 2) (.lit s i') g := by
  generalize ha : Tr.lit false i = a at h
  induction h with
  | weak _ ih => exact (ih ha).weak
  | tt | unK | unO | unD | binK | put => cases ha
  | binD d => cases d <;> cases ha
  | lit s0 i0 =>
    cases ha
    cases s
    · exact (Ed.atom _ _ _ hi).weak
    · exact (Ed.atom _ _ _ hi).neg
  | atom s0 i0 j0 hj =>
    cases ha
    cases s
    · exact (Ed.atom _ _ _ hj).weak.weak
    · exact (Ed.atom _ _ _ hj).neg.weak
  | neg _ ih => exact (ih ha).neg
  | up s o _ hs ih => exact (ih ha).up s o hs
  | grow d s o _ hs hk hy ih _ => exact ((ih ha).grow d s o hs hk hy).le (by omega)

theorem eq_x {a b : Tr} {f} (h : a.x f = b) : a = b.x f := by
  rw [← h]; simp

theorem no_tt {j i g} (h : Ed S p j (.lit false i) g) : ∀ s, g ≠ .tt s := by
  generalize ha : Tr.lit false i = a at h
  induction h with
  | weak _ ih => exact ih ha
  | tt | unK | unO | unD | binK | put => cases ha
  | binD d => cases d <;> cases ha
  | lit | atom | up => intro s h; cases h
  | neg _ ih =>
    intro s h
    exact ih ha _ (eq_x h)
  | grow d => intro s h; cases d <;> cases h

/-- What becomes an atom becomes whatever an atom does. -/
theorem past_atom {j i g} (hg : Ed S p j (.lit false i) g) (hi : S i) {n a b}
    (h : Ed S p n a b) : ∀ s i', b = .lit s i' → Ed S p (n + j + 3) a (g.x s) := by
  have base : ∀ s0 s i0, s0 = s → Ed S p (j + 3) (.lit s0 i0) (g.x s) := by
    rintro s0 s i0 rfl
    cases s0
    · simpa using (fresh hg hi false i0).weak
    · exact (fresh hg hi true i0).neg
  induction h with
  | weak _ ih => intro s i' h; exact (ih s i' h).le (by omega)
  | tt => intro s i' h; cases h
  | unK | unO | up => intro s i' h; cases h
  | binK _ _ _ hd => intro s i' h; revert h; unfold mk; split <;> intro h <;> cases h
  | grow d => intro s i' h; cases d <;> cases h
  | lit s0 i0 => intro s i' h; cases h; exact (base _ _ _ rfl).le (by omega)
  | atom s0 i0 => intro s i' h; cases h; exact (base _ _ _ rfl).le (by omega)
  | neg _ ih =>
    intro s i' h
    have := (ih (s ^^ true) i' (eq_x h)).neg
    simp at this
    exact this.le (by omega)
  | unD s0 o _ ih =>
    intro s i' h
    have := (ih (s ^^ s0) i' (eq_x h)).unD s0 o
    simp at this
    exact this.le (by omega)
  | binD d s0 o b _ ih =>
    intro s i' h
    have := (ih (s ^^ s0) i' (eq_x h)).binD d s0 o b
    simp at this
    exact this.le (by omega)
  | put s0 f hp hk _ ih =>
    intro s i' h
    have := (ih (s ^^ f) i' (eq_x h)).put s0 f hp hk
    simp at this
    exact this.le (by omega)

/-- What becomes a constant becomes, for 4, whatever an atom does. -/
theorem past_tt {j i g} (hp : p = true) (hg : Ed S p j (.lit false i) g) (hi : S i) {n a b}
    (h : Ed S p n a b) : ∀ s' s, b = .tt s' → Ed S p (n + j + 4) a (g.x s) := by
  induction h with
  | weak _ ih => intro s' s h; exact (ih s' s h).le (by omega)
  | tt s0 => intro s' s _; exact (hg.put s0 s hp hi).le (by omega)
  | lit | atom | unK | unO | up => intro s' s h; cases h
  | binK _ _ _ hd => intro s i' h; revert h; unfold mk; split <;> intro h <;> cases h
  | grow d => intro s i' h; cases d <;> cases h
  | neg _ ih =>
    intro s' s h
    have := (ih _ (s ^^ true) (eq_x h)).neg
    simp at this
    exact this.le (by omega)
  | unD s0 o _ ih =>
    intro s' s h
    have := (ih _ (s ^^ s0) (eq_x h)).unD s0 o
    simp at this
    exact this.le (by omega)
  | binD d s0 o b _ ih =>
    intro s' s h
    have := (ih _ (s ^^ s0) (eq_x h)).binD d s0 o b
    simp at this
    exact this.le (by omega)
  | put s0 f _ _ hy _ => intro s' s h; exact absurd (eq_x h) (no_tt hy _)

theorem past_leaf {j i g n a b s} (hp : p = true) (h : Ed S p n a b) (hb : Leaf (b.x s))
    (hg : Ed S p j (.lit false i) g) (hi : S i) : Ed S p (n + j + 4) a (g.x s) := by
  rcases hb with ⟨i', hb⟩ | ⟨s', hb⟩
  · have := past_atom hg hi h s i' (by rw [eq_x hb]; simp [x])
    exact this.weak
  · exact past_tt hp hg hi h _ s (eq_x hb)

/-! ## Kinds of move -/

/-- A move at the root that adds something. -/
def Direct (S : Nat → Prop) (k : Nat) (b c : Tr) : Prop :=
  (k = 1 ∧ c = b.x true) ∨
  (k = 1 ∧ ∃ s o, (s = true → b.sign = true) ∧ c = .un s o (b.x s)) ∨
  (k = 2 ∧ ∃ d s o i, (s = true → b.sign = true) ∧ S i ∧ c = mk d s o (b.x s) (.lit false i))

theorem Ed.direct {n k a b c} (h : Ed S p n a b) (hd : Direct S k b c) : Ed S p (n + k) a c := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, s, o, hs, rfl⟩ | ⟨rfl, d, s, o, i, hs, hi, rfl⟩
  · exact h.neg
  · exact h.up s o hs
  · exact h.grow d s o hs hi (.lit false i)

/-- `b` is an operator, negated when `s`, that can be taken away for `q` and
leaves `d`. -/
def Strip (q : Nat) (s : Bool) (b d : Tr) : Prop :=
  (q = 1 ∧ ∃ o, b = .un s o d) ∨ (q = 2 ∧ ∃ e o z, Leaf z ∧ b = mk e s o d z)

theorem Strip.x {q s b d} (h : Strip q s b d) (f) : Strip q (s ^^ f) (b.x f) d := by
  rcases h with ⟨rfl, o, rfl⟩ | ⟨rfl, e, o, z, hz, rfl⟩
  · exact .inl ⟨rfl, o, rfl⟩
  · exact .inr ⟨rfl, e, o, z, hz, by simp⟩

theorem Strip.of_x {q s b d f} (h : Strip q s (b.x f) d) : Strip q (s ^^ f) b d := by
  simpa using h.x f

theorem Strip.move {q s b d} (h : Strip q s b d) : TMove S q b (d.x s) := by
  rcases h with ⟨rfl, o, rfl⟩ | ⟨rfl, e, o, z, hz, rfl⟩
  · exact .dropUn s o d
  · exact .drop e s o d z hz

theorem mk_cases {d s o a b d' s' o' a' b'} (h : mk d s o a b = mk d' s' o' a' b') :
    s = s' ∧ o = o' ∧ ((d = d' ∧ a = a' ∧ b = b') ∨ (d = !d' ∧ a = b' ∧ b = a')) := by
  cases d <;> cases d' <;> simp [mk] at h <;> simp [h]

theorem bin_mk (s o a b) : Tr.bin s o a b = mk false s o a b := rfl
theorem mk_turn (d s o a b) : mk (!d) s o a b = mk d s o b a := by cases d <;> rfl

theorem tt_moves {k s c} (h : TMove S k (.tt s) c) : Direct S k (.tt s) c := by
  generalize hb : Tr.tt s = b at h ⊢
  cases h with
  | neg => exact .inl ⟨rfl, rfl⟩
  | up s' o' _ hs => exact .inr (.inl ⟨rfl, s', o', hs, rfl⟩)
  | add d s' o' _ i hs hi => exact .inr (.inr ⟨rfl, d, s', o', i, hs, hi, rfl⟩)
  | drop d => cases d <;> cases hb
  | _ => cases hb

theorem lit_moves {k s i c} (h : TMove S k (.lit s i) c) :
    Direct S k (.lit s i) c ∨ (k = 1 ∧ ∃ j, S j ∧ c = .lit s j) := by
  generalize hb : Tr.lit s i = b at h ⊢
  cases h with
  | neg => exact .inl (.inl ⟨rfl, rfl⟩)
  | up s' o' _ hs => exact .inl (.inr (.inl ⟨rfl, s', o', hs, rfl⟩))
  | add d s' o' _ i hs hi => exact .inl (.inr (.inr ⟨rfl, d, s', o', i, hs, hi, rfl⟩))
  | lit s i j hj => cases hb; exact .inr ⟨rfl, j, hj, rfl⟩
  | drop d => cases d <;> cases hb
  | _ => cases hb

theorem un_moves {k s o y c} (h : TMove S k (.un s o y) c) : Direct S k (.un s o y) c ∨
    (k = 1 ∧ c = y.x s) ∨ (k = 1 ∧ ∃ o', c = .un s o' y) ∨
    ∃ y', TMove S k y y' ∧ c = .un s o y' := by
  generalize hb : Tr.un s o y = b at h
  cases h with
  | swap | lit | bin | inL | inR => cases hb
  | neg => exact .inl (.inl ⟨rfl, rfl⟩)
  | up s' o' _ hs => exact .inl (.inr (.inl ⟨rfl, s', o', hs, rfl⟩))
  | add d s' o' _ i hs hi => exact .inl (.inr (.inr ⟨rfl, d, s', o', i, hs, hi, rfl⟩))
  | dropUn => cases hb; exact .inr (.inl ⟨rfl, rfl⟩)
  | un s o o' => cases hb; exact .inr (.inr (.inl ⟨rfl, o', rfl⟩))
  | drop d => cases d <;> cases hb
  | inUn s o h => cases hb; exact .inr (.inr (.inr ⟨_, h, rfl⟩))

theorem mk_moves {k d s o y z c} (h : TMove S k (mk d s o y z) c) :
    Direct S k (mk d s o y z) c ∨
    (k = 0 ∧ Bin.comm o ∧ c = mk (!d) s o y z) ∨ (k = 1 ∧ ∃ o', c = mk d s o' y z) ∨
    (k = 2 ∧ Leaf z ∧ c = y.x s) ∨ (k = 2 ∧ Leaf y ∧ c = z.x s) ∨
    (∃ y', TMove S k y y' ∧ c = mk d s o y' z) ∨ ∃ z', TMove S k z z' ∧ c = mk d s o y z' := by
  generalize hb : mk d s o y z = b at h
  cases h with
  | lit | dropUn | un | inUn => cases d <;> cases hb
  | neg => exact .inl (.inl ⟨rfl, rfl⟩)
  | up s' o' _ hs => exact .inl (.inr (.inl ⟨rfl, s', o', hs, rfl⟩))
  | add d s' o' _ i hs hi => exact .inl (.inr (.inr ⟨rfl, d, s', o', i, hs, hi, rfl⟩))
  | swap s o a b hc =>
    refine .inr (.inl ⟨rfl, ?_⟩)
    cases d <;> cases hb <;> exact ⟨hc, rfl⟩
  | bin s o o' =>
    refine .inr (.inr (.inl ⟨rfl, o', ?_⟩))
    cases d <;> cases hb <;> rfl
  | drop d' s' o' a w hw =>
    obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := mk_cases hb
    · exact .inr (.inr (.inr (.inl ⟨rfl, hw, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hw, rfl⟩))))
  | inL s o c h =>
    cases d <;> cases hb
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, h, rfl⟩)))))
  | inR s o c h =>
    cases d <;> cases hb
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, h, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h, rfl⟩)))))

/-- A move that adds nothing at the root goes alike under a negation, and it
leaves the sign unless it takes the root away. -/
theorem move_kinds {k b c} (h : TMove S k b c) : Direct S k b c ∨
    (∀ f, TMove S k (b.x f) (c.x f)) ∧
      (c.sign = b.sign ∨ ∃ d, Strip k b.sign b d ∧ c = d.x b.sign) := by
  cases h with
  | neg => exact .inl (.inl ⟨rfl, rfl⟩)
  | up s' o' _ hs => exact .inl (.inr (.inl ⟨rfl, s', o', hs, rfl⟩))
  | add d s' o' _ i hs hi => exact .inl (.inr (.inr ⟨rfl, d, s', o', i, hs, hi, rfl⟩))
  | swap s o a b h => exact .inr ⟨fun f => .swap _ o a b h, .inl rfl⟩
  | lit s i j h => exact .inr ⟨fun f => .lit _ i j h, .inl rfl⟩
  | un s o o' a => exact .inr ⟨fun f => .un _ o o' a, .inl rfl⟩
  | bin s o o' a b => exact .inr ⟨fun f => .bin _ o o' a b, .inl rfl⟩
  | inUn s o h => exact .inr ⟨fun f => .inUn _ o h, .inl rfl⟩
  | inL s o c h => exact .inr ⟨fun f => .inL _ o c h, .inl rfl⟩
  | inR s o c h => exact .inr ⟨fun f => .inR _ o c h, .inl rfl⟩
  | dropUn s o a =>
    exact .inr ⟨fun f => by simpa using TMove.dropUn (S := S) (s ^^ f) o a,
      .inr ⟨a, .inl ⟨rfl, o, rfl⟩, rfl⟩⟩
  | drop d s o a z h =>
    exact .inr ⟨fun f => by simpa using TMove.drop (S := S) d (s ^^ f) o a z h,
      .inr ⟨a, .inr ⟨rfl, d, o, z, h, by simp⟩, by simp⟩⟩

/-! ## The edits are closed under moves -/

/-- `T y` is something, of cost `w`, put above `y` and under a negation. -/
structure Wrap (S : Nat → Prop) (p : Bool) (w : Nat) (T : Tr → Tr) : Prop where
  under {m a y} : Ed S p m a y → y.sign = true → Ed S p (m + w) a (T (y.x true))
  over {m a y} : Ed S p m a y → Ed S p (m + w) a ((T y).x true)

theorem Wrap.un (o) : Wrap S p 1 (.un true o) where
  under h hs := h.up true o fun _ => hs
  over h := by simpa using h.up false o (by simp)

theorem Wrap.bin (d o) {i j g} (hi : S i) (hg : Ed S p j (.lit false i) g) :
    Wrap S p (j + 2) (fun y => Tr.mk d true o y g) where
  under h hs := (h.grow d true o (fun _ => hs) hi hg).le (by omega)
  over h := by
    have := h.grow d false o (by simp) hi hg
    simp at this ⊢
    exact this.le (by omega)

theorem Wrap.both {w T} (hw : Wrap S p w T) {m a y} (h : Ed S p m a y) :
    Ed S p (m + w + 1) a (T y) := by simpa using (hw.over h).neg

/-- Moves from edits whose costs sum to less than `N`. -/
def Below (S : Nat → Prop) (p : Bool) (N : Nat) : Prop :=
  ∀ {n k a b c}, Ed S p n a b → TMove S k b c → n + k < N → Ed S p (n + k) a c

/-- What is under a negation can lose its root for something else. -/
theorem put_for_root {N w T} (hp : p = true) (hN : Below S p N) (hw : Wrap S p w T) {n a b}
    (h : Ed S p n a b) : ∀ {q d}, n + q ≤ N → Strip q true b d → d.sign = true →
      Ed S p (n + q + w) a (T d) := by
  induction h with
  | weak _ ih => intro q d hn hb hd; exact (ih (by omega) hb hd).le (by omega)
  | tt | lit | atom =>
    intro q d _ hb; rcases hb with ⟨_, o, hb⟩ | ⟨_, e, o, z, _, hb⟩
    · cases hb
    · cases e <;> cases hb
  | neg h _ =>
    intro q d hn hb hd
    have := hw.both (hN h (hb.of_x.move (S := S)) (by omega))
    simp at this; exact this.le (by omega)
  | unK s o h _ =>
    intro q d hn hb hd
    rcases hb with ⟨rfl, o', hb⟩ | ⟨_, e, o, z, _, hb⟩
    · cases hb
      have := (hw.over h).unD true o
      simp at this; exact this.le (by omega)
    · cases e <;> cases hb
  | unO s o o' h _ =>
    intro q d hn hb hd
    rcases hb with ⟨rfl, o', hb⟩ | ⟨_, e, o, z, _, hb⟩
    · cases hb
      have := (hw.over h).unD true o
      simp at this; exact this.le (by omega)
    · cases e <;> cases hb
  | unD s o h ih =>
    intro q d hn hb hd
    cases s
    · have := (ih (q := q) (by omega) (by simpa using hb) hd).unD false o
      simp at this; exact this.le (by omega)
    · have := (hw.over (hN h (hb.of_x.move (S := S)) (by omega))).unD true o
      simp at this; exact this.le (by omega)
  | binD e s o b h ih =>
    intro q d hn hb hd
    cases s
    · have := (ih (q := q) (by omega) (by simpa using hb) hd).binD e false o b
      simp at this; exact this.le (by omega)
    · have := (hw.over (hN h (hb.of_x.move (S := S)) (by omega))).binD e true o b
      simp at this; exact this.le (by omega)
  | binK s ha hb' hc _ _ =>
    rename_i o0 _ _ l r _ _ _ _
    intro q d hn hb hd
    rcases hb with ⟨_, o, hb⟩ | ⟨rfl, e, o, z, hz, hb⟩
    · unfold Tr.mk at hb; split at hb <;> cases hb
    · obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := mk_cases hb
      · have := (hw.over ha).binD false true o0 r
        have hr := red_leaf hb' hz
        simp at this; exact this.le (by omega)
      · have := (hw.over hb').binD true true o0 l
        have hr := red_leaf ha hz
        simp at this; exact this.le (by omega)
  | up s o h hs _ =>
    intro q d hn hb hd
    rcases hb with ⟨rfl, o', hb⟩ | ⟨_, e, o, z, _, hb⟩
    · cases hb; simp [hs rfl] at hd
    · cases e <;> cases hb
  | grow e s o h hs hi hy _ _ =>
    intro q d hn hb hd
    rcases hb with ⟨_, o, hb⟩ | ⟨rfl, e', o', z, hz, hb⟩
    · cases e <;> cases hb
    · obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := mk_cases hb
      · simp [hs rfl] at hd
      · have := past_leaf hp h hz (hw.over hy) hi
        simp at this; exact this.le (by omega)
  | put s f hp' hi h ih =>
    intro q d hn hb hd
    cases f
    · have := (ih (q := q) (by omega) (by simpa using hb) hd).put s false hp' hi
      simp at this; exact this.le (by omega)
    · have := (hw.over (hN h (hb.of_x.move (S := S)) (by omega))).put s true hp' hi
      simp at this; exact this.le (by omega)

/-- A move under an operator that is put above an edit. -/
theorem move_under {N w T} (hp : p = true) (hN : Below S p N) (hw : Wrap S p w T) {n a b}
    (h : Ed S p n a b) (ih : ∀ {k c}, n + k ≤ N → TMove S k b c → Ed S p (n + k) a c)
    {s k c} (hs : s = true → b.sign = true) (hn : n + k ≤ N) (hm : TMove S k (b.x s) c) :
    Ed S p (n + k + w) a ((T c).x !s) := by
  cases s
  · exact hw.over (ih hn (by simpa using hm))
  have hs := hs rfl
  rcases move_kinds hm with hd | ⟨hx, hc⟩
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, s', o, hs', rfl⟩ | ⟨rfl, d, s', o, i, hs', hi, rfl⟩
    · have := hw.both h
      simp; exact this.le (by omega)
    · cases s'
      · have := hw.under (h.up true o fun _ => hs) rfl
        simpa using this
      · simp [hs] at hs'
    · cases s'
      · have := hw.under (h.grow d true o (fun _ => hs) hi (.lit false i)) (by simp)
        simpa using this
      · simp [hs] at hs'
  · have hx := hx true
    simp at hx
    cases hcs : c.sign
    · have := hw.under (ih hn hx) (by simp [hcs])
      simpa using this
    · rcases hc with hc | ⟨d, hd, rfl⟩
      · simp [hs, hcs] at hc
      · simp [hs] at hd hcs ⊢
        exact put_for_root hp hN hw h hn (by simpa using hd.of_x) hcs

/-- An edit that is moved is an edit, at no more than the sum of the costs. -/
theorem Ed.move (hp : p = true) {n k a b c} (h : Ed S p n a b) (hm : TMove S k b c) :
    Ed S p (n + k) a c := by
  suffices hall : ∀ N, Below S p N from hall (n + k + 1) h hm (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro n k a b c _ _ hn; omega
  | succ N hN =>
  intro n k a b c h hm hn
  replace hn := Nat.le_of_lt_succ hn
  revert hm
  induction h generalizing k c with
  | weak _ ih => intro hm; exact (ih (by omega) hm).le (by omega)
  | tt s => intro hm; exact (Ed.tt s).direct (tt_moves hm)
  | lit s i =>
    intro hm
    rcases lit_moves hm with hd | ⟨rfl, j, hj, rfl⟩
    · exact (Ed.lit s i).direct hd
    · exact .atom _ _ _ hj
  | atom s i j hj =>
    intro hm
    rcases lit_moves hm with hd | ⟨rfl, j, hj', rfl⟩
    · exact (Ed.atom s i j hj).direct hd
    · exact (Ed.atom _ _ _ hj').weak
  | neg h ih =>
    intro hm
    rcases move_kinds hm with hd | ⟨hx, _⟩
    · exact h.neg.direct hd
    · have hx := hx true; simp at hx
      have := (ih (by omega) hx).neg
      simp at this; exact this.le (by omega)
  | unD s o h ih =>
    intro hm
    rcases move_kinds hm with hd | ⟨hx, _⟩
    · exact (h.unD s o).direct hd
    · have hx := hx s; simp at hx
      have := (ih (by omega) hx).unD s o
      simp at this; exact this.le (by omega)
  | binD d s o b h ih =>
    intro hm
    rcases move_kinds hm with hd | ⟨hx, _⟩
    · exact (h.binD d s o b).direct hd
    · have hx := hx s; simp at hx
      have := (ih (by omega) hx).binD d s o b
      simp at this; exact this.le (by omega)
  | put s f hp' hi h ih =>
    intro hm
    rcases move_kinds hm with hd | ⟨hx, _⟩
    · exact (h.put s f hp' hi).direct hd
    · have hx := hx f; simp at hx
      have := (ih (by omega) hx).put s f hp' hi
      simp at this; exact this.le (by omega)
  | unK s o h ih =>
    intro hm
    rcases un_moves hm with hd | ⟨rfl, rfl⟩ | ⟨rfl, o', rfl⟩ | ⟨y, hy, rfl⟩
    · exact (h.unK s o).direct hd
    · exact h.unD s o
    · exact h.unO s o o'
    · exact (ih hn hy).unK s o
  | unO s o o' h ih =>
    intro hm
    rcases un_moves hm with hd | ⟨rfl, rfl⟩ | ⟨rfl, o'', rfl⟩ | ⟨y, hy, rfl⟩
    · exact (h.unO s o o').direct hd
    · exact (h.unD s o).weak
    · exact (h.unO s o o'').weak
    · exact ((ih (by omega) hy).unO s o o').le (by omega)
  | binK s ha hb hc iha ihb =>
    intro hm
    rcases mk_moves hm with hd | ⟨rfl, ho, rfl⟩ | ⟨rfl, o', rfl⟩ | ⟨rfl, hz, rfl⟩ | ⟨rfl, hz, rfl⟩ |
      ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (ha.binK s hb hc).direct hd
    · exact ha.binK s hb (hc.turn ho)
    · exact (ha.binK s hb (hc.op o')).le (by omega)
    · have := red_leaf hb hz
      exact (ha.binD false s _ _).le (by omega)
    · have := red_leaf ha hz
      exact (hb.binD true s _ _).le (by omega)
    · exact ((iha (by omega) hy).binK s hb hc).le (by omega)
    · exact (ha.binK s (ihb (by omega) hy) hc).le (by omega)
  | up s o h hs ih =>
    intro hm
    rcases un_moves hm with hd | ⟨rfl, rfl⟩ | ⟨rfl, o', rfl⟩ | ⟨y, hy, rfl⟩
    · exact (h.up s o hs).direct hd
    · simpa using h.weak.weak
    · exact (h.up s o' hs).weak
    · have := move_under hp hN (Wrap.un o) h ih hs (by omega) hy
      simp at this; exact this.le (by omega)
  | grow d s o h hs hi hg ih ihg =>
    intro hm
    rcases mk_moves hm with hd | ⟨rfl, ho, rfl⟩ | ⟨rfl, o', rfl⟩ | ⟨rfl, hz, rfl⟩ | ⟨rfl, hz, rfl⟩ |
      ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (h.grow d s o hs hi hg).direct hd
    · exact h.grow (!d) s o hs hi hg
    · exact (h.grow d s o' hs hi hg).weak
    · simp; exact h.le (by omega)
    · exact (past_leaf hp h hz hg hi).le (by omega)
    · have := move_under hp hN (Wrap.bin d o hi hg) h ih hs (by omega) hy
      simp at this; exact this.le (by omega)
    · exact (h.grow d s o hs hi (ihg (by omega) hy)).le (by omega)

/-- Whatever moves reach, the edits reach as cheaply. -/
theorem TChain.ed {n a b} (h : TChain S n a b) : Ed S true n a b := by
  induction h with
  | refl a => exact .refl a
  | step _ hm ih => exact ih.move rfl hm
  | weak _ ih => exact ih.weak

/-! ## The edits are no more than moves reach -/

theorem TChain.le {m n a b} (h : TChain S m a b) (hmn : m ≤ n) : TChain S n a b := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.weak

theorem TChain.trans {m n a b c} (h : TChain S m a b) (k : TChain S n b c) :
    TChain S (m + n) a c := by
  induction k with
  | refl => exact h
  | step _ hm ih => exact Nat.add_assoc .. ▸ (ih h).step hm
  | weak _ ih => exact (ih h).weak

theorem TChain.one {k a b} (h : TMove S k a b) : TChain S k a b :=
  ((TChain.refl a).step h).le (by omega)

/-- A context lifts a chain, when it lifts each move. -/
theorem TChain.map {n a b} (h : TChain S n a b) (f : Tr → Tr)
    (hf : ∀ {k a b}, TMove S k a b → TMove S k (f a) (f b)) : TChain S n (f a) (f b) := by
  induction h with
  | refl a => exact .refl _
  | step _ hm ih => exact ih.step (hf hm)
  | weak _ ih => exact ih.weak

theorem TChain.mk {m n a b a' b'} (h : TChain S m a a') (k : TChain S n b b') (d s o) :
    TChain S (m + n) (mk d s o a b) (mk d s o a' b') := by
  cases d
  · exact (h.map (.bin s o · b) (.inL s o b)).trans (k.map (.bin s o a') (.inR s o a'))
  · exact (h.map (.bin s o b) (.inR s o b)).trans (k.map (.bin s o · a') (.inL s o a'))

/-- `red` is reached. -/
theorem red_chain (a : Tr) : ∀ f, ∃ z, Leaf z ∧ TChain S (red a f) a (z.x f) := by
  induction a with
  | tt s => exact fun f => ⟨.tt (s ^^ f), .inr ⟨_, rfl⟩, by simpa [x, red] using TChain.refl (.tt s)⟩
  | lit s i =>
    refine fun f => ⟨.lit false i, .inl ⟨i, rfl⟩, ?_⟩
    cases s <;> cases f <;> simp [red, x]
    · exact .refl _
    · exact .one (.neg _)
    · exact .one (.neg _)
    · exact .refl _
  | un s o a ih =>
    intro f
    have ⟨z, hz, h⟩ := ih (s ^^ f)
    refine ⟨z, hz, ?_⟩
    have := (h.map (.un s o) (.inUn s o)).step (.dropUn s o _)
    simp only [x_x, Bool.xor_assoc, Bool.xor_comm f s] at this
    refine TChain.le (b := z.x f) ?_ (Nat.le_of_eq (Nat.add_comm _ _) : _ ≤ 1 + red a (s ^^ f))
    cases s <;> cases f <;> simpa using this
  | bin s o a b iha ihb =>
    intro f
    have side : ∀ d a b, (∀ f, ∃ z, Leaf z ∧ TChain S (red a f) a (z.x f)) →
        (∀ f, ∃ z, Leaf z ∧ TChain S (red b f) b (z.x f)) →
        ∃ z, Leaf z ∧ TChain S (red a (s ^^ f) + (red b false + 2)) (mk d s o a b) (z.x f) := by
      intro d a b ha hb
      have ⟨z, hz, h⟩ := ha (s ^^ f)
      have ⟨y, hy, k⟩ := hb false
      refine ⟨z, hz, ?_⟩
      have := (h.mk k d s o).step (.drop d s o _ _ (by simpa using hy))
      refine TChain.le (b := z.x f) ?_ (Nat.le_of_eq (Nat.add_assoc _ _ _))
      cases s <;> cases f <;> simpa using this
    simp only [red]
    rcases Nat.le_total (red a (s ^^ f) + (red b false + 2)) (red b (s ^^ f) + (red a false + 2))
      with h | h
    · rw [Nat.min_eq_left h]; exact side false a b iha ihb
    · rw [Nat.min_eq_right h]; exact side true b a ihb iha

theorem Sw.chain {c o o' d} (h : Sw c o o' d) (s a b) :
    TChain S c (.bin s o a b) (mk d s o' a b) := by
  induction h with
  | refl => exact .refl _
  | @op _ _ o' d o'' _ ih => cases d <;> exact ih.step (.bin s o' o'' _ _)
  | @turn _ _ o' d _ hc ih => cases d <;> exact ih.step (.swap s o' _ _ hc)

theorem Ed.chain (h : Ed S false n a b) : TChain S n a b := by
  induction h with
  | weak _ ih => exact ih.weak
  | tt | lit => exact .refl _
  | atom s i j hj => exact .one (.lit s i j hj)
  | unK s o _ ih => exact ih.map (.un s o) (.inUn s o)
  | unO s o o' _ ih => exact (ih.map (.un s o) (.inUn s o)).step (.un s o o' _)
  | unD s o _ ih => exact (ih.map (.un s o) (.inUn s o)).step (.dropUn s o _)
  | binK s _ _ hc iha ihb => exact (iha.mk ihb false s _).trans (hc.chain s _ _)
  | binD d s o b _ ih =>
    have ⟨z, hz, h⟩ := red_chain (S := S) b false
    exact (ih.mk h d s o).step (.drop d s o _ _ (by simpa using hz))
  | neg _ ih => exact ih.step (.neg _)
  | up s o _ hs ih => exact ih.step (.up s o _ hs)
  | grow d s o _ hs hi _ ih ihy =>
    exact ((ih.step (.add d s o _ _ hs hi)).trans ((TChain.refl _).mk ihy d s o)).le (by omega)
  | put _ _ hp => cases hp

/-! ## A constant need not be put for anything -/

/-- Equivalence, kept by every operator, for which a true conjunct and a false
disjunct change nothing. Equivalence on infinite words is one ([`Same`]), and
so is equivalence on finite words. -/
structure Cong (E : Tr → Tr → Prop) : Prop where
  refl a : E a a
  trans {a b c} : E a b → E b c → E a c
  x {a b} (f) : E a b → E (a.x f) (b.x f)
  un {a b} (s o) : E a b → E (.un s o a) (.un s o b)
  bin {a b a' b'} (d s o) : E a a' → E b b' → E (mk d s o a b) (mk d s o a' b')
  and_tt a : E a (.bin false .and (.tt false) a)
  or_ff a : E a (.bin false .or (.tt true) a)

/-- Each edit has an equal in meaning and sign that puts nothing for a
constant and costs no more. -/
theorem Ed.no_put {E} (hE : Cong E) {p n a b} (h : Ed S p n a b) :
    ∃ b', Ed S false n a b' ∧ b.sign = b'.sign ∧ E b b' := by
  induction h with
  | weak _ ih => have ⟨b', h, hb⟩ := ih; exact ⟨b', h.weak, hb⟩
  | tt s => exact ⟨_, .tt s, rfl, hE.refl _⟩
  | lit s i => exact ⟨_, .lit s i, rfl, hE.refl _⟩
  | atom s i j hj => exact ⟨_, .atom s i j hj, rfl, hE.refl _⟩
  | unK s o _ ih => have ⟨b', h, _, hb⟩ := ih; exact ⟨_, h.unK s o, rfl, hE.un s o hb⟩
  | unO s o o' _ ih => have ⟨b', h, _, hb⟩ := ih; exact ⟨_, h.unO s o o', rfl, hE.un s o' hb⟩
  | unD s o _ ih =>
    have ⟨b', h, hs, hb⟩ := ih; exact ⟨_, h.unD s o, by simp [hs], hE.x s hb⟩
  | binK s _ _ hc iha ihb =>
    have ⟨_, ha, _, hea⟩ := iha
    have ⟨_, hb, _, heb⟩ := ihb
    exact ⟨_, ha.binK s hb hc, by simp, hE.bin _ s _ hea heb⟩
  | binD d s o b _ ih =>
    have ⟨b', h, hs, hb⟩ := ih; exact ⟨_, h.binD d s o b, by simp [hs], hE.x s hb⟩
  | neg _ ih => have ⟨b', h, hs, hb⟩ := ih; exact ⟨_, h.neg, by simp [hs], hE.x true hb⟩
  | up s o _ hk ih =>
    have ⟨b', h, hs, hb⟩ := ih
    exact ⟨_, h.up s o (fun e => hs ▸ hk e), rfl, hE.un s o (hE.x s hb)⟩
  | grow d s o _ hk hi _ ih ihy =>
    have ⟨b', h, hs, hb⟩ := ih
    have ⟨y', hy, _, hey⟩ := ihy
    exact ⟨_, h.grow d s o (fun e => hs ▸ hk e) hi hy, by simp, hE.bin d s o (hE.x s hb) hey⟩
  | @put s f n i y _ hi _ ih =>
    have ⟨y', hy, hs, he⟩ := ih
    -- `y.x f` without its sign.
    have body : ∀ g, Ed S false (n + 1) (.lit false i) (y'.x g) := by
      intro g; cases g
      · simpa using hy.weak
      · exact hy.neg
    cases hr : (y.x f).sign
    · refine ⟨.bin false (if s then .or else .and) (.tt s) (y'.x f), ?_, rfl, ?_⟩
      · have := (Ed.tt (S := S) (p := false) s).grow false false (if s then .or else .and)
          (by simp) hi (body f)
        simp [Tr.mk] at this
        exact this.le (by omega)
      · refine hE.trans (hE.x f he) ?_
        cases s
        · exact hE.and_tt _
        · exact hE.or_ff _
    · refine ⟨.bin true .and (.tt false) (y'.x (f ^^ true)), ?_, rfl, ?_⟩
      · have ht : Ed S false 1 (.tt s) (.tt true) := by
          cases s
          · exact (Ed.tt false).neg
          · exact (Ed.tt true).weak
        have := ht.grow false true .and (fun _ => rfl) hi (body (f ^^ true))
        simp [Tr.mk] at this ⊢
        exact this.le (by omega)
      · have := hE.x true (hE.trans (hE.x (f ^^ true) he) (hE.and_tt _))
        simpa using this

/-- **The listing is complete.** Whatever moves over the atoms `S` reach for
`n` is equivalent to an edit of cost `n` or less, and every edit is reached. -/
theorem edits_are_reached {E} (hE : Cong E) {n a} :
    (∀ b, TChain S n a b → ∃ b', Ed S false n a b' ∧ E b b') ∧
      ∀ b, Ed S false n a b → TChain S n a b :=
  ⟨fun _ h => have ⟨b', h, _, he⟩ := h.ed.no_put hE; ⟨b', h, he⟩, fun _ h => h.chain⟩

/-- `a` as a formula. -/
def Tr.fm : Tr → Fm
  | .tt s => if s then .ff else .tt
  | .lit s i => if s then .not (.atom i) else .atom i
  | .un s o a => if s then .not (o.mk a.fm) else o.mk a.fm
  | .bin s o a b => if s then .not (o.mk a.fm b.fm) else o.mk a.fm b.fm

/-- Equivalence on infinite words, at every position. -/
def Same (a b : Tr) : Prop := ∀ ρ, a.fm.eval ρ = b.fm.eval ρ

theorem eval_x (a : Tr) (ρ) : (a.x true).fm.eval ρ = neg (a.fm.eval ρ) := by
  have nn : ∀ P : Pred, neg (neg P) = P := fun P => funext fun t => by simp [neg]
  cases a with
  | tt s => cases s <;> funext t <;> simp [x, Tr.fm, Fm.eval, neg]
  | lit s | un s | bin s => cases s <;> simp [x, Tr.fm, Fm.eval, nn]

theorem same_cong : Cong Same where
  refl _ _ := rfl
  trans h k ρ := (h ρ).trans (k ρ)
  x f h ρ := by
    cases f
    · simpa using h ρ
    · rw [eval_x, eval_x, h ρ]
  un s o h ρ := by cases s <;> cases o <;> simp [Tr.fm, Un.mk, Fm.eval, h ρ]
  bin d s o h k ρ := by
    cases d <;> cases s <;> cases o <;> simp [Tr.mk, Tr.fm, Bin.mk, Fm.eval, h ρ, k ρ]
  and_tt a ρ := by simp [Tr.fm, Bin.mk, Fm.eval]
  or_ff a ρ := by simp [Tr.fm, Bin.mk, Fm.eval]

/-! ## Every formula has a cost -/

/-- `a` has no constant. -/
def Tr.Plain : Tr → Prop
  | .tt _ => False
  | .lit _ _ => True
  | .un _ _ a => a.Plain
  | .bin _ _ a b => a.Plain ∧ b.Plain

/-- Every atom of the formula is in `S`. -/
def Over (S : Nat → Prop) : Fm → Prop
  | .tt | .ff => True
  | .atom i => S i
  | .not a | .X a | .F a | .G a => Over S a
  | .and a b | .or a b | .imp a b | .iff a b | .U a b | .W a b | .R a b => Over S a ∧ Over S b

/-- Every atom of `a` is in `S`. -/
def Tr.Over (S : Nat → Prop) : Tr → Prop
  | .tt _ => True
  | .lit _ i => S i
  | .un _ _ a => a.Over S
  | .bin _ _ a b => a.Over S ∧ b.Over S

theorem to_lit {i} (hi : S i) (a : Tr) : ∃ n, TChain S n a (.lit false i) := by
  have ⟨z, hz, h⟩ := red_chain (S := S) a false
  simp at h
  rcases hz with ⟨j, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨_, h.step (.lit _ _ _ hi)⟩
  · have add : TMove S 2 (.tt s) (mk true false .and (.lit false i) (.tt s)) := by
      simpa [mk] using TMove.add (S := S) false false .and (.tt s) i (by simp) hi
    have := (h.step add).step (.drop true false .and _ _ (.inr ⟨s, rfl⟩))
    simp at this
    exact ⟨_, this⟩

theorem from_lit {i} (hi : S i) (b : Tr) (hb : b.Plain) (hs : b.Over S) :
    ∃ n, TChain S n (.lit false i) b := by
  have sign : ∀ s (b : Tr), (∃ n, TChain S n (.lit false i) b) →
      ∃ n, TChain S n (.lit false i) (b.x s) := by
    rintro (_ | _) b ⟨n, h⟩
    · exact ⟨n, by simpa using h⟩
    · exact ⟨_, h.step (.neg b)⟩
  induction b with
  | tt => exact hb.elim
  | lit s j =>
    have := sign s (.lit false j) ⟨_, .one (.lit false i j hs)⟩
    simpa [x] using this
  | un s o a ih =>
    have ⟨_, h⟩ := ih hb hs
    have := sign s (.un false o a) ⟨_, by simpa using h.step (.up false o a (by simp))⟩
    simpa using this
  | bin s o a b iha ihb =>
    have ⟨_, ha⟩ := iha hb.1 hs.1
    have ⟨_, hb⟩ := ihb hb.2 hs.2
    have := ha.step (.add false false o a i (by simp) hi)
    simp at this
    have := sign s (.bin false o a b) ⟨_, this.trans ((TChain.refl a).mk hb false false o)⟩
    simpa [x] using this

/-- `n` is the least cost from `a` to `b` by moves over `S`. -/
def TCost (S : Nat → Prop) (a b : Tr) (n : Nat) : Prop :=
  TChain S n a b ∧ ∀ m, TChain S m a b → n ≤ m

theorem exists_tcost {i} (hi : S i) (a : Tr) {b : Tr} (hb : b.Plain) (hs : b.Over S) :
    ∃ n, TCost S a b n := by
  have ⟨_, h₁⟩ := to_lit hi a
  have ⟨_, h₂⟩ := from_lit hi b hb hs
  exact exists_least ⟨_, h₁.trans h₂⟩

/-- Every formula, as a tree with its constants written `i ∨ ¬i` and
`i ∧ ¬i`. -/
def plain (i : Nat) : Fm → Tr
  | .tt => .bin false .or (.lit false i) (.lit true i)
  | .ff => .bin false .and (.lit false i) (.lit true i)
  | .atom j => .lit false j
  | .not a => (plain i a).x true
  | .X a => .un false .X (plain i a)
  | .F a => .un false .F (plain i a)
  | .G a => .un false .G (plain i a)
  | .and a b => .bin false .and (plain i a) (plain i b)
  | .or a b => .bin false .or (plain i a) (plain i b)
  | .imp a b => .bin false .imp (plain i a) (plain i b)
  | .iff a b => .bin false .iff (plain i a) (plain i b)
  | .U a b => .bin false .U (plain i a) (plain i b)
  | .W a b => .bin false .W (plain i a) (plain i b)
  | .R a b => .bin false .R (plain i a) (plain i b)

theorem x_plain (a : Tr) (f) : ((a.x f).Plain ↔ a.Plain) ∧ ((a.x f).Over S ↔ a.Over S) := by
  cases a <;> simp [Tr.Plain, Tr.Over]

/-- Every formula over `S` is equivalent to a tree over `S` without
constants. -/
theorem plain_form {i} (hi : S i) (ψ : Fm) : (plain i ψ).Plain ∧
    (Over S ψ → (plain i ψ).Over S) ∧ ∀ ρ, (plain i ψ).fm.eval ρ = ψ.eval ρ := by
  induction ψ with
  | tt => exact ⟨⟨trivial, trivial⟩, fun _ => ⟨hi, hi⟩,
      fun ρ => funext fun t => by simp [plain, Tr.fm, Bin.mk, Fm.eval, neg, em]⟩
  | ff => exact ⟨⟨trivial, trivial⟩, fun _ => ⟨hi, hi⟩,
      fun ρ => funext fun t => by simp [plain, Tr.fm, Bin.mk, Fm.eval, neg]⟩
  | atom j => exact ⟨trivial, id, fun _ => rfl⟩
  | not a ih =>
    exact ⟨(x_plain (S := S) _ _).1.2 ih.1, fun h => (x_plain _ _).2.2 (ih.2.1 h),
      fun ρ => by rw [plain, eval_x, ih.2.2]; rfl⟩
  | X a ih | F a ih | G a ih =>
    exact ⟨ih.1, ih.2.1, fun ρ => by simp [plain, Tr.fm, Un.mk, Fm.eval, ih.2.2]⟩
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb | iff a b iha ihb | U a b iha ihb
  | W a b iha ihb | R a b iha ihb =>
    exact ⟨⟨iha.1, ihb.1⟩, fun h => ⟨iha.2.1 h.1, ihb.2.1 h.2⟩,
      fun ρ => by simp [plain, Tr.fm, Bin.mk, Fm.eval, iha.2.2, ihb.2.2]⟩

/-! ## Other atoms make nothing cheaper -/

/-- `a` with each atom `j` as `f j`. -/
def rename (f : Nat → Nat) : Tr → Tr
  | .tt s => .tt s
  | .lit s i => .lit s (f i)
  | .un s o a => .un s o (rename f a)
  | .bin s o a b => .bin s o (rename f a) (rename f b)

theorem rename_x (f) (a : Tr) (g) : rename f (a.x g) = (rename f a).x g := by cases a <;> rfl
theorem rename_sign (f) (a : Tr) : (rename f a).sign = a.sign := by cases a <;> rfl
theorem rename_mk (f d s o a b) :
    rename f (mk d s o a b) = mk d s o (rename f a) (rename f b) := by cases d <;> rfl

theorem TMove.rename {S' : Nat → Prop} {f : Nat → Nat} (hf : ∀ j, S (f j)) {k a b}
    (h : TMove S' k a b) : TMove S k (rename f a) (rename f b) := by
  induction h with
  | swap s o a b h => exact .swap s o _ _ h
  | neg a => rw [rename_x]; exact .neg _
  | lit s i j => exact .lit s _ _ (hf j)
  | up s o a h => simp only [Gawain.rename, rename_x]; exact .up s o _ (by rwa [rename_sign])
  | dropUn s o a => rw [rename_x]; exact .dropUn s o _
  | un s o o' a => exact .un s o o' _
  | bin s o o' a b => exact .bin s o o' _ _
  | add d s o a i h =>
    rw [rename_mk, rename_x]; exact .add d s o _ _ (by rwa [rename_sign]) (hf i)
  | drop d s o a z hz =>
    rw [rename_mk, rename_x]
    refine .drop d s o _ _ ?_
    rcases hz with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  | inUn s o _ ih => exact .inUn s o ih
  | inL s o c _ ih => exact .inL s o _ ih
  | inR s o c _ ih => exact .inR s o _ ih

theorem rename_over {f : Nat → Nat} (hf : ∀ j, S j → f j = j) {a : Tr} (h : a.Over S) :
    rename f a = a := by
  induction a with
  | tt => rfl
  | lit s i => simp [rename, hf i h]
  | un s o a ih => simp [rename, ih h]
  | bin s o a b iha ihb => simp [rename, iha h.1, ihb h.2]

/-- A chain between two formulas over `S` can keep to `S` at the same cost. -/
theorem chain_over {S' : Nat → Prop} {i} (hi : S i) {n a b} (h : TChain S' n a b)
    (ha : a.Over S) (hb : b.Over S) : TChain S n a b := by
  let f := fun j => if S j then j else i
  have hin : ∀ j, S (f j) := fun j => by by_cases hj : S j <;> simp [f, hj, hi]
  have hid : ∀ j, S j → f j = j := fun j hj => by simp [f, hj]
  have go : ∀ {n a b}, TChain S' n a b → TChain S n (rename f a) (rename f b) := by
    intro n a b h
    induction h with
    | refl a => exact .refl _
    | step _ hm ih => exact ih.step (hm.rename hin)
    | weak _ ih => exact ih.weak
  have := go h
  rwa [rename_over hid ha, rename_over hid hb] at this

/-! ## The answer is global -/

/-- No edit of `φ` over the atoms `S` within a cost below `c` is a repair, and
`A` covers those within `c`. Then every repair over `S` without constants, of
any size, costs `c` or more, and one of cost `c` is implied by a member. `Rep`,
`Le`, and `E` can be any property, relation, and equivalence that agree, so
this holds for finite words as it does for infinite ones. -/
theorem answer_is_global {E} (hE : Cong E) {i} (hi : S i) {Rep : Tr → Prop}
    {Le : Tr → Tr → Prop} (hrep : ∀ {b b'}, E b b' → Rep b → Rep b')
    (hle : ∀ {a b b'}, E b b' → Le a b' → Le a b) {φ : Tr} {c : Nat} {A : List Tr}
    (hbelow : ∀ b n, n < c → Ed S false n φ b → ¬ Rep b)
    (hcover : ∀ b, Ed S false c φ b → Rep b → ∃ a ∈ A, Le a b)
    {ψ : Tr} (hψ : ψ.Plain) (hs : ψ.Over S) (hr : Rep ψ) :
    ∃ n, TCost S φ ψ n ∧ c ≤ n ∧ (n = c → ∃ a ∈ A, Le a ψ) := by
  have ⟨n, hn⟩ := exists_tcost hi φ hψ hs
  have ⟨b, hb, he⟩ := (edits_are_reached hE).1 ψ hn.1
  refine ⟨n, hn, Nat.le_of_not_lt fun hlt => hbelow b n hlt hb (hrep he hr), ?_⟩
  rintro rfl
  have ⟨a, ha, h⟩ := hcover b hb (hrep he hr)
  exact ⟨a, ha, hle he h⟩

end Gawain
