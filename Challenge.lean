module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto

/-! Independent statement file for the threshold problem. Win is the
guaranteed excess, Price an upper bound on the total, Exact an attained
price. A tree of clique size h is a (h−1)-tree. -/

@[expose] public section
namespace Dense

open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I : Finset V} {n m : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

/-- A finite Lister strategy guaranteeing at least the indicated excess. -/
inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {n : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I →
        Win G (S \ I) (n + I.card - M.card)) :
      Win G S n

variable {c : V → V} {b h k t : ℕ}

def Price (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ k, Win G S k → S.card + k ≤ b

def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => tri i + (i+1)

def Clique (G : Graph V) (Q : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ Q → ∀ ⦃v⦄, v ∈ Q → u ≠ v → G.Adj u v

/-- A tree of cliques of order h (treewidth h−1). The first bag is a
clique, and each further vertex is attached exactly to an old (h−1)-clique. -/
inductive KTree (G : Graph V) (h : ℕ) : Finset V → Prop where
 | start {S : Finset V} (size : S.card = h) (complete : Clique G S) : KTree G h S
 | step {S Q : Finset V} {x : V} (old : KTree G h S) (fresh : x ∉ S) (sub : Q ⊆ S)
     (size : Q.card + 1 = h) (face : Clique G Q)
     (link : ∀ y ∈ S, G.Adj x y ↔ y ∈ Q) : KTree G h (insert x S)

/-- Only the values on the current position matter. A vertex can serve as
the name of a colour, so no assumption on the ambient type is needed. -/
def Proper (G : Graph V) (c : V → V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → G.Adj x y → c x ≠ c y

def cell (c : V → V) (S : Finset V) (z : V) : Finset V := S.filter fun x => c x = z

def Paired (c : V → V) (S : Finset V) : Prop := ∀ z, (cell c S z).card ≤ 2

structure Frame (G : Graph V) (c : V → V) (S : Finset V) (h : ℕ) : Prop where
 tree : KTree G h S
 proper : Proper G c S
 count : (S.image c).card = h

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

/-- A universal Lister bound and a labelled graph attaining it.
The first quantifier covers arbitrary vertex types in the base universe. -/
def Minimum (h t b : ℕ) : Prop :=
  (∀ {U : Type} [DecidableEq U] (G : Graph U) (S : Finset U),
    S.card = h+t → KTree G h S → ∃ a, b ≤ S.card+a ∧ Win G S a) ∧
  ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = h+t ∧ KTree G h S ∧ Price G S b

def Universal (G : Graph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, x ≠ y → G.Adj x y

noncomputable def universalSet (G : Graph V) (S : Finset V) : Finset V := by
  classical
  exact S.filter (Universal G S)

theorem exists_score (G : Graph V) (S : Finset V) : ∃! b, Exact G S b := by
  sorry

theorem recurrence (r : S.Nonempty) :
    Exact G S b ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ v, Exact G (S \ I) v ∧ M.card + v ≤ b) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ v, Exact G (S \ I) v ∧ b ≤ M.card + v) := by
  sorry

theorem KTree.colouring (g : KTree G h S) : ∃ c : V → V, Frame G c S h := by
  sorry

theorem Price.paired (p : Proper G c S) (u : Paired c S)
    (l : (S.image c).card = h) (q : S.card = h+t) :
    Price G S (tri h + tri t) := by
  sorry

theorem Frame.paired_lower (p : Frame G c S (k+1)) (u : Paired c S)
    (q : S.card = k+1+t) : Win G S (tri k + min (k+1) (tri (t-1))) := by
  sorry

theorem Frame.long_lower (p : Frame G c S (k+1)) (u : ¬Paired c S) :
    Win G S (tri k + k) := by
  sorry

theorem Frame.large (p : Frame G c S (k+1)) (u : ¬Paired c S) (hp : 0 < k)
    (o : k+1+5 ≤ S.card) : Win G S (tri k + (k+1)) := by
  sorry

theorem split_below (a : t ≤ h) (b : 4 ≤ t) (r : h < tri (t-1)) :
    ∃ (G : Graph ℕ) (S : Finset ℕ) (c : ℕ → ℕ), S.card = h+t ∧
      Frame G c S h ∧ Paired c S ∧ Price G S (tri h + tri t - 1) := by
  sorry

theorem threshold_iff (r : 5 ≤ t) :
    Minimum (k+1) t (tri (k+1) + tri t) ↔ tri (t-1) ≤ k+1 := by
  sorry

theorem minimizing_trees (o : S.card = k+1+t) (g : KTree G (k+1) S)
    (e : tri (t-1) < k ∨ (5 ≤ t ∧ tri (t-1) ≤ k)) :
    Exact G S (tri (k+1) + tri t) ↔
      ∃ c : V → V, Proper G c S ∧ (S.image c).card = k+1 ∧ Paired c S := by
  sorry

theorem small_minimum (r : t ≤ 4) :
    Minimum (k+1) t (tri (k+1) + t + min k (tri (t-1))) := by
  sorry

theorem five_minimum (r : 0 < k) :
    Minimum (k+1) 5 (tri (k+1) + 5 + min (k+1) 10) := by
  sorry

theorem boundary_tie :
    ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = 15 ∧ KTree G 10 S ∧
      Exact G S (tri 10 + tri 5) ∧
      ∀ c, Frame G c S 10 → ¬Paired c S := by
  sorry

theorem count_criterion (g : KTree G (k+1) S) (o : S.card = k+1+t)
    (e : tri (t-1) < k ∨ (5 ≤ t ∧ tri (t-1) ≤ k)) :
    Exact G S (tri (k+1)+tri t) ↔ (universalSet G S).card + t = k+1 := by
  sorry

theorem core_criterion (o : S.card = k+1+t) (r : 5 ≤ t) (e : tri (t-1) ≤ k) :
    (KTree G (k+1) S ∧ Exact G S (tri (k+1)+tri t)) ↔
    ∃ A U : Finset V, Disjoint U A ∧ S = U ∪ A ∧ U.card + t = k+1 ∧ A.card = t+t ∧
      (∀ x ∈ U, Universal G S x) ∧ KTree G t A ∧ universalSet G A = ∅ := by
  sorry

end Dense
