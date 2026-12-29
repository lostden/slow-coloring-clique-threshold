module
public import DenseTrees.Sharp

/-! Explicit trees with a central clique and a prescribed omitted neighbour. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

lemma make_tree (q : Clique G Q) (d : Disjoint Q L) (g : Free G L)
    (a : ∀ x ∈ L, f x ∈ Q) (b : ∀ x ∈ L, ∀ y ∈ Q, G.Adj x y ↔ y ≠ f x) :
    KTree G Q.card (Q ∪ L) := by
  induction L using Finset.induction_on with
  | empty => rw [union_empty]; exact .start rfl q
  | @insert x L i ih =>
    have j : L ⊆ insert x L := subset_insert _ _
    have y := mem_insert_self x L
    have v := a _ y
    have t := ih (d.mono_right j) (g.sub j) (fun _ m => a _ (j m)) (fun _ m => b _ (j m))
    rw [union_insert]
    have z := erase_subset (f x) Q
    refine .step t (fun m => (mem_union.mp m).elim (fun s => disjoint_left.mp d s y) i)
      (z.trans subset_union_left) (card_erase_add_one v) (q.sub z) ?_
    intro u h
    rcases mem_union.mp h with m|m
    · rw [b _ y _ m,mem_erase]
      exact ⟨fun e => ⟨e,m⟩,And.left⟩
    · exact iff_of_false (g y (j m)) (fun k => disjoint_left.mp d (z k) (j m))

def fan (h : ℕ) (f : ℕ → ℕ) : Graph ℕ where
  Adj x y := x ≠ y ∧
    ((x < h ∧ y < h) ∨ (x < h ∧ h ≤ y ∧ x ≠ f y) ∨ (y < h ∧ h ≤ x ∧ y ≠ f x))
  symm := by intro x y p; dsimp at *; omega
  loop := fun _ v => v.1 rfl

def leaves (h t : ℕ) := (range t).image fun i => h+i

lemma leaf_card (h t : ℕ) : (leaves h t).card = t := by
  unfold leaves
  rw [card_image_of_injOn (by intro i _ j _ e; exact Nat.add_left_cancel e),card_range]

lemma leaf_bound {v : ℕ} (i : v ∈ leaves h t) : h ≤ v ∧ v < h+t := by
  obtain ⟨j,m,rfl⟩ := mem_image.mp i
  rw [mem_range] at m
  omega

lemma leaf_sep (h t : ℕ) : Disjoint (range h) (leaves h t) :=
  disjoint_left.mpr (fun _ i j => Nat.not_le_of_lt (mem_range.mp i) (leaf_bound j).1)

lemma fan_core (h : ℕ) (f : ℕ → ℕ) : Clique (fan h f) (range h) := by
  intro i u j v n
  exact ⟨n,.inl ⟨mem_range.mp u,mem_range.mp v⟩⟩

lemma fan_free (h t : ℕ) (f : ℕ → ℕ) : Free (fan h f) (leaves h t) := by
  intro x u y v
  have := leaf_bound u
  have := leaf_bound v
  simp only [fan]; omega

lemma fan_link (f : ℕ → ℕ) {v w : ℕ} (a : v ∈ leaves h t) (b : w ∈ range h) :
    (fan h f).Adj v w ↔ w ≠ f v := by
  have := leaf_bound a
  rw [mem_range] at b
  simp only [fan]; omega

lemma fan_tree {f : ℕ → ℕ} (a : ∀ v ∈ leaves h t, f v ∈ range h) :
    KTree (fan h f) h (range h ∪ leaves h t) := by
  have u := make_tree (fan_core h f) (leaf_sep h t) (fan_free h t f) a
    (fun _ i _ j => fan_link f i j)
  rw [card_range] at u; exact u

lemma fan_card (h t : ℕ) : (range h ∪ leaves h t).card = h+t := by
  rw [card_union_of_disjoint (leaf_sep h t),card_range,leaf_card]

def splitFan (h : ℕ) := fan h (fun v => v-h)

lemma fan_match (a : t ≤ h) :
    Matching (splitFan h) (range h) (leaves h t) (fun v => v-h) := by
  have u : ∀ v ∈ leaves h t, v-h ∈ range h := by
    intro v i
    rw [mem_range]
    have := leaf_bound i
    omega
  refine ⟨leaf_sep _ _,?_,u,?_⟩
  · intro x i y j e
    have := leaf_bound i
    have := leaf_bound j
    dsimp only at e
    omega
  · intro x i e
    exact (fan_link _ i (u x i)).mp e rfl

theorem split_exists (a : t ≤ h) :
    ∃ (G : Graph ℕ) (S : Finset ℕ) (c : ℕ → ℕ), S.card = h+t ∧
      Frame G c S h ∧ Paired c S := by
  have m := fan_match a
  have z := fan_tree m.targets
  refine ⟨splitFan h,_,_,fan_card _ _,⟨z,m.proper,?_⟩,m.paired⟩
  rw [m.colours,card_range]

theorem split_below (a : t ≤ h) (b : 4 ≤ t) (r : h < tri (t-1)) :
    ∃ (G : Graph ℕ) (S : Finset ℕ) (c : ℕ → ℕ), S.card = h+t ∧
      Frame G c S h ∧ Paired c S ∧ Price G S (tri h + tri t - 1) := by
  have m := fan_match a
  have z := fan_tree m.targets
  refine ⟨splitFan h,_,_,fan_card _ _,⟨z,m.proper,?_⟩,m.paired,?_⟩
  · rw [m.colours,card_range]
  · have p := m.strict (fan_free _ _ _) (by rw [leaf_card]; omega)
      (by rw [card_range,leaf_card]; exact r)
    rw [card_range,leaf_card] at p; exact p

end Dense
