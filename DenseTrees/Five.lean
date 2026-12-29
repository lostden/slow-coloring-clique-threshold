module
public import DenseTrees.Joined
public import DenseTrees.Threshold

/-! The exceptional case of five vertices outside the starting clique. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def omitAt (h x : ℕ) := if x = h then 1 else 0

lemma leaf_base (h : ℕ) : h ∈ leaves h 5 :=
  mem_image.mpr ⟨0,by simp,rfl⟩

lemma five_count (r : 2 ≤ h) :
    (insert 0 ((leaves h 5).erase h)).card = 5 := by
  have v := card_erase_of_mem (leaf_base h)
  have j : 0 ∉ (leaves h 5).erase h := fun i => by
    have := leaf_bound (mem_of_mem_erase i)
    omega
  rw [card_insert_of_notMem j,v,leaf_card]

lemma five_tree (r : 2 ≤ h) :
    KTree (fan h (omitAt h)) h (range h ∪ leaves h 5) := by
  apply fan_tree
  intro v _
  rw [mem_range]
  unfold omitAt; split <;> omega

lemma five_broom (r : 2 ≤ h) :
    Broom (fan h (omitAt h)) 1 h 0 (insert 0 ((leaves h 5).erase h)) := by
  have z : ∀ x ∈ (leaves h 5).erase h, h < x := by
    intro x i
    have := leaf_bound (mem_of_mem_erase i)
    have := (mem_erase.mp i).1
    omega
  refine ⟨?_,mem_insert_self _ _,?_,?_,by omega,?_,?_⟩
  · intro x i y j
    rcases mem_insert.mp i with rfl|a <;> rcases mem_insert.mp j with rfl|b
    · exact (fan h (omitAt h)).loop _
    · have := z y b; simp only [fan,omitAt]; split_ifs <;> omega
    · have := z x a; simp only [fan,omitAt]; split_ifs <;> omega
    · exact fan_free h 5 _ (mem_of_mem_erase a) (mem_of_mem_erase b)
  · intro i
    have := z _ ((mem_insert.mp i).resolve_left (by decide))
    omega
  · simp; omega
  · simp [fan,omitAt]
  · intro v i n
    exact fan_free h 5 _ (leaf_base _) (mem_of_mem_erase ((mem_insert.mp i).resolve_left n))

lemma five_upper (j : ℕ) :
    Price (fan (j+2) (omitAt (j+2))) (range (j+2) ∪ leaves (j+2) 5)
      (tri (j+2) + 5 + (j+2)) := by
  let h := j+2
  let A := ((range h).erase 0).erase 1
  let L := insert 0 ((leaves h 5).erase h)
  have r : 2 ≤ h := by unfold h;omega
  have len : A.card = j := by
    unfold A
    rw [card_erase_of_mem (by simp; omega),card_erase_of_mem (by simp; omega),card_range]
    unfold h; omega
  have d : Disjoint A (deck 1 h L) := by
    apply disjoint_left.mpr
    intro x i m
    simp only [A,mem_erase,mem_range] at i
    simp only [deck,L,mem_insert,mem_erase] at m
    have w : x ∉ leaves h 5 := fun l => by have := leaf_bound l; omega
    have : x ≠ h := by omega
    tauto
  have v := (five_broom r).joined (five_count r) d
  rw [len] at v
  have s : range h ∪ leaves h 5 ⊆ A ∪ deck 1 h L := by
    intro x i
    simp only [A,L,deck,mem_union,mem_insert,mem_erase] at i ⊢
    grind
  exact (v.sub s).weaken (by rw [tri_succ (j+1),tri_succ j];omega)

lemma five_long (_r : 2 ≤ h) {c : ℕ → ℕ}
    (p : Frame (fan h (omitAt h)) c (range h ∪ leaves h 5) h) :
    ¬Paired c (range h ∪ leaves h 5) := by
  have u := p.covers subset_union_left (fan_core _ _) (card_range h)
  have v : (leaves h 5).erase h ⊆ cell c (range h ∪ leaves h 5) (c 0) := by
    intro x i
    have l := mem_of_mem_erase i
    have z : x ∈ range h ∪ leaves h 5 := mem_union_right _ l
    have j := mem_image_of_mem c z
    rw [← u] at j
    obtain ⟨y,w,t⟩ := mem_image.mp j
    have y0 : y = 0 := by
      by_contra b
      apply p.proper z (mem_union_left _ w) _ t.symm
      rw [fan_link _ l w,omitAt,ite_eq_right (mem_erase.mp i).1]
      exact b
    exact mem_cell.mpr ⟨z,by rw [← t,y0]⟩
  intro a
  have z := (card_le_card v).trans (a (c 0))
  rw [card_erase_of_mem (leaf_base h),leaf_card] at z
  omega

theorem five_minimum (r : 0 < k) :
    Minimum (k+1) 5 (tri (k+1) + 5 + min (k+1) 10) := by
  constructor
  · intro U _ G S o g
    obtain ⟨c,p⟩ := g.colouring
    have w : Win G S (tri k + min (k+1) 10) := by
      by_cases u : Paired c S
      · exact p.paired_lower u o
      · exact (p.large u r (by omega)).down (by omega)
    exact ⟨_,by rw [tri_succ]; omega,w⟩
  · by_cases d : k+1 ≤ 10
    · cases k with
      | zero => omega
      | succ j =>
        rw [min_eq_left d]
        exact ⟨_,_,fan_card _ _,five_tree (by omega),five_upper j⟩
    · obtain ⟨G,S,_,o,g,u⟩ := split_exists (show 5 ≤ k+1 by omega)
      have v := (g.paired_exact u o (by rw [show tri (5-1) = 10 by rfl]; omega)).1
      rw [show tri 5 = 15 by rfl] at v
      exact ⟨G,S,o,g.tree,v.weaken (by omega)⟩

theorem boundary_tie :
    ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = 15 ∧ KTree G 10 S ∧
      Exact G S (tri 10 + tri 5) ∧
      ∀ c, Frame G c S 10 → ¬Paired c S := by
  refine ⟨fan 10 (omitAt 10),_,fan_card 10 5,five_tree (by decide),⟨five_upper 8,?_⟩,
    fun _ p => five_long (by decide) p⟩
  obtain ⟨x,t,u⟩ := (five_minimum (k := 9) (by decide)).1 _ _ (fan_card _ _) (five_tree (by decide))
  exact ⟨x,Nat.le_antisymm (five_upper 8 x u) t,u⟩

end Dense
