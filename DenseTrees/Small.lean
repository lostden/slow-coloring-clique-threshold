module
public import DenseTrees.Fan

/-! Book examples for the remaining parameters. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma tri_add (i j : ℕ) : tri (i+j) = tri i + tri j + i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,tri_succ (i+j),ih,tri_succ j,Nat.mul_succ]
    omega

lemma twice_tri (i : ℕ) : 2 * tri i = i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tri_succ,Nat.mul_add,ih,Nat.succ_mul i (i+1+1),Nat.mul_succ i (i+1)]
    omega

lemma Book.upper (b : Book G S k) (q : S.card = k+1+t) (e : t+1 < tri (n+2)) :
    Price G S (tri (k+1) + t + k*n) := by
  obtain ⟨Q,i,d,_,f,_⟩ := b
  have m : (S \ Q).card = t+1 := by have := card_split i; omega
  have y := Price.extra (Price.free f) (k := n+1) (by rw [m]; exact e) Q
  rw [union_sdiff_of_subset i,d,m,tri_add (n+1) k,Nat.mul_comm (n+1) k,Nat.mul_succ] at y
  exact y.weaken (by rw [tri_succ k]; omega)

lemma book_example (k t : ℕ) :
    ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = k+1+t ∧ KTree G (k+1) S ∧ Book G S k := by
  let h := k+1
  let Z := fun _ : ℕ => 0
  have r : 0 ∈ range h := mem_range.mpr (Nat.succ_pos _)
  have e : ∀ x ∈ leaves h t, Z x ∈ range h := fun _ _ => r
  refine ⟨fan h Z,_,fan_card h t,fan_tree e,(range h).erase 0,
    (erase_subset _ _).trans subset_union_left,?_,(fan_core h Z).sub (erase_subset _ _),?_,?_⟩
  · rw [card_erase_of_mem r,card_range]; exact Nat.add_sub_cancel _ _
  · intro x u y v
    have ax : x = 0 ∨ h ≤ x := by
      simp only [mem_sdiff,mem_erase,mem_range] at u
      omega
    have ay : y = 0 ∨ h ≤ y := by
      simp only [mem_sdiff,mem_erase,mem_range] at v
      omega
    simp only [fan,Z]; omega
  · intro x u y v
    simp only [mem_sdiff,mem_erase,mem_range] at u v
    simp only [fan,Z]; omega

lemma gap_book (h : k+1 < t) :
    tri (k+1) + t + k*(t/2) < tri (k+1) + tri t := by
  have y := Nat.mul_le_mul_right (t/2) (show k+1 ≤ t-1 by omega)
  rw [Nat.succ_mul] at y
  have b := Nat.mul_le_mul_left (t-1) (show 2*(t/2) ≤ t by omega)
  rw [Nat.mul_left_comm] at b
  have := twice_tri (t-1)
  rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at this
  have := tri_shift t
  omega

lemma small_quota (t : ℕ) : t+1 < tri (t/2+2) := by
  rw [tri_succ (t/2+1),tri_succ (t/2)]
  omega

theorem book_below (h : k+1 < t) :
    ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = k+1+t ∧ KTree G (k+1) S ∧
    Price G S (tri (k+1)+tri t-1) := by
  obtain ⟨G,S,d,g,b⟩ := book_example k t
  have := gap_book h
  exact ⟨G,S,d,g,(b.upper d (small_quota _)).weaken (by omega)⟩

end Dense
