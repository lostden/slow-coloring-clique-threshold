module
public import DenseTrees.Paired

/-! Lister on trees with short colour classes. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma paired_number (k t r : ℕ) (lo : 1 ≤ r) (hi : r ≤ 2) (u : r ≤ t+1) :
    tri (k+1) + min (k+2) (tri (t-1)) + r ≤
      k+2+t + (tri k + min (k+1) (tri (t+1-r-1))) := by
  rw [tri_succ k]
  by_cases h : r = 1
  · rw [h,Nat.add_sub_cancel]
    by_cases z : t = 0
    · subst t; simp only [Nat.zero_sub,tri_zero]; omega
    · omega
  · have d : r = 2 := by omega
    have n : 1 ≤ t := by omega
    by_cases b : t = 1
    · subst t; simp only [d,show 1-1=0 by decide,tri_zero]; omega
    · have e : t-1 = t+1-r-1+1 := by omega
      rw [e,tri_succ (t+1-r-1)]
      omega

theorem Frame.paired_lower (p : Frame G c S (k+1)) (u : Paired c S)
    (q : S.card = k+1+t) : Win G S (tri k + min (k+1) (tri (t-1))) := by
  induction k generalizing S t with
  | zero =>
    have l := p.count
    obtain ⟨x,h⟩ := card_eq_one.mp l
    have r : cell c S x = S := by
      refine Subset.antisymm cell_sub ?_
      intro a b
      have j := mem_image_of_mem c b
      rw [h,mem_singleton] at j
      exact mem_cell.mpr ⟨b,j⟩
    have j := u x
    rw [r] at j
    rw [show t - 1 = 0 by omega,tri_zero,min_eq_right (by omega),add_zero]
    exact p.win
  | succ k ih =>
    apply p.lower_step (M := S) (by rfl) (card_pos.mp (by omega))
    · rintro I i _ _ ⟨Q,s,e,g⟩
      have y := card_le_card s
      have z := card_split i
      exact ⟨tri (k+1),by omega,Win.clique g s e⟩
    · intro z v i ne d
      have a := card_pos.mpr ne
      have b := u z
      obtain ⟨_,_,_,w,e⟩ := cell_drop p.proper u v p.count q
      have y := ih d (u.sub sdiff_subset) w
      exact ⟨_,by rw [q]; exact paired_number k t _ a b e,y⟩

lemma tri_shift (n : ℕ) : tri (n-1) + n = tri n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel,tri_succ n]

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

theorem Frame.paired_exact (p : Frame G c S (k+1)) (u : Paired c S)
    (q : S.card = k+1+t) (r : tri (t-1) ≤ k+1) :
    Exact G S (tri (k+1) + tri t) := by
  have w := p.paired_lower u q
  rw [min_eq_right r] at w
  refine ⟨Price.paired p.proper u p.count q,_,?_,w⟩
  rw [tri_succ]
  have := tri_shift t
  omega

end Dense
