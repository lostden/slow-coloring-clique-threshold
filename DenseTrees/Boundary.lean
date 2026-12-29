module
public import DenseTrees.LongPlus

/-! One repeated colour gives a book. The lower bounds meet for dense trees. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Book (G : Graph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ Q ⊆ S, Q.card = k ∧ Clique G Q ∧ Free G (S \ Q) ∧
    ∀ x ∈ Q, ∀ y ∈ S \ Q, G.Adj x y

lemma Frame.book (p : Frame G c S (k+1)) (u : ¬Paired c S)
    (b : ¬Spread G c S (k+1)) : Book G S k := by
  unfold Paired at u
  push Not at u
  obtain ⟨z,r⟩ := u
  let A := cell c S z
  have az : A ⊆ S := cell_sub
  have g : ∀ x ∈ S \ A, cell c S (c x) = {x} := by
    intro x j
    obtain ⟨v,w⟩ := mem_sdiff.mp j
    have n : z ≠ c x := fun e => w (mem_cell.mpr ⟨v,e.symm⟩)
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (cell_self v))
    rw [card_singleton]
    exact p.thin b z (by omega) _ n
  have clique : Clique G (S \ A) :=
    fun _ i _ j n => p.universal (g _ i) (sdiff_subset j) n
  have e : (S \ A).card = k := by
    have zz : z ∈ S.image c := by
      obtain ⟨x,i⟩ := card_pos.mp (show 0 < (cell c S z).card by omega)
      exact mem_image.mpr ⟨x,mem_cell.mp i⟩
    have t := p.drop zz
    rw [← card_image_of_injOn (p.proper.inj clique sdiff_subset)]
    exact t.count
  refine ⟨S \ A,sdiff_subset,e,clique,?_,?_⟩
  · apply (p.proper.free z).sub
    intro x i
    obtain ⟨w,v⟩ := mem_sdiff.mp i
    by_contra j
    exact v (mem_sdiff.mpr ⟨w,j⟩)
  · intro x i y j
    exact p.universal (g x i) (sdiff_subset j) (by rintro rfl; exact (mem_sdiff.mp j).2 i)

lemma Book.lower (b : Book G S k) (u : k + tri (n+1) ≤ S.card) :
    Win G S (tri k + k*n) := by
  obtain ⟨Q,q,e,l,_,a⟩ := b
  have := card_split q
  exact many_neighbours l q sdiff_subset disjoint_sdiff_self_right a e (by omega)

theorem Frame.large (p : Frame G c S (k+1)) (u : ¬Paired c S) (hp : 0 < k)
    (o : k+1+5 ≤ S.card) : Win G S (tri k + (k+1)) := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases r : Spread G c S (k+2)
    · exact p.ramified u r (by omega)
    have b := p.book u r
    have z := b.lower (n := 2) (by rw [show tri (2+1) = 6 by rfl]; omega)
    exact z.down (by omega)

theorem Frame.lower (p : Frame G c S (k+1)) (o : S.card = k+1+t) :
    Win G S (tri k + min k (tri (t-1))) := by
  by_cases u : Paired c S
  · exact (p.paired_lower u o).down (by omega)
  exact (p.long_lower u).down (by omega)

theorem Frame.threshold (p : Frame G c S (k+1)) (o : S.card = k+1+t)
    (l : 5 ≤ t) (e : tri (t-1) ≤ k+1) :
    Win G S (tri k + tri (t-1)) := by
  have hp : 0 < k := by have := le_tri (t-1); omega
  by_cases u : Paired c S
  · exact (p.paired_lower u o).down (by omega)
  exact (p.large u hp (by omega)).down (by omega)

theorem Frame.classify (p : Frame G c S (k+1)) (o : S.card = k+1+t)
    (e : tri (t-1) < k ∨ (5 ≤ t ∧ tri (t-1) ≤ k)) :
    Exact G S (tri (k+1) + tri t) ↔ Paired c S := by
  refine ⟨fun z => ?_,fun v => p.paired_exact v o (by omega)⟩
  by_contra b
  have := tri_shift t
  rcases e with s|⟨s,d⟩
  · have w := z.1 _ (p.long_lower b)
    rw [tri_succ k] at w
    omega
  · have hp : 0 < k := by have := le_tri (t-1); omega
    have w := z.1 _ (p.large b hp (by omega))
    rw [tri_succ k] at w
    omega

end Dense
