module
public import DenseTrees.Long

/-! Two changes of colour at a clique, or a single repeated colour. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Spread (G : Graph V) (c : V → V) (S : Finset V) (h : ℕ) : Prop :=
  ∃ Q ⊆ S, Q.card = h ∧ Clique G Q ∧
    ∃ x ∈ S, x ∉ Q ∧ ∃ y ∈ S, y ∉ Q ∧ c x ≠ c y ∧
      ∀ v ∈ Q, G.Adj v x ∨ G.Adj v y

omit [DecidableEq V] in
lemma Spread.mono (p : Spread G c A h) (a : A ⊆ S) : Spread G c S h := by
  obtain ⟨Q,u,e,q,x,i,j,y,k,l,n,t⟩ := p
  exact ⟨Q,u.trans a,e,q,x,a i,j,y,a k,l,n,t⟩

lemma fresh_cell (n : c x ≠ z) : cell c (insert x S) z = cell c S z := by
  ext y
  by_cases w : y = x
  · subst y; simp [n]
  · simp [w]

lemma Frame.thin (p : Frame G c S h) (b : ¬Spread G c S h) :
    ∀ z, 2 ≤ (cell c S z).card → ∀ y, z ≠ y → (cell c S y).card ≤ 1 := by
  have g := p.tree
  induction g with
  | @start S e q =>
    exact fun _ _ y _ => on_clique q (p.proper.free y) cell_sub
  | @step S A x old f a e q link ih =>
    have r := p.unique old (subset_insert _ _)
    have d := ih r (fun u => b (u.mono (subset_insert _ _)))
    have sm : ∀ z, c x ≠ z → (cell c (insert x S) z).card ≤ 1 := by
      intro z n
      rw [fresh_cell n]
      by_contra big
      have l : 2 ≤ (cell c S z).card := by omega
      obtain ⟨Q,i,j,k,w⟩ := old.extend a q
      have y : c x ∈ Q.image c := by
        rw [p.covers (i.trans (subset_insert _ _)) w k]
        exact mem_image_of_mem c (mem_insert_self _ _)
      obtain ⟨v,uv,cv⟩ := mem_image.mp y
      have vA : v ∉ A := fun t =>
        p.proper (mem_insert_self _ _) (mem_insert_of_mem (i uv))
          ((link v (i uv)).mpr t) cv.symm
      have eq : Q = insert v A := by
        symm
        exact eq_of_subset_of_card_le (insert_subset uv j) (by
          rw [card_insert_of_notMem vA,k,e])
      have unique : cell c S (c v) = {v} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (cell_self (i uv)))
        rw [card_singleton,cv]
        exact d z l (c x) n.symm
      have miss : ¬cell c S z ⊆ Q := fun y => big (on_clique w (r.proper.free z) y)
      obtain ⟨u,uz,uq⟩ := not_subset.mp miss
      have us := cell_sub uz
      have xu : c x ≠ c u := by rw [(mem_cell.mp uz).2]; exact n
      apply b
      refine ⟨Q,i.trans (subset_insert _ _),k,w,x,mem_insert_self _ _,
        fun t => f (i t),u,mem_insert_of_mem us,uq,xu,?_⟩
      intro y yy
      rw [eq] at yy
      rcases mem_insert.mp yy with rfl|m
      · exact .inr (r.universal unique us (by rintro rfl; contradiction))
      · exact .inl (G.symm ((link _ (a m)).mpr m))
    intro z l y n
    have eq : c x = z := by by_contra t; have := sm z t; omega
    exact sm y (eq ▸ n)

end Dense
