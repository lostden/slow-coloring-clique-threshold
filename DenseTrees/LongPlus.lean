module
public import DenseTrees.Third

/-! The stronger lower bound at the threshold. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

theorem Frame.ramified (p : Frame G c S (k+2)) (u : ¬Paired c S)
    (r : Spread G c S (k+2)) (b : k+2+4 ≤ S.card) :
    Win G S (tri (k+1) + (k+2)) := by
  obtain ⟨Q,a,e,q,x,i,j,y,l,d,n,z⟩ := r
  have s := insert_subset i (insert_subset l a)
  obtain ⟨M,m,v,w⟩ := third_or_short p.proper q n j d s (by omega)
  have xu : x ∈ M := v (mem_insert_self _ _)
  have yu : y ∈ M := v (mem_insert_of_mem (mem_insert_self _ _))
  have qm : Q ⊆ M := (subset_insert y Q).trans ((subset_insert _ _).trans v)
  apply p.lower_step m ⟨x,xu⟩
  · rintro I t _ f ⟨B,sb,eb,qb⟩
    have o : ∀ v ∈ Q, ∃ y ∈ M, y ∉ Q ∧ G.Adj v y := by
      intro a r
      rcases z a r with h|h
      · exact ⟨x,xu,j,h⟩
      · exact ⟨y,yu,d,h⟩
    have := miss_strict q f qm t o
    exact ⟨_,by omega,Win.clique qb sb eb⟩
  · intro a _ j _ t
    obtain ⟨d,g⟩ := w a j
    exact ⟨tri k + k,by rw [tri_succ k]; omega,t.long_lower (unpaired_drop u d)⟩

/-- A lower bound for a clique with at least T_(j+1) common neighbours. -/
lemma many_neighbours (q : Clique G Q) (a : Q ⊆ S) (s : A ⊆ S) (d : Disjoint Q A)
    (e : ∀ x ∈ Q, ∀ y ∈ A, G.Adj x y) (l : Q.card = k)
    (t : tri (n+1) ≤ A.card) : Win G S (tri k + k*n) := by
  induction n generalizing S A k Q with
  | zero =>
    obtain ⟨y,v⟩ := card_pos.mp (show 0 < A.card from t)
    have u : y ∉ Q := fun w => disjoint_left.mp d w v
    have g : Clique G (insert y Q) := by
      intro i hi j hj r
      rcases mem_insert.mp hi with rfl|b <;> rcases mem_insert.mp hj with rfl|w
      · exact (r rfl).elim
      · exact G.symm (e _ w _ v)
      · exact e _ b _ v
      · exact q b w r
    rw [Nat.mul_zero,add_zero]
    exact Win.clique g (insert_subset (s v) a) (by rw [card_insert_of_notMem u,l])
  | succ n prev =>
    induction k generalizing S Q with
    | zero => rw [Nat.zero_mul,add_zero]; exact .zero _
    | succ k ih =>
      rw [tri_succ (n+1)] at t
      obtain ⟨L,i,r⟩ := exists_subset_card_eq (show n+2 ≤ A.card from by omega)
      have m := union_subset a (i.trans s)
      have size := card_union_of_disjoint (d.mono_right i)
      apply Win.mark m (card_pos.mp (by omega))
      intro I j _ f
      by_cases b : ∃ x ∈ I, x ∈ Q
      · obtain ⟨x,v,w⟩ := b
        have uq : I ⊆ Q := by
          intro y yv
          exact (mem_union.mp (j yv)).resolve_right (fun z => f v yv (e _ w _ (i z)))
        have z := on_clique q f uq
        have y := card_pos.mpr (show I.Nonempty from ⟨x,v⟩)
        have sz := card_split uq
        have sub : A ⊆ S \ I := fun _ u => mem_sdiff.mpr
          ⟨s u,fun h => disjoint_left.mp d (uq h) u⟩
        have hh := ih (q.sub (A := Q) (B := Q \ I) sdiff_subset)
          (sdiff_subset_sdiff a (by rfl)) sub (d.mono_left sdiff_subset)
          (fun _ g => e _ (sdiff_subset g)) (by omega)
        refine ⟨_,?_,hh⟩
        rw [tri_succ k,Nat.succ_mul]; omega
      · have u : I ⊆ L := fun y yv => (mem_union.mp (j yv)).resolve_left
          (fun w => b ⟨y,yv,w⟩)
        have aq : Q ⊆ S \ I := fun y h => mem_sdiff.mpr ⟨a h,fun w => b ⟨y,w,h⟩⟩
        have z := card_le_card u
        have cl := card_split (u.trans i)
        have hh := prev q aq (sdiff_subset_sdiff s (by rfl)) (d.mono_right sdiff_subset)
          (fun x h y w => e x h y (sdiff_subset w)) l (by omega)
        refine ⟨_,?_,hh⟩
        rw [Nat.mul_succ]; omega

end Dense
