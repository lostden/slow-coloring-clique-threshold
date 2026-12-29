module
public import DenseTrees.Short

/-! A large colour class forces an additional k units of excess. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma short_inter (q : Clique G Q) (f : Free G I) : (I ∩ Q).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x i y j
  obtain ⟨a,b⟩ := mem_inter.mp i
  obtain ⟨s,t⟩ := mem_inter.mp j
  exact q.unique f a s b t

lemma on_clique (q : Clique G Q) (f : Free G I) (s : I ⊆ Q) : I.card ≤ 1 := by
  have a := short_inter q f
  rwa [inter_eq_left.mpr s] at a

lemma miss_size (q : Clique G Q) (f : Free G I) (u : Q ⊆ M) (w : I ⊆ M) :
    I.card + Q.card ≤ M.card + 1 := by
  have := card_le_card (union_subset w u)
  have := short_inter q f
  have := card_union_add_card_inter I Q
  omega

lemma miss_strict (q : Clique G Q) (f : Free G I) (u : Q ⊆ M) (w : I ⊆ M)
    (cover : ∀ x ∈ Q, ∃ y ∈ M, y ∉ Q ∧ G.Adj x y) :
    I.card + Q.card ≤ M.card := by
  have c := card_union_add_card_inter I Q
  have v := union_subset w u
  rcases (I ∩ Q).eq_empty_or_nonempty with e|⟨x,i⟩
  · have := card_le_card v
    rw [e,card_empty] at c
    omega
  have := short_inter q f
  obtain ⟨r,s⟩ := mem_inter.mp i
  obtain ⟨y,m,b,a⟩ := cover _ s
  have j : (I ∪ Q).card < M.card := card_lt_card ⟨v,fun l =>
    b ((mem_union.mp (l m)).resolve_left (f.exclude a r))⟩
  omega

lemma unpaired_drop (u : ¬Paired c S) (s : (cell c S z).card ≤ 2) :
    ¬Paired c (S \ cell c S z) := by
  intro b
  apply u
  intro y
  by_cases e : y = z
  · exact e.symm ▸ s
  · refine (card_le_card ?_).trans (b y)
    intro x i
    obtain ⟨t,rfl⟩ := mem_cell.mp i
    exact mem_cell.mpr ⟨mem_sdiff.mpr ⟨t,fun m => e (mem_cell.mp m).2⟩,rfl⟩

lemma one_extra (p : Frame G c S h) (u : ¬Paired c S) :
    ∃ M ⊆ S, M.card = h+1 ∧ (∃ Q ⊆ M, Q.card = h ∧ Clique G Q) ∧
      ∀ z, cell c S z ⊆ M → (cell c S z).card ≤ 1 := by
  unfold Paired at u
  push Not at u
  obtain ⟨z,v⟩ := u
  obtain ⟨Q,a,e,q⟩ := p.tree.bag
  have f := p.proper.free z
  have n : ¬cell c S z ⊆ Q := fun s => by have := on_clique q f s; omega
  obtain ⟨x,i,j⟩ := not_subset.mp n
  have d := insert_subset (cell_sub i) a
  refine ⟨insert x Q,d,by rw [card_insert_of_notMem j,e],⟨Q,subset_insert _ _,e,q⟩,?_⟩
  intro y r
  by_cases b : y = z
  · subst y
    have m := miss_size q f (subset_insert x Q) r
    rw [card_insert_of_notMem j] at m
    omega
  · apply on_clique q (p.proper.free y)
    intro l k
    exact (mem_insert.mp (r k)).resolve_left (by
      rintro rfl
      exact b ((mem_cell.mp k).2.symm.trans (mem_cell.mp i).2))

theorem Frame.long_lower (p : Frame G c S (k+1)) (u : ¬Paired c S) :
    Win G S (tri k + k) := by
  induction k generalizing S with
  | zero => exact p.win
  | succ k ih =>
    obtain ⟨M,m,e,⟨Q,r,t,q⟩,single⟩ := one_extra p u
    apply p.lower_step m (card_pos.mp (by omega))
    · rintro I i _ f ⟨B,s,l,b⟩
      have := miss_size q f r i
      exact ⟨_,by omega,Win.clique b s l⟩
    · intro z _ a _ d
      have j := single z a
      exact ⟨tri k + k,by rw [tri_succ k]; omega,ih d (unpaired_drop u (by omega))⟩

end Dense
