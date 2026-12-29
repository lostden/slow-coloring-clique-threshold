module
public import DenseTrees.Spread

/-! Choosing the third extra vertex of a marking. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma one_more (p : Proper G c S) (q : Clique G Q) (v : cell c S z ⊆ insert x Q) :
    (cell c S z).card ≤ 2 := by
  have d := miss_size q (p.free z) (subset_insert x Q) v
  have := card_insert_le x Q
  omega

lemma two_more (p : Proper G c S) (q : Clique G Q) (n : c x ≠ c y)
    (v : cell c S z ⊆ insert x (insert y Q)) : (cell c S z).card ≤ 2 := by
  by_cases e : c x = z
  · apply one_more (x := x) p q
    intro l k
    rcases mem_insert.mp (v k) with rfl|b
    · exact mem_insert_self _ _
    have j := (mem_insert.mp b).resolve_left (by
      rintro rfl; exact n (e.trans (mem_cell.mp k).2.symm))
    exact mem_insert_of_mem j
  · apply one_more (x := y) p q
    intro l k
    exact (mem_insert.mp (v k)).resolve_left (by rintro rfl; exact e (mem_cell.mp k).2)

lemma third_or_short (p : Proper G c S) (q : Clique G Q) (n : c x ≠ c y)
    (xq : x ∉ Q) (yq : y ∉ Q) (u : insert x (insert y Q) ⊆ S) (b : Q.card + 4 ≤ S.card) :
    ∃ M ⊆ S, insert x (insert y Q) ⊆ M ∧
      ∀ z, cell c S z ⊆ M → (cell c S z).card ≤ 2 ∧
        Q.card + 1 + (cell c S z).card ≤ M.card := by
  let A := insert x (insert y Q)
  have eq : Q.card + 2 = A.card := by
    unfold A
    have g : x ∉ insert y Q := fun v => xq ((mem_insert.mp v).resolve_left
      (fun h => n (congrArg c h)))
    rw [card_insert_of_notMem g,card_insert_of_notMem yq]
  by_cases j : ∃ v ∈ S \ A, ∀ z, cell c S z ⊆ insert v A → (cell c S z).card ≤ 2
  · obtain ⟨v,i,l⟩ := j
    obtain ⟨r,s⟩ := mem_sdiff.mp i
    refine ⟨insert v A,insert_subset r u,subset_insert _ _,?_⟩
    intro z t
    have f := l z t
    refine ⟨f,?_⟩
    rw [card_insert_of_notMem s]
    omega
  push Not at j
  have bad : ∀ v ∈ S \ A, c v ∈ ({c x,c y} : Finset V) ∧ cell c S (c v) ⊆ insert v A := by
    intro v i
    obtain ⟨z,r,s⟩ := j v i
    have w : c v = z := by
      by_contra t
      have k : cell c S z ⊆ A := fun l h => (mem_insert.mp (r h)).resolve_left
        (by rintro rfl; exact t (mem_cell.mp h).2)
      have := two_more p q n k
      omega
    rw [w]
    refine ⟨?_,r⟩
    by_contra t
    have g : cell c S z ⊆ insert v Q := by
      intro l h
      rcases mem_insert.mp (r h) with rfl|a
      · exact mem_insert_self _ _
      rcases mem_insert.mp a with rfl|a
      · exact (t (mem_insert.mpr (.inl (mem_cell.mp h).2.symm))).elim
      rcases mem_insert.mp a with rfl|a
      · exact (t (mem_insert.mpr (.inr (mem_singleton.mpr (mem_cell.mp h).2.symm)))).elim
      exact mem_insert_of_mem a
    have := one_more p q g
    omega
  have inj : Set.InjOn c (↑(S \ A) : Set V) := by
    intro v i w k l
    exact (mem_insert.mp ((bad w k).2 (mem_cell.mpr ⟨(mem_sdiff.mp i).1,l⟩))).resolve_right
      (mem_sdiff.mp i).2
  have onto : (S \ A).image c = {c x,c y} := by
    apply eq_of_subset_of_card_le
    · intro z t
      obtain ⟨v,i,rfl⟩ := mem_image.mp t
      exact (bad v i).1
    · rw [card_image_of_injOn inj,card_pair n]
      have := card_split (show A ⊆ S from u)
      have z : A.card ≤ Q.card + 2 := by
        unfold A
        have := card_insert_le y Q
        have := card_insert_le x (insert y Q)
        omega
      omega
  refine ⟨A,u,by rfl,?_⟩
  intro z i
  have l : z ∉ ({c x,c y} : Finset V) := by
    rw [← onto]
    intro w
    obtain ⟨v,j,rfl⟩ := mem_image.mp w
    exact (mem_sdiff.mp j).2 (i (cell_self (mem_sdiff.mp j).1))
  have k : cell c S z ⊆ Q := by
    intro v w
    rcases mem_insert.mp (i w) with rfl|r
    · exact (l (mem_insert.mpr (.inl (mem_cell.mp w).2.symm))).elim
    rcases mem_insert.mp r with rfl|r
    · exact (l (mem_insert.mpr (.inr (mem_singleton.mpr (mem_cell.mp w).2.symm)))).elim
    exact r
  have := on_clique q (p.free z) k
  omega

end Dense
