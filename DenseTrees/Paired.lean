module
public import DenseTrees.Hit

/-! A general upper bound for colour classes of size one or two. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma cell_pos (v : z ∈ S.image c) : (cell c S z).Nonempty := by
  obtain ⟨y,w,rfl⟩ := mem_image.mp v
  exact ⟨y,cell_self w⟩

lemma cell_drop (p : Proper G c S) (u : Paired c S) (v : z ∈ S.image c)
    (l : (S.image c).card = h+1) (q : S.card = h+1+t) :
    Proper G c (S \ cell c S z) ∧ Paired c (S \ cell c S z) ∧
    ((S \ cell c S z).image c).card = h ∧
    (S \ cell c S z).card = h+(t+1-(cell c S z).card) ∧
    (cell c S z).card ≤ t+1 := by
  have a := card_split (cell_sub (y := z) (c := c) (S := S))
  have b : ((S \ cell c S z).image c).card = h := by
    rw [drop_palette,card_erase_of_mem v,l,Nat.add_sub_cancel]
  have g := card_image_le (s := S \ cell c S z) (f := c)
  exact ⟨p.sub sdiff_subset,u.sub sdiff_subset,b,by omega,by omega⟩

lemma no_pair_card (u : Paired c S) (m : M ⊆ S)
    (a : ¬∃ z ∈ S.image c, cell c S z ⊆ M ∧ (cell c S z).card = 2) :
    M.card ≤ (S.image c).card := by
  have i : Set.InjOn c (↑M : Set V) := by
    intro x w y r e
    by_contra n
    have sub : ({x,y} : Finset V) ⊆ cell c S (c x) :=
      insert_subset (cell_self (m w)) (singleton_subset_iff.mpr (mem_cell.mpr ⟨m r,e.symm⟩))
    have b : ({x,y} : Finset V).card = 2 := card_pair n
    have k := eq_of_subset_of_card_le sub (by rw [b]; exact u _)
    apply a
    refine ⟨c x,mem_image_of_mem c (m w),?_,k ▸ b⟩
    rw [← k]
    exact insert_subset w (singleton_subset_iff.mpr r)
  rw [← card_image_of_injOn i]
  exact card_le_card (image_mono c m)

lemma partial_image (_m : M ⊆ S) (a : ¬∃ z ∈ S.image c, cell c S z ⊆ M)
    (i : I ⊆ M) : (S \ I).image c = S.image c := by
  apply Subset.antisymm (image_mono c sdiff_subset)
  intro z t
  by_contra b
  apply a
  refine ⟨z,t,?_⟩
  intro y u
  obtain ⟨l,rfl⟩ := mem_cell.mp u
  by_contra r
  exact b (mem_image_of_mem c (mem_sdiff.mpr ⟨l,fun s => r (i s)⟩))

theorem Price.paired (p : Proper G c S) (u : Paired c S)
    (l : (S.image c).card = h) (q : S.card = h+t) :
    Price G S (tri h + tri t) := by
  induction S using Finset.strongInductionOn generalizing h t with
  | _ S ih =>
    apply Price.play (by have := le_tri h; have := le_tri t; omega)
    intro M m r
    obtain ⟨x,w⟩ := r
    have hpos := card_pos.mpr (show (S.image c).Nonempty from ⟨_,mem_image_of_mem c (m w)⟩)
    cases h with
    | zero => omega
    | succ h =>
      have answer : ∀ z ∈ S.image c, cell c S z ⊆ M →
          M.card ≤ h+1 + (if (cell c S z).card = 2 then t else 0) →
          Reply G S M (tri (h+1) + tri t) := by
        intro z v s a
        obtain ⟨g,b,y,e,d⟩ := cell_drop p u v l q
        have k := cell_pos v
        have f := card_pos.mpr k
        have j := u z
        have next := ih _ (show S \ cell c S z ⊂ S from ⟨sdiff_subset,fun h => by
          have := card_le_card h
          have := card_split (s.trans m)
          omega⟩) g b y e
        apply Reply.make s k (p.free z) (by rfl) next
        rw [tri_succ h]
        split at a
        · cases t with
          | zero => omega
          | succ t =>
            rw [show t+1+1-(cell c S z).card = t by omega,tri_succ t]
            omega
        · rw [show t+1-(cell c S z).card = t by omega]
          omega
      by_cases a : ∃ z ∈ S.image c, cell c S z ⊆ M ∧ (cell c S z).card = 2
      · obtain ⟨z,v,s,d⟩ := a
        apply answer z v s
        rw [ite_eq_left d]; have := card_le_card m; omega
      have y := no_pair_card u m a
      by_cases b : ∃ z ∈ S.image c, cell c S z ⊆ M
      · obtain ⟨z,v,s⟩ := b
        exact answer z v s (by omega)
      have j := card_image_le (s := S \ M) (f := c)
      rw [partial_image m b (by rfl),l] at j
      have z := card_split m
      have d := card_pos.mpr (show M.Nonempty from ⟨x,w⟩)
      cases t with
      | zero => omega
      | succ t =>
        have i : ({x} : Finset V) ⊆ M := singleton_subset_iff.mpr w
        have f := card_split (i.trans m)
        rw [card_singleton] at f
        have g := ih (S \ {x}) ⟨sdiff_subset,fun a => by have := card_le_card a; omega⟩
          (p.sub sdiff_subset) (u.sub sdiff_subset) ((partial_image m b i).symm ▸ l :
          ((S \ {x}).image c).card = h+1) (show (S \ {x}).card = h+1+t from by omega)
        apply Reply.make i (singleton_nonempty _) (Free.single _ _) (by rfl) g
        rw [tri_succ t]; omega

end Dense
