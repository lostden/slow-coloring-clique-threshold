module
public import DenseTrees.GameValue

/-! A degree test for minimizers. No construction order is needed. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Universal (G : Graph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, x ≠ y → G.Adj x y

noncomputable def universalSet (G : Graph V) (S : Finset V) : Finset V := by
  classical
  exact S.filter (Universal G S)

omit [DecidableEq V] in
lemma mem_universal : x ∈ universalSet G S ↔ Universal G S x := by
  classical
  unfold universalSet
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

lemma Frame.lonely (p : Frame G c S h) :
    x ∈ universalSet G S ↔ cell c S (c x) = {x} := by
  rw [mem_universal]
  constructor
  · rintro ⟨v,w⟩
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (cell_self v))
    intro y u
    obtain ⟨j,k⟩ := mem_cell.mp u
    exact mem_singleton.mpr (by_contra fun m => p.proper v j (w y j (Ne.symm m)) k.symm)
  · intro e
    have i : x ∈ cell c S (c x) := by rw [e]; exact mem_singleton_self _
    exact ⟨cell_sub i,fun _ j n => p.universal e j n⟩

lemma Frame.count_universal (p : Frame G c S h) (j : Q ⊆ S) (g : Clique G Q)
    (e : Q.card = h) : (universalSet G S).card + ((S \ Q).image c).card = h := by
  have sub : universalSet G S ⊆ Q := by
    intro x m
    have u := mem_image_of_mem c (mem_universal.mp m).1
    rw [← p.covers j g e] at u
    obtain ⟨y,i,k⟩ := mem_image.mp u
    have a : y ∈ cell c S (c x) := mem_cell.mpr ⟨j i,k⟩
    rw [p.lonely.mp m,mem_singleton] at a
    exact a ▸ i
  have a : (Q \ universalSet G S).image c = (S \ Q).image c := by
    ext z
    constructor
    · intro v
      obtain ⟨x,i,rfl⟩ := mem_image.mp v
      obtain ⟨u,r⟩ := mem_sdiff.mp i
      by_contra t
      apply r
      rw [p.lonely]
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (cell_self (j u)))
      intro y m
      obtain ⟨k,l⟩ := mem_cell.mp m
      have yq : y ∈ Q := by_contra (fun b => t (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨k,b⟩,l⟩))
      exact mem_singleton.mpr (p.proper.inj g j yq u l)
    · intro v
      obtain ⟨x,i,rfl⟩ := mem_image.mp v
      obtain ⟨u,r⟩ := mem_sdiff.mp i
      have k := mem_image_of_mem c u
      rw [← p.covers j g e] at k
      obtain ⟨y,v,w⟩ := mem_image.mp k
      refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨v,?_⟩,w⟩
      intro z
      have b : x ∈ cell c S (c y) := mem_cell.mpr ⟨u,w.symm⟩
      rw [p.lonely.mp z,mem_singleton] at b
      exact r (b.symm ▸ v)
  rw [← a,card_image_of_injOn (p.proper.inj (g.sub sdiff_subset) (sdiff_subset.trans j))]
  have := card_split sub
  omega

lemma Frame.universal_test (p : Frame G c S h) (o : S.card = h+t) :
    h ≤ (universalSet G S).card + t ∧
      (Paired c S ↔ (universalSet G S).card + t = h) := by
  obtain ⟨Q,j,e,g⟩ := p.tree.bag
  have m := p.count_universal j g e
  have hl := card_split j
  have hi := card_image_le (s := S \ Q) (f := c)
  refine ⟨by omega,?_,?_⟩
  · intro u
    have f : Set.InjOn c (↑(S \ Q) : Set V) := by
      intro x i y w k
      obtain ⟨a,b⟩ := mem_sdiff.mp i
      obtain ⟨d,l⟩ := mem_sdiff.mp w
      have v := mem_image_of_mem c a
      rw [← p.covers j g e] at v
      obtain ⟨z,q,r⟩ := mem_image.mp v
      have zz : z ∈ cell c S (c x) := mem_cell.mpr ⟨j q,r⟩
      have s := card_erase_add_one zz
      have := u (c x)
      apply card_le_one.mp (show ((cell c S (c x)).erase z).card ≤ 1 by omega)
      · exact mem_erase.mpr ⟨fun a => b (a.symm ▸ q),cell_self a⟩
      · exact mem_erase.mpr ⟨fun a => l (a.symm ▸ q),mem_cell.mpr ⟨d,k.symm⟩⟩
    rw [card_image_of_injOn f] at m
    omega
  · intro a
    have i := injOn_of_card_image_eq (s := S \ Q) (f := c) (by omega)
    intro z
    let C := cell c S z
    have q := short_inter g (p.proper.free z)
    have d : (C \ Q).card ≤ 1 := by
      apply card_le_one.mpr
      intro x u y v
      obtain ⟨s,t⟩ := mem_sdiff.mp u
      obtain ⟨w,r⟩ := mem_sdiff.mp v
      exact i (mem_sdiff.mpr ⟨cell_sub s,t⟩) (mem_sdiff.mpr ⟨cell_sub w,r⟩)
        ((mem_cell.mp s).2.trans (mem_cell.mp w).2.symm)
    have b := card_sdiff_add_card_inter C Q
    change (C ∩ Q).card ≤ 1 at q
    change C.card ≤ 2
    omega

theorem count_criterion (g : KTree G (k+1) S) (o : S.card = k+1+t)
    (e : tri (t-1) < k ∨ (5 ≤ t ∧ tri (t-1) ≤ k)) :
    Exact G S (tri (k+1)+tri t) ↔ (universalSet G S).card + t = k+1 := by
  obtain ⟨c,p⟩ := g.colouring
  exact (p.classify o e).trans (p.universal_test o).2

end Dense
