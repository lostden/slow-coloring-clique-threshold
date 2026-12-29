module
public import DenseTrees.Frame

/-! Proper colourings, singletons and deleting a colour. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma KTree.colouring (g : KTree G h S) : ∃ c : V → V, Frame G c S h := by
  induction g with
  | @start S e q =>
    refine ⟨id,.start e q,?_,by simpa using e⟩
    intro x _ y _ a
    exact Graph.ne a
  | @step S Q x old f a e q link ih =>
    obtain ⟨c,p⟩ := ih
    have m : (Q.image c).card < (S.image c).card := by
      rw [card_image_of_injOn (p.proper.inj q a),p.count]
      omega
    obtain ⟨z,v,w⟩ := exists_mem_notMem_of_card_lt_card m
    let d := fun y => if y = x then z else c y
    have u : ∀ y ∈ S, d y = c y := by
      intro y i
      exact ite_eq_right (by rintro rfl; contradiction)
    have t : ∀ y ∈ S, G.Adj x y → d x ≠ d y := by
      intro y j r
      rw [u y j,show d x = z from ite_eq_left rfl]
      intro k
      exact w (mem_image.mpr ⟨y,(link y j).mp r,k.symm⟩)
    refine ⟨d,.step old f a e q link,?_,?_⟩
    · intro r i s j l
      rcases mem_insert.mp i with rfl|k <;> rcases mem_insert.mp j with rfl|b
      · exact (G.loop _ l).elim
      · exact t _ b l
      · exact (t _ k (G.symm l)).symm
      · rw [u r k,u s b]
        exact p.proper k b l
    · rw [image_insert,show d x = z from ite_eq_left rfl,image_congr u,insert_eq_of_mem v,p.count]

lemma Frame.universal (p : Frame G c S h) (t : cell c S (c x) = {x}) (i : y ∈ S)
    (n : x ≠ y) : G.Adj x y := by
  have q : Clique G {y} := by
    intro r u s v m
    exact (m ((mem_singleton.mp u).trans (mem_singleton.mp v).symm)).elim
  obtain ⟨Q,a,b,e,g⟩ := p.tree.extend (singleton_subset_iff.mpr i) q
  have u : x ∈ cell c S (c x) := by rw [t]; exact mem_singleton_self _
  have r : c x ∈ Q.image c := by
    rw [p.covers a g e]
    exact mem_image_of_mem _ (cell_sub u)
  obtain ⟨v,w,k⟩ := mem_image.mp r
  have j : v ∈ cell c S (c x) := mem_cell.mpr ⟨a w,k⟩
  rw [t] at j
  exact g ((mem_singleton.mp j) ▸ w) (b (mem_singleton_self _)) n

lemma drop_palette (c : V → V) (S : Finset V) (z : V) :
    (S \ cell c S z).image c = (S.image c).erase z := by
  ext x
  simp only [mem_erase,mem_image,mem_sdiff,mem_cell]
  constructor
  · rintro ⟨y,⟨i,j⟩,rfl⟩
    exact ⟨fun e => j ⟨i,e⟩,y,i,rfl⟩
  · rintro ⟨a,y,b,rfl⟩
    exact ⟨y,⟨b,fun e => a e.2⟩,rfl⟩

lemma one_hit (p : Proper G c S) (q : Clique G Q) (s : Q ⊆ S)
    (u : z ∈ Q.image c) : (Q \ cell c S z).card + 1 = Q.card := by
  obtain ⟨y,i,rfl⟩ := mem_image.mp u
  have e : Q \ cell c S (c y) = Q.erase y := by
    ext x
    simp only [mem_sdiff,mem_cell,mem_erase]
    exact ⟨fun a => ⟨fun eq => a.2 ⟨s a.1,congrArg c eq⟩,a.1⟩,
      fun a => ⟨a.2,fun b => a.1 (p.inj q s a.2 i b.2)⟩⟩
  rw [e,card_erase_add_one i]

lemma new_face (s : Q ⊆ S) (q : Clique G Q) (l : ∀ y ∈ S, G.Adj x y ↔ y ∈ Q) :
    Clique G (insert x Q) := by
  intro u i v j ne
  rcases mem_insert.mp i with rfl|w <;> rcases mem_insert.mp j with rfl|t
  · exact (ne rfl).elim
  · exact (l _ (s t)).mpr t
  · exact G.symm ((l _ (s w)).mpr w)
  · exact q w t ne

lemma Frame.drop (p : Frame G c S (h+1)) (v : z ∈ S.image c) :
    Frame G c (S \ cell c S z) h := by
  refine ⟨?_,p.proper.sub sdiff_subset,by
    rw [drop_palette,card_erase_of_mem v,p.count,Nat.add_sub_cancel]⟩
  generalize eq : h+1 = k at p
  have g := p.tree
  induction g with
  | @start S e q =>
    exact .start (by have := one_hit p.proper q (by rfl) v; omega) (q.sub sdiff_subset)
  | @step S Q x old f a e q link ih =>
    have t := p.unique old (subset_insert _ _)
    have pal : S.image c = (insert x S).image c :=
      eq_of_subset_of_card_le (image_mono c (subset_insert x S)) (by rw [p.count,t.count])
    have prev := ih (pal.symm ▸ v) t
    by_cases m : c x = z
    · have r : insert x S \ cell c (insert x S) z = S \ cell c S z := by
        ext i
        by_cases b : i = x
        · subst i; simp [m,f]
        · simp [b]
      rw [r]; exact prev
    · have r : insert x S \ cell c (insert x S) z = insert x (S \ cell c S z) := by
        ext i
        by_cases b : i = x
        · subst i; simp [m]
        · simp [b]
      rw [r]
      have w : z ∈ (insert x Q).image c := by
        rw [p.covers (insert_subset_insert x a) (new_face a q link)
          (by rw [card_insert_of_notMem (fun u => f (a u)),e])]
        exact v
      rw [image_insert] at w
      have o := one_hit t.proper q a ((mem_insert.mp w).resolve_left (Ne.symm m))
      refine .step prev (fun i => f (sdiff_subset i)) (sdiff_subset_sdiff a (by rfl))
        (by omega) (q.sub sdiff_subset) ?_
      intro y i
      obtain ⟨u,b⟩ := mem_sdiff.mp i
      rw [link y u,mem_sdiff]
      exact ⟨fun l => ⟨l,b⟩,And.left⟩

end Dense
