module
public import DenseTrees.Pressure

/-! Matching a set of vertices to distinct nonneighbours. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

structure Matching (G : Graph V) (Q L : Finset V) (f : V → V) : Prop where
  sep : Disjoint Q L
  inj : Set.InjOn f (↑L : Set V)
  targets : ∀ x ∈ L, f x ∈ Q
  holes : ∀ x ∈ L, ¬G.Adj x (f x)

def colour (L : Finset V) (f : V → V) (v : V) : V := if v ∈ L then f v else v

lemma Matching.right (p : Matching G Q L f) (i : x ∈ Q) : colour L f x = x :=
  ite_eq_right (disjoint_left.mp p.sep i)

lemma left_colour (f : V → V) (j : x ∈ L) : colour L f x = f x :=
  ite_eq_left j

lemma Matching.proper (p : Matching G Q L f) : Proper G (colour L f) (Q ∪ L) := by
  intro x a y b e n
  rcases mem_union.mp a with r|s <;> rcases mem_union.mp b with t|v
  · rw [p.right r,p.right t] at n
    exact Graph.ne e n
  · rw [p.right r,left_colour f v] at n
    rw [n] at e
    exact p.holes y v (G.symm e)
  · rw [left_colour f s,p.right t] at n
    rw [← n] at e
    exact p.holes x s e
  · rw [left_colour f s,left_colour f v] at n
    exact Graph.ne e (p.inj s v n)

lemma Matching.paired (p : Matching G Q L f) : Paired (colour L f) (Q ∪ L) := by
  intro z
  let C := cell (colour L f) (Q ∪ L) z
  have a : (C ∩ Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro x u y v
    obtain ⟨s,t⟩ := mem_inter.mp u
    obtain ⟨w,r⟩ := mem_inter.mp v
    exact (p.right t).symm.trans (((mem_cell.mp s).2.trans (mem_cell.mp w).2.symm).trans (p.right r))
  have b : (C ∩ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro x u y v
    obtain ⟨s,t⟩ := mem_inter.mp u
    obtain ⟨w,r⟩ := mem_inter.mp v
    apply p.inj t r
    exact (left_colour f t).symm.trans (((mem_cell.mp s).2.trans (mem_cell.mp w).2.symm).trans
      (left_colour f r))
  have u : C ⊆ (C ∩ Q) ∪ (C ∩ L) := by
    intro x i
    rcases mem_union.mp (cell_sub i) with j|j
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨i,j⟩))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨i,j⟩))
  exact (card_le_card u).trans ((card_union_le _ _).trans (by omega))

lemma Matching.colours (p : Matching G Q L f) : (Q ∪ L).image (colour L f) = Q := by
  ext x
  constructor
  · intro i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    rcases mem_union.mp j with u|u
    · rw [p.right u]; exact u
    · rw [left_colour f u]; exact p.targets y u
  · exact fun i => mem_image.mpr ⟨x,mem_union_left _ i,p.right i⟩

lemma Matching.price (p : Matching G Q L f) :
    Price G (Q ∪ L) (tri Q.card + tri L.card) :=
  Price.paired p.proper p.paired (congrArg Finset.card p.colours) (card_union_of_disjoint p.sep)

lemma Matching.opening (p : Matching G Q L f)
    (w : Pressure G (Q ∪ L) M (tri Q.card + tri L.card))
    (r : M ≠ Q ∪ L) (q : 2 ≤ Q.card) (t : 2 ≤ L.card) :
    M.card ≤ Q.card ∧ ¬Free G M ∧
      ((∃ x ∈ M, x ∈ Q ∧ x ∉ L.image f) ∨
       (M.card = L.card ∧ ∀ x ∈ L, x ∈ M ∨ f x ∈ M)) := by
  obtain ⟨b,d,g⟩ := w.shape p.proper p.paired (congrArg Finset.card p.colours)
    (card_union_of_disjoint p.sep) r q t
  have mate : ∀ x ∈ L, f x ≠ x ∧ colour L f x = colour L f (f x) := by
    intro x i
    have j := p.targets x i
    refine ⟨fun a => disjoint_left.mp p.sep (a ▸ j) i,?_⟩
    rw [p.right j,left_colour f i]
  refine ⟨b,d,?_⟩
  rcases g with ⟨x,i,e⟩|⟨l,v⟩
  · have single : ∀ y ∈ Q ∪ L, colour L f y = colour L f x → y = x := by
      intro y j k
      have m : y ∈ cell (colour L f) (Q ∪ L) (colour L f x) := mem_cell.mpr ⟨j,k⟩
      rwa [e,mem_singleton] at m
    have j : x ∈ Q := (mem_union.mp (w.sub i)).resolve_right (fun a =>
      (mate x a).1 (single _ (mem_union_left _ (p.targets x a)) (mate _ a).2.symm))
    refine .inl ⟨x,i,j,?_⟩
    intro a
    obtain ⟨y,u,rfl⟩ := mem_image.mp a
    exact (mate y u).1 (single _ (mem_union_right _ u) (mate _ u).2).symm
  · exact .inr ⟨l,fun x i => v x (mem_union_right _ i) _ (mem_union_left _ (p.targets x i))
      (mate _ i).2 (mate _ i).1.symm⟩

end Dense
