module
public import DenseTrees.Game

/-! Clique construction and colour classes. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

/-- A tree of cliques of order h (treewidth h−1). The first bag is a
clique, and each further vertex is attached exactly to an old (h−1)-clique. -/
inductive KTree (G : Graph V) (h : ℕ) : Finset V → Prop where
 | start {S : Finset V} (size : S.card = h) (complete : Clique G S) : KTree G h S
 | step {S Q : Finset V} {x : V} (old : KTree G h S) (fresh : x ∉ S) (sub : Q ⊆ S)
     (size : Q.card + 1 = h) (face : Clique G Q)
     (link : ∀ y ∈ S, G.Adj x y ↔ y ∈ Q) : KTree G h (insert x S)

/-- Only the values on the current position matter. A vertex can serve as
the name of a colour, so no assumption on the ambient type is needed. -/
def Proper (G : Graph V) (c : V → V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → G.Adj x y → c x ≠ c y

def cell (c : V → V) (S : Finset V) (z : V) : Finset V := S.filter fun x => c x = z

def Paired (c : V → V) (S : Finset V) : Prop := ∀ z, (cell c S z).card ≤ 2

structure Frame (G : Graph V) (c : V → V) (S : Finset V) (h : ℕ) : Prop where
 tree : KTree G h S
 proper : Proper G c S
 count : (S.image c).card = h

@[simp] lemma mem_cell : x ∈ cell c S y ↔ x ∈ S ∧ c x = y := mem_filter

lemma cell_sub : cell c S y ⊆ S := fun _ u => (mem_cell.mp u).1

lemma cell_mono (s : A ⊆ S) : cell c A y ⊆ cell c S y :=
  fun _ u => mem_cell.mpr ⟨s (mem_cell.mp u).1,(mem_cell.mp u).2⟩

lemma cell_self (s : x ∈ S) : x ∈ cell c S (c x) := mem_cell.mpr ⟨s,rfl⟩

lemma Paired.sub (a : Paired c S) (s : A ⊆ S) : Paired c A :=
  fun z => (card_le_card (cell_mono s)).trans (a z)

omit [DecidableEq V] in
lemma Proper.sub (p : Proper G c S) (s : A ⊆ S) : Proper G c A :=
  fun _ i _ j => p (s i) (s j)

lemma Proper.free (p : Proper G c S) (z : V) : Free G (cell c S z) := by
  intro i u j v e
  obtain ⟨r,t⟩ := mem_cell.mp u
  obtain ⟨s,w⟩ := mem_cell.mp v
  exact p r s e (t.trans w.symm)

omit [DecidableEq V] in
lemma Proper.inj (p : Proper G c S) (g : Clique G A) (a : A ⊆ S) :
    Set.InjOn c (↑A : Set V) := by
  intro x i y j e
  exact by_contra fun ne => p (a i) (a j) (g i j ne) e

lemma KTree.extend (g : KTree G h S) (a : A ⊆ S) (b : Clique G A) :
    ∃ Q ⊆ S, A ⊆ Q ∧ Q.card = h ∧ Clique G Q := by
  induction g generalizing A with
  | start e t => exact ⟨_,by rfl,a,e,t⟩
  | @step S B x old f u e q link ih =>
    by_cases t : x ∈ A
    · have l : Clique G (insert x B) := by
        intro i p j r n
        rcases mem_insert.mp p with rfl|w <;> rcases mem_insert.mp r with rfl|v
        · exact (n rfl).elim
        · exact (link _ (u v)).mpr v
        · exact G.symm ((link _ (u w)).mpr w)
        · exact q w v n
      refine ⟨insert x B,insert_subset_insert x u,?_,?_,l⟩
      · intro y i
        rcases mem_insert.mp (a i) with rfl | j
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((link y j).mp (b t i (by rintro rfl; contradiction)))
      · rw [card_insert_of_notMem (fun i => f (u i)),e]
    · obtain ⟨Q,l,v,m,n⟩ := ih (A := A) (fun y i => (mem_insert.mp (a i)).resolve_left
        (by rintro rfl; contradiction)) b
      exact ⟨Q,l.trans (subset_insert _ _),v,m,n⟩

lemma KTree.bag (g : KTree G h S) : ∃ Q ⊆ S, Q.card = h ∧ Clique G Q := by
  obtain ⟨Q,a,_,e,t⟩ := g.extend (empty_subset _) (by intro x i; simp at i)
  exact ⟨Q,a,e,t⟩

lemma Frame.covers (p : Frame G c S h) (a : Q ⊆ S) (b : Clique G Q) (q : Q.card = h) :
    Q.image c = S.image c :=
  eq_of_subset_of_card_le (image_mono c a) (by rw [card_image_of_injOn (p.proper.inj b a),p.count,q])

lemma Frame.unique (p : Frame G c S h) (t : KTree G h A) (s : A ⊆ S) : Frame G c A h := by
  obtain ⟨Q,a,e,q⟩ := t.bag
  refine ⟨t,p.proper.sub s,?_⟩
  have u := card_le_card (image_mono (f := c) a)
  rw [card_image_of_injOn (p.proper.inj q (a.trans s))] at u
  have v := card_le_card (image_mono (f := c) s)
  rw [p.count] at v
  omega

end Dense
