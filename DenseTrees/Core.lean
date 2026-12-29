module
public import DenseTrees.Universal

/-! Deleting and adjoining universal vertices characterizes all minimizers above the threshold. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma KTree.peel (p : KTree G h S) (i : A ⊆ universalSet G S) :
    KTree G (h-A.card) (S \ A) := by
  induction A using Finset.induction_on with
  | empty => simpa using p
  | @insert x A f ih =>
    have g := ih (fun _ v => i (mem_insert_of_mem v))
    have u := mem_universal.mp (i (mem_insert_self x A))
    have m : x ∈ S \ A := mem_sdiff.mpr ⟨u.1,f⟩
    have l : x ∈ universalSet G (S \ A) := mem_universal.mpr
      ⟨m,fun y v => u.2 y (sdiff_subset v)⟩
    have e : S \ insert x A = (S \ A) \ {x} := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_singleton]
      tauto
    rw [e,card_insert_of_notMem f,← Nat.sub_sub]
    generalize eq : h - A.card = n at g ⊢
    obtain ⟨d,q⟩ := g.colouring
    have w := mem_image_of_mem d m
    cases n with
    | zero =>
      have := card_pos.mpr ⟨_,w⟩
      have := q.count
      omega
    | succ n =>
      have r := (q.drop w).tree
      rw [q.lonely.mp l] at r
      exact r

lemma bigger_clique (q : Clique G S) (l : ∀ y ∈ S, G.Adj x y) :
    Clique G (insert x S) := by
  intro y i z j n
  rcases mem_insert.mp i with rfl|u <;> rcases mem_insert.mp j with rfl|v
  · exact (n rfl).elim
  · exact l _ v
  · exact G.symm (l _ u)
  · exact q u v n

lemma KTree.apex (p : KTree G h S) (f : x ∉ S) (l : ∀ y ∈ S, G.Adj x y) :
    KTree G (h+1) (insert x S) := by
  induction p with
  | start e q => exact .start (by rw [card_insert_of_notMem f,e]) (bigger_clique q l)
  | @step S Q y old fresh sub size face link ih =>
    have a : x ∉ S := fun v => f (mem_insert_of_mem v)
    have b : x ≠ y := fun e => f (e.symm ▸ mem_insert_self y S)
    have t : ∀ z ∈ S, G.Adj x z := fun z i => l z (mem_insert_of_mem i)
    rw [insert_comm]
    refine .step (ih a t) (by simpa [Ne.symm b] using fresh) (insert_subset_insert x sub)
      ?_ (bigger_clique face (fun z v => t z (sub v))) ?_
    · rw [card_insert_of_notMem (fun v => a (sub v)),size]
    · intro z j
      rcases mem_insert.mp j with rfl|v
      · exact iff_of_true (G.symm (l _ (mem_insert_self _ _))) (mem_insert_self _ _)
      · have k : z ≠ x := fun e => a (e ▸ v)
        simpa [k] using link _ v

lemma KTree.join_universal (p : KTree G h A) (d : Disjoint B A)
    (u : ∀ x ∈ B, Universal G (B ∪ A) x) : KTree G (h+B.card) (B ∪ A) := by
  induction B using Finset.induction_on with
  | empty => simpa using p
  | @insert x B f ih =>
    rw [disjoint_insert_left] at d
    have w : B ∪ A ⊆ insert x B ∪ A := union_subset_union (subset_insert _ _) (by rfl)
    have g := ih d.2 (fun y i => ⟨mem_union_left _ i,
      fun z j => (u y (mem_insert_of_mem i)).2 z (w j)⟩)
    have a : x ∉ B ∪ A := by simp [f,d.1]
    rw [card_insert_of_notMem f,← Nat.add_assoc,insert_union]
    exact g.apex a (fun z v => (u x (mem_insert_self x B)).2 z (w v)
      (fun e => a (e.symm ▸ v)))

lemma outside_universal (u : ∀ x ∈ B, Universal G (B ∪ A) x) (m : y ∈ A) :
    y ∈ universalSet G (B ∪ A) ↔ y ∈ universalSet G A := by
  rw [mem_universal,mem_universal]
  refine ⟨fun z => ⟨m,fun x i => z.2 x (mem_union_right _ i)⟩,?_⟩
  intro v
  refine ⟨mem_union_right _ m,?_⟩
  intro x i n
  rcases mem_union.mp i with j|j
  · exact G.symm ((u x j).2 y (mem_union_right _ m) (Ne.symm n))
  · exact v.2 _ j n

theorem core_criterion (o : S.card = k+1+t) (r : 5 ≤ t) (e : tri (t-1) ≤ k) :
    (KTree G (k+1) S ∧ Exact G S (tri (k+1)+tri t)) ↔
    ∃ A U : Finset V, Disjoint U A ∧ S = U ∪ A ∧ U.card + t = k+1 ∧ A.card = t+t ∧
      (∀ x ∈ U, Universal G S x) ∧ KTree G t A ∧ universalSet G A = ∅ := by
  constructor
  · rintro ⟨g,z⟩
    let U := universalSet G S
    let A := S \ U
    have a : U ⊆ S := fun _ i => (mem_universal.mp i).1
    have b : S = U ∪ A := (union_sdiff_of_subset a).symm
    have c : U.card + t = k+1 := (count_criterion g o (.inr ⟨r,e⟩)).mp z
    have j : ∀ x ∈ U, Universal G S x := fun _ i => mem_universal.mp i
    refine ⟨A,U,disjoint_sdiff_self_right,b,c,?_,j,?_,?_⟩
    · have m : A.card + U.card = S.card := card_split a
      omega
    · have f : k+1-U.card = t := by omega
      exact f ▸ g.peel (A := U) (by rfl)
    · apply eq_empty_iff_forall_notMem.mpr
      intro y i
      have m : y ∈ A := (mem_universal.mp i).1
      have u : ∀ x ∈ U, Universal G (U ∪ A) x := by rw [← b]; exact j
      have q := (outside_universal u m).mpr i
      rw [← b] at q
      exact (mem_sdiff.mp m).2 q
  · rintro ⟨A,U,d,rfl,c,_,u,p,m⟩
    have a : t + U.card = k+1 := by omega
    have g := p.join_universal d u
    rw [a] at g
    refine ⟨g,(count_criterion g o (.inr ⟨r,e⟩)).mpr ?_⟩
    have q : universalSet G (U ∪ A) = U := by
      refine Subset.antisymm ?_ (fun x i => mem_universal.mpr (u x i))
      intro x i
      rcases mem_union.mp (mem_universal.mp i).1 with j|j
      · exact j
      · have t := (outside_universal u j).mp i
        rw [m] at t
        exact (notMem_empty _ t).elim
    rwa [q]

end Dense
