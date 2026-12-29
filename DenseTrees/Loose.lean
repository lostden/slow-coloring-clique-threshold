module
public import DenseTrees.Matching

/-! A matching after the loss of at most two partners. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

def lost (Q L : Finset V) (f : V → V) : Finset V :=
  L.filter fun x => f x ∉ Q

@[simp] lemma mem_lost : x ∈ lost Q L f ↔ x ∈ L ∧ f x ∉ Q := mem_filter

structure Loose (G : Graph V) (Q L : Finset V) (f : V → V) : Prop where
  sep : Disjoint Q L
  free : Free G L
  inj : Set.InjOn f (↑L : Set V)
  hole : ∀ x ∈ L, f x ∈ Q → ¬G.Adj x (f x)

omit [DecidableEq V] in
lemma Loose.sub (p : Loose G Q L f) (a : A ⊆ Q) (b : B ⊆ L) : Loose G A B f :=
  ⟨p.sep.mono a b,p.free.sub b,fun _ i _ j => p.inj (b i) (b j),fun x i j => p.hole x (b i) (a j)⟩

lemma Loose.core_remove (p : Loose G Q L f) (x : V) :
    (lost Q L f).card ≤ (lost (Q.erase x) L f).card ∧
    (lost (Q.erase x) L f).card ≤ (lost Q L f).card + 1 := by
  let A := lost Q L f
  let B := lost (Q.erase x) L f
  have i : A ⊆ B := by
    intro y v
    obtain ⟨m,w⟩ := mem_lost.mp v
    exact mem_lost.mpr ⟨m,fun j => w (mem_of_mem_erase j)⟩
  have h : ∀ y ∈ B \ A, y ∈ L ∧ f y = x := by
    intro y w
    obtain ⟨u,r⟩ := mem_sdiff.mp w
    obtain ⟨j,k⟩ := mem_lost.mp u
    refine ⟨j,?_⟩
    by_contra n
    exact r (mem_lost.mpr ⟨j,fun v => k (mem_erase.mpr ⟨n,v⟩)⟩)
  have y : (B \ A).card ≤ 1 := card_le_one.mpr (fun x a y b =>
    p.inj (h _ a).1 (h _ b).1 ((h _ a).2.trans (h _ b).2.symm))
  have := card_split i
  exact ⟨card_le_card i,show B.card ≤ A.card+1 from by omega⟩

lemma core_spare (j : x ∉ L.image f) : lost (Q.erase x) L f = lost Q L f := by
  ext y
  simp only [mem_lost,mem_erase]
  exact ⟨fun h => ⟨h.1,fun a => h.2 ⟨fun r => j (mem_image.mpr ⟨y,h.1,r⟩),a⟩⟩,
    fun h => ⟨h.1,fun u => h.2 u.2⟩⟩

lemma leaf_remove (x : V) : lost Q (L.erase x) f = (lost Q L f).erase x := by
  ext y; simp [and_assoc]

def retarget (Q : Finset V) (f : V → V) (z y : V) := if f y ∈ Q then f y else z

lemma promoted (p : Loose G Q L f) (i : z ∈ lost Q L f) (d : (lost Q L f).card ≤ 2) :
    Matching G (insert z Q) (L.erase z) (retarget Q f z) := by
  obtain ⟨l,n⟩ := mem_lost.mp i
  have a : z ∉ Q := fun j => disjoint_left.mp p.sep j l
  have b : ((lost Q L f).erase z).card ≤ 1 := by rw [card_erase_of_mem i]; omega
  constructor
  · refine disjoint_left.mpr ?_
    intro y u v
    exact (mem_insert.mp u).elim (mem_erase.mp v).1
      (fun w => disjoint_left.mp p.sep w (mem_of_mem_erase v))
  · intro x u y v e
    have h := mem_of_mem_erase u
    have k := mem_of_mem_erase v
    unfold retarget at e
    split at e <;> split at e
    · exact p.inj h k e
    · exact (a (e ▸ by assumption)).elim
    · exact (a (e.symm ▸ by assumption)).elim
    · exact card_le_one.mp b x (mem_erase.mpr ⟨(mem_erase.mp u).1,mem_lost.mpr ⟨h,by assumption⟩⟩)
        y (mem_erase.mpr ⟨(mem_erase.mp v).1,mem_lost.mpr ⟨k,by assumption⟩⟩)
  · intro x _
    unfold retarget
    split
    · exact mem_insert_of_mem (by assumption)
    · exact mem_insert_self _ _
  · intro x u
    unfold retarget
    split
    · exact p.hole _ (mem_of_mem_erase u) (by assumption)
    · exact p.free (mem_of_mem_erase u) l

lemma regroup (Q : Finset V) (i : z ∈ L) :
    insert z Q ∪ L.erase z = Q ∪ L := by
  rw [insert_union,← union_insert,insert_erase i]

lemma Loose.alternative (p : Loose G Q L f) (m : (lost Q L f).card = 2)
    (l : 3 ≤ L.card) (w : Pressure G (Q ∪ L) M (tri (Q.card+1) + tri (L.card-1)))
    (r : M ≠ Q ∪ L) :
    M.card ≤ Q.card+1 ∧
      ((∃ x ∈ M, x ∈ Q ∧ x ∉ L.image f) ∨
       (M.card = L.card-1 ∧ ∃ x ∈ M, x ∈ lost Q L f)) := by
  obtain ⟨z,i⟩ := card_pos.mp (show 0 < (lost Q L f).card by omega)
  have f' := promoted p i (by omega)
  have u := (mem_lost.mp i).1
  have zq : z ∉ Q := fun a => disjoint_left.mp p.sep a u
  have ec := card_insert_of_notMem zq
  have el := card_erase_of_mem u
  have cl := card_le_card_of_injOn _ f'.targets f'.inj
  have ww : Pressure G (insert z Q ∪ L.erase z) M
      (tri (insert z Q).card + tri (L.erase z).card) := by
    rw [regroup Q u,ec,el]; exact w
  have open' := f'.opening ww (by rw [regroup Q u]; exact r) (by omega) (by omega)
  obtain ⟨d,_,b⟩ := open'
  refine ⟨by omega,?_⟩
  have y : ∃ v ∈ L.erase z, v ∈ lost Q L f ∧ retarget Q f z v = z := by
    obtain ⟨v,j⟩ := card_pos.mp (show 0 < ((lost Q L f).erase z).card from by
      rw [card_erase_of_mem i,m]; decide)
    obtain ⟨e,k⟩ := mem_erase.mp j
    obtain ⟨o,t⟩ := mem_lost.mp k
    exact ⟨v,mem_erase.mpr ⟨e,o⟩,k,ite_eq_right t⟩
  obtain ⟨v,j,k,e⟩ := y
  rcases b with ⟨x,a,h,t⟩|⟨a,h⟩
  · have xq : x ∈ Q := (mem_insert.mp h).resolve_left
      (fun g => t (mem_image.mpr ⟨v,j,e.trans g.symm⟩))
    refine .inl ⟨x,a,xq,?_⟩
    intro g
    obtain ⟨y,o,rfl⟩ := mem_image.mp g
    have n : y ≠ z := by rintro rfl; exact (mem_lost.mp i).2 xq
    exact t (mem_image.mpr ⟨y,mem_erase.mpr ⟨n,o⟩,ite_eq_left xq⟩)
  · refine .inr ⟨by omega,?_⟩
    rcases h v j with o|o
    · exact ⟨v,o,k⟩
    · rw [e] at o; exact ⟨z,o,i⟩

end Dense
