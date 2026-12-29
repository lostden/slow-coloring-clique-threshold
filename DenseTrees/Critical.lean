module
public import DenseTrees.Broom

/-! The four-mark case in Ireland's construction with six additions to a k-clique. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

variable {c w : V}

lemma Broom.four_left (h : Broom G c w x L) (d : Disjoint Q (deck c w L))
    (s : A ⊆ L) (r : A.card = 2) :
    Price G (Q ∪ deck c w A) (tri Q.card + 2*Q.card + 6) := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp r
  let g := fun i => if i = w then c else u
  have a := s (mem_insert_self u {v})
  have b := s (mem_insert_of_mem (mem_singleton_self v))
  have wc := h.sep.symm
  have nc := h.first
  have nw := h.last
  have wv : w ≠ v := by rintro rfl; contradiction
  have cu : c ≠ u := by rintro rfl; contradiction
  have cv : c ≠ v := by rintro rfl; contradiction
  have wu : w ≠ u := by rintro rfl; contradiction
  have gw : g w = c := ite_eq_left rfl
  have gv : g v = u := ite_eq_right wv.symm
  have miss : ∀ i ∈ deck c w L, i ∉ Q := fun _ j k => disjoint_left.mp d k j
  have cq := miss c (mem_insert_self _ _)
  have wq := miss w (mem_insert_of_mem (mem_insert_self _ _))
  have uq := miss u (mem_insert_of_mem (mem_insert_of_mem a))
  have vq := miss v (mem_insert_of_mem (mem_insert_of_mem b))
  have ma : Matching G (insert c (insert u Q)) {w,v} g := by
    constructor
    · simp [disjoint_left]; grind
    · intro i j k l e
      simp only [Finset.mem_coe,mem_insert,mem_singleton] at j l
      grind
    · intro i j
      simp only [mem_insert,mem_singleton] at j ⊢
      grind
    · intro i j
      rcases mem_insert.mp j with rfl|t
      · rw [gw]
        exact fun j => h.gap (G.symm j)
      · rw [mem_singleton.mp t,gv]
        exact h.free b a
  have e := ma.price
  rw [card_insert_of_notMem (by simp [cu,cq]),card_insert_of_notMem uq,card_pair wv,
    tri_succ (Q.card+1),tri_succ Q.card,show tri 2=3 by rfl] at e
  apply (e.sub (A := Q ∪ deck c w {u,v}) _).weaken (by omega)
  intro y j
  simp only [mem_union,mem_insert,mem_singleton,deck] at j ⊢
  tauto

lemma Broom.critical (h : Broom G c w x L) (l : L.card = 5)
    (d : Disjoint Q (deck c w L)) (s : M ⊆ deck c w L) (m : M.card = 4) :
    ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      Price G (Q ∪ (deck c w L \ I)) (tri Q.card + 2*Q.card + 6) := by
  let Y := M ∩ L
  have ym : Y ⊆ M := inter_subset_left
  have yl : Y ⊆ L := inter_subset_right
  have a := h.markSize s (show Y = M ∩ L from rfl)
  by_cases j : c ∈ M ∧ w ∈ M
  · refine ⟨{c,w},insert_subset j.1 (singleton_subset_iff.mpr j.2),insert_nonempty _ _,
      h.pair,?_⟩
    have y := Price.extra (Price.free h.free) (k := 2) (by rw [l]; decide) Q
    rw [l,tri_add,show tri 2 = 3 by rfl] at y
    apply (y.sub (A := Q ∪ (deck c w L \ {c,w})) _).weaken (by omega)
    intro v i
    simp only [deck,mem_insert,mem_union,mem_sdiff,mem_singleton] at i ⊢
    tauto
  · have u : 3 ≤ Y.card := by split_ifs at a <;> grind
    have k := card_split yl
    obtain ⟨A,t,b,r⟩ := exists_subsuperset_card_eq (s := L \ Y) (t := L) (n := 2)
      sdiff_subset (by omega) (by omega)
    refine ⟨Y,ym,card_pos.mp (by omega),h.free.sub yl,(h.four_left d b r).sub ?_⟩
    intro v i
    have : v ∈ L \ Y → v ∈ A := fun e => t e
    simp only [mem_union,deck,mem_insert,mem_sdiff] at i this ⊢
    tauto

end Dense
