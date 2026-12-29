module
public import DenseTrees.Loose
public import DenseTrees.Extra

/-! When one or two partners are missing, the upper bound has slack. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

lemma tri_enough (t : ℕ) (b : 3 ≤ t) : t ≤ tri (t-1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Nat.add_sub_cancel]
    by_cases a : 3 ≤ t
    · have := ih a; have := tri_shift t; omega
    · rw [show t = 2 by omega]; decide

lemma meet_core (p : Loose G Q L f) (s : M ⊆ Q ∪ L) (b : ¬Free G M) :
    ∃ x ∈ M, x ∈ Q := by
  by_contra a
  exact b (p.free.sub (fun y j => (mem_union.mp (s j)).resolve_left (fun t => a ⟨y,j,t⟩)))

lemma remove_core (_p : Loose G Q L f)
    (w : Pressure G (Q ∪ L) M (tri (Q.card+1) + tri (L.card-1)))
    (b : M.card ≤ Q.card+1) (i : x ∈ M) (j : x ∈ Q)
    (v : Price G (Q.erase x ∪ L) (tri ((Q.erase x).card+1) + tri (L.card-1) - 1)) : False := by
  have s : (Q ∪ L) \ {x} ⊆ Q.erase x ∪ L := by
    intro y t
    simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at t ⊢
    tauto
  have k := w.cost _ (singleton_subset_iff.mpr i) (singleton_nonempty x) (Free.single _ _) _ (v.sub s)
  rw [card_erase_add_one j,tri_succ Q.card] at k
  have := le_tri Q.card
  have := card_pos.mpr (show Q.Nonempty from ⟨x,j⟩)
  omega

lemma two_at_three (p : Loose G Q L f) (l : L.card = 3)
    (w : Pressure G (Q ∪ L) M (tri (Q.card+1) + tri (L.card-1)))
    (b : M.card = L.card-1) : False := by
  by_cases a : Free G M
  · have e := card_split w.sub
    rw [card_union_of_disjoint p.sep] at e
    have k := w.cost M (by rfl) w.pos a _ (Price.clique _ _)
    rw [show ((Q ∪ L) \ M).card = Q.card+1 by omega,l,show tri (3-1) = 3 by rfl] at k
    omega
  · obtain ⟨x,i,j⟩ := meet_core p w.sub a
    have s : (Q ∪ L) \ {x} ⊆ Q.erase x ∪ L := by
      intro y t
      simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at t ⊢
      tauto
    have k := w.cost _ (singleton_subset_iff.mpr i) (singleton_nonempty x) (Free.single _ _) _
      ((Price.three p.free l (Q.erase x)).sub s)
    rw [show (Q.erase x).card+2 = Q.card+1 by have := card_erase_add_one j; omega,l,
      show tri (3-1) = 3 by rfl] at k
    omega

theorem Loose.strict (p : Loose G Q L f) (low : 1 ≤ (lost Q L f).card)
    (high : (lost Q L f).card ≤ 2) (l : 3 ≤ L.card) :
    Price G (Q ∪ L) (tri (Q.card+1) + tri (L.card-1) - 1) := by
  generalize eq : Q.card + L.card = n
  induction n using Nat.strong_induction_on generalizing Q L with
  | h n ih =>
    obtain ⟨z,i⟩ := card_pos.mp (show 0 < (lost Q L f).card by omega)
    have k := promoted p i high
    have u := (mem_lost.mp i).1
    have zq : z ∉ Q := fun a => disjoint_left.mp p.sep a u
    have ec := card_insert_of_notMem zq
    have el := card_erase_of_mem u
    have cl := card_le_card_of_injOn _ k.targets k.inj
    have big := tri_enough _ l
    have size := card_union_of_disjoint p.sep
    apply no_pressure (by rw [tri_succ]; have := le_tri Q.card; omega)
    intro M w
    have proper : M ≠ Q ∪ L := by
      rintro rfl
      have s : (Q ∪ L) \ L ⊆ Q := by
        intro x t
        exact (mem_union.mp (mem_sdiff.mp t).1).resolve_right (mem_sdiff.mp t).2
      have j := w.cost L subset_union_right (card_pos.mp (by omega)) p.free _
        ((Price.clique _ _).sub s)
      rw [tri_succ] at j
      omega
    have step : ∀ x ∈ M, x ∈ Q → M.card ≤ Q.card+1 →
        (lost (Q.erase x) L f).card ≤ 2 → False := by
      intro x j a b r
      have := card_erase_add_one a
      have d := p.core_remove x
      apply remove_core p w b j a
      exact ih _ (show (Q.erase x).card+L.card < n by omega)
        (p.sub (erase_subset _ _) (by rfl)) (by omega) r l rfl
    by_cases e : (lost Q L f).card = 2
    · obtain ⟨b,s⟩ := p.alternative e l w proper
      rcases s with ⟨x,j,a,r⟩|⟨d,x,j,v⟩
      · exact step _ j a b (by rw [core_spare r]; exact high)
      by_cases o : L.card = 3
      · exact two_at_three p o w d
      have xl := (mem_lost.mp v).1
      have y := card_erase_add_one xl
      have h : (lost Q (L.erase x) f).card = 1 := by
        rw [leaf_remove,card_erase_of_mem v,e]
      have a := ih _ (show Q.card+(L.erase x).card < n by omega)
        (p.sub (by rfl) (erase_subset _ _)) (by omega) (by omega) (by omega) rfl
      have s : (Q ∪ L) \ {x} ⊆ Q ∪ L.erase x := by
        intro z t
        simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at t ⊢
        tauto
      have g := w.cost _ (singleton_subset_iff.mpr j) (singleton_nonempty x) (Free.single _ _) _
        (a.sub s)
      have e' : tri (L.card-1) = tri ((L.erase x).card-1)+(L.card-1) := by
        rw [← card_erase_of_mem xl,tri_shift]
      have := le_tri (Q.card+1)
      omega
    · have ww : Pressure G (insert z Q ∪ L.erase z) M
          (tri (insert z Q).card + tri (L.erase z).card) := by
        rw [regroup Q u,ec,el]; exact w
      obtain ⟨b,a,_⟩ := k.opening ww (by rw [regroup Q u]; exact proper) (by omega) (by omega)
      obtain ⟨x,j,g⟩ := meet_core p w.sub a
      have := p.core_remove x
      exact step x j g (by omega) (by omega)

end Dense
