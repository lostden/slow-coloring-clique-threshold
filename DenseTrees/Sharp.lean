module
public import DenseTrees.Strict

/-! The bound is strict below the threshold for a clique with distinct omitted partners. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

omit [DecidableEq V] in
lemma Matching.toLoose (p : Matching G Q L f) (g : Free G L) : Loose G Q L f :=
  ⟨p.sep,g,p.inj,fun x h _ => p.holes x h⟩

theorem Matching.strict (p : Matching G Q L f) (g : Free G L)
    (l : 4 ≤ L.card) (r : Q.card < tri (L.card-1)) :
    Price G (Q ∪ L) (tri Q.card + tri L.card - 1) := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    have y := card_le_card_of_injOn _ p.targets p.inj
    have e := card_union_of_disjoint p.sep
    have z := tri_shift L.card
    apply no_pressure (by have := le_tri Q.card; omega)
    intro M w
    have v : M ≠ Q ∪ L := by
      rintro rfl
      have s : (Q ∪ L) \ L ⊆ Q := by
        intro x t
        exact (mem_union.mp (mem_sdiff.mp t).1).resolve_right (mem_sdiff.mp t).2
      have j := w.cost L subset_union_right (card_pos.mp (by omega)) g _
        ((Price.clique _ _).sub s)
      omega
    obtain ⟨b,d,a⟩ := p.opening w v (by omega) (by omega)
    have reply : ∀ x ∈ M, x ∈ Q →
        ∀ n, Price G (Q.erase x ∪ L) n → tri Q.card + tri L.card ≤ M.card + n := by
      intro x i _ n t
      have s : (Q ∪ L) \ {x} ⊆ Q.erase x ∪ L := by
        intro y u
        simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at u ⊢
        tauto
      exact w.cost _ (singleton_subset_iff.mpr i) (singleton_nonempty x)
        (Free.single _ _) _ (t.sub s)
    have spare : ∀ x ∈ M, x ∈ Q → x ∉ L.image f → False := by
      intro x i j t
      have v : Matching G (Q.erase x) L f :=
        ⟨p.sep.mono_left (erase_subset _ _),p.inj,fun k h => mem_erase.mpr
          ⟨fun a => t (mem_image.mpr ⟨k,h,a⟩),p.targets k h⟩,p.holes⟩
      have eq := card_erase_add_one j
      have o := reply x i j _ (ih _ (erase_ssubset j) v (by omega))
      have zz := tri_shift Q.card
      rw [← card_erase_of_mem j] at zz
      have := le_tri L.card
      omega
    rcases a with ⟨x,i,j,t⟩|⟨t,_⟩
    · exact spare _ i j t
    obtain ⟨x,i,j⟩ := meet_core (p.toLoose g) w.sub d
    have u : x ∈ L.image f := by_contra (spare _ i j)
    obtain ⟨v,a,rfl⟩ := mem_image.mp u
    have m : lost (Q.erase (f v)) L f = {v} := by
      ext y
      rw [mem_lost,mem_singleton]
      refine ⟨fun h => ?_,?_⟩
      · exact p.inj h.1 a (by
          by_contra n
          exact h.2 (mem_erase.mpr ⟨n,p.targets y h.1⟩))
      · rintro rfl
        exact ⟨a,notMem_erase _ _⟩
    have j' := ((p.toLoose g).sub (erase_subset (f v) Q) (by rfl)).strict
      (by rw [m,card_singleton]) (by rw [m,card_singleton]; decide) (by omega)
    have o := reply _ i j _ j'
    rw [card_erase_add_one j] at o
    have := le_tri Q.card
    omega

end Dense
