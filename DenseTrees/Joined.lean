module
public import DenseTrees.Critical

/-! Ireland's upper bound at six additions and the resulting extremal formula. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {a b h k n t : ℕ}

variable {L E : Finset V} {f : V → V}

variable {c w : V}

theorem Broom.joined (h : Broom G c w x L) (l : L.card = 5)
    (d : Disjoint Q (deck c w L)) :
    Price G (Q ∪ deck c w L) (tri Q.card + 3*Q.card + 10) := by
  let T := deck c w L
  have v : Price G T 10 := by
    have y := h.price
    rw [l] at y
    exact y
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    apply Price.play (by rw [card_union_of_disjoint d,h.size]; omega)
    intro M m p
    let Y := M ∩ T
    have i : Y ⊆ M := inter_subset_left
    have j : Y ⊆ T := inter_subset_right
    have a : M.card ≤ Q.card + Y.card := by
      have u : M ⊆ Q ∪ Y := by
        intro t b
        exact mem_union.mpr ((mem_union.mp (m b)).imp_right (fun e => mem_inter.mpr ⟨b,e⟩))
      exact (card_le_card u).trans (card_union_le _ _)
    have prev : ∀ J : Finset V, (Q ∪ T) \ J ⊆ Q ∪ (T \ J) := by
      intro J y g
      simp only [mem_union,mem_sdiff] at g ⊢
      tauto
    have large : Y.card ≤ 3 → (∃ z ∈ M, z ∈ Q) →
        Reply G (Q ∪ T) M (tri Q.card + 3*Q.card+10) := by
      rintro b ⟨z,r,t⟩
      have o := ih (Q.erase z) (erase_ssubset t) (d.mono_left (erase_subset _ _))
      have e := tri_shift Q.card
      have w := card_erase_add_one t
      rw [← card_erase_of_mem t] at e
      apply Reply.make (singleton_subset_iff.mpr r) (singleton_nonempty z) (Free.single _ _) _ o
      · omega
      · intro x b
        simp only [mem_union,mem_sdiff,mem_singleton,mem_erase,T] at b ⊢
        tauto
    by_cases k : Y.card = 4
    · obtain ⟨I,b,u,f,g⟩ := h.critical l d j k
      exact Reply.make (b.trans i) u f (prev I) g (by omega)
    by_cases y : 5 ≤ Y.card
    · obtain ⟨I,b,u,f,n,g,r⟩ := v.answer j (card_pos.mp (by omega))
      have o := g.extra (k := 2) (by rw [show tri (2+1)=6 by rfl]; omega) Q
      rw [tri_add,show tri 2 = 3 by rfl] at o
      exact Reply.make (b.trans i) u f (prev I) o (by omega)
    by_cases z : ∃ x ∈ M, x ∈ Q
    · exact large (by omega) z
    · have s : M ⊆ T := fun x b => (mem_union.mp (m b)).resolve_left (fun t => z ⟨x,b,t⟩)
      obtain ⟨I,b,u,f,n,g,r⟩ := v.answer s p
      have := card_pos.mpr p
      have o := g.extra (k := 3) (by rw [show tri (3+1)=10 by rfl]; omega) Q
      rw [tri_add,show tri 3 = 6 by rfl] at o
      exact Reply.make b u f (prev I) o (by omega)

end Dense
