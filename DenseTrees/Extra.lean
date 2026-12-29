module
public import DenseTrees.Boundary

/-! Adding vertices to a priced position, after the one-vertex estimate of Ireland. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

lemma Price.more (p : Price G S b) (x : V) (t : b < tri (k+1)) :
    Price G (insert x S) (b+(k+1)) := by
  induction S using Finset.strongInductionOn generalizing b k with
  | _ S ih =>
    have z := p.size
    apply Price.play (by have := card_insert_le x S; omega)
    intro M m l
    by_cases a : x ∈ M ∧ M.card ≤ k+1
    · exact Reply.make (singleton_subset_iff.mpr a.1) (singleton_nonempty x) (Free.single _ _)
        (by intro v i; simp only [mem_sdiff,mem_singleton,mem_insert] at i; tauto) p (by omega)
    have sub : M.erase x ⊆ S := by
      intro v i
      exact (mem_insert.mp (m (mem_of_mem_erase i))).resolve_left (mem_erase.mp i).1
    have c := card_pos.mpr l
    have ne : (M.erase x).Nonempty := by
      by_cases g : x ∈ M
      · have big : k + 1 < M.card := Nat.lt_of_not_le (fun le => a ⟨g,le⟩)
        exact card_pos.mp (by rw [card_erase_of_mem g]; omega)
      · rwa [erase_eq_of_notMem g]
    obtain ⟨I,i,u,f,r,q,e⟩ := p.answer sub ne
    have v := card_pos.mpr u
    have ds := card_split (i.trans sub)
    have w : S \ I ⊂ S := ⟨sdiff_subset,fun d => by have := card_le_card d; omega⟩
    have h : insert x S \ I ⊆ insert x (S \ I) := by
      intro j o
      simp only [mem_sdiff,mem_insert] at o ⊢
      tauto
    by_cases g : x ∈ M
    · have big : k + 1 < M.card := Nat.lt_of_not_le (fun le => a ⟨g,le⟩)
      rw [card_erase_of_mem g] at e
      rw [tri_succ k] at t
      cases k with
      | zero => rw [tri_zero] at t; omega
      | succ k =>
        exact Reply.make (i.trans (erase_subset _ _)) u f h (ih _ w q (k := k) (by omega))
          (by omega)
    · rw [erase_eq_of_notMem g] at e
      exact Reply.make (i.trans (erase_subset _ _)) u f h (ih _ w q (k := k) (by omega))
        (by omega)

theorem Price.extra (p : Price G S b) (t : b < tri (k+1)) (Q : Finset V) :
    Price G (Q ∪ S) (b + (tri (k + Q.card) - tri k)) := by
  induction Q using Finset.induction_on with
  | empty => simpa using p
  | @insert x Q i ih =>
    rw [insert_union,card_insert_of_notMem i,Nat.add_succ,tri_succ (k+Q.card)]
    have g : b+(tri (k+Q.card)-tri k) < tri (k+Q.card+1) := by
      rw [tri_succ k] at t
      rw [tri_succ]
      have := tri_mono (show k ≤ k+Q.card from Nat.le_add_right _ _)
      omega
    exact (ih.more x g).weaken (by
      have := tri_mono (show k ≤ k+Q.card from Nat.le_add_right _ _)
      omega)

lemma Price.three (f : Free G A) (u : A.card = 3) (Q : Finset V) :
    Price G (Q ∪ A) (tri (Q.card+2)) := by
  have g := Price.extra (Price.free f) (k := 2) (by rw [u]; decide) Q
  rw [u,show tri 2 = 3 by rfl,Nat.add_comm 2 Q.card] at g
  exact g.weaken (by have := tri_mono (show 2 ≤ Q.card+2 by omega); rw [show tri 2 = 3 by rfl] at this; omega)

end Dense
