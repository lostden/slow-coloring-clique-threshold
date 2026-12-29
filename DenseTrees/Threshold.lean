module
public import DenseTrees.Small

/-! Exact threshold, small cases and the minimizing colour profiles. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

/-- A universal Lister bound and a labelled graph attaining it.
The first quantifier covers arbitrary vertex types in the base universe. -/
def Minimum (h t b : ℕ) : Prop :=
  (∀ {U : Type} [DecidableEq U] (G : Graph U) (S : Finset U),
    S.card = h+t → KTree G h S → ∃ a, b ≤ S.card+a ∧ Win G S a) ∧
  ∃ (G : Graph ℕ) (S : Finset ℕ), S.card = h+t ∧ KTree G h S ∧ Price G S b

lemma Minimum.exclude {V : Type} [DecidableEq V] {G : Graph V} {S : Finset V} (p : Minimum h t b) (o : S.card = h+t)
    (g : KTree G h S) (v : Price G S (b-1)) (l : 0 < b) : False := by
  obtain ⟨a,m,w⟩ := p.1 G S o g
  have := v _ w
  omega

lemma meet_threshold (o : S.card = k+1+t) (g : KTree G (k+1) S)
    (r : 5 ≤ t) (m : tri (t-1) ≤ k+1) :
    ∃ a, tri (k+1) + tri t ≤ S.card + a ∧ Win G S a := by
  obtain ⟨_,p⟩ := g.colouring
  have w := p.threshold o r m
  exact ⟨_,by rw [tri_succ k]; have := tri_shift t; omega,w⟩

theorem threshold_iff (r : 5 ≤ t) :
    Minimum (k+1) t (tri (k+1) + tri t) ↔ tri (t-1) ≤ k+1 := by
  constructor
  · intro p
    by_contra b
    have y : 0 < tri (k+1) + tri t := by have := le_tri t; omega
    by_cases z : t ≤ k+1
    · obtain ⟨G,S,_,e,f,_,v⟩ := split_below z (by omega) (by omega)
      exact p.exclude e f.tree v y
    · obtain ⟨G,S,e,f,v⟩ := book_below (show k+1 < t by omega)
      exact p.exclude e f v y
  · intro e
    refine ⟨fun _ _ o g => meet_threshold o g r e,?_⟩
    have := tri_enough t (by omega)
    obtain ⟨G,S,_,o,g,u⟩ := split_exists (show t ≤ k+1 by omega)
    exact ⟨G,S,o,g.tree,(g.paired_exact u o e).1⟩

theorem small_minimum (r : t ≤ 4) :
    Minimum (k+1) t (tri (k+1) + t + min k (tri (t-1))) := by
  constructor
  · intro U i G S o g
    obtain ⟨c,p⟩ := g.colouring
    have w := p.lower o
    exact ⟨_,by rw [tri_succ k]; omega,w⟩
  · by_cases d : k ≤ tri (t-1)
    · obtain ⟨G,S,o,g,b⟩ := book_example k t
      have w := b.upper o (n := 1) (by rw [show tri (1+2) = 6 by rfl]; omega)
      rw [Nat.mul_one] at w
      rw [min_eq_left d]
      exact ⟨G,S,o,g,w⟩
    · have := le_tri (t-1)
      obtain ⟨G,S,_,o,g,u⟩ := split_exists (show t ≤ k+1 by omega)
      have v := (g.paired_exact u o (by omega)).1
      have := tri_shift t
      exact ⟨G,S,o,g.tree,v.weaken (by omega)⟩

theorem minimizing_trees (o : S.card = k+1+t) (g : KTree G (k+1) S)
    (e : tri (t-1) < k ∨ (5 ≤ t ∧ tri (t-1) ≤ k)) :
    Exact G S (tri (k+1) + tri t) ↔
      ∃ c : V → V, Proper G c S ∧ (S.image c).card = k+1 ∧ Paired c S := by
  constructor
  · intro l
    obtain ⟨c,p⟩ := g.colouring
    exact ⟨c,p.proper,p.count,(p.classify o e).mp l⟩
  · rintro ⟨c,u,m,b⟩
    exact ((Frame.mk g u m).classify o e).mpr b

end Dense
