module
public import DenseTrees.Boundary

/-! Necessary conditions for an opening to exhaust a colouring bound. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

structure Pressure (G : Graph V) (S M : Finset V) (b : ℕ) : Prop where
  sub : M ⊆ S
  pos : M.Nonempty
  cost : ∀ I ⊆ M, I.Nonempty → Free G I → ∀ p, Price G (S \ I) p → b ≤ M.card + p

lemma no_pressure (size : S.card < b) (a : ∀ M, Pressure G S M b → False) :
    Price G S (b-1) := by
  apply Price.play (by omega)
  intro M m ne
  by_contra r
  apply a M
  refine ⟨m,ne,?_⟩
  intro I i u f p d
  by_contra l
  exact r ⟨I,i,u,f,p,d,by omega⟩

lemma Pressure.exact (w : Pressure G S M b) (i : I ⊆ M) (u : I.Nonempty) (f : Free G I)
    (p : Price G (S \ I) n) (a : M.card + n ≤ b) (pos : 0 < n) :
    M.card + n = b ∧ ¬ Price G (S \ I) (n-1) ∧
      (Free G M → M = I) := by
  have l := w.cost I i u f _ p
  have e := card_split (i.trans w.sub)
  have k := card_le_card w.sub
  have z := p.size
  refine ⟨by omega,?_,?_⟩
  · intro r
    have := w.cost I i u f _ r
    omega
  · intro g
    have d := card_split w.sub
    have j : S \ M ⊆ S \ I := sdiff_subset_sdiff (by rfl) i
    have pr : Price G (S \ M) (n-((S \ I).card - (S \ M).card)) := by
      intro t h
      have := card_le_card j
      have := p _ (h.mono j)
      omega
    have := w.cost M (by rfl) w.pos g _ pr
    exact (eq_of_subset_of_card_le i (by omega)).symm

lemma Pressure.cell_size (w : Pressure G S M (tri h + tri t))
    (p : Proper G c S) (u : Paired c S) (l : (S.image c).card = h)
    (q : S.card = h+t) (r : M ≠ S) (v : z ∈ S.image c) (j : cell c S z ⊆ M) :
    (cell c S z).card = 1 := by
  have i := cell_pos v
  have d := card_pos.mpr i
  have y := u z
  have b := card_lt_card (show M ⊂ S from ⟨w.sub,fun b => r (Subset.antisymm w.sub b)⟩)
  have := card_pos.mpr (show (S.image c).Nonempty from ⟨z,v⟩)
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨g,a,k,e,f⟩ := cell_drop p u v l q
    have m := w.cost _ j i (p.free z) _ (Price.paired g a k e)
    by_contra n
    cases t with
    | zero => omega
    | succ t =>
      rw [show t+1+1-(cell c S z).card = t by omega,tri_succ h,tri_succ t] at m
      omega

lemma Pressure.shape (w : Pressure G S M (tri h + tri t))
    (p : Proper G c S) (u : Paired c S) (l : (S.image c).card = h)
    (q : S.card = h+t) (r : M ≠ S) (hh : 2 ≤ h) (tt : 2 ≤ t) :
    M.card ≤ h ∧ ¬Free G M ∧
      ((∃ x ∈ M, cell c S (c x) = {x}) ∨
       (M.card = t ∧ ∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≠ y → x ∈ M ∨ y ∈ M)) := by
  have bound := no_pair_card u w.sub (by
    rintro ⟨z,v,j,d⟩
    have := w.cell_size p u l q r v j
    omega)
  rw [l] at bound
  refine ⟨bound,?_⟩
  by_cases a : ∃ z ∈ S.image c, cell c S z ⊆ M
  · obtain ⟨z,v,j⟩ := a
    have d := w.cell_size p u l q r v j
    obtain ⟨x,e⟩ := card_eq_one.mp d
    have b : x ∈ cell c S z := by rw [e]; exact mem_singleton_self _
    have g := (mem_cell.mp b).2
    refine ⟨?_,.inl ⟨x,j b,by rw [g,e]⟩⟩
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨f,z',o,k,_⟩ := cell_drop p u v l q
      rw [d,Nat.add_sub_cancel] at k
      have next := Price.paired f z' o k
      have m := w.exact j (cell_pos v) (p.free z) next (by rw [tri_succ h]; omega) (by have := le_tri t; omega)
      intro t'
      have s := m.2.2 t'
      have j' := m.1
      rw [tri_succ h] at j'
      rw [s] at j'
      omega
  · obtain ⟨x,i⟩ := w.pos
    have z := card_split w.sub
    have b := card_image_le (s := S \ M) (f := c)
    rw [partial_image w.sub a (by rfl),l] at b
    have v : ({x} : Finset V) ⊆ M := singleton_subset_iff.mpr i
    have j := card_split (v.trans w.sub)
    rw [card_singleton] at j
    have e := (congrArg Finset.card (partial_image w.sub a v)).trans l
    have next := Price.paired (p.sub sdiff_subset) (u.sub sdiff_subset) e
        (show (S \ {x}).card = h+(t-1) by omega)
    have s := tri_shift t
    have m := w.exact v (singleton_nonempty x) (Free.single _ _) next (by omega) (by have := le_tri h; omega)
    have tm : M.card = t := by have := m.1; omega
    refine ⟨fun f => ?_,.inr ⟨tm,?_⟩⟩
    · have y := m.2.2 f
      rw [y,card_singleton] at tm
      omega
    · have g : Set.InjOn c (↑(S \ M) : Set V) := by
        apply injOn_of_card_image_eq
        rw [partial_image w.sub a (by rfl),l]
        omega
      intro x a y b n u
      by_contra j
      exact u (g (mem_sdiff.mpr ⟨a,fun z => j (.inl z)⟩)
        (mem_sdiff.mpr ⟨b,fun z => j (.inr z)⟩) n)

end Dense
