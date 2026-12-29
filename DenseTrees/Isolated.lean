module
public import DenseTrees.Small

/-! Supporting lemmas for the subdivided star. Adapted from Numbers, Price
and Isolated in slow-coloring-two-trees v1.0.0, under Apache-2.0. -/
@[expose] public section
namespace Dense
open Finset

def tau : ℕ → ℕ
  | 0 => 0
  | n+1 => let d := tau n; if tri (d+1) ≤ n+1 then d+1 else d

variable {i j d n r t : ℕ}

lemma tau_bounds (r : ℕ) : tri (tau r) ≤ r ∧ r < tri (tau r + 1) := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [tau]
    split
    · rename_i h
      exact ⟨h, by rw [tri_succ]; omega⟩
    · omega

lemma tau_le_of_lt (h : r < tri (d + 1)) : tau r ≤ d := by
  apply Nat.le_of_not_gt
  intro hh
  have := tri_mono (n := d+1) (m := tau r) hh
  have := tau_bounds r
  omega

lemma le_tau (h : tri d ≤ r) : d ≤ tau r := by
  apply Nat.le_of_not_gt
  intro hh
  have := tri_mono (n := tau r+1) (m := d) hh
  have := tau_bounds r
  omega

lemma tau_mono (h : i ≤ j) : tau i ≤ tau j :=
  le_tau (Nat.le_trans (tau_bounds i).1 h)

lemma tau_step (r : ℕ) : tau (r+1) ≤ tau r + 1 := by
  rw [tau]; split <;> omega

variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I A B : Finset V}
  {x y z : V} {b p n : ℕ}

lemma Price.shrink (h : Price G S b) (m : M ⊆ S) (ne : M.Nonempty) :
    ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ Price G (S \ I) (b-M.card) := by
  obtain ⟨I,i,t,f,q,p,k⟩ := h.answer m ne
  exact ⟨I,i,t,f,p.weaken (by omega)⟩

lemma Price.join (h : Price G S b) (x : V) :
    Price G (insert x S) (b+1+tau b) :=
  (h.more x (tau_bounds b).2).weaken (by omega)

lemma Price.isolated (h : Price G S b) (e : ∀ v ∈ S, ¬G.Adj x v) :
    Price G (insert x S) (b+1) := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    have z := h.size
    apply Price.play (by have := card_insert_le x S; omega)
    intro M sub m
    have a : M.erase x ⊆ S := by
      intro v i
      exact (mem_insert.mp (sub (mem_of_mem_erase i))).resolve_left (mem_erase.mp i).1
    by_cases pos : (M.erase x).Nonempty
    · obtain ⟨I,i,t,f,w⟩ := h.shrink a pos
      have is' := i.trans a
      have c := card_split is'
      have n := card_pos.mpr t
      have g := ih (S \ I) ⟨sdiff_subset,fun j => by have := card_le_card j; omega⟩
        w (fun v j => e v (mem_sdiff.mp j).1)
      have ms := card_le_card a
      by_cases hx : x ∈ M
      · apply Reply.make (insert_subset hx (i.trans (erase_subset _ _))) (insert_nonempty _ _)
          (f.add (fun v j => e _ (is' j))) _ w
        · rw [card_erase_of_mem hx] at ms ⊢
          have := card_pos.mpr m
          omega
        · intro v j
          simp only [mem_sdiff,mem_insert] at j ⊢
          tauto
      · apply Reply.make (i.trans (erase_subset _ _)) t f _ g
        · rw [erase_eq_of_notMem hx] at ms ⊢; omega
        · intro v j
          simp only [mem_sdiff,mem_insert] at j ⊢
          tauto
    · have l : M ⊆ {x} := by
        intro v i
        exact mem_singleton.mpr (by by_contra ne; exact pos ⟨v,mem_erase.mpr ⟨ne,i⟩⟩)
      obtain ⟨v,i⟩ := m
      have xm := mem_singleton.mp (l i) ▸ i
      have mc := card_le_card l
      rw [card_singleton] at mc
      exact Reply.make (singleton_subset_iff.mpr xm) (singleton_nonempty _) (Free.single _ x)
        (by intro v j; simp only [mem_sdiff,mem_insert,mem_singleton] at j;tauto) h (by omega)

lemma Price.lonelyEdge (a : x ∈ A) (f : Free G A) (g : ∀ v ∈ A, v ≠ x → ¬G.Adj y v) :
    Price G (insert y A) (A.card+2) := by
  classical
  have p : Price G {y,x} 3 := by
    have v := (Price.free (Free.single G x)).join y
    rw [card_singleton] at v; exact v
  have add : ∀ L ⊆ A.erase x, Price G (L ∪ {y,x}) (3+L.card) := by
    intro L
    induction L using Finset.induction_on with
    | empty => intro _;simpa using p
    | @insert v L hv ih =>
      intro s
      obtain ⟨vx,va⟩ := mem_erase.mp (s (mem_insert_self _ _))
      have k := (subset_insert _ _).trans s
      rw [insert_union,card_insert_of_notMem hv,← Nat.add_assoc]
      apply (ih k).isolated
      intro u i
      rcases mem_union.mp i with ul|m
      · exact f va (mem_of_mem_erase (k ul))
      · rcases mem_insert.mp m with rfl|e
        · exact fun l => g _ va vx (G.symm l)
        · rw [mem_singleton.mp e]; exact f va a
  have w := add (A.erase x) (by rfl)
  rw [card_erase_of_mem a] at w
  apply (w.sub (A := insert y A) _).weaken
  · have := card_pos.mpr (show A.Nonempty from ⟨x,a⟩);omega
  · intro v i
    simp only [mem_insert,mem_union,mem_erase,mem_singleton] at i ⊢
    grind

end Dense
