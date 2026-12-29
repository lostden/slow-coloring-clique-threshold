module
public import DenseTrees.Isolated

/-! Adapted from Broom in slow-coloring-two-trees v1.0.0 (Apache-2.0).
Ireland's tree with one subdivided arm. The bound below is included
to check sharpness at the triangular orders, including their first case. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {L R Y M : Finset V} {c w x : V}

def deck (c w : V) (L : Finset V) := insert c (insert w L)

structure Broom (G : Graph V) (c w x : V) (L : Finset V) : Prop where
  free : Free G L
  tail : x ∈ L
  first : c ∉ L
  last : w ∉ L
  sep : c ≠ w
  gap : ¬G.Adj c w
  other : ∀ v ∈ L, v ≠ x → ¬G.Adj w v

lemma Broom.size (h : Broom G c w x L) : (deck c w L).card = L.card+2 := by
  unfold deck
  rw [card_insert_of_notMem (by simp [h.sep,h.first]),card_insert_of_notMem h.last]

lemma Broom.pair (h : Broom G c w x L) : Free G {c,w} :=
  (Free.single _ _).add (by simpa using h.gap)

omit [DecidableEq V] in
lemma Broom.restrict (h : Broom G c w x L) (s : R ⊆ L) (a : x ∈ R) : Broom G c w x R :=
  ⟨h.free.sub s,a,fun i => h.first (s i),fun i => h.last (s i),h.sep,h.gap,
    fun v i => h.other v (s i)⟩

lemma Broom.markSize (h : Broom G c w x L) (s : M ⊆ deck c w L)
    (y : Y = M ∩ L) :
    M.card = Y.card + (if c ∈ M then 1 else 0) + (if w ∈ M then 1 else 0) := by
  have co : c ∉ Y := fun i => h.first (mem_inter.mp (y ▸ i : c ∈ M ∩ L)).2
  have wo : w ∉ Y := fun i => h.last (mem_inter.mp (y ▸ i : w ∈ M ∩ L)).2
  have eq : M = (if c ∈ M then insert c Y else Y) ∪ (if w ∈ M then {w} else ∅) := by
    subst Y
    ext v
    have f : v ∈ M → v = c ∨ v = w ∨ v ∈ L := by
      intro i; simpa only [deck,mem_insert] using s i
    split <;> split <;> simp only [mem_union,mem_insert,mem_singleton,mem_inter,notMem_empty] <;> grind
  conv => lhs; rw [eq]
  split <;> split <;> simp [co,wo,h.sep]

lemma Broom.star (h : Broom G c w x L) (s : R ⊆ L) :
    Price G (insert c R) (R.card+1+tau R.card) :=
  (Price.free (h.free.sub s)).join c

lemma Broom.short (h : Broom G c w x L) (s : R ⊆ L) (a : x ∉ R) :
    Price G (deck c w R) (R.card+2+tau R.card) := by
  have q := (h.star s).isolated (x := w) (by
    intro v i
    rcases mem_insert.mp i with rfl|m
    · exact fun g => h.gap (G.symm g)
    · exact h.other v (s m) (by rintro rfl; contradiction))
  rw [insert_comm] at q
  exact q.weaken (by omega)

lemma tau_drop {a b : ℕ} (p : 0 < a) (s : b+tau (a-1)+2 ≤ a) :
    tau b < tau (a-1) := by
  have e := (tau_bounds (a-1)).2
  rw [tri_succ] at e
  by_contra neg
  have h := tri_mono (n := tau (a-1)) (m := tau b) (by omega)
  have := tau_bounds b
  omega

set_option maxHeartbeats 800000 in
theorem Broom.price (h : Broom G c w x L) :
    Price G (deck c w L) (L.card + 3 + tau (L.card-1)) := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    have pos : 0 < L.card := card_pos.mpr ⟨x,h.tail⟩
    have co := h.first
    have wo := h.last
    have ne := h.sep
    apply Price.play (by rw [h.size]; omega)
    intro M s m
    let Y := M ∩ L
    have ym : Y ⊆ M := inter_subset_left
    have yl : Y ⊆ L := inter_subset_right
    have b := h.markSize s (show Y = M ∩ L from rfl)
    have mc := card_pos.mpr m
    by_cases q : c ∈ M ∧ w ∈ M ∧ M.card ≤ tau (L.card-1)+3
    · apply Reply.make (insert_subset q.1 (singleton_subset_iff.mpr q.2.1))
        (insert_nonempty _ _) h.pair _ (Price.free h.free) (by omega)
      intro v i
      simp only [deck,mem_sdiff,mem_insert,mem_singleton] at i
      tauto
    by_cases r : c ∈ M ∧ w ∉ M ∧ M.card ≤ tau (L.card-1)+1
    · apply Reply.make (singleton_subset_iff.mpr r.1) (singleton_nonempty c) (Free.single _ c) _
        (Price.lonelyEdge h.tail h.free h.other) (by omega)
      intro v i
      simp only [deck,mem_sdiff,mem_insert,mem_singleton] at i ⊢
      tauto
    let R := L \ Y
    have rl : R ⊆ L := sdiff_subset
    have rc : R.card + Y.card = L.card := card_split yl
    have a : M.card ≤ Y.card+2 := by split_ifs at b <;> omega
    have big : M.card = Y.card+2 → tau (L.card-1)+2 ≤ Y.card := by
      intro eq
      split_ifs at b <;> grind
    have mono := tau_mono (card_le_card rl)
    by_cases xy : x ∈ Y
    · have y : 0 < Y.card := card_pos.mpr ⟨x,xy⟩
      have v := tau_mono (i := R.card) (j := L.card-1) (by omega)
      have nr : x ∉ R := fun i => (mem_sdiff.mp i).2 xy
      apply Reply.make ym ⟨x,xy⟩ (h.free.sub yl) _ (h.short rl nr)
      · by_cases f : M.card = Y.card+2
        · have j := big f
          have := tau_drop (b := R.card) pos (by omega)
          omega
        · omega
      · intro v i
        simp only [deck,mem_sdiff,mem_insert,R] at i ⊢
        tauto
    have xr : x ∈ R := mem_sdiff.mpr ⟨h.tail,xy⟩
    by_cases wm : w ∈ M
    · have cc : Free G (insert w Y) := (h.free.sub yl).add
        (fun v i => h.other v (yl i) (by rintro rfl; contradiction))
      apply Reply.make (insert_subset wm ym) (insert_nonempty _ _) cc _ (h.star rl)
      · by_cases f : M.card = Y.card+2
        · have j := big f
          have := tau_drop (b := R.card) pos (by omega)
          omega
        · have j := tau_step (L.card-1)
          rw [Nat.sub_add_cancel pos] at j
          omega
      · intro v i
        simp only [deck,mem_sdiff,mem_insert,R] at i ⊢
        tauto
    · have cases' : M.card = Y.card ∨
          (M.card = Y.card+1 ∧ tau (L.card-1)+1 ≤ Y.card) := by
        split_ifs at b <;> grind
      have y : 0 < Y.card := by omega
      have st : R ⊂ L := ⟨rl,fun l => by have := card_le_card l;omega⟩
      have res := ih R st (h.restrict rl xr)
      apply Reply.make ym (card_pos.mp y) (h.free.sub yl) _ res
      · rcases cases' with e|⟨e,f⟩
        · have := tau_mono (i := R.card-1) (j := L.card-1) (by omega)
          omega
        · have pp : 0 < R.card := card_pos.mpr ⟨x,xr⟩
          have := tau_drop (b := R.card-1) pos (by omega)
          omega
      · intro v i
        simp only [deck,mem_sdiff,mem_insert,R] at i ⊢
        tauto

end Dense
