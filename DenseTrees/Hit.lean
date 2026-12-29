module
public import DenseTrees.Colour

/-! An independent set meeting every largest clique is one whole class. -/
@[expose] public section
namespace Dense
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Hits (G : Graph V) (h : ℕ) (S I : Finset V) : Prop :=
  ∀ Q ⊆ S, Q.card = h → Clique G Q → ∃ x ∈ Q, x ∈ I

omit [DecidableEq V] in
lemma Hits.sub (a : Hits G h S I) (s : A ⊆ S) : Hits G h A I :=
  fun _ i => a _ (i.trans s)

omit [DecidableEq V] in
lemma concord (p : Proper G c S) (s : Q ⊆ S) (q : Clique G Q)
    (f : Free G I) (u : x ∈ Q) (v : x ∈ I) (w : y ∈ Q) :
    y ∈ I ↔ c y = c x :=
  ⟨fun t => congrArg c (q.unique f t v w u),
   fun e => (p.inj q s w u e).symm ▸ v⟩

lemma Frame.transversal (p : Frame G c S h) (f : Free G I) (a : Hits G h S I) :
    ∃ z ∈ S.image c, ∀ y ∈ S, y ∈ I ↔ c y = z := by
  have g := p.tree
  induction g with
  | @start S e q =>
    obtain ⟨x,u,v⟩ := a S (by rfl) e q
    exact ⟨c x,mem_image_of_mem _ u,fun _ w => concord p.proper (by rfl) q f u v w⟩
  | @step S Q x old fresh sub e q link ih =>
    have w : S ⊆ insert x S := subset_insert _ _
    have r := p.unique old w
    obtain ⟨z,v,t⟩ := ih r (a.sub w)
    have i := insert_subset_insert x sub
    have k : (insert x Q).card = h := by
      rw [card_insert_of_notMem (fun u => fresh (sub u)),e]
    have q' := new_face sub q link
    obtain ⟨j,u,b⟩ := a _ i k q'
    have s : z ∈ (insert x S).image c := image_mono c w v
    have az : c j = z := by
      rcases mem_insert.mp u with rfl|u'
      · have nz : z ∉ Q.image c := by
          intro y
          obtain ⟨l,m,rfl⟩ := mem_image.mp y
          exact f b ((t _ (sub m)).mpr rfl) ((link _ (sub m)).mpr m)
        rw [← p.covers i q' k,image_insert] at s
        exact ((mem_insert.mp s).resolve_right nz).symm
      · exact (t j (sub u')).mp b
    refine ⟨z,s,?_⟩
    intro y m
    rcases mem_insert.mp m with rfl|m'
    · rw [← az]
      exact concord p.proper i q' f u b (mem_insert_self _ _)
    · exact t y m'

lemma Frame.response (p : Frame G c S h) (f : Free G I) (i : I ⊆ S) :
    (∃ z ∈ S.image c, I = cell c S z) ∨
    ∃ Q ⊆ S \ I, Q.card = h ∧ Clique G Q := by
  by_cases a : Hits G h S I
  · obtain ⟨z,v,u⟩ := p.transversal f a
    refine .inl ⟨z,v,?_⟩
    ext x
    exact ⟨fun j => mem_cell.mpr ⟨i j,(u _ (i j)).mp j⟩, fun j =>
      (u _ (mem_cell.mp j).1).mpr (mem_cell.mp j).2⟩
  · unfold Hits at a
    push Not at a
    obtain ⟨Q,v,e,q,r⟩ := a
    exact .inr ⟨Q,fun y m => mem_sdiff.mpr ⟨v m,r y m⟩,e,q⟩

lemma Frame.lower_step {b : ℕ} (p : Frame G c S (k+1)) (m : M ⊆ S) (e : M.Nonempty)
    (miss : ∀ I ⊆ M, I.Nonempty → Free G I → (∃ Q ⊆ S \ I, Q.card = k+1 ∧ Clique G Q) →
      ∃ v, b + I.card ≤ M.card + v ∧ Win G (S \ I) v)
    (hit : ∀ z ∈ S.image c, cell c S z ⊆ M → (cell c S z).Nonempty →
      Frame G c (S \ cell c S z) k →
      ∃ v, b + (cell c S z).card ≤ M.card + v ∧ Win G (S \ cell c S z) v) :
    Win G S b := by
  apply Win.mark m e
  intro I i u f
  rcases p.response f (i.trans m) with ⟨z,a,rfl⟩|q
  · exact hit z a i u (p.drop a)
  · exact miss I i u f q

lemma Frame.win (p : Frame G c S (k+1)) : Win G S (tri k) := by
  obtain ⟨Q,a,e,q⟩ := p.tree.bag
  exact Win.clique q a e

lemma Frame.order (p : Frame G c S h) : h ≤ S.card := p.count ▸ card_image_le

end Dense
