import RankCoordinates
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths
open Planar.Paths.CycleBasis Planar.Paths.IntegerBase
variable {V : OrdinaryVASS d} {i j : Fin d} {p q : Fin V.states}

def view (i j : Fin d) (z : Effect d) : Plane.Vec := (z i,z j)

def shadow (V : OrdinaryVASS d) (i j : Fin d) : Plane.Graph (Fin V.states) :=
  fun p a q => ∃ e, V.edge p q e ∧ view i j e = a

theorem shadow_bound (V : OrdinaryVASS d) (i j : Fin d) :
    Strip.Bounded (shadow V i j) (UnaryPrune.W V) := by
  rintro p _ q ⟨e,h,rfl⟩
  have m : edgeMagnitude e ≤ (V.edges.map fun t => edgeMagnitude t.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨⟨p,q,e⟩,h,rfl⟩)
  have := edge_abs_le e i
  have := edge_abs_le e j
  unfold view UnaryPrune.W
  omega

theorem view_sum (w : List (Effect d)) :
    effect (w.map (view i j)) = view i j (wordEffect w) := by
  simp [effect,coord,wordEffect,view,Function.comp_def]

theorem send (h : EffectWalk V.edge p q w) (i j : Fin d) :
    ∃ t : Contraction.Path (shadow V i j) p q, t.word = w.map (view i j) := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons p q a r w e _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨.cons (view i j a) ⟨a,e,rfl⟩ t,by simp [Contraction.Path.word,h]⟩

theorem pull (t : Contraction.Path (shadow V i j) p q) :
    ∃ w, EffectWalk V.edge p q w ∧ t.word = w.map (view i j) := by
  induction t with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons a e _ ih =>
    obtain ⟨u,h,rfl⟩ := e
    obtain ⟨w,g,m⟩ := ih
    exact ⟨u::w,.cons h g,by simp [Contraction.Path.word,m]⟩

noncomputable def lifted (c : Loop (shadow V i j)) := Classical.choose (pull c.path)
theorem lifted_spec (c : Loop (shadow V i j)) :
    EffectWalk V.edge c.base c.base (lifted c) ∧ c.path.word = (lifted c).map (view i j) :=
  Classical.choose_spec (pull c.path)

theorem linear (h : Controls V i j) {u v w : List (Effect d)}
    {p q r : Fin V.states} (a : EffectWalk V.edge p p u) (b : EffectWalk V.edge q q v)
    (c : EffectWalk V.edge r r w) (s t : Int)
    (e : view i j (wordEffect w) = Rays.combine s t (view i j (wordEffect u)) (view i j (wordEffect v))) :
    ∀ l, wordEffect w l = s*wordEffect u l+t*wordEffect v l := by
  intro l
  obtain ⟨A,B,C,nz,g⟩ := h l
  have x := g _ _ a
  have y := g _ _ b
  have z := g _ _ c
  simp only [view,Rays.combine,Prod.mk.injEq] at e
  apply Int.eq_of_mul_eq_mul_left nz
  grind

theorem exact_view (h : Controls V i j) {u v : List (Effect d)}
    {p q : Fin V.states} (a : EffectWalk V.edge p p u) (b : EffectWalk V.edge q q v)
    (e : view i j (wordEffect u) = view i j (wordEffect v)) : wordEffect u = wordEffect v := by
  have eq := linear h b b a 1 0 (by simp [e,Rays.combine])
  funext l; simpa using eq l

noncomputable def physical (h : Controls V i j) :
    MultiLoops.Physical (shadow V i j) d (UnaryPrune.W V) where
  value c := wordEffect (lifted c)
  short c len l := by
    rw [(lifted_spec c).2,List.length_map] at len
    exact Nat.le_trans (wordEffect_abs_le ..) (Scheme.word_cost
      (V := V) ((boundedWords_correct ..).mpr ⟨len,V.walk_symbols (lifted_spec c).1⟩))
  linear c u v a b e := by
    simp only [label,(lifted_spec c).2,(lifted_spec u).2,(lifted_spec v).2,view_sum] at e
    exact linear h (lifted_spec u).1 (lifted_spec v).1 (lifted_spec c).1 a b e
end AckermannBVASS.Joint.PlaneRank
