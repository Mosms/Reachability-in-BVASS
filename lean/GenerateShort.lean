import PeriodBank

namespace AckermannBVASS.Inventory
open Rows Dimension

def residual (a b : Effect d) : Effect d := fun i => a i - b i

variable {E F : Q → Q → Effect d → Prop} {H : Fin m → Effect d}

theorem transfer (byEdge : ∀ p r a, E p r a → ∃ b, F p r b ∧ Hull H (residual a b))
    (path : EffectWalk E p r u) :
    ∃ w, EffectWalk F p r w ∧ Hull H (residual (wordEffect u) (wordEffect w)) := by
  induction path with
  | nil =>
    refine ⟨[],.nil,?_⟩
    rw [show residual (wordEffect ([] : List (Effect d))) (wordEffect []) = fun _ => 0 by
      funext j; simp [residual]]
    exact Hull.zero H
  | @cons p l a r u e _ ih =>
    obtain ⟨b,step,first⟩ := byEdge p l a e
    obtain ⟨w,walk,rest⟩ := ih
    refine ⟨_,.cons step walk,?_⟩
    rw [wordEffect_cons,wordEffect_cons,show residual (addEffect a (wordEffect u))
      (addEffect b (wordEffect w)) =
      addEffect (residual a b) (residual (wordEffect u) (wordEffect w)) by
        funext i; simp only [residual,addEffect]; omega]
    exact first.add rest

theorem discharge (byEdge : ∀ p r a, E p r a → ∃ b, F p r b ∧ Hull H (residual a b))
    (paid : ∀ p w, EffectWalk F p p w → Hull H (wordEffect w))
    (path : EffectWalk E p p u) : Hull H (wordEffect u) := by
  obtain ⟨w,t,diff⟩ := transfer byEdge path
  have eq : addEffect (residual (wordEffect u) (wordEffect w)) (wordEffect w) = wordEffect u := by
    funext j; simp [addEffect,residual]
  rw [← eq]
  exact diff.add (paid p w t)

theorem cycles (V : OrdinaryVASS d) {p : Fin V.states} (path : EffectWalk V.edge p p w) :
    Hull V.generators (wordEffect w) := by
  obtain ⟨pieces,eq,valid⟩ := short_cycles_generate path
  rw [← eq]
  clear eq
  induction pieces with
  | nil =>
    change Hull V.generators (wordEffect [])
    rw [show wordEffect ([] : List (Effect d)) = fun _ => 0 by funext j; simp [wordEffect]]
    exact Hull.zero _
  | cons u us ih =>
    obtain ⟨len,r,walk⟩ := valid u List.mem_cons_self
    obtain ⟨i,e⟩ := List.mem_iff_get.mp ((V.shortCycles_correct r u).mpr ⟨len,walk⟩)
    have first := Hull.gen V.generators i
    have same : V.generators i = wordEffect u :=
      congrArg (fun t : Fin V.states × List (Effect d) => wordEffect t.2) e
    rw [same] at first
    rw [List.flatten_cons,wordEffect_append]
    exact first.add (ih (fun t m => valid t (List.mem_cons_of_mem _ m)))

variable (T : Table D d q) (paths : Family.Paths D) (strong : Strong T) (o : Fin q)
local notation "G" => Bank.H (data T paths strong o)

theorem base_approx (e : short T (height T) p r a) :
    ∃ b, (baseGraph T paths).edge p r b ∧ Hull G (residual a b) := by
  obtain ⟨t,mem,rfl,rfl,x,hx,rfl⟩ := (lifted_spec ..).mpr e
  obtain ⟨c,hc,m⟩ := (Family.formula paths t.label).covers x hx
  have tag : Tag.mk t c ∈ tags T paths := List.mem_flatMap.mpr
    ⟨t,mem,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  obtain ⟨f,rfl⟩ := c.in_linear x m
  refine ⟨addEffect t.edge.update (intVec c.base),List.mem_map.mpr ⟨_,tag,rfl⟩,?_⟩
  have eq : residual (addEffect t.edge.update (intVec (add c.base (monoidSum c.periods f))))
      (addEffect t.edge.update (intVec c.base)) = intVec (monoidSum c.periods f) := by
    funext j; simp only [residual,addEffect,intVec,add,Int.natCast_add]; omega
  rw [eq]
  exact pay T paths strong o _ tag f

theorem short_paid (path : EffectWalk (short T (height T)) p p w) :
    Hull G (wordEffect w) :=
  discharge (F := (baseGraph T paths).edge) (fun _ _ _ => base_approx T paths strong o)
    (fun _ _ t => (cycles _ t).left _) path

end AckermannBVASS.Inventory
