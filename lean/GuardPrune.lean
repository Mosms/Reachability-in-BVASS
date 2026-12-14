import PaintPaths

namespace AckermannBVASS.Dimension
open Rows Rank Marks Eliminate Restrict

variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {s : Unary.Solver D d} {p : Fin q} (R : Ray C s p)

def Ray.cutoffAt (g : Effect d) := rangeBound (routing s C.net) s g
  (dot g (intVec (add R.base R.step))).natAbs

def Ray.rows := (DualBasis.rows H).map Subtype.val

def Ray.budget := ((Ray.rows (H := H)).map R.cutoffAt).sum

theorem Ray.below {u : Run q d} (valid : u.Valid (Expand.plain T))
    (sep : Separator id H g) (mem : g ∈ Ray.rows (H := H))
    (low : dot g (intVec u.root.2) ≤ dot g (intVec (add R.base R.step))) :
    Paint.Below g R.budget u := by
  intro t sub
  have vt : t.Valid (Expand.plain T) := by
    clear low
    induction sub with
    | self => exact valid
    | descend h _ ih => exact ih (Tree.valid_child valid h)
  have ok := conservative C.gen sep
  have lower := Restrict.lower (routing s C.net) s ok C.side C.bin (Expand.reachable C.bin vt)
  obtain ⟨w,walk,tr⟩ := Context.executes_iff.mp (sub.context valid)
  have back := cheap (routing s C.net) g ok (Expand.path C.bin walk)
  rw [tr.output,eval_add] at low
  have lim : R.cutoffAt g ≤ R.budget := Siblings.summand (List.mem_map.mpr ⟨g,mem,rfl⟩)
  unfold Ray.cutoffAt rangeBound at lim
  omega

def Ray.depth := Paint.bound (Ray.rows (H := H)) R.budget (q+q) (Height.loss T)

theorem Ray.prune {Z : Fin q → Vec d → Prop} (stable : Zone.Stable T Z)
    (run : AtMost (grammar (system T) Z) k p x) (inside : R.contains C s p x) :
    ∃ u : Run q d, ∃ L, u.root.1 = tag p true ∧ u.Valid (Expand.plain T) ∧ u.height ≤ R.depth ∧
      Batch.Layout (Marks.restricted (grammar (system T) Z) (k-1)) u L ∧
      Trace (Batch.blank d) (Batch.full L) (intVec x) ∧
      ∀ g ∈ DualBasis.rows H,
        dot g.val (intVec (add R.base R.step)) < dot g.val (intVec u.root.2) := by
  obtain ⟨t,rt,mt⟩ := Expand.mark stable run (h := k-1) (c := true) (by omega) (by simp)
  obtain ⟨u,pr,vu,le,eq⟩ := Paint.bounded (Ray.rows (H := H)) R.budget (Expand.binary C.bin)
    (by unfold Height.loss; omega) (Marks.neg (Height.loss_bound T)) t (Marks.valid mt)
  obtain ⟨L,layout,tr⟩ := marked_layout pr mt
  rw [rt] at tr
  refine ⟨u,L,pr.state.symm.trans (by rw [rt]),vu,le,layout,tr,?_⟩
  intro g mem
  apply Int.lt_of_not_ge
  intro low
  have m : g.val ∈ Ray.rows (H := H) := List.mem_map.mpr ⟨g,mem,rfl⟩
  have kept := eq _ m (R.below vu g.property m low)
  rw [rt] at kept
  have := inside.2 g mem
  dsimp only at kept
  omega

end AckermannBVASS.Dimension
