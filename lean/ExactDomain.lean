import Cuts

namespace AckermannBVASS.Siblings
open Rows Rank

inductive Actual (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) : Fin q → Vec n → Prop
  | hit : dominates x b → Actual sel T b p x
  | single : rule (system T) [p] r a →
      (∀ j, (u j : Int) = (x j : Int) - a (sel j)) →
      Actual sel T b p u → Actual sel T b r x
  | pair : (rule (system T) [p,s] r a ∨ rule (system T) [s,p] r a) →
      Reach (system T) s y →
      (∀ j, (u j : Int) = (x j : Int) - a (sel j) - y (sel j)) →
      Actual sel T b p u → Actual sel T b r x

variable {solve : Unary.Solver D d} {sel : Fin n → Fin d} {T : Table D d q}
    {M N : List (Mark q n)} {b : Vec n}

theorem grow (sub : M ⊆ N) (h : success solve sel T M b p x = true) :
    success solve sel T N b p x = true := by
  obtain ⟨r,z,t,le⟩ := (success_spec ..).mp h
  refine (success_spec ..).mpr ⟨r,z,?_,le⟩
  clear le h
  induction t with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨a,mem,eq⟩ := OrdinaryVASS.step_iff.mp step
    refine .cons (OrdinaryVASS.step_iff.mpr ⟨a,?_,eq⟩) ih
    rcases List.mem_append.mp mem with u | v
    · exact List.mem_append_left _ u
    · obtain ⟨t,ht,ok⟩ := List.mem_flatMap.mp v
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,sub ht,ok⟩)

theorem actual_of_success (real : Real sel T M) (hit : success solve sel T M b p x = true) :
    Actual sel T b p x := by
  obtain ⟨r,z,path,le⟩ := (success_spec ..).mp hit
  clear hit
  induction path with
  | nil => exact .hit le
  | cons step _ ih =>
    obtain ⟨a,mem,eq⟩ := OrdinaryVASS.step_iff.mp step
    rcases List.mem_append.mp mem with u | v
    · obtain ⟨w,hw,he⟩ := genuine solve sel u
      refine .single ((singles_spec ..).mp hw) (fun j => ?_) (ih le)
      have := eq j
      simp [he,sumList,zero] at this
      omega
    · obtain ⟨⟨s,y⟩,mem,e⟩ := List.mem_flatMap.mp v
      obtain ⟨w,hw,he⟩ := genuine solve sel e
      obtain ⟨t,ht,h⟩ := real _ mem
      change project sel t = y at h
      subst y
      refine .pair ((twins_spec ..).mp hw) ht (fun j => ?_) (ih le)
      have := eq j
      simp [he,sumList,zero,project] at this
      omega

theorem extend_path {V : OrdinaryVASS n} {p r : Fin V.states} {x y : Vec n}
    (hit : CoverAt V.graph b p y) (edge : (⟨r,p,a⟩ : Edge (Fin V.states) n) ∈ V.edges)
    (ge : ∀ j, (y j : Int) ≤ (x j : Int) + a j) : CoverAt V.graph b r x := by
  let v : Vec n := fun j => ((x j : Int)+a j).toNat
  have e : step V.graph r p x v := by
    refine OrdinaryVASS.step_iff.mpr ⟨a,edge,fun j => ?_⟩
    have := ge j
    simp [v,sumList,zero]
    omega
  exact (hit.upward (y := v) (by intro j; have := ge j; unfold v; omega)).step e

theorem success_of_actual (solve : Unary.Solver D d)
    (all : ∀ p x, Reach (system T) p x → listed sel M p x) (h : Actual sel T b p x) :
    success solve sel T M b p x = true := by
  rw [success_spec]
  induction h with
  | hit dom => exact ⟨_,_,.nil,dom⟩
  | single e eq _ ih =>
    obtain ⟨a,mem,ge⟩ := dominated solve sel (zero n) ((singles_spec ..).mpr e)
    refine extend_path (V := graph solve sel T M) (a := a) ih (List.mem_append_left _ mem)
      (fun j => ?_)
    have := eq j
    have h := ge j
    simp [zero] at h
    omega
  | pair e side eq _ ih =>
    obtain ⟨⟨s,v⟩,mem,hs,dom⟩ := all _ _ side
    obtain rfl := hs
    obtain ⟨a,edge,ge⟩ := dominated solve sel v ((twins_spec ..).mpr e)
    refine extend_path (V := graph solve sel T M) (a := a) ih
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(s,v),mem,edge⟩)) (fun j => ?_)
    have := eq j
    have := ge j
    have h := dom j
    simp only [project] at h
    omega

end AckermannBVASS.Siblings
