import ProjectionStep
import SingletonLeaves

namespace AckermannBVASS.Siblings
open Rows Trees

private theorem least (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases less : ∃ j, j < k ∧ P j
    · obtain ⟨j,lt,hj⟩ := less
      exact ih j lt hj
    exact ⟨k,hk,fun j hj => Nat.le_of_not_lt (fun lt => less ⟨j,lt,hj⟩)⟩

/-- Search a sequence known to contain a witness. The minimizer appears only
    in the termination argument. -/
def findSome (f : Nat → Option α) (h : ∃ k, (f k).isSome = true)
    (i : Nat) (prior : ∀ j, j < i → f j = none) : {v : α // ∃ k, f k = some v} :=
  match eq : f i with
  | some v => ⟨v,i,eq⟩
  | none => findSome f h (i+1) (by
      intro j lt
      by_cases e : j = i
      · rwa [e]
      exact prior j (by omega))
termination_by Classical.choose (least _ h) - i
decreasing_by
  have hit := (Classical.choose_spec (least _ h)).1
  have lt : i < Classical.choose (least _ h) := by
    apply Nat.lt_of_not_ge
    intro le
    have e : f (Classical.choose (least _ h)) = none := by
      rcases Nat.eq_or_lt_of_le le with he | hl
      · rwa [he]
      · exact prior _ hl
    rw [e] at hit
    contradiction
  omega

variable (solve : Unary.Solver D d) {sel : Fin n → Fin d} {T : Table D d q}

def representative (h : projection sel T p z) :
    {x : Vec d // Reach (system T) p x ∧ project sel x = z} := by
  let f := fun k => Height.witness solve (fibre sel (Height.roots T k p) z)
  have hit : ∃ k, (f k).isSome = true := by
    obtain ⟨x,⟨t,rt,vt⟩,eq⟩ := h
    exact ⟨t.height,(Height.witness_spec ..).mpr ⟨x,(fibre_spec ..).mpr
      ⟨(Height.roots_spec ..).mpr ⟨t,rt,vt,Nat.le_refl _⟩,eq⟩⟩⟩
  let y := findSome f hit 0 (by simp)
  refine ⟨y.val,?_⟩
  obtain ⟨k,hk⟩ := y.property
  obtain ⟨w,eq⟩ := (fibre_spec sel (Height.roots T k p) z _).mp
    (Height.witness_sound solve _ hk)
  obtain ⟨t,rt,vt,_⟩ := (Height.roots_spec ..).mp w
  exact ⟨⟨t,rt,vt⟩,eq⟩

variable (out : Output sel T b)

def Output.fromSeeds (u : {z // z ∈ minimal out.marks}) :
    {x : Vec d // Reach (system T) u.val.1 x ∧ project sel x = u.val.2} := by
  have h : projection sel (withLeaves T out.entries) u.val.1 u.val.2 := by
    obtain ⟨x,t,e⟩ := ((out.minima _ _).mp u.property).1
    exact ⟨x,(withLeaves_spec out.valid).mpr t,e⟩
  let x := representative solve h
  exact ⟨x.val,(withLeaves_spec out.valid).mp x.property.1,x.property.2⟩

def Output.retrieve (u : {z // z ∈ minimal out.marks}) :
    {x : Vec d // Reach (system T) u.val.1 x ∧ project sel x = u.val.2} :=
  match e : cached sel out.entries u.val with
  | some v => by
    obtain ⟨m,a,b⟩ := cache_hit e
    exact ⟨v.2,a ▸ out.valid v m,b⟩
  | none => out.fromSeeds solve u

theorem Output.fallback {z : Mark q n} (m : z ∈ minimal out.marks)
    (e : cached sel out.entries z = none) : Actual sel T b z.1 z.2 :=
  out.miss _ (List.mem_filter.mp m).1 e

def Output.liftOne (u : {z // z ∈ minimal out.marks}) : Mark q d :=
  (u.val.1,(out.retrieve solve u).val)

def Output.lifts := (minimal out.marks).attach.map (out.liftOne solve)

theorem Output.lifts_spec (p : Fin q) (z : Vec n) :
    (∃ x, (p,x) ∈ out.lifts solve ∧ project sel x = z) ↔ Minimal (projection sel T p) z := by
  rw [← out.minima]
  constructor
  · rintro ⟨x,mem,rfl⟩
    obtain ⟨⟨⟨r,v⟩,hv⟩,_,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [(out.retrieve solve ⟨(r,v),hv⟩).property.2]
    exact hv
  · intro h
    exact ⟨_,List.mem_map.mpr ⟨⟨(p,z),h⟩,List.mem_attach ..,rfl⟩,
      (out.retrieve solve ⟨(p,z),h⟩).property.2⟩

theorem Output.lifts_real (u : Mark q d) (mem : u ∈ out.lifts solve) :
    Reach (system T) u.1 u.2 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  exact (out.retrieve solve z).property.1

end AckermannBVASS.Siblings
