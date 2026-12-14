import InternalFork
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

variable (solve : Unary.Solver D d)

def returnsTo (T : Table D d q) (r p : Fin q) :=
  !(Restrict.connect solve T r p (Restrict.depth T)).isEmpty

theorem returns_spec (T : Table D d q) (r p : Fin q) :
    returnsTo solve T r p = true ↔ comes T r p := by
  unfold returnsTo
  cases e : Restrict.connect solve T r p (Restrict.depth T) with
  | nil =>
    refine ⟨by simp,fun h => ?_⟩
    have := Restrict.availableRoute solve h
    rw [e] at this; simp at this
  | cons w l =>
    have m : w ∈ Restrict.connect solve T r p (Restrict.depth T) := by rw [e]; simp
    exact ⟨fun _ => ⟨_,Pump.walk_valid solve T ((Restrict.connect_spec ..).mp m).2⟩,fun _ => rfl⟩

def optionsFor (T : Table D d q) (p : Fin q) :=
  (Unary.tags solve (twins T p)).filter fun t =>
    returnsTo solve T t.row.edge.target p &&
    returnsTo solve T t.row.edge.target t.row.edge.source &&
    Height.cover solve T t.row.edge.source (zero d)

def pairValue (t : Unary.Tag D d q) :=
  addEffect t.row.edge.update (intVec t.colour.base)

theorem option_valid {t} (g : t ∈ optionsFor solve T p) :
    let s := t.row.edge.source
    let r := t.row.edge.target
    let b := pairValue t
    (Rank.rule (system T) [s,p] r b ∨ Rank.rule (system T) [p,s] r b) ∧
      comes T r p ∧ comes T r s ∧ ∃ y, Reach (system T) s y := by
  obtain ⟨m,h⟩ := List.mem_filter.mp g
  simp only [Bool.and_eq_true,returns_spec,Height.cover_spec] at h
  obtain ⟨u,l,z⟩ := List.mem_flatMap.mp m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp z
  obtain ⟨y,hy,_⟩ := h.2
  exact ⟨(twins_spec ..).mp ⟨_,l,rfl,rfl,_,c.base_mem,rfl⟩,h.1.1,h.1.2,y,hy⟩

theorem options_spec (T : Table D d q) (p : Fin q) :
    (∃ t, t ∈ optionsFor solve T p) ↔ Internal T p := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨pair,h,g,u⟩ := option_valid solve m
    exact ⟨_,_,_,pair.symm,h,g,u⟩
  rintro ⟨s,r,a,pair,h,g,y,u⟩
  obtain ⟨t,l,rfl,rfl,v,hv,_⟩ := (twins_spec ..).mpr pair.symm
  obtain ⟨c,hc,_⟩ := (solve t.label).covers v hv
  exact ⟨⟨t,c⟩,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨t,l,List.mem_map.mpr ⟨_,hc,rfl⟩⟩,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨(returns_spec ..).mpr h,(returns_spec ..).mpr g⟩,
      (Height.cover_spec ..).mpr ⟨y,u,fun _ => Nat.zero_le _⟩⟩⟩⟩

def selectFork (inside : Internal T p) : {t // t ∈ optionsFor solve T p} := by
  match e : optionsFor solve T p with
  | [] =>
    have := (options_spec solve T p).mpr inside
    rw [e] at this; simp at this
  | t::_ => exact ⟨t,List.mem_cons_self⟩

end AckermannBVASS.Joint.Effective.Geometric
