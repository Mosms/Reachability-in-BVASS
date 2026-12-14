import SeedTable
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}

variable {sel : Fin n → Fin d} {M : List (Mark q n)} {b : Vec n}
theorem success_side (solve : Unary.Solver D d)
    (all : ∀ p x, Residue.side T p → Reach (system T) p x → listed sel M p x) (h : Actual sel T b p x) :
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
    obtain ⟨⟨s,v⟩,mem,hs,dom⟩ := all _ _ ⟨_,_,_,e⟩ side
    obtain rfl := hs
    obtain ⟨a,edge,ge⟩ := dominated solve sel v ((twins_spec ..).mpr e)
    refine extend_path (V := graph solve sel T M) (a := a) ih
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(s,v),mem,edge⟩)) (fun j => ?_)
    have := eq j
    have := ge j
    have h := dom j
    simp only [project] at h
    omega

def smallMarks (solve : Unary.Solver D d) {u : Vec d} (A : Output id T u) :=
  seedList solve A.trim

theorem small_marks (solve : Unary.Solver D d) {u : Vec d} (A : Output id T u)
    (a : Seeded T) (ma : MarkSize s A) :
    (smallMarks solve A).length ≤ s ∧ (∀ z ∈ smallMarks solve A,
      Height.small (system T) 1 z.1 z.2 ∧ norm z.2 ≤ s) := by
  constructor
  · exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) ma.length)
  rintro ⟨i,x⟩ mem
  have e := (seed_list solve A.trim).side _ mem
  have m : (i,x) ∈ minimal A.marks := (List.mem_filter.mp mem).1
  have y := (A.minima i x).mp m
  obtain ⟨z,hz,le⟩ := a _ e _ ((seed_list solve A.trim).real _ mem)
  have eq := y.2 z (by
    obtain ⟨t,rt,vt,_⟩ := hz
    exact ⟨z,⟨t,rt,vt⟩,rfl⟩) le
  subst z
  exact ⟨hz,ma.small _ (List.mem_filter.mp m).1⟩

theorem projected_hit (solve : Unary.Solver D d) {u : Vec d} (A : Output id T u)
    (h : Actual sel T b p x) :
    success solve sel T (restrictList sel (smallMarks solve A)) b p x = true := by
  apply success_side solve _ h
  intro r y side run
  obtain ⟨⟨z,v⟩,m,eq,l⟩ := (seed_list solve A.trim).cover r side y run
  change z = r at eq
  subst z
  exact ⟨(r,project sel v),List.mem_map.mpr ⟨(r,v),m,rfl⟩,rfl,fun j => l (sel j)⟩

theorem seeded_reverse {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} {u : Vec d} {A : Output id T u}
      (sel : Fin n → Fin d) {b : Vec n} {p : Fin q} {z : Vec n},
      TableSize s T → n ≤ s → Seeded T → MarkSize s A → Actual sel T b p z →
      let R := budget (max 2 D) k s
      ∀ t, 1 ≤ t → s ≤ t →
      ∃ r x v, dominates x b ∧ EffectWalk (short T t) r p v ∧
        v.length ≤ reverseLimit q R b ∧ wordMagnitude v ≤ reverseLimit q R b*(d*(R+t)) ∧
        AckermannBVASS.Trace (intVec x) (v.map (Tail.mask sel)) (intVec z) := by
  obtain ⟨k,f⟩ := reverse_budget h
  refine ⟨k,?_⟩
  intro s d q n T u A sel b p z ht ns seeded ma hit R t pos st
  let solve := Family.solver (d := d) paths
  let M := restrictList sel (smallMarks solve A)
  obtain ⟨len,ok⟩ := small_marks solve A seeded ma
  have l : M.length ≤ s := by unfold M; rw [restrictList,List.length_map]; exact len
  have mag : ∀ y ∈ M, norm y.2 ≤ s := by
    intro y m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans (norm_proj a.2 sel) (ok a h).2
  have lifts : BoundedLifts sel (withLeaves T []) M t := by
    intro y m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact ⟨a.2,seed_small [] (small_up (ok a h).1 pos),Nat.le_trans (ok a h).2 st,rfl⟩
  obtain ⟨tags,mass⟩ := f sel M ht ns l mag
  obtain ⟨r,x,v,dom,w,ll,mm,tr⟩ := success_short tags lifts (projected_hit solve A hit)
  have lim := reverse_limit (b := b) mass
  simp only [withLeaves,List.map_nil,List.append_nil] at w
  exact ⟨r,x,v,dom,w,Nat.le_trans ll lim,Nat.le_trans mm (Nat.mul_le_mul_right _ lim),tr⟩
end AckermannBVASS.Joint.Effective.Geometric
