import BaseTour
namespace AckermannBVASS.Inventory
open Rows Joint UnaryPrune Joint.Effective.Geometric

structure Planned (E : Fin q → Fin q → Effect d → Prop) {T : Table D d q} {o : Fin q}
    (A : Bank T o) (s : Nat) : Prop where
  plan : TourPlan D E o A.H s
  size : A.size ≤ s
  abs : ∀ i j, (A.H i j).natAbs ≤ s

variable {T : Table D d q} {o : Fin q} {E : Fin q → Fin q → Effect d → Prop}

theorem Planned.join {A B : Bank T o} (a : Planned E A s) (b : Planned E B t) :
    Planned E (A.join B) (s+t) := by
  refine ⟨a.plan.join b.plan,Nat.add_le_add a.size b.size,?_⟩
  change ∀ i : Fin (A.size+B.size), ∀ j, ((Fin.addCases A.H B.H : Fin (A.size+B.size) → Effect d) i j).natAbs ≤ s+t
  intro i j
  cases i using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using Nat.le_trans (a.abs i j) (Nat.le_add_right s t)
  | right i => simpa only [Fin.addCases_right] using Nat.le_trans (b.abs i j) (Nat.le_add_left t s)

theorem Planned.up {A : Bank T o} (a : Planned E A s) (l : s ≤ t) : Planned E A t := by
  refine ⟨?_,Nat.le_trans a.size l,fun _ _ => Nat.le_trans (a.abs _ _) l⟩
  obtain ⟨base,g,v,f⟩ := a.plan
  refine ⟨base,g,Nat.le_trans v l,?_⟩
  intro M u w h i j
  obtain ⟨L,m,b,ev,p⟩ := f M u w h i j
  refine ⟨L,Nat.le_trans m l,fun _ e => request_up (b _ e) (Nat.mul_le_mul_right _ l),ev,?_⟩
  intro k hit
  obtain ⟨r,x,y,z⟩ := p k hit
  exact ⟨r,x,Nat.le_trans y (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)),z⟩

theorem merge_plan {f : α → Bank T o} (a : ∀ i, Planned E (f i) s) (L : List α) :
    Planned E (merge f L) (L.length*s) := by
  induction L with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact ⟨TourPlan.empty D E o,Nat.zero_le _,fun i => Fin.elim0 i⟩
  | cons i L ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (a i).join ih

variable (T : Table D d q) (paths : Family.Paths D) (g : Dimension.Strong T)
local notation "V" => baseGraph T paths
local notation "E₀" => short T (height T)

def routeSize (G : OrdinaryVASS d) := G.states + G.states*W G

theorem base_routes (p r : Fin q) (strong : Dimension.Strong T) :
    ∃ w, EffectWalk E₀ p r w ∧ volume w ≤ routeSize V := by
  obtain ⟨w,l,t⟩ := route V p r (base_strong T paths strong)
  exact ⟨w,base_short T paths t,Nat.add_le_add l
    (Nat.le_trans (PlaneRank.mass_le t) (Nat.mul_le_mul_right _ l))⟩

def TagFits (s : Nat) (t : Tag D d q) :=
  (∀ j, (t.row.edge.update j).natAbs ≤ s) ∧ Width s t.row.label ∧ Fields s t.colour

theorem periods_plan (o : Fin q) (t : {a // a ∈ tags T paths}) (h : TagFits s t.val)
    (l : routeSize V ≤ s) (dim : d ≤ s) :
    Planned E₀ (periods T paths g o t) (periodCost s) := by
  obtain ⟨a,x,u⟩ := base_routes T paths o t.val.row.edge.source g
  obtain ⟨b,y,v⟩ := base_routes T paths t.val.row.edge.target o g
  have e (z) (m : t.val.row.label.atVec z) :
      E₀ t.val.row.edge.source t.val.row.edge.target (addEffect t.val.row.edge.update (intVec z)) :=
    (lifted_spec ..).mp ⟨_,row_mem T paths t.property,rfl,rfl,z,m,rfl⟩
  have inc : s ≤ periodCost s := Nat.le_add_right ..
  refine ⟨period_plan t.val.colour e x y (Nat.le_trans u l) (Nat.le_trans v l) dim h.1 h.2.1 h.2.2,
    Nat.le_trans h.2.2.2.2.1 inc,?_⟩
  intro i j
  change ((t.val.colour.periods.get i j : Nat) : Int).natAbs ≤ _
  rw [Int.natAbs_natCast]
  exact Nat.le_trans (norm_covers _ _) (Nat.le_trans (h.2.2.2.2.2 _ (List.get_mem ..)) inc)

theorem data_plan (o : Fin q) (h : ∀ t ∈ tags T paths, TagFits s t)
    (l : routeSize V ≤ s) (dim : d ≤ s) :
    Planned E₀ (data T paths g o)
      (cycleSize V + (V).shortCycles.length + routeSize V + (tags T paths).length*periodCost s) := by
  have a : Planned E₀ (loops T paths g o) (cycleSize V + (V).shortCycles.length + routeSize V) := by
    refine ⟨?_,show (V).shortCycles.length ≤ _ by omega,?_⟩
    · obtain ⟨b,t,v,f⟩ := loop_plan T paths (base_strong T paths g) o
      refine ⟨b,t,by omega,?_⟩
      intro M u w p i j
      obtain ⟨L,n,y,e,r⟩ := f M u w p i j
      refine ⟨L,by omega,fun _ m => request_up (y _ m) (Nat.mul_le_mul_right _ (by omega)),e,?_⟩
      intro k z
      obtain ⟨w,t,m,eq⟩ := r k z
      exact ⟨w,t,Nat.le_trans m (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))),eq⟩
    intro i j
    exact Nat.le_trans (generator_abs V i j) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
  have eq : (tags T paths).length = (tags T paths).attach.length := List.length_attach.symm
  rw [eq]
  exact a.join (merge_plan (fun t => periods_plan T paths g o t (h _ t.property) l dim) _)
end AckermannBVASS.Inventory
