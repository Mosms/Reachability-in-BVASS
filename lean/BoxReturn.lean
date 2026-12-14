import BoxWaves
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open SideLayers
variable {T : Table D d q} {P : Fin q → Vec d → Prop} {p r : Fin q} {solve : Unary.Solver D d}

theorem ClosedAt.modular {T : Table D d q} {P} (h : ClosedAt B T P)
    (M : Nat) (s : Fin m → Fin q) (v : Fin m → Int) (a : Effect d) :
    ClosedAt B (Modular.table M s v a T) (fun i => P (s i)) := by
  intro t m w x f sz l e kids eq
  obtain ⟨is,_,g⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,k⟩ := List.mem_flatMap.mp g
  obtain ⟨row,b,rfl⟩ := List.mem_map.mp k
  change l.map Prod.fst = is at e
  subst is
  obtain ⟨u,z,⟨c,_⟩,_,rfl⟩ := f.join
  rw [show project (Fin.castAdd 0) (pack u z) = u from funext fun _ => pack_l ..] at eq
  apply h.label b c sz (l.map fun y => (s y.1,y.2))
  · simp [List.map_map,Function.comp_def]
  · intro y k
    obtain ⟨x,o,rfl⟩ := List.mem_map.mp k
    exact kids x o
  simpa only [List.map_map,Function.comp_def] using eq


theorem Solid.pick {A : Form D d} (h : Solid solve B A)
    (e : Height.witness solve A = some x) : Cut B B A x := by
  obtain ⟨c,m,rfl⟩ := Option.map_eq_some_iff.mp e
  exact h _ (List.mem_of_mem_head? m)

theorem reps_safe (D : Nat) :
    ∃ k, ∀ {s d q M B} {T : Table D d q} (i : Fin d) (p : Fin q) (pos : 0 < M),
      TableSize s T → M ≤ s → ∀ {P}, ClosedAt B T P → Shield D (budget 2 k s) B →
      ∀ z ∈ Modular.representatives M T i (Family.solver (via D)) p pos, P p z := by
  obtain ⟨i,f⟩ := Inventory.restriction_elem
  obtain ⟨j,g⟩ := bounded_size
  refine ⟨i+j,?_⟩
  intro s d q M B T r p pos a le P cl sh z m
  obtain ⟨v,_,eq⟩ := List.mem_filterMap.mp m
  have t := (Inventory.modular_table a r p pos le).up (f s)
  have w := g t (Arity.number (Modular.index q M) (p,v))
  unfold budget at sh; rw [iterate_add] at sh
  have cut := (sh.solid (Nat.le_trans a.dim (Nat.le_trans (LinearBVASS.grow 2 (i+j) s)
    (by unfold budget; rw [iterate_add]; exact Nat.le_refl _))) w).pick eq
  have sub : ClosedAt B (Modular.tagged M T r p pos) (fun j => P (Modular.read M p pos j).1) :=
    cl.modular M _ _ _
  have e : Modular.read M p pos (Arity.number (Modular.index q M) (p,v)) = (p,v) :=
    Arity.read_num _ (List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
      List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩⟩)
  have res := sub.height _ _ _ cut
  rwa [e] at res


def PaidEdge (B : Nat) (P : Fin q → Vec d → Prop) (p r : Fin q) (a : Effect d) :=
  ∀ x y, P p x → norm y ≤ B → intVec y = addEffect (intVec x) a → P r y

theorem PaidEdge.run {a : Effect d} {u : List (Effect d)} {x y : Vec d}
    (walk : EffectWalk (PaidEdge B P) p r (a::u))
    (t : AckermannBVASS.Trace (intVec x) (a::u) (intVec y)) (m : P p x) (l : norm y + wordMagnitude u ≤ B) : P r y := by
  induction u generalizing p x a with
  | nil =>
    cases walk with
    | cons e w =>
      cases w
      apply e x y m (by omega)
      funext i; have := congrFun t.output i; simp [wordEffect,addEffect] at this ⊢; omega
  | cons b u ih =>
    cases walk with
    | cons e w =>
      cases t with
      | cons _ t =>
        let z := addEffect (intVec x) a
        have pos : ∀ j, 0 ≤ z j := by cases t; assumption
        let v : Vec d := fun j => (z j).toNat
        have eq : intVec v = z := funext fun j => Int.toNat_of_nonneg (pos j)
        have n : norm v ≤ B := by
          apply norm_upper
          intro j
          have b' := wordEffect_abs_le (b::u) j
          have c := norm_covers y j
          have g := congrFun t.output j
          change (y j : Int) = z j + wordEffect (b::u) j at g
          unfold v; omega
        apply ih w _ (e x v m n eq)
        · simp only [wordMagnitude,List.map_cons,List.sum_cons] at l ⊢; omega
        rw [eq]; exact t

theorem ClosedAt.twinTag (h : ClosedAt B T P) {t : Unary.Tag D d q}
    (g : ReadyRows solve B (twins T p)) (m : t ∈ Unary.tags solve (twins T p))
    (y : Vec d) :
    (P p y → PaidEdge B P t.row.edge.source t.row.edge.target (addEffect (pairValue t) (intVec y))) ∧
    (P t.row.edge.source y → PaidEdge B P p t.row.edge.target (addEffect (pairValue t) (intVec y))) := by
  obtain ⟨u,l,s⟩ := List.mem_flatMap.mp m
  obtain ⟨c,o,rfl⟩ := List.mem_map.mp s
  have k := g _ l _ o
  simp only [twins,collect,liftRows,List.mem_flatMap,List.mem_map] at l
  obtain ⟨i,_,r,_,row,b,rfl⟩ := l
  constructor
  · intro v x z a sz e
    apply h.pair b k sz a v
    intro j; have := congrFun e j; simp [intVec,pairValue,addEffect] at this; omega
  intro v x z a sz e
  apply h.pair b k sz v a
  intro j; have := congrFun e j; simp [intVec,pairValue,addEffect] at this; omega

theorem ClosedAt.netPay (h : ClosedAt B T P) (a : ReadyRows solve B (Rows.singles T))
    (b : ∀ p, ReadyRows solve B (twins T p)) (f : ∀ p, Solid solve B (Height.roots T k p))
    (e : (Pump.net solve T k).edge p r w) : PaidEdge B P p r w := by
  obtain ⟨⟨i,j,u⟩,mem,eq⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨t,l,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
    obtain ⟨v,z,c⟩ := List.mem_flatMap.mp l
    obtain ⟨y,o,rfl⟩ := List.mem_map.mp c
    intro x y' m sz eq
    apply h.singles v z _ _ _ m (a _ z _ o) sz
    intro j; have := congrFun eq j; simp [intVec,addEffect,negEffect,zero] at this; omega
  obtain ⟨⟨s,y⟩,l,u⟩ := List.mem_flatMap.mp m
  obtain ⟨t,mt,eq⟩ := List.mem_map.mp u
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
  obtain ⟨i,_,m'⟩ := List.mem_flatMap.mp l
  obtain ⟨c,o,e⟩ := List.mem_map.mp m'
  cases e
  intro x y' v sz eq
  apply (h.twinTag (b s) mt c.base).1 (h.height k s _ (f _ _ o)) x y' v sz
  funext j; have := congrFun eq j; simp [intVec,addEffect,negEffect,pairValue] at this ⊢; omega

theorem ClosedAt.above (h : ClosedAt B T P)
    (m : Cut B B (Height.above (Height.roots T k p) b) y) : P p (add b y) := by
  obtain ⟨x,g,f⟩ := Cut.post m
  obtain ⟨z,o,e⟩ := CR.act f
  obtain rfl := (point_spec ..).mp o.sound
  have eq : x = add b y := by
    funext j; have := e j; simp [zero,negEffect,intVec] at this; unfold add; omega
  rw [← eq]; exact h.height _ _ _ g

theorem ClosedAt.high (h : ClosedAt B T P) (cof : Cofinal (system T) p)
    (b : Vec d) (u : Solid solve B (Height.above (Height.roots T (Height.bound T b) p) b)) :
    P p (SideLayers.high solve cof b).val := by
  unfold SideLayers.high
  dsimp only
  split
  · rename_i e
    have hit := (Height.cover_spec solve T p b).mpr (cof b)
    unfold Height.cover at hit
    rw [e] at hit; contradiction
  rename_i y e
  exact h.above (u.pick e)

theorem height_solid (D : Nat) :
    ∃ k, ∀ {s d q B} {T : Table D d q}, TableSize s T → Shield D (budget 2 k s) B →
      (∀ p, Solid (Family.solver (via D)) B (Height.roots T (depth T) p)) ∧
      ∀ p b, norm b ≤ s →
        Solid (Family.solver (via D)) B (Height.above (Height.roots T (Height.bound T b) p) b) := by
  have x : Elementary id (fun z : Nat => z) := initial fun _ => Nat.le_refl _
  have a := x.plus max_height
  obtain ⟨k,f⟩ := (max_width.plus above_width).compose (p := fun s => s+maxHeight s) a
  refine ⟨k,?_⟩
  intro s d q B T ht sh
  have up := Nat.le_add_right s (maxHeight s)
  constructor
  · intro p
    exact sh.solid (Nat.le_trans ht.dim (LinearBVASS.grow 2 k s))
      ((roots_size (ht.up up) (Nat.max_le.mpr ⟨Nat.le_trans ht.states up,Nat.le_trans
        (bound_size ht (zero d) (norm_upper _ (fun _ => Nat.zero_le _))) (Nat.le_add_left ..)⟩) p).up
          (Nat.le_trans (Nat.le_add_right ..) (f s)))
  intro p b m
  exact sh.solid (Nat.le_trans ht.dim (LinearBVASS.grow 2 k s))
    ((above_size (ht.up up) (Nat.le_trans (bound_size ht b m) (Nat.le_add_left ..)) p b
      (Nat.le_trans m up)).up (Nat.le_trans (Nat.le_add_left ..) (f s)))

end AckermannBVASS.ClockTM
