import PaidBank
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Small LinearBVASS Joint.Effective.Geometric

theorem paid_lift {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n m R B} {T : Table D d q} {sel : Fin n → Fin d}
      {H : Fin m → Effect d} {b : Vec n} {w : Vec d} {a : Fin q → Effect d}
      {C : List (Mark q d)} {z : Mark q n},
      TableSize s T → n ≤ s → R ≤ s → B ≤ s → norm b ≤ s →
      (∀ j, (a z.1 j).natAbs ≤ s) → norm z.2 ≤ s →
      (∀ u ∈ C, Reach (system T) u.1 u.2) →
      Cone sel T b H w → Cosets.charges T H a → Cosets.eligible sel H a z.1 z.2 = true →
      Prepared T H w z.1 s → Routes sel T b z.1 s s →
      let L := budget (max 2 D) k s
      ∃ g : LiftData sel (withLeaves T C) b z L, g.factor R B ≤ L := by
  obtain ⟨i,f⟩ := cofinal_cost h
  obtain ⟨j,g⟩ := translate_elem
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,e⟩ := x.plus factor_elem
  refine ⟨i+j+k,?_⟩
  intro s d q n m R B T sel H b w a C z t ns rs bs nb ac zs valid cone charge hit ready routes
  obtain ⟨bank,per,buf,vol⟩ := ready.cycles
  obtain ⟨v,cos,eq,lim⟩ := coset_size (leaf_charges valid charge) hit t.dim ns
    ready.arity ready.size ac zs
  obtain ⟨y,run,ny,high⟩ := f t (cone.cofinal z.1) bank.buffer buf
  let A := budget (max 2 D) (i+j) s
  have sa : s ≤ A := LinearBVASS.grow ..
  have ia : budget (max 2 D) i s ≤ A :=
    mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have va : edgeMagnitude v ≤ A := Nat.le_trans (Nat.le_trans lim (g s))
    (mono (Nat.le_max_left ..) (Nat.le_add_left ..) (Nat.le_refl _))
  let G : LiftData sel (withLeaves T C) b z A :=
    ⟨m,H,w,v,y,s,higher (seed_bank C bank) (Nat.le_trans ready.high sa),
      (leaf_cone valid cone).data z.1,cos,eq,small_up (seed_small C run) ia,high,
      (seed_routes C routes).up sa⟩
  have factor : G.factor R B ≤ factorMax A :=
    factor_bound_data G (Nat.le_trans t.dim sa) (Nat.le_trans t.states sa)
      (Nat.le_trans ns sa) (Nat.le_trans ready.arity sa)
      (fun i j => Nat.le_trans (ready.size i j) sa) (Nat.le_trans ready.step sa) va
      (Nat.le_trans ny ia) sa (Nat.le_trans per sa) (Nat.le_trans buf sa)
      (fun i => Nat.le_trans (vol i) sa) (Nat.le_trans nb sa) (Nat.le_trans rs sa) (Nat.le_trans bs sa)
  have l : A+factorMax A ≤ budget (max 2 D) (i+j+k) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (e A) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨G.raise (Nat.le_trans (Nat.le_add_right ..) l),Nat.le_trans factor
    (Nat.le_trans (Nat.le_add_left ..) l)⟩

theorem upgrade_routes {T : Table D d q} {sel : Fin n → Fin d} {b : Vec n}
    (x : Routes sel T b p s s) (l : s ≤ t) : Routes sel T b p t t := by
  have a := x.up l
  constructor
  · intro r
    obtain ⟨u,v,h,i,j⟩ := a.conn r
    exact ⟨u,v,by omega,by omega,by omega⟩
  intro r
  obtain ⟨u,v,h,i,j,k⟩ := a.neg r
  exact ⟨u,v,h,i,by omega,by omega⟩
end AckermannBVASS.Inventory
