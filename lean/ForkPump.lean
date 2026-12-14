import ForkSelection
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Residue
theorem forward (solve : Unary.Solver D d) (inside : Internal T p) :
    comes T p (selectFork solve inside).val.row.edge.source := by
  obtain ⟨pair,_,g,y,hy⟩ := option_valid solve (selectFork solve inside).property
  exact comes.trans ⟨_,.cons (.inr ⟨_,_,_,pair.symm,.start (.inl hy),rfl⟩) .nil⟩ g

def internalPump (solve : Unary.Solver D d) (inside : Internal T p)
    (cof : Cofinal (system T) p) : PumpAt T p := by
  let t := (selectFork solve inside).val
  let a := pairValue t
  let r := Restrict.route solve (option_valid solve (selectFork solve inside).property).2.1
  let u := r.val
  let b := fun j => (a j).natAbs + wordMagnitude u + 1
  let y := high solve (large_at cof (Restrict.route solve (forward solve inside)).property) b
  let z := addEffect a (intVec y.val)
  have e : Tail.edge T p t.row.edge.target z :=
    .inr ⟨_,_,_,(option_valid solve (selectFork solve inside).property).1.symm,.start (.inl y.property.1),rfl⟩
  have big (j) : (wordMagnitude u : Int) < z j := by
    have h : b j ≤ y.val j := y.property.2 j
    unfold z addEffect intVec
    unfold b at h
    omega
  let c := fun j => (z j + wordEffect u j).toNat
  have pos (j) : 0 < z j + wordEffect u j := by
    have := big j
    have := wordEffect_abs_le u j
    omega
  refine ⟨c,fun j => by unfold c; have := pos j; omega,z::u,.cons e r.property,
    .cons (fun _ => by simp [zero,intVec]) ?_⟩
  rw [show addEffect (intVec (zero d)) z = z by funext j; simp [addEffect,intVec,zero],
    show intVec c = addEffect z (wordEffect u) from funext fun j =>
      Int.toNat_of_nonneg (Int.le_of_lt (pos j))]
  exact trace_from_wordMagnitude _ _ (fun j => Int.le_of_lt (big j))

theorem internal_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {p : Fin q} (v : Internal T p) (cof : Cofinal (system T) p), TableSize s T →
      norm (internalPump (Family.solver paths) v cof).c ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := tag_size h
  obtain ⟨j,u⟩ := Inventory.route_cost h
  obtain ⟨k,g⟩ := high_size h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,y⟩ := (x.plus x).plus (LinearBVASS.fixed 1)
  obtain ⟨r,w⟩ := (x.plus x).plus x
  refine ⟨i+j+l+k+r,?_⟩
  intro s d q T p v cof a
  let solve := Family.solver (d := d) paths
  let t := (selectFork solve v).val
  let route := Restrict.route solve (option_valid solve (selectFork solve v).property).2.1
  let b := fun j => (pairValue t j).natAbs + wordMagnitude route.val + 1
  let big := large_at cof (Restrict.route solve (forward solve v)).property
  let z := (high solve big b).val
  let B := budget (max 2 D) (i+j) s
  let C := budget (max 2 D) l B
  let U := budget (max 2 D) k C
  have tb (j) : (pairValue t j).natAbs ≤ B :=
    Nat.le_trans ((f ((table_rows a).2 p)).1 t (List.mem_filter.mp (selectFork solve v).property).1 j)
      (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have rb : wordMagnitude route.val ≤ B := Nat.le_trans (u a (option_valid solve (selectFork solve v).property).2.1)
    (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
  have bc : B+B+1 ≤ C := Nat.le_trans (y B)
    (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sb : s ≤ B := LinearBVASS.grow ..
  have cu : C ≤ U := LinearBVASS.grow ..
  have bu : norm b ≤ C := Joint.norm_upper _ (fun j =>
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (tb j) rb)) bc)
  have zu : norm z ≤ U := g big b (a.up (by omega)) bu
  have final : U+U+U ≤ budget (max 2 D) (i+j+l+k+r) s := by
    unfold budget; rw [iterate_add,iterate_add,iterate_add]
    exact Nat.le_trans (w U) (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  apply Joint.norm_upper
  intro m
  change (pairValue t m + (z m : Int) + wordEffect route.val m).toNat ≤ _
  have := tb m
  have := wordEffect_abs_le route.val m
  have := norm_covers z m
  omega

end AckermannBVASS.Joint.Effective.Geometric
