import BoxReturn
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open SideLayers
variable {T : Table D d q} {P : Fin q → Vec d → Prop} {p r : Fin q} {solve : Unary.Solver D d}

open Spine Invariant
theorem paid_pump (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q M} {T : Table D d q} {p : Fin q} (v : Internal T p) (cof : Cofinal (system T) p), TableSize s T →
      ∀ {P}, ClosedAt M T P → Shield D (budget D k s) M →
      let G := internalPump (Family.solver (via D)) v cof
      ∃ a u, G.word = a::u ∧ EffectWalk (PaidEdge M P) p p (a::u) ∧ wordMagnitude u + wordMagnitude u ≤ M := by
  have h := via_limit D
  obtain ⟨i,f⟩ := tag_size h
  obtain ⟨j,u⟩ := Inventory.route_cost h
  obtain ⟨k,g⟩ := height_solid D
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,y⟩ := (x.plus x).plus (LinearBVASS.fixed 1)
  refine ⟨i+j+l+k,?_⟩
  intro s d q M T p v cof a P cl sh G
  let solve := Family.solver (d := d) (via D)
  let t := (selectFork solve v).val
  let route := Restrict.route solve (option_valid solve (selectFork solve v).property).2.1
  let b := fun j => (pairValue t j).natAbs + wordMagnitude route.val + 1
  let big := large_at cof (Restrict.route solve (forward solve v)).property
  let z := (high solve big b).val
  let B := budget (max 2 D) (i+j) s
  let C := budget (max 2 D) l B
  have tb (j) : (pairValue t j).natAbs ≤ B :=
    Nat.le_trans ((f ((table_rows a).2 p)).1 t (List.mem_filter.mp (selectFork solve v).property).1 j)
      (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have rb : wordMagnitude route.val ≤ B := Nat.le_trans (u a (option_valid solve (selectFork solve v).property).2.1)
    (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
  have bc : B+B+1 ≤ C := Nat.le_trans (y B)
    (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sb : s ≤ B := LinearBVASS.grow ..
  have bu : norm b ≤ C := Joint.norm_upper _ (fun j =>
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (tb j) rb)) bc)

  have sc : s ≤ C := by omega
  have pay : budget 2 k C ≤ budget D (i+j+l+k) s := by
    unfold C B budget; rw [iterate_add (F D) (i+j+l),iterate_add (F D) (i+j),Nat.max_eq_right hd]
    exact mono hd (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨_,hi⟩ := g (a.up sc) (sh.down pay)
  have shs := sh.down (LinearBVASS.grow D (i+j+l+k) s)
  have z' := cl.high big b (hi _ b bu)
  have left := (cl.twinTag (shs.ready ((table_rows a).2 p) a.dim)
    (List.mem_filter.mp (selectFork solve v).property).1 z).2 z'
  have path := ((connect_spec ..).mp (route_valid solve
    (option_valid solve (selectFork solve v).property).2.1)).2
  have samples := (g a (sh.down (Nat.le_trans (mono hd (Nat.le_refl k) (Nat.le_refl s))
    (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))))).1
  have right : EffectWalk (PaidEdge M P) t.row.edge.target p route.val :=
    path.mono fun _ _ _ e => cl.netPay (shs.ready (table_rows a).1 a.dim)
      (fun j => shs.ready ((table_rows a).2 j) a.dim) samples e
  refine ⟨_,route.val,rfl,.cons left right,?_⟩
  have := Nat.le_trans (LinearBVASS.grow 2 k C) (Nat.le_trans pay sh.cap)
  omega

theorem pump_safe {G : PumpAt T p} {a : Effect d} {u : List (Effect d)}
    (e : G.word = a::u) (w : EffectWalk (PaidEdge B P) p p (a::u))
    (l : wordMagnitude u + wordMagnitude u ≤ B) (h : P p x) (n : Nat)
    (m : ∀ j, rayPoint x G.c n j + rayPoint x G.c n j ≤ B) : P p (rayPoint x G.c n) := by
  induction n with
  | zero => simpa [show rayPoint x G.c 0 = x by funext j; simp [rayPoint]]
  | succ n ih =>
    have t := G.path.translate (b := intVec (rayPoint x G.c n)) (fun _ => by simp [intVec])
    rw [e,show addEffect (intVec (zero d)) (intVec (rayPoint x G.c n)) =
        intVec (rayPoint x G.c n) by funext j; simp [intVec,addEffect,zero],
      show addEffect (intVec G.c) (intVec (rayPoint x G.c n)) =
        intVec (rayPoint x G.c (n+1)) by
        funext j; simp [intVec,addEffect,rayPoint,Nat.succ_mul]; omega] at t
    apply PaidEdge.run w t (ih _)
    · have sz : norm (rayPoint x G.c (n+1)) ≤ B/2 := norm_upper _ (fun j => by have := m j; omega)
      omega
    intro j; have := m j; simp [rayPoint,Nat.succ_mul] at this ⊢; omega


theorem fork_safe (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q B} {T : Table D d q} (i : Fin d) {p : Fin q} (g : Internal T p)
      (rank : Bound T 1) (bin : Binary (system T)) (cof : Cofinal (system T) p), TableSize s T →
      ∀ {P}, ClosedAt B T P → Shield D (budget D k s) B →
      ∀ x, Cut B B (forkBank (Family.solver (via D)) i g rank bin cof).form x → P p x := by
  obtain ⟨i,f⟩ := internal_cost (via_limit D)
  obtain ⟨j,v⟩ := reps_safe D
  obtain ⟨k,g⟩ := paid_pump hd
  refine ⟨i+j+k,?_⟩
  intro s d q B T t p a rank bin cof ht P cl sh x cut
  let G := internalPump (Family.solver (via D)) a cof
  have u : G.c t ≤ budget D i s := Nat.le_trans (norm_covers _ _)
    (Nat.le_trans (f a cof ht) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _)))
  obtain ⟨y,m,h⟩ := Cut.union cut
  have b := v t p (G.pos t) (ht.up (LinearBVASS.grow D i s)) u cl
    (sh.down (Nat.le_trans (mono hd (Nat.le_refl j) (Nat.le_refl _))
      (Nat.le_trans (subsequent j (Nat.le_refl (budget D i s)))
        (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))))) y m
  obtain ⟨z,l,e,w,r⟩ := g a cof ht cl (sh.down (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)))
  obtain ⟨o,u,⟨ray',v⟩,eq,rfl⟩ := Cut.join h
  rw [show project (Fin.castAdd d) (pack o u) = o from funext fun _ => pack_l ..]
  simp only [zeros_iff,AffineTerm.value_add,AffineTerm.value_scale,coord_eval,pack_l,pack_r] at eq
  obtain ⟨n,rfl⟩ := (ray_spec ..).mp ray'.sound
  apply pump_safe (G := G) e w r b n
  intro i
  have he : (rayPoint y G.c n i : Int) + rayPoint y G.c n i + -1 * (u i : Int) = 0 := eq i
  have := Nat.le_trans (norm_covers u i) v.small
  omega

end AckermannBVASS.ClockTM
