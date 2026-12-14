import CountedTrees
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Arity Encoding LinearBVASS Relations
variable {S : PlainSystem Nat d}

open Siblings

theorem counted_size (p : Nat) (ds : d ≤ s) (l : S.rules.length ≤ s)
    (u : ∀ a ∈ S.rules, a.children.length ≤ s ∧ ∀ j, (a.update j).natAbs ≤ 2^s) :
    TableSize (prepared (s+1)) (Arity.prepare (d+1) (counted S) p) := by
  apply prepared_size p (Nat.succ_le_succ ds)
  · simpa [counted] using Nat.le_succ_of_le l
  intro a m
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
  refine ⟨Nat.le_succ_of_le (u _ h).1,fun j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [tally]; exact Nat.one_le_two_pow
  simpa [tally] using Nat.le_trans ((u _ h).2 i)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ s))

theorem count_down (ok : ScaleOK (d+1) k) (p : Nat) (x : Vec d) (run : Reach S.labelled p x)
    (wd : Width s ((rootFormulas ok (Arity.prepare (d+1) (counted S) p)
      (prepare_binary (d+1) (counted S) p)).form (number (support (splitRules (counted S)) (.inl p)) (.inl p))))
    (ds : d+1 ≤ s) (nx : norm x ≤ s)
    (lim : ∀ (G : Form (d+1) (d+1)) (z : Vec (d+1)), FormSize (2^fibreWidth s) G →
      Height.witness (Family.solver (pathsWithClock (d+1))) G = some z → norm z ≤ B) :
    ∃ t : Tree d Nat, t.root = (p,x) ∧ t.Valid S.labelled ∧ weightTree t ≤ B := by
  let T := Arity.prepare (d+1) (counted S) p
  let r := number (support (splitRules (counted S)) (.inl p)) (.inl p)
  let A := rootFormulas ok T (prepare_binary (d+1) (counted S) p)
  let G := fibre Fin.succ (A.form r) x
  have spec (y) : G.atVec y ↔ Reach (counted S).labelled p y ∧ dropCount y = x :=
    (fibre_spec ..).trans (and_congr_left fun _ =>
      (A.spec r y).trans (prepare_iff (d+1) (counted S) p y))
  obtain ⟨t,rt,vt⟩ := run
  have ex : ∃ y, G.atVec y := by
    refine ⟨Fin.cases (weightTree t) x,(spec _).mpr ⟨⟨addCount t,?_,add_counted t vt⟩,?_⟩⟩
    · rw [add_root,rt]
    · funext j; simp [dropCount]
  let solve := Family.solver (d := d+1) (pathsWithClock (d+1))
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec solve G).mpr ex)
  have small := lim G y (fibre_size Fin.succ ds ds (by omega) wd x nx).size hy
  obtain ⟨⟨v,rv,hv⟩,eq⟩ := (spec y).mp (Height.witness_sound _ _ hy)
  have val := erase_counted v hv
  refine ⟨eraseCount v,by rw [erased_root,rv]; simp [eq],val.1,?_⟩
  rw [val.2,rv]
  exact Nat.le_trans (norm_covers y 0) small



theorem exists_run_with_bounded_node_count (hd : 1 ≤ d) :
    ∃ k, ∀ {s} {S : PlainSystem Nat d} (p : Nat) (x : Vec d),
      d ≤ s → S.rules.length ≤ s →
      (∀ a ∈ S.rules, a.children.length ≤ s ∧ ∀ j, (a.update j).natAbs ≤ 2^s) →
      norm x ≤ 2^s → Reach S.labelled p x →
      ∃ t : Tree d Nat, t.root = (p,x) ∧ t.Valid S.labelled ∧
        weightTree t ≤ bvassTime (d+1) k s := by
  have h := Nat.succ_le_succ hd
  obtain ⟨k,ok⟩ := scale_exists h
  obtain ⟨a,g⟩ := root_formula_width h ok
  obtain ⟨b,f⟩ := witness_cost (direct (d+1))
  rw [Nat.max_eq_right h] at f
  have y : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨i,u⟩ := prepared_elem.compose (p := fun s => s+1) (y.plus (LinearBVASS.fixed 1))
  obtain ⟨j,z⟩ := (LinearBVASS.fixed 2).power fibre_elem
  refine ⟨i+a+(j+b),?_⟩
  intro s S p x ds l updates nx run
  let T := Arity.prepare (d+1) (counted S) p
  let B := bvassTime (d+1) (i+a) s
  have sz : TableSize (budget 2 i s) T := (counted_size p ds l updates).up (u s)
  have bs : budget 2 i s ≤ B := elementary_budget_le_bvass_time h s i a
  have lift : F (2*(d+1)-1) (budget (2*(d+1)-2) a (budget 2 i s)) ≤ B := by
    apply F_arg_mono
    unfold budget; rw [iterate_add (F _) i a]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have xn : norm x ≤ B := by
    apply Nat.le_trans _ (Nat.le_trans (u s) bs)
    apply Nat.le_trans nx
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ s)
    change _ ≤ prepared (s+1)
    unfold prepared; omega
  apply count_down ok p x run ((g (prepare_binary _ _ _) sz _).up lift)
    (Nat.le_trans sz.dim bs) xn
  intro G v width hit
  apply Nat.le_trans (f width hit)
  apply Nat.le_trans _ (budget_le_bvass_time_after_composition h (i+a) (j+b) s)
  unfold budget; rw [iterate_add (F _) j b]
  exact mono (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_trans (z B) (mono h (Nat.le_refl _) (Nat.le_refl _)))

theorem bounded_search_iff_reachable (hd : 1 ≤ d) :
    ∃ k, ∀ w, Search.test d (bvassTime (d+1) k w.length) w = true ↔ language (some d) w := by
  obtain ⟨k,h⟩ := exists_run_with_bounded_node_count hd
  refine ⟨k,fun w => ⟨Search.sound,?_⟩⟩
  rintro ⟨r,dec,dim,S,p,x,e,t,run⟩
  have eq := dim d rfl
  subst d
  have b := input_bound dec
  obtain ⟨l,u⟩ := plain_size b e
  obtain ⟨ds,nx⟩ := target_size b t
  obtain ⟨v,rv,ok,len⟩ := h p x ds l u nx run
  exact (Search.test_iff ..).mpr ⟨r,dec,rfl,S,(p,x),e,t,v,rv,ok,Nat.le_trans (height_weight _) len⟩

end AckermannBVASS.Joint.Effective.Geometric
