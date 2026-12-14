import WordBox
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint.Effective.Geometric
variable {d B q N : Nat} {S : PlainSystem Nat d}


theorem sum_weight (ts : List (Tree d Nat)) (j : Fin d)
    (h : ∀ t ∈ ts, t.root.2 j ≤ weightTree t * N) :
    sumList (ts.map (fun t => t.root.2)) j ≤ (ts.map weightTree).sum * N := by
  induction ts with
  | nil => simp [sumList]
  | cons t ts ih =>
    simp only [sumList,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem roots_bound (updates : ∀ a ∈ S.rules, ∀ j, (a.update j).natAbs ≤ N)
    (t : Tree d Nat) (ok : t.Valid S.labelled) : ∀ j, t.root.2 j ≤ weightTree t * N := by
  induction t using Paint.induct with
  | step r z x ts ih =>
    rw [Tree.Valid] at ok
    obtain ⟨⟨X,m,h⟩,_,eq,kids⟩ := ok
    obtain ⟨a,g,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change z = zero d at h; subst z
    intro j
    have v := updates a g j
    have u := sum_weight ts j (N := N) fun y m => ih _ m (kids _ m) j
    have k := eq j
    simp only [zero] at k
    rw [weightTree,Nat.succ_mul]
    change x j ≤ _
    omega

theorem box_node {r : Transition Nat d} (m : r ∈ S.rules)
    (ts : List (Tree d Nat)) (states : ts.map (fun t => t.root.1) = r.children)
    (eq : equation r.update (zero d) (ts.map (fun t => t.root.2)) x)
    (kids : ∀ t ∈ ts, InBox B q S t.root.1 t.root.2)
    (bound : ∀ i, x i ≤ B) : InBox B q S r.target x := by
  obtain ⟨v,l,rfl⟩ := pack_vec x bound
  refine ⟨v,l,rfl,?_⟩
  intro t b g
  have h (i : Nat) (a : i < ts.length) := kids _ (List.getElem_mem (l := ts) a)
  let f := fun i => if a : i < ts.length then Classical.choose (h i a) else 0
  have spec (i) (a : i < ts.length) : f i < width d B ∧
      unpack d B (f i) = ts[i].root.2 ∧ marked (width d B) t ts[i].root.1 (f i) := by
    unfold f; rw [dite_eq_left a]
    obtain ⟨u,y,z⟩ := Classical.choose_spec (h i a)
    exact ⟨u,y,z _ b g⟩
  obtain ⟨c,hc,e⟩ := pack_digits _ (width_pos d B) ts.length f (fun i a => (spec i a).1)
  have len : r.children.length = ts.length := by rw [← states,List.length_map]
  apply g _ m _ l c (by rw [len]; exact hc)
  · intro i a
    have y := spec i (by omega)
    simp only [← states,List.getElem_map,e i (by omega)]
    exact y.2.2
  have rep : childrenVec d B c r.children.length = ts.map (fun t => t.root.2) := by
    rw [len]
    apply List.ext_getElem
    · simp [childrenVec]
    intro i a _
    have z : i < ts.length := by simpa [childrenVec] using a
    simp [childrenVec,e i z,(spec i z).2.1]
  rw [rep]; exact eq

theorem box_complete (updates : ∀ a ∈ S.rules, ∀ j, (a.update j).natAbs ≤ N)
    (t : Tree d Nat) (ok : t.Valid S.labelled) (bound : weightTree t * N ≤ B) :
    InBox B q S t.root.1 t.root.2 := by
  induction t using Paint.induct with
  | step r z x ts ih =>
    have h := roots_bound updates _ ok
    rw [Tree.Valid] at ok
    obtain ⟨⟨X,m,k⟩,states,eq,kids⟩ := ok
    obtain ⟨a,g,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change z = zero d at k; subst z
    apply box_node g ts states eq _ (fun i => Nat.le_trans (h i) bound)
    intro u m
    apply ih _ m (kids _ m)
    rw [weightTree] at bound
    exact Nat.le_trans (Nat.mul_le_mul_right N (Nat.le_succ_of_le
      (Siblings.summand (List.mem_map.mpr ⟨_,m,rfl⟩)))) bound

end AckermannBVASS.ClockTM
