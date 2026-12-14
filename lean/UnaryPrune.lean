import High
import AckermannBVASS.OrdinaryCover
import AckermannBVASS.PhysicalProjection
import AckermannBVASS.CycleInventory

namespace AckermannBVASS.Siblings
theorem summand {k : Nat} {L : List Nat} (h : k ∈ L) : k ≤ L.sum := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m; omega
end AckermannBVASS.Siblings
namespace AckermannBVASS.UnaryPrune
variable (V : OrdinaryVASS d) (p : Fin V.states) (x : Vec d)

def system : System (Fin V.states) d :=
  ⟨(⟨[],intVec x,p⟩,fun z => z = zero d) :: V.edges.map fun e =>
    (⟨[e.source],e.update,e.target⟩,fun z => z = zero d)⟩

def W := 1 + (V.edges.map fun e => edgeMagnitude e.update).sum

theorem negative : maxNegative (S := system V p x) (W V) := by
  intro r h j
  rcases List.mem_cons.mp h with rfl | m
  · change -(W V : Int) ≤ (x j : Int)
    omega
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  have l : edgeMagnitude e.update ≤ (V.edges.map fun e => edgeMagnitude e.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨e,he,rfl⟩)
  have := edge_abs_le e.update j
  change -(W V : Int) ≤ e.update j
  unfold W; omega

theorem seed : ∃ t, t.root = (p,x) ∧ Tree.Valid (system V p x) t :=
  ⟨.node ⟨[],intVec x,p⟩ (zero d) x [],rfl,
    Tree.valid_node ⟨_,List.mem_cons_self,rfl⟩ rfl
      (fun j => by simp [intVec,zero,sumList]) (by simp)⟩

theorem build (path : EffectWalk V.edge r s w) (tr : Trace (intVec y) w (intVec z))
    {t : Tree d (Fin V.states)} (h : t.Valid (system V p x)) (rt : t.root = (r,y)) :
    ∃ u, Tree.Valid (system V p x) u ∧ u.root = (s,z) ∧
      ∀ j H, High j H t ∨ (∃ a b, w = a++b ∧ (H : Int) ≤ y j + wordEffect a j) → High j H u := by
  induction path generalizing y t with
  | nil =>
    have eq : z = y := by
      funext j
      have e := congrFun tr.output j
      apply Int.ofNat_inj.mp
      simpa [addEffect,intVec,wordEffect] using e
    subst z
    refine ⟨t,h,rt,fun j H a => ?_⟩
    rcases a with a | ⟨a,b,e,g⟩
    · exact a
    simp at e
    simp [e.1,wordEffect] at g
    exact .here (by rw [rt]; exact g)
  | @cons r l a s w edge _ ih =>
    cases tr with
    | cons _ tr =>
      let v := fun j => (y j + a j).toNat
      have eq : intVec v = addEffect (intVec y) a :=
        funext fun j => Int.toNat_of_nonneg (tr.start_nonneg j)
      rw [← eq] at tr
      let u := Tree.node ⟨[r],a,l⟩ (zero d) v [t]
      have hv : u.Valid (system V p x) := by
        refine Tree.valid_node ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨⟨r,l,a⟩,edge,rfl⟩),rfl⟩ (by simp [rt]) (fun j => ?_) (by simpa using h)
        have e := congrFun eq j
        simp [intVec,addEffect] at e
        simp [sumList,rt,zero]; omega
      obtain ⟨t',ht,ft,high⟩ := ih tr hv (show u.root = (l,v) from rfl)
      refine ⟨t',ht,ft,fun j H test => high j H ?_⟩
      rcases test with test | ⟨pre,b,e,g⟩
      · exact .inl (.child List.mem_cons_self test)
      cases pre with
      | nil =>
        simp [wordEffect] at g
        exact .inl (.child List.mem_cons_self (.here (by rw [rt]; exact g)))
      | cons c cs =>
        obtain ⟨rfl,hc⟩ := List.cons.inj e
        refine .inr ⟨cs,b,hc,?_⟩
        rw [wordEffect_cons] at g
        have := congrFun eq j
        simp only [intVec,addEffect] at this g
        omega

theorem extract {t : Tree d (Fin V.states)} (valid : t.Valid (system V p x)) (le : t.height ≤ H) :
    ∃ w, w.length ≤ H ∧ EffectWalk V.edge p t.root.1 w ∧ Trace (intVec x) w (intVec t.root.2) := by
  induction H generalizing t with
  | zero => have := t.height_pos; omega
  | succ H ih =>
    cases t with
    | node r v y ts =>
      rw [Tree.Valid] at valid
      obtain ⟨⟨X,mem,hv⟩,cs,eq,all⟩ := valid
      rcases List.mem_cons.mp mem with e | m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        change v = zero d at hv
        subst v
        simp at cs
        subst ts
        have e : x = y := by
          funext j
          have a := eq j
          simp [sumList,zero,intVec] at a
          omega
        subst y
        exact ⟨[],by simp,.nil,.nil (fun j => Int.natCast_nonneg _)⟩
      obtain ⟨e,he,hpair⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      have edge : V.edge e.source e.target e.update := he
      change v = zero d at hv
      subst v
      match ts with
      | [u] =>
        have child := (Tree.height_node_le.mp le) u List.mem_cons_self
        obtain ⟨w,l,g,h⟩ := ih (all _ List.mem_cons_self) child
        have s : u.root.1 = e.source := (List.cons.inj cs).1
        rw [s] at g
        refine ⟨w++[e.update],by simp; omega,g.append (.cons edge .nil),h.append ?_⟩
        have f : addEffect (intVec u.root.2) e.update = intVec y := by
          funext j
          have a := eq j
          simp [sumList,zero] at a
          simp [addEffect,intVec]; omega
        refine .cons (fun j => Int.natCast_nonneg _) ?_
        rw [f]
        exact .nil (fun j => Int.natCast_nonneg _)
      | [] | _::_::_ => simp at cs

end AckermannBVASS.UnaryPrune
