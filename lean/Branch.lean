import High
import Rays

namespace AckermannBVASS

/-- A walk in the productive graph with at most n edges. -/
inductive Walk (S : System Q d) : Nat → Q → Q → Prop
  | nil : Walk S n p p
  | cons : SpineEdge S p q e → Walk S n q r → Walk S (n+1) p r

theorem Walk.execute {S : System Q d} (neg : maxNegative (S := S) W)
    (walk : Walk S n p r) {x : Vec d} (large : ∀ j, n*W ≤ x j) :
    ∃ y, Context S p x r y ∧ ∀ j, x j ≤ y j + n*W := by
  induction walk generalizing x with
  | nil => exact ⟨x,.hole,fun j => Nat.le_add_right ..⟩
  | @cons p q e n r edge _ ih =>
    have loss (j : Fin d) : -(W : Int) ≤ e j := by
      obtain ⟨τ,X,z,L,R,rule,_,_,_,_,rfl⟩ := edge
      have hh : -(W : Int) ≤ τ.update j := neg (τ,X) rule j
      unfold spineEffect
      omega
    let u := fun j => ((x j : Int) + e j).toNat
    have step (j : Fin d) : (u j : Int) = (x j : Int) + e j ∧ n*W ≤ u j := by
      have h := large j
      rw [Nat.succ_mul] at h
      have := loss j
      unfold u
      omega
    obtain ⟨y,ctx,hy⟩ := ih (x := u) (fun j => (step j).2)
    refine ⟨y,.cons edge (fun j => (step j).1) ctx,fun j => ?_⟩
    rw [Nat.succ_mul]
    have := hy j
    have := loss j
    have := step j
    omega

structure Fork (S : System Q d) (n : Nat) (p : Q) where
  left : Q
  right : Q
  parent : Q
  update : Effect d
  label : Vec d → Prop
  choice : Vec d
  rule : (⟨[left,right],update,parent⟩,label) ∈ S.rules
  valid : label choice
  first : Walk S n p left
  second : Walk S n p right
  back : Walk S n parent p

theorem Fork.gain {S : System Q d} (f : Fork S n p)
    (neg : maxNegative (S := S) W) {x : Vec d}
    (large : ∀ j, 3*(n*W)+W+1 ≤ x j) (reach : Reach S p x) :
    ∃ y, Reach S p y ∧ ∀ j, x j + 1 ≤ y j := by
  have h (j : Fin d) : n*W ≤ x j := by have := large j; omega
  obtain ⟨u,cu,hu⟩ := f.first.execute neg h
  obtain ⟨v,cv,hv⟩ := f.second.execute neg h
  obtain ⟨t,ht,ok⟩ := cv.plug reach
  let e := spineEffect ⟨[f.left,f.right],f.update,f.parent⟩ f.choice [t]
  have edge : SpineEdge S f.left f.parent e := by
    refine ⟨_,f.label,f.choice,[],[t],f.rule,f.valid,rfl,?_,?_,rfl⟩
    · simp [ht]
    · simpa using ok
  let z := fun j => ((u j : Int) + e j).toNat
  have good (j : Fin d) : (z j : Int) = (u j : Int) + e j ∧ x j+1+n*W ≤ z j := by
    have loss : -(W : Int) ≤ f.update j := neg _ f.rule j
    have := large j
    have := hu j
    have := hv j
    simp [z,e,spineEffect,sumList,ht]
    omega
  have cz : Context S f.left u f.parent z := .cons edge (fun j => (good j).1) .hole
  obtain ⟨y,cy,hy⟩ := f.back.execute neg (x := z)
    (fun j => by have := good j; omega)
  exact ⟨y,(cu.trans (cz.trans cy)).plug reach,fun j => by
    have := hy j; have := good j; omega⟩

theorem Fork.cofinal_iff {S : System Q d} (f : Fork S n p)
    (neg : maxNegative (S := S) W) :
    Cofinal S p ↔ ∃ x, Reach S p x ∧ ∀ j, 3*(n*W)+W+1 ≤ x j := by
  constructor
  · exact fun h => h (fun _ => 3*(n*W)+W+1)
  rintro ⟨x,hx,large⟩ b
  have iter (k : Nat) : ∃ y, Reach S p y ∧ ∀ j, x j + k ≤ y j := by
    induction k with
    | zero => exact ⟨x,hx,fun j => Nat.le_refl _⟩
    | succ k ih =>
      obtain ⟨u,hu,bu⟩ := ih
      obtain ⟨v,hv,bv⟩ := f.gain neg (fun j => by have := large j; have := bu j; omega) hu
      exact ⟨v,hv,fun j => by have := bu j; have := bv j; omega⟩
  obtain ⟨y,hy,by'⟩ := iter (norm b)
  exact ⟨y,hy,fun j => by have := norm_covers b j; have := by' j; omega⟩

theorem Walk.weaken {S : System Q d} (h : Walk S n p r) (le : n ≤ m) :
    Walk S m p r := by
  induction h generalizing m with
  | nil => exact .nil
  | cons e _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .cons e (ih (by omega))

theorem Walk.short {S : System (Fin q) d} (h : Walk S n p r) : Walk S (q-1) p r := by
  have aux : ∃ m, ∃ L : List (Fin q), L.Nodup ∧ L.length = m+1 ∧
      p ∈ L ∧ ∀ a ∈ L, Walk S m a r := by
    induction h with
    | @nil n p => exact ⟨0,[p],by simp,rfl,by simp,by simp; exact .nil⟩
    | @cons p u e n r edge _ ih =>
      obtain ⟨m,L,nd,len,mem,paths⟩ := ih
      by_cases hp : p ∈ L
      · exact ⟨m,L,nd,len,hp,paths⟩
      refine ⟨m+1,p::L,List.nodup_cons.mpr ⟨hp,nd⟩,by simp [len],by simp,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .cons edge (paths u mem)
      · exact (paths a ha).weaken (by omega)
  obtain ⟨m,L,nd,len,mem,paths⟩ := aux
  have bound := nd.length_le_of_subset (show L ⊆ List.finRange q from fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at bound
  exact (paths p mem).weaken (by omega)

def Fork.shorten {S : System (Fin q) d} (f : Fork S n p) : Fork S (q-1) p :=
  ⟨f.left,f.right,f.parent,f.update,f.label,f.choice,f.rule,f.valid,
   f.first.short,f.second.short,f.back.short⟩

theorem Fork.threshold {S : System (Fin q) d} (f : Fork S n p)
    (neg : maxNegative (S := S) W) (pred : Walk S m u p)
    (reach : Reach S u x) (big : ∀ j, 4*q*W+1 ≤ x j) : Cofinal S p := by
  have eq : q*W = (q-1)*W+W := by
    have := p.isLt
    calc
      _ = (q-1+1)*W := congrArg (· * W) (by omega)
      _ = _ := Nat.succ_mul _ _
  simp only [Nat.mul_assoc] at big
  obtain ⟨y,ctx,le⟩ := pred.short.execute neg (x := x) (fun j => by have := big j; omega)
  apply (f.shorten.cofinal_iff neg).mpr
  exact ⟨y,ctx.plug reach,fun j => by have := big j; have := le j; omega⟩

theorem Fork.reduce {rs : List (LabelledRule (Fin q) (d+1))}
    (f : Fork (labelledSystem rs) n p) (pos : 1 ≤ W)
    (neg : maxNegative (S := labelledSystem rs) W)
    (pred : Walk (labelledSystem rs) m u p) (nc : ¬ Cofinal (labelledSystem rs) p)
    (x : Vec (d+1)) :
    Reach (labelledSystem rs) u x ↔
    ∃ j, let B := cutoff (d+1) q W (4*q*W+1) - 1
         x j ≤ B ∧ Reach (labelledSystem (projectRules j B rs))
           (u,capState B (x j)) (dropCoordinate j x) :=
  projection_of_failed_cover pos neg (fun _ r big => nc (f.threshold neg pred r big)) x

/-- A binary rule at the head of a return walk. The two possible orders
    of children give the same spine effect. -/
structure Port (S : System Q d) (u v : Q) where
  parent : Q
  rule : Transition Q d
  target : rule.target = parent
  pair : rule.children = [u,v] ∨ rule.children = [v,u]
  label : Vec d → Prop
  choice : Vec d
  mem : (rule,label) ∈ S.rules
  valid : label choice
  back : ∃ n, Walk S n parent u

theorem Port.edge {S : System Q d} (f : Port S u v) (r : Reach S v x) :
    SpineEdge S u f.parent (fun j => f.rule.update j + (f.choice j : Int) + x j) := by
  obtain ⟨t,eq,valid⟩ := r
  rcases f.pair with h|h
  · refine ⟨_,_,_,[],[t],f.mem,f.valid,f.target,by simp [eq,h],by simpa using valid,?_⟩
    funext j
    simp [spineEffect,eq,sumList]
  · refine ⟨_,_,_,[t],[],f.mem,f.valid,f.target,by simp [eq,h],by simpa using valid,?_⟩
    funext j
    simp [spineEffect,eq,sumList]

theorem Port.pump {S : System (Fin q) d} (f : Port S u v)
    (neg : maxNegative (S := S) W) (cof : Cofinal S v) :
    ∃ c, Context S u (zero d) u c ∧ ∀ j, 0 < c j := by
  obtain ⟨x,rx,big⟩ := cof (fun _ => q*W+1)
  obtain ⟨_,walk⟩ := f.back
  let y := fun j => (f.rule.update j + (f.choice j : Int) + x j).toNat
  have good (j : Fin d) : (y j : Int) = ((zero d j : Nat) : Int) +
      (f.rule.update j + (f.choice j : Int) + x j) ∧ (q-1)*W < y j := by
    have loss : -(W : Int) ≤ f.rule.update j := neg _ f.mem j
    have bound : q*W+1 ≤ x j := big j
    have eq : q*W = (q-1)*W+W := by
      have := u.isLt
      exact Eq.trans (congrArg (· * W) (show q = q-1+1 by omega)) (Nat.succ_mul _ _)
    simp only [y,zero]
    omega
  obtain ⟨c,ctx,g⟩ := walk.short.execute neg (x := y) (fun j => Nat.le_of_lt (good j).2)
  exact ⟨c,.cons (f.edge rx) (fun j => (good j).1) ctx,
    fun j => by have := good j; have := g j; omega⟩

/-- Two choices of sibling give closed contexts with a common offset. -/
theorem Port.shared {S : System Q d} (f : Port S u v)
    (neg : maxNegative (S := S) W) :
    ∃ a b, ∀ x, Reach S v x → Context S u a u (add b x) := by
  obtain ⟨n,walk⟩ := f.back
  let a := fun _ : Fin d => n*W+W
  let z := fun j => ((a j : Int) + (f.rule.update j + (f.choice j : Int))).toNat
  have hz (j : Fin d) : n*W ≤ z j ∧ (z j : Int) = (a j : Int) +
      (f.rule.update j + (f.choice j : Int)) := by
    have loss : -(W : Int) ≤ f.rule.update j := neg _ f.mem j
    unfold z a
    omega
  obtain ⟨b,ctx,_⟩ := walk.execute neg (x := z) (fun j => (hz j).1)
  refine ⟨a,b,fun x rx => .cons (f.edge rx) ?_ (ctx.translate x)⟩
  intro j
  have := hz j
  unfold add
  omega

/-- Collinearity of closed effects at two child states, expressed by minors. -/
def RankOneAt (S : System Q d) (u v : Q) : Prop :=
  ∀ c a b, Context S u (zero d) u c → Context S v a v b →
    ∀ i j, b j * c i + a i * c j = a j * c i + b i * c j

theorem port_rays {S : System (Fin q) d} (i : Fin d)
    (f : Port S u v) (g : Port S v u)
    (neg : maxNegative (S := S) W) (cof : Cofinal S v) (rank : RankOneAt S u v) :
    ∃ c : Vec d, (∀ j, 0 < c j) ∧ ∃ base : Fin (c i) → Option (Vec d),
      ∀ x, Reach S u x ↔ ∃ r y n, base r = some y ∧ x = rayPoint y c n := by
  obtain ⟨c,pump,pos⟩ := f.pump neg cof
  obtain ⟨a,b,common⟩ := g.shared neg
  refine ⟨c,pos,finite_rays (pos i) pump ?_⟩
  intro x y rx ry j
  have hx := rank c a _ pump (common x rx) i j
  have hy := rank c a _ pump (common y ry) i j
  simp only [add,Nat.add_mul] at hx hy
  omega

namespace PlainSystem

def coverTest (S : PlainSystem (Fin q) d) (W : Nat) (p : Fin q) (b : Vec d) : Bool :=
  (S.runTable (cutoff d q W (norm b))).any fun t =>
    decide (t.root.1 = p ∧ ∀ j, b j ≤ t.root.2 j)

theorem coverTest_correct (S : PlainSystem (Fin q) d) (pos : 1 ≤ W)
    (neg : maxNegative (S := S.labelled) W) (p : Fin q) (b : Vec d) :
    S.coverTest W p b = true ↔ ∃ x, Reach S.labelled p x ∧ dominates x b := by
  simp only [coverTest,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,mem,state,le⟩
    exact ⟨t.root.2,⟨t,Prod.ext state rfl,(S.runTable_sound _ mem).1⟩,le⟩
  · rintro ⟨x,⟨t,root,valid⟩,le⟩
    have dom : dominates t.root.2 b := by rw [root]; exact le
    obtain ⟨u,pr,ok,large,height⟩ := pruning_bound d q S.labelled W pos neg t b valid dom
    have eq := pr.state
    obtain ⟨v,mem,same⟩ := S.runTable_complete _ ok height
    refine ⟨v,mem,?_⟩
    rw [← same,← eq,root]
    exact ⟨rfl,large⟩

theorem cofinalTest_correct (S : PlainSystem (Fin q) d) (pos : 1 ≤ W)
    (neg : maxNegative (S := S.labelled) W) (f : Fork S.labelled n p) :
    S.coverTest W p (fun _ => 4*q*W+1) = true ↔ Cofinal S.labelled p := by
  rw [S.coverTest_correct pos neg]
  exact ⟨fun ⟨_,r,h⟩ => f.threshold neg (Walk.nil (n := 0)) r h,fun h => h _⟩

end PlainSystem
end AckermannBVASS
