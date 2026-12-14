import Planar.Paths.Plane

namespace Planar.Paths.Strip
open Plane Contraction Control

def xy : Bool → Int → Int → Vec | true,x,y => (x,y) | false,x,y => (y,x)
def locked : Bool → Vec → Int | true,v => v.1 | false,v => v.2
def free : Bool → Vec → Int | true,v => v.2 | false,v => v.1

@[simp] theorem locked_xy (s : Bool) (x y : Int) : locked s (xy s x y)=x := by cases s <;> rfl
@[simp] theorem free_xy (s : Bool) (x y : Int) : free s (xy s x y)=y := by cases s <;> rfl
@[simp] theorem xy_self (s : Bool) (v : Vec) : xy s (locked s v) (free s v)=v := by cases s <;> rfl
theorem xy_add (s : Bool) (x y a b : Int) : add (xy s x y) (xy s a b) = xy s (x+a) (y+b) := by
  cases s <;> rfl
theorem xy_nonneg (s : Bool) {x y : Int} (hx : 0≤x) (hy : 0≤y) : nonneg (xy s x y) := by
  cases s <;> exact ⟨by assumption,by assumption⟩
theorem coord_nonneg (s : Bool) (v : Vec) (h : nonneg v) : 0≤locked s v ∧ 0≤free s v := by
  cases s with | false => exact ⟨h.2,h.1⟩ | true => exact h

def pack (p : Fin N) (x : Fin D) : Fin (N*D) :=
  ⟨x.val + p.val*D,by
    have a := x.isLt
    have b := Nat.mul_le_mul_right D (show p.val+1≤N from p.isLt)
    rw [Nat.succ_mul] at b; omega⟩

def state (h : 0<D) (i : Fin (N*D)) : Fin N :=
  ⟨i.val/D,(Nat.div_lt_iff_lt_mul h).mpr i.isLt⟩
def coord (i : Fin (N*D)) : Int := (i.val%D : Nat)

@[simp] theorem state_pack (h : 0<D) (p : Fin N) (x : Fin D) : state h (pack p x)=p := by
  apply Fin.ext; simp [state,pack,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt x.isLt]

@[simp] theorem coord_pack (p : Fin N) (x : Fin D) : coord (pack p x)=x.val := by
  simp [coord,pack,Nat.mod_eq_of_lt x.isLt]

def GStrip (G : Plane.Graph (Fin N)) (hd : 0<D) (s : Bool) : Height.Graph (Fin (N*D)) :=
  fun p a q => G (state hd p) (xy s (coord q-coord p) a) (state hd q)

variable {G : Plane.Graph (Fin N)} {D : Nat}

def project {hd : 0<D} {s : Bool} {p q : Fin (N*D)} :
    Trail (GStrip G hd s) p q → Path G (state hd p) (state hd q)
  | .nil _ => .nil _
  | .cons (p:=p) (r:=r) a e t => .cons (xy s (coord r-coord p) a) e (project t)

theorem project_length {hd : 0<D} {s : Bool} (t : Trail (GStrip G hd s) p q) :
    (project t).word.length=t.word.length := by
  induction t with
  | nil => rfl
  | cons a e t ih => simp [project,Path.word,Trail.word,ih]

theorem project_exec {hd : 0<D} {s : Bool} (t : Trail (GStrip G hd s) p q) (y : Int)
    (legal : Legal y t.word) :
    Executes (xy s (coord p) y) (project t).word (xy s (coord q) (y+t.word.sum)) := by
  induction t generalizing y with
  | nil p =>
    simp only [Trail.word,List.sum_nil,Int.add_zero]
    exact .nil (xy_nonneg _ (Int.natCast_nonneg _) legal)
  | @cons p r q a edge t ih =>
    have hx : 0 ≤ coord p := Int.natCast_nonneg _
    apply Executes.cons (xy_nonneg _ hx legal.1)
    rw [xy_add,show coord p+(coord r-coord p)=coord r by omega]
    simpa [Trail.word,Int.add_assoc] using ih (y+a) legal.2

theorem project_append {hd : 0<D} {s : Bool} (t : Trail (GStrip G hd s) p r)
    (v : Trail (GStrip G hd s) r q) : (project (t.append v)).word =
      (project t).word++(project v).word := by
  induction t with
  | nil => rfl
  | cons a e t ih => simp [Trail.append,project,Path.word,ih]

theorem project_repeat {hd : 0<D} {s : Bool} (t : Trail (GStrip G hd s) p p) (k : Nat) :
    (project (ScalarFlat.Trail.repeat t k)).word = Repeats (project t).word k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ScalarFlat.Trail.repeat,project_append,Repeats,ih]

/-- Feasible one-star witnesses in the packed scalar graph yield the same
star, written length, and repetition count on original planar edges. -/
theorem restore {hd : 0<D} {s : Bool} {p q : Fin (N*D)}
    (v : ScalarFlat.Scheme (GStrip G hd s) p q) (k : Nat)
    (ok : Legal y (v.pre.word ++ copies v.loop.word k ++ v.post.word))
    (e : y+(v.pre.word ++ copies v.loop.word k ++ v.post.word).sum = z) :
    Plane.Scheme G (state hd p,xy s (coord p) y) (state hd q,xy s (coord q) z) 1 v.length
      (v.pre.word.length+k*v.loop.word.length+v.post.word.length) := by
  have pieces := (legal_append _ _ _).mp ok
  have front := (legal_append _ _ _).mp pieces.1
  have pre := Plane.Scheme.fixed (project v.pre) (project_exec _ y front.1)
  let t := ScalarFlat.Trail.repeat v.loop k
  have lp : t.word=copies v.loop.word k := ScalarFlat.Trail.repeat_word _ _
  have run := project_exec t (y+v.pre.word.sum) (lp ▸ front.2)
  rw [project_repeat,lp] at run
  have loop := Plane.Scheme.star (project v.loop) k run
  have post := Plane.Scheme.fixed (project v.post) (project_exec _ _ pieces.2)
  rw [List.sum_append,← Int.add_assoc] at post
  have both := (pre.append loop).append post
  have last : y+v.pre.word.sum+(copies v.loop.word k).sum+v.post.word.sum=z := by
    simpa [List.sum_append,Int.add_assoc] using e
  simpa [project_length,ScalarFlat.Scheme.length,last] using both

/-- Every configuration on the path is in the designated finite strip. -/
def Confined (s : Bool) (D : Nat) (t : Path (Step G) p q) : Prop :=
  ∀ z ∈ t.sources ++ [q], 0≤locked s z.2 ∧ locked s z.2<(D:Int)

private def tag (s : Bool) (p : Config (Fin N)) (h : 0≤locked s p.2 ∧ locked s p.2<(D:Int)) :
    Fin (N*D) := pack p.1 ⟨(locked s p.2).toNat,by omega⟩

private theorem tagCoord (s : Bool) (p : Config (Fin N)) (h : 0≤locked s p.2 ∧ locked s p.2<(D:Int)) :
    coord (tag s p h) = locked s p.2 := by simp [tag,Int.toNat_of_nonneg h.1]

private theorem scalarize (s : Bool) (hd : 0<D) (t : Path (Step G) p q) (ok : Confined s D t)
    (hp : 0≤locked s p.2 ∧ locked s p.2<(D:Int)) (hq : 0≤locked s q.2 ∧ locked s q.2<(D:Int))
    (legal : nonneg p.2) :
    ∃ v : Trail (GStrip G hd s) (tag s p hp) (tag s q hq), Legal (free s p.2) v.word ∧
      free s p.2+v.word.sum=free s q.2 := by
  induction t with
  | nil p => exact ⟨.nil _,(coord_nonneg s p.2 legal).2,by simp [Trail.word]⟩
  | @cons p r q a edge t ih =>
    have ot : Confined s D t := by
      intro c hc; exact ok c (List.mem_cons_of_mem _ hc)
    have rt : 0≤locked s r.2 ∧ locked s r.2<(D:Int) := by
      apply ot
      cases t <;> simp [Path.sources]
    obtain ⟨v,vl,ve⟩ := ih ot rt hq edge.2.2.2
    have jump : xy s (locked s r.2 - locked s p.2) (free s a) = a := by
      rw [edge.2.1]; cases s <;> simp [xy,locked,free,add] <;> apply Prod.ext <;> simp <;> omega
    have e' : GStrip G hd s (tag s p hp) (free s a) (tag s r rt) := by
      simp only [GStrip,tagCoord,jump]; simpa [tag] using edge.1
    have eq : free s p.2 + free s a = free s r.2 := by rw [edge.2.1]; cases s <;> rfl
    refine ⟨.cons (free s a) e' v,⟨(coord_nonneg s p.2 legal).2,eq ▸ vl⟩,?_⟩
    change free s p.2+(free s a+v.word.sum)=_
    rw [← Int.add_assoc,eq,ve]

def Bounded (G : Plane.Graph Q) (W : Nat) := ∀ p a q, G p a q →
  -(W:Int)≤a.1 ∧ a.1≤W ∧ -(W:Int)≤a.2 ∧ a.2≤W

theorem strip {p q : Config (Fin N)} (s : Bool) (hd : 0<D) (W H : Nat) (bd : Bounded G W)
    (t : Path (Step G) p q) (ok : Confined s D t) (legal : nonneg p.2) :
    ∃ l a, Plane.Scheme G p q 1 l a ∧ l≤ScalarFlat.bound (N*D) W ∧
      ((free s p.2≤H ∧ free s q.2≤H) →
        a ≤ l+(2*H+l*W)*l) := by
  have hp : 0≤locked s p.2 ∧ locked s p.2<(D:Int) := by
    apply ok; cases t <;> simp [Path.sources]
  have hq := ok q (by simp)
  obtain ⟨v,vl,ve⟩ := scalarize s hd t ok hp hq legal
  have reach : ScalarFlat.Reachable (GStrip G hd s) (tag s p hp) (free s p.2) (tag s q hq) (free s q.2) := by
    simpa [ScalarFlat.Reachable,ve] using ScalarFlat.realizes v _ vl
  have scalarBound : ∀ p a q, GStrip G hd s p a q → -(W:Int)≤a ∧ a≤W := by
    intro p a q e; have h := bd _ _ _ e; cases s <;> simp [xy] at h <;> omega
  obtain ⟨F,cap,cover⟩ := ScalarFlat.finite_scalar_flat W scalarBound (tag s p hp) (tag s q hq)
  obtain ⟨plan,mem,joins⟩ := (cover _ _).mp reach
  have lower := (coord_nonneg s p.2 legal).2
  have upper : 0≤free s q.2 := by have := legal_end vl; omega
  have choice : ∃ k, (free s p.2≤H ∧ free s q.2≤H → k≤2*H+plan.length*W) ∧
    Legal (free s p.2) (plan.pre.word++copies plan.loop.word k++plan.post.word) ∧
    free s p.2+(plan.pre.word++copies plan.loop.word k++plan.post.word).sum=free s q.2 := by
    by_cases endpoints : free s p.2≤H ∧ free s q.2≤H
    · obtain ⟨k,h,a,b⟩ := ScalarFlat.bounded_multiplicity plan W H scalarBound lower upper endpoints.1 endpoints.2 joins
      exact ⟨k,fun _ => h,a,b⟩
    · obtain ⟨k,a,b⟩ := joins; exact ⟨k,fun h => False.elim (endpoints h),a,b⟩
  obtain ⟨k,lk,a,b⟩ := choice
  have result := restore plan k a b
  simp only [tagCoord,xy_self] at result
  simp only [tag,state_pack] at result
  refine ⟨_,_,result,cap plan mem,?_⟩
  intro h
  have bl : plan.loop.word.length ≤ plan.length := by unfold ScalarFlat.Scheme.length; omega
  have len := Nat.mul_le_mul (lk h) bl
  have reorder (i j k a : Nat) : i+a+k ≤ i+j+k+a := by omega
  calc
    _ ≤ plan.length+k*plan.loop.word.length :=
      reorder plan.pre.word.length plan.loop.word.length plan.post.word.length _
    _ ≤ _ := Nat.add_le_add_left len _

end Planar.Paths.Strip
