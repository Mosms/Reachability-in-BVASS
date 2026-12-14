import Planar.Paths.RayWords

namespace Planar.Paths.IntegerLoops
open Plane Contraction IntegerBase CycleBasis RayWords Rays

variable {G : Plane.Graph (Fin N)}

def starLength (cs : List (Loop G × Nat)) := (cs.map fun e => e.1.path.word.length).sum
def signedOK (sx sy : Bool) (v : Plane.Vec) := 0≤Cone.signed sx v.1 ∧ 0≤Cone.signed sy v.2

structure Prepared (t : Path G p p) (W : Nat) where
  fixed : Path G p p
  stars : List (Loop G × Nat)
  sx : Bool
  sy : Bool
  number : stars.length≤2
  written : fixed.word.length+starLength stars≤totalBound N W
  net : effect t.word=plus (effect fixed.word) (Sparse.total (entries stars))
  lawful : ∀ e∈stars, visits fixed e.1.base ∧ label e.1≠(0,0) ∧ signedOK sx sy (label e.1)

private theorem orientation (v : Plane.Vec) :
    ∃ sx sy, signedOK sx sy v := by
  refine ⟨decide (0≤v.1),decide (0≤v.2),?_⟩
  unfold signedOK Cone.signed
  constructor <;> split <;> simp_all <;> omega

private theorem few (t base : Path G p p) (cs : List (Loop G × Nat)) (W : Nat)
    (n : cs.length≤1) (bl : base.word.length≤baseBound N W)
    (bal : effect t.word=plus (effect base.word) (Sparse.total (entries cs)))
    (all : ∀ e∈cs, visits base e.1.base ∧ e.1.path.word.length≤N ∧ label e.1≠(0,0)) :
    Nonempty (Prepared t W) := by
  have K : baseBound N W≤fixedBound N W := by unfold fixedBound; omega
  have L : N≤starBound N W := by unfold starBound; omega
  cases cs with
  | nil => exact ⟨⟨base,[],true,true,by simp,by simp [starLength,totalBound]; omega,bal,by simp⟩⟩
  | cons e tail =>
    cases tail with
    | cons => simp at n
    | nil =>
      have ⟨visit,length,ne⟩ := all e (by simp)
      obtain ⟨sx,sy,sign⟩ := orientation (label e.1)
      exact ⟨⟨base,[e],sx,sy,by simp,by simp [starLength,totalBound]; omega,
        bal,by simpa using And.intro visit (And.intro ne sign)⟩⟩

private theorem scale_good (h : 0<c) (g : Cone.Good v) : Cone.Good (scale c v) := by
  have p := Int.mul_pos h g.2.2
  rw [Int.mul_add] at p
  exact ⟨Int.mul_nonneg (Int.le_of_lt h) g.1,Int.mul_nonneg (Int.le_of_lt h) g.2.1,p⟩

private theorem det_left (c : Int) (u v : Plane.Vec) : det (scale c u) v = c*det u v := by
  dsimp [det,scale]; grind
private theorem det_right (c : Int) (u v : Plane.Vec) : det u (scale c v) = c*det u v := by
  dsimp [det,scale]; grind

private theorem nonzero_image {u v r : Plane.Vec} (ne : det u v≠0) (g : Cone.Good r) :
    combine r.1 r.2 u v≠(0,0) := by
  intro eq
  have a := congrArg (fun z => det z v) eq
  have b := congrArg (det u) eq
  have h₁ : r.1*det u v=0 := by dsimp [det,combine] at *; grind
  have h₂ : r.2*det u v=0 := by dsimp [det,combine] at *; grind
  have x := (Int.mul_eq_zero.mp h₁).resolve_right ne
  have y := (Int.mul_eq_zero.mp h₂).resolve_right ne
  have := g.2.2; omega

private theorem scaled_sign {sx sy : Bool} (c : Int) (non : 0≤c) {u v r : Plane.Vec}
    (h : signedOK sx sy (combine r.1 r.2 u v)) :
    signedOK sx sy (combine (c*r.1) (c*r.2) u v) := by
  have lift (b : Bool) (a z : Int) (ok : 0≤Cone.signed b (r.1*a+r.2*z)) :
      0≤Cone.signed b (c*r.1*a+c*r.2*z) := by
    have := Int.mul_nonneg non ok
    cases b <;> dsimp [Cone.signed] at * <;> grind
  exact ⟨lift sx _ _ h.1,lift sy _ _ h.2⟩

private theorem pair (t base : Path G p p) (u v : Loop G) (a b W : Nat) (bd : Strip.Bounded G W)
    (bl : base.word.length≤baseBound N W) (U : visits base u.base) (V : visits base v.base)
    (ul : u.path.word.length≤N) (vl : v.path.word.length≤N)
    (un : Sparse.norm (N*W) (label u)) (vn : Sparse.norm (N*W) (label v))
    (ind : det (label u) (label v)≠0) (hj : 0<N*W) (ap : 0<a) (bp : 0<b)
    (bal : effect t.word=plus (effect base.word) (combine a b (label u) (label v))) :
    Nonempty (Prepared t W) := by
  let k : Plane.Vec := (a,b)
  have kg : Cone.Good k := ⟨by dsimp [k]; omega,by dsimp [k]; omega,by dsimp [k]; omega⟩
  obtain ⟨sx,sy,l,h,L,H,lk,kh,quadrant⟩ := Cone.enclosing (k:=k) hj
    (by dsimp [k]; omega) (by dsimp [k]; omega) un.1 un.2 vn.1 vn.2
  obtain ⟨A⟩ := generator base u v W bd bl U V ul vl un vn ind l L
  obtain ⟨B⟩ := generator base u v W bd bl U V ul vl un vn ind h H
  let dl := scale (A.factor:Int) l
  let dh := scale (B.factor:Int) h
  have gl : Cone.Good dl := scale_good (by exact_mod_cast A.positive) L.1
  have gh : Cone.Good dh := scale_good (by exact_mod_cast B.positive) H.1
  have l' : Cone.Before dl k := by
    change 0≤det (scale _ _) _; rw [det_left]; exact Int.mul_nonneg (Int.natCast_nonneg _) lk
  have h' : Cone.Before k dh := by
    change 0≤det _ (scale _ _); rw [det_right]; exact Int.mul_nonneg (Int.natCast_nonneg _) kh
  obtain ⟨n,m,x,y,xb,yb,round⟩ := Cone.round_rays dl dh k gl gh kg l' h'
  have cap {r : Int} {c : Nat} (R : r≤(N*W : Nat)) (hc : c≤H0 N W) :
      (c:Int)*r ≤ (rayMax N W : Int) := by
    have h₁ := Int.mul_le_mul_of_nonneg_left R (Int.natCast_nonneg c)
    have h₂ := Nat.mul_le_mul_right (N*W) hc
    unfold rayMax; omega
  have ex : x≤2*rayMax N W := by
    have i:=cap L.2.1 A.bounded; have j:=cap H.2.1 B.bounded
    change _≤(A.factor:Int)*l.1+(B.factor:Int)*h.1 at xb; omega
  have ey : y≤2*rayMax N W := by
    have i:=cap L.2.2.1 A.bounded; have j:=cap H.2.2.1 B.bounded
    change _≤(A.factor:Int)*l.2+(B.factor:Int)*h.2 at yb; omega
  obtain ⟨fixed,size,fnet,kept⟩ := insert_pair base u v x y U V
  have ui := Nat.mul_le_mul ex ul
  have vj := Nat.mul_le_mul ey vl
  have fs : fixed.word.length≤fixedBound N W := by
    unfold fixedBound; rw [show 4*rayMax N W*N=2*rayMax N W*N+2*rayMax N W*N by grind]; omega
  have lh := Cone.before_trans L.1 kg H.1 lk kh
  have law {r : Plane.Vec} (R : Cone.Small (N*W) r) (gen : Generator G p base u v r W)
      (sign : signedOK sx sy (combine r.1 r.2 (label u) (label v))) :
      visits fixed gen.cycle.base ∧ label gen.cycle≠(0,0) ∧ signedOK sx sy (label gen.cycle) := by
    have good := scale_good (show 0<(gen.factor:Int) by exact_mod_cast gen.positive) R.1
    refine ⟨kept _ gen.visit,?_,?_⟩
    · rw [gen.exactEffect]; exact nonzero_image ind good
    · rw [gen.exactEffect]; exact scaled_sign _ (Int.natCast_nonneg _) sign
  have la := law L A (quadrant l L.1 (Cone.before_refl _) lh)
  have lb := law H B (quadrant h H.1 lh (Cone.before_refl _))
  refine ⟨⟨fixed,[(A.cycle,n),(B.cycle,m)],sx,sy,by simp,?_,?_,?_⟩⟩
  · have ha:=A.length; have hb:=B.length; simp [starLength,totalBound]; omega
  · rw [bal,fnet]
    have ex := congrArg Prod.fst round
    have ey := congrArg Prod.snd round
    simp only [k,dl,dh,combine,plus,scale] at ex ey
    change plus _ (combine _ _ _ _) = plus _ (plus (scale n (label A.cycle)) (plus (scale m (label B.cycle)) (0,0)))
    rw [A.exactEffect,B.exactEffect]
    apply Prod.ext <;> simp [plus,combine,scale] <;> grind
  · intro e he; rcases List.mem_cons.mp he with rfl|hb
    · exact la
    · have := List.mem_singleton.mp hb; subst e; exact lb

/-- Two bounded stars realize the integer closed walk's exact displacement.
All star displacements are nonzero and have simultaneous coordinate signs. -/
theorem prepare (t : Path G p p) (W : Nat) (jp : 0<N*W) (bd : Strip.Bounded G W) :
    Nonempty (Prepared t W) := by
  obtain ⟨base,cs,bl,ind,net,ok⟩ := normalize t W jp bd
  have solo (xs : List (Loop G×Nat)) (h : xs.length≤1)
      (eq : Sparse.total (entries xs)=Sparse.total (entries cs))
      (sub : ∀ e∈xs, e∈cs) := few t base xs W h bl (by rwa [eq])
        (fun e he => ⟨(ok e (sub e he)).1,(ok e (sub e he)).2.1,(ok e (sub e he)).2.2.1⟩)
  cases cs with
  | nil => exact solo [] (by simp) rfl (by simp)
  | cons a tail =>
    cases tail with
    | nil => exact solo [a] (by simp) rfl (by simp)
    | cons b tail =>
      rcases a with ⟨u,i⟩; rcases b with ⟨v,j⟩
      cases tail with
      | cons => cases ind
      | nil =>
        have U:=ok (u,i) (by simp)
        have V:=ok (v,j) (by simp)
        by_cases iz : i=0
        · exact solo [(v,j)] (by simp) (by simp [entries,Sparse.total,iz,scale,plus]) (by simp)
        by_cases jz : j=0
        · exact solo [(u,i)] (by simp) (by simp [entries,Sparse.total,jz,scale,plus]) (by simp)
        have d : det (label u) (label v)≠0 := by cases ind with | two h => exact h
        exact pair t base u v i j W bd bl U.1 V.1 U.2.1 V.2.1 U.2.2.2 V.2.2.2 d jp (by omega)
          (by omega) (by simpa [entries,Sparse.total,plus,scale,combine] using net)

end Planar.Paths.IntegerLoops
