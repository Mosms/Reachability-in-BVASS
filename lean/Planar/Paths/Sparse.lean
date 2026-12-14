import Planar.Paths.Rays
import Planar.Paths.Height

namespace Planar.Paths.Sparse
open Rays

abbrev Entry := Vec × Nat
def total : List Entry → Vec
  | [] => (0,0)
  | (u,n)::xs => plus (scale n u) (total xs)

theorem total_append (xs ys : List Entry) : total (xs++ys)=plus (total xs) (total ys) := by
  induction xs with
  | nil => simp [total,plus]
  | cons x xs ih => rcases x with ⟨u,n⟩; simp [total,ih,plus,Int.add_assoc]

inductive Least : List Entry → Prop where
  | nil : Least []
  | cons : (∀ k ys, ys.map Prod.fst=xs.map Prod.fst →
      total ((u,k)::ys)=total ((u,n)::xs) → n≤k) → Least xs → Least ((u,n)::xs)

/-- Lexicographic minimization at a fixed finite list of displacement types. -/
theorem minimize (vs : List Vec) (xs : List Entry) (shape : xs.map Prod.fst=vs) :
    ∃ ys, ys.map Prod.fst=vs ∧ total ys=total xs ∧ Least ys := by
  induction vs generalizing xs with
  | nil => cases xs with | nil => exact ⟨[],rfl,rfl,.nil⟩ | cons => simp at shape
  | cons v vs ih =>
    cases xs with
    | nil => simp at shape
    | cons x xs =>
      obtain ⟨u,n⟩ := x
      simp only [List.map_cons,List.cons.injEq] at shape
      obtain ⟨rfl,sh⟩ := shape
      let P (j : Nat) := ∃ ys : List Entry, ys.map Prod.fst=vs ∧ total ((u,j)::ys)=total ((u,n)::xs)
      obtain ⟨k,_,⟨zs,zshape,zt⟩,low⟩ := Height.first_true P (N:=n) ⟨xs,sh,rfl⟩
      obtain ⟨ys,yshape,yt,ymin⟩ := ih zs zshape
      have final : total ((u,k)::ys)=total ((u,n)::xs) := by simpa [total,yt] using zt
      refine ⟨(u,k)::ys,by simp [yshape],final,.cons ?_ ymin⟩
      intro j us s e
      by_cases order : k≤j
      · exact order
      · exact False.elim (low j (by omega) ⟨us,s.trans yshape,e.trans final⟩)

private theorem change_one (xs : List Entry) (v : Vec) (n : Nat) (mem : (v,n)∈xs)
    (c : Int) (enough : c≤(n:Int)) :
    ∃ ys, ys.map Prod.fst=xs.map Prod.fst ∧ total xs=plus (total ys) (scale c v) ∧
      ∀ e∈xs, e.1≠v → e∈ys := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
  let k := ((n:Int)-c).toNat
  have kk : (k:Int)=(n:Int)-c := Int.toNat_of_nonneg (by omega)
  refine ⟨l++(v,k)::r,by simp [eq],?_,?_⟩
  · rw [eq,total_append,total_append]
    apply Prod.ext <;> simp [total,plus,scale,kk] <;> grind
  · intro e he ne; rw [eq] at he; simp only [List.mem_append,List.mem_cons] at he ⊢
    rcases he with h|rfl|h
    · exact .inl h
    · exact False.elim (ne rfl)
    · exact .inr (.inr h)

def norm (J : Nat) (u : Vec) := u.1.natAbs≤J ∧ u.2.natAbs≤J
def thresh (J : Nat) := 2*J*J+1
def frequent (J : Nat) (xs : List Entry) := xs.filter fun e => decide (thresh J≤e.2)

inductive Independent : List Entry → Prop where
  | nil : Independent []
  | one : Independent [x]
  | two : det x.1 y.1 ≠ 0 → Independent [x,y]

private theorem orient {a b c : Int} {u v w : Vec} (a0 : a≠0)
    (eq : plus (combine a b u v) (scale c w)=(0,0)) :
    ∃ A B C : Int, 0<A ∧ A.natAbs=a.natAbs ∧ B.natAbs=b.natAbs ∧ C.natAbs=c.natAbs ∧
      plus (combine A B u v) (scale C w)=(0,0) := by
  by_cases h : 0<a
  · exact ⟨a,b,c,h,rfl,rfl,rfl,eq⟩
  · refine ⟨-a,-b,-c,by omega,by simp,by simp,by simp,?_⟩
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    simp only [plus,combine,scale] at h₁ h₂
    apply Prod.ext <;> simp [plus,combine,scale] <;> grind

private theorem pair_relation (u v : Vec) (v0 : v≠(0,0)) (col : det u v=0) (J : Nat)
    (hu : norm J u) (hv : norm J v) :
    ∃ a b : Int, 0<a ∧ a.natAbs≤J ∧ b.natAbs≤J ∧ combine a b u v=(0,0) := by
  have raw : ∃ a b : Int, a≠0 ∧ a.natAbs≤J ∧ b.natAbs≤J ∧ combine a b u v=(0,0) := by
    by_cases x : v.1≠0
    · refine ⟨v.1,-u.1,x,hv.1,by simpa using hu.1,?_⟩
      apply Prod.ext <;> simp [combine] <;> dsimp [det] at col <;> grind
    · have y : v.2 ≠ 0 := by intro z; apply v0; apply Prod.ext <;> simp_all
      refine ⟨v.2,-u.2,y,hv.2,by simpa using hu.2,?_⟩
      apply Prod.ext <;> simp [combine] <;> dsimp [det] at col <;> grind
  obtain ⟨a,b,a0,ha,hb,h⟩ := raw
  have e : plus (combine a b u v) (scale 0 (0,0))=(0,0) := by simp [h,plus,scale]
  obtain ⟨A,B,C,p,A',B',_,o⟩ := orient a0 e
  refine ⟨A,B,p,A' ▸ ha,B' ▸ hb,?_⟩
  apply Prod.ext
  · simpa [plus,scale] using congrArg Prod.fst o
  · simpa [plus,scale] using congrArg Prod.snd o

private theorem no_pair {xs : List Entry} {u v : Vec} {n m : Nat}
    (least : Least ((u,n)::xs)) (mem : (v,m)∈xs)
    {a b : Int} (pos : 0<a) (aN : a≤n) (bN : b≤m) (eq : combine a b u v=(0,0)) : False := by
  obtain ⟨ys,shape,sum,_⟩ := change_one xs v m mem b bN
  let k := ((n:Int)-a).toNat
  have kk : (k:Int)=(n:Int)-a := Int.toNat_of_nonneg (by omega)
  have newSum : total ((u,k)::ys)=total ((u,n)::xs) := by
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    simp only [combine] at x y
    rw [total,total,sum]
    apply Prod.ext <;> simp [plus,scale,kk] <;> grind
  cases least with
  | cons minimum _ => have := minimum k ys shape newSum; omega

private theorem no_triple {xs : List Entry} {u v w : Vec} {n m l : Nat}
    (least : Least ((u,n)::xs)) (vm : (v,m)∈xs) (wm : (w,l)∈xs) (ne : w≠v)
    {a b c : Int} (pos : 0<a) (aN : a≤n) (bN : b≤m) (cN : c≤l)
    (eq : plus (combine a b u v) (scale c w)=(0,0)) : False := by
  obtain ⟨ys,shape,sum,keep⟩ := change_one xs v m vm b bN
  obtain ⟨zs,zshape,zsum,_⟩ := change_one ys w l (keep (w,l) wm ne) c cN
  let k := ((n:Int)-a).toNat
  have kk : (k:Int)=(n:Int)-a := Int.toNat_of_nonneg (by omega)
  have newSum : total ((u,k)::zs)=total ((u,n)::xs) := by
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    simp only [combine,plus,scale] at x y
    rw [total,total,sum,zsum]
    apply Prod.ext <;> simp [plus,scale,kk] <;> grind
  cases least with
  | cons minimum _ => have := minimum k zs (zshape.trans shape) newSum; omega

theorem sparsity (J : Nat) (Jp : 0<J) (xs : List Entry) (least : Least xs)
    (bound : ∀ e∈xs, norm J e.1 ∧ e.1≠(0,0)) : Independent (frequent J xs) := by
  induction least with
  | nil => exact .nil
  | @cons u n xs min tail ih =>
    have normU := (bound (u,n) (by simp)).1
    have good (e) (he : e∈xs) := bound e (by simp [he])
    have it := ih good
    by_cases h : thresh J≤n
    · rw [frequent,List.filter_cons_of_pos (by simpa using h)]
      have entry {v : Entry} (m : v∈frequent J xs) : v∈xs ∧ thresh J≤v.2 := by
        simpa [frequent] using List.mem_filter.mp m
      have Jle : J≤2*J*J := by
        have := Nat.mul_le_mul_right J (show 1≤2*J by omega); omega
      have large {c : Int} {m : Nat} (cb : c.natAbs ≤ 2*J*J) (en : thresh J≤m) : c ≤ (m:Int) := by
        have := Int.le_natAbs (a:=c); unfold thresh at en; omega
      generalize eq : frequent J xs = vs at it
      change Independent ((u,n)::frequent J xs); rw [eq]
      cases it with
      | nil => exact .one
      | @one e =>
        obtain ⟨v,m⟩ := e
        obtain ⟨here,en⟩ := entry (v:=(v,m)) (by simp [eq])
        apply Independent.two
        intro col
        obtain ⟨a,b,pos,A,B,zero⟩ := pair_relation u v (good _ here).2 col J normU (good _ here).1
        exact no_pair (.cons min tail) here pos (large (Nat.le_trans A Jle) h)
          (large (Nat.le_trans B Jle) en) zero
      | @two e f independent =>
        obtain ⟨v,m⟩ := e; obtain ⟨w,l⟩ := f
        obtain ⟨vm,ve⟩ := entry (v:=(v,m)) (by simp [eq])
        obtain ⟨wm,we⟩ := entry (v:=(w,l)) (by simp [eq])
        have V := (good _ vm).1; have Z := (good _ wm).1
        have d {x y : Vec} (hx : norm J x) (hy : norm J y) : (det x y).natAbs≤2*J*J :=
          det_bound hx.1 hx.2 hy.1 hy.2
        have ne : w≠v := by intro e; subst w; apply independent; dsimp [det]; grind
        obtain ⟨a,b,c,p,A,B,C,Zeq⟩ := orient independent (circuit u v w)
        exact False.elim (no_triple (.cons min tail) vm wm ne p
          (large (A ▸ d V Z) h) (large (B ▸ d Z normU) ve) (large (C ▸ d normU V) we) Zeq)
    · simpa [frequent,h] using it

end Planar.Paths.Sparse
