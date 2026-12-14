import Planar.Paths.Rays

namespace Planar.Paths.Cone
open Rays

def Good (v : Vec) : Prop := 0≤v.1 ∧ 0≤v.2 ∧ 0<v.1+v.2
def Small (J : Nat) (v : Vec) : Prop := Good v ∧ v.1≤J ∧ v.2≤J ∧
  (v.1=0 → v.2=1) ∧ (v.2=0 → v.1=1)
def Before (u v : Vec) : Prop := 0≤det u v
def dot (u v : Vec) : Int := u.1*v.1+u.2*v.2

theorem before_refl (u : Vec) : Before u u := by dsimp [Before,det]; grind
theorem before_total (u v : Vec) : Before u v ∨ Before v u := by dsimp [Before,det]; grind
theorem before_trans {u v w : Vec} (gu : Good u) (gv : Good v) (gw : Good w)
    (uv : Before u v) (vw : Before v w) : Before u w := by
  have a := Int.mul_nonneg (Int.le_of_lt gu.2.2) vw
  have b := Int.mul_nonneg (Int.le_of_lt gw.2.2) uv
  have eq : (v.1+v.2)*det u w = (u.1+u.2)*det v w+(w.1+w.2)*det u v := by
    dsimp [det]; grind
  by_cases ok : Before u w
  · exact ok
  · have bad := Int.mul_neg_of_pos_of_neg gv.2.2 (show det u w<0 by unfold Before at ok; omega)
    omega

def e₁ : Vec := (1,0)
def e₂ : Vec := (0,1)

theorem axes (J : Nat) (h : 0<J) : Small J e₁ ∧ Small J e₂ := by
  simp [Small,Good,e₁,e₂]; omega
theorem bracket (g : Good k) : Before e₁ k ∧ Before k e₂ := by
  simpa [Before,det,e₁,e₂] using And.intro g.2.1 g.1

/-- The signed restriction of one physical coordinate is an interval in the
positive coefficient quadrant. Only its two integer row entries can introduce a new ray. -/
theorem row_interval (r k : Vec) (J : Nat) (hj : 0<J) (kx : 0<k.1) (ky : 0<k.2)
    (rx : r.1.natAbs≤J) (ry : r.2.natAbs≤J) (rk : 0≤dot r k) :
    ∃ l h : Vec, Small J l ∧ Small J h ∧ Before l k ∧ Before k h ∧
      ∀ z, Good z → Before l z → Before z h → 0≤dot r z := by
  have kg : Good k := ⟨by omega,by omega,by omega⟩
  obtain ⟨e₁s,e₂s⟩ := axes J hj
  obtain ⟨le,he⟩ := bracket kg
  have upx := Int.le_natAbs (a:=r.1)
  have upy := Int.le_natAbs (a:=r.2)
  have lowx := Int.le_natAbs (a:=-r.1)
  have lowy := Int.le_natAbs (a:=-r.2)
  rw [Int.natAbs_neg] at lowx lowy
  by_cases hx : r.1<0
  · have hy : 0<r.2 := by
      by_cases h : r.2≤0
      · have p := Int.mul_neg_of_neg_of_pos hx kx
        have q := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt ky)
        dsimp [dot] at rk; omega
      · omega
    let l : Vec := (r.2,-r.1)
    have same (z : Vec) : det l z=dot r z := by dsimp [l,det,dot]; grind
    refine ⟨l,e₂,?_,e₂s,by change 0≤det l k; rwa [same],he,?_⟩
    · dsimp [Small,Good,l]; omega
    · intro z _ v _; change 0≤det l z at v; rwa [same] at v
  · by_cases hy : r.2<0
    · have hx' : 0<r.1 := by
        by_cases h : r.1≤0
        · have p := Int.mul_neg_of_neg_of_pos hy ky
          have q := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt kx)
          dsimp [dot] at rk; omega
        · omega
      let h : Vec := (-r.2,r.1)
      have same (z : Vec) : det z h = dot r z := by dsimp [h,det,dot]; grind
      refine ⟨e₁,h,e₁s,?_,le,by change 0≤det k h; rwa [same],?_⟩
      · dsimp [Small,Good,h]; omega
      · intro z _ _ v; change 0≤det z h at v; rwa [same] at v
    · refine ⟨e₁,e₂,e₁s,e₂s,le,he,?_⟩
      intro z good _ _
      exact Int.add_nonneg (Int.mul_nonneg (by omega) good.1) (Int.mul_nonneg (by omega) good.2.1)

def signed (sg : Bool) (x : Int) : Int := if sg then x else -x
def oriented (r : Vec) (k : Vec) : Bool := decide (0≤dot r k)
def row (sg : Bool) (r : Vec) : Vec := (signed sg r.1,signed sg r.2)
theorem dot_row (sg : Bool) (r k : Vec) : dot (row sg r) k = signed sg (dot r k) := by
  cases sg <;> simp [dot,row,signed] <;> grind
theorem signed_target (r k : Vec) : 0≤dot (row (oriented r k) r) k := by
  rw [dot_row]; simp [oriented,signed]; split <;> omega
theorem signed_abs (sg : Bool) (i : Int) : (signed sg i).natAbs=i.natAbs := by cases sg <;> simp [signed]

theorem tighter {l h a b k : Vec} (L : Small J l) (H : Small J h)
    (A : Small J a) (B : Small J b)
    (lk : Before l k) (kh : Before k h) (ak : Before a k) (kb : Before k b) :
    ∃ l' h', Small J l' ∧ Small J h' ∧ Before l' k ∧ Before k h' ∧
      (Before l l' ∧ Before a l') ∧ (Before h' h ∧ Before h' b) := by
  have lo : ∃ z, Small J z ∧ Before z k ∧ Before l z ∧ Before a z := by
    rcases before_total l a with p|p
    · exact ⟨a,A,ak,p,before_refl _⟩
    · exact ⟨l,L,lk,before_refl _,p⟩
  have hi : ∃ z, Small J z ∧ Before k z ∧ Before z h ∧ Before z b := by
    rcases before_total b h with p|p
    · exact ⟨b,B,kb,p,before_refl _⟩
    · exact ⟨h,H,kh,before_refl _,p⟩
  obtain ⟨z,zs,zk,lz,az⟩ := lo
  obtain ⟨y,ys,ky,yh,yb⟩ := hi
  exact ⟨z,y,zs,ys,zk,ky,⟨lz,az⟩,yh,yb⟩

/-- Each boundary direction has coordinates at most J and is normalized on
coefficient axes. Its image is in the same signed quadrant as the target. -/
theorem enclosing {u v k : Vec} {J : Nat} (hj : 0<J) (kx : 0<k.1) (ky : 0<k.2)
    (ux : u.1.natAbs≤J) (uy : u.2.natAbs≤J) (vx : v.1.natAbs≤J) (vy : v.2.natAbs≤J) :
    ∃ (sx sy : Bool) (l h : Vec), Small J l ∧ Small J h ∧ Before l k ∧ Before k h ∧
      (∀ z, Good z → Before l z → Before z h →
        0≤signed sx (combine z.1 z.2 u v).1 ∧ 0≤signed sy (combine z.1 z.2 u v).2) := by
  let x : Vec := (u.1,v.1)
  let y : Vec := (u.2,v.2)
  let sx := oriented x k
  let sy := oriented y k
  obtain ⟨l,h,L,H,lk,kh,X⟩ := row_interval (row sx x) k J hj kx ky
    (by simpa [row,x,signed_abs] using ux) (by simpa [row,x,signed_abs] using vx) (signed_target _ _)
  obtain ⟨a,b,A,B,ak,kb,Y⟩ := row_interval (row sy y) k J hj kx ky
    (by simpa [row,y,signed_abs] using uy) (by simpa [row,y,signed_abs] using vy) (signed_target _ _)
  obtain ⟨m,n,M,N,mk,kn,⟨lm,am⟩,⟨nh,nb⟩⟩ := tighter L H A B lk kh ak kb
  refine ⟨sx,sy,m,n,M,N,mk,kn,?_⟩
  intro z gz mz zn
  have posX := X z gz (before_trans L.1 M.1 gz lm mz) (before_trans gz N.1 H.1 zn nh)
  have posY := Y z gz (before_trans A.1 M.1 gz am mz) (before_trans gz N.1 B.1 zn nb)
  rw [dot_row] at posX posY
  simpa [combine,x,y,dot,Int.mul_comm] using And.intro posX posY

private theorem round_component (d a b i j k : Int) (dp : 0<d) (ip : 0≤i) (jp : 0≤j)
    (eq : d*k=a*i+b*j) :
    0≤k-(a/d)*i-(b/d)*j ∧ k-(a/d)*i-(b/d)*j ≤ i+j := by
  let x := k-(a/d)*i-(b/d)*j
  have d₁ := Int.mul_ediv_add_emod a d
  have d₂ := Int.mul_ediv_add_emod b d
  have ex : d*x=(a%d)*i+(b%d)*j := by dsimp [x]; grind
  have a₀ := Int.emod_nonneg a (show d≠0 by omega)
  have b₀ := Int.emod_nonneg b (show d≠0 by omega)
  have a₁ := Int.emod_lt_of_pos a dp
  have b₁ := Int.emod_lt_of_pos b dp
  have lo := Int.add_nonneg (Int.mul_nonneg a₀ ip) (Int.mul_nonneg b₀ jp)
  have ui := Int.mul_nonneg (show 0≤d-a%d by omega) ip
  have uj := Int.mul_nonneg (show 0≤d-b%d by omega) jp
  change 0≤x ∧ x≤i+j
  constructor
  · by_cases h : 0≤x
    · exact h
    · have := Int.mul_neg_of_pos_of_neg dp (show x<0 by omega); omega
  · by_cases h : x≤i+j
    · exact h
    · have bad := Int.mul_pos dp (show 0<x-(i+j) by omega)
      grind

private theorem collinear_round (l k : Vec) (gl : Good l) (gk : Good k) (eq : det l k=0) :
    ∃ n : Nat, (0≤k.1-(n:Int)*l.1 ∧ k.1-(n:Int)*l.1≤l.1) ∧
      (0≤k.2-(n:Int)*l.2 ∧ k.2-(n:Int)*l.2≤l.2) := by
  have aux (i j c v : Int) (ip : 0<i) (jp : 0≤j) (cp : 0≤c) (e : i*v=c*j) :
      ∃ n : Nat, (0≤c-(n:Int)*i ∧ c-(n:Int)*i≤i) ∧
        (0≤v-(n:Int)*j ∧ v-(n:Int)*j≤j) := by
    have ii := round_component i c 0 i 0 c ip (Int.le_of_lt ip) (by omega) (by grind)
    have jj := round_component i c 0 j 0 v ip jp (by omega) (by grind)
    refine ⟨(c/i).toNat,?_⟩
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg cp (Int.le_of_lt ip))]
    simpa using And.intro ii jj
  by_cases x : 0<l.1
  · exact aux _ _ _ _ x gl.2.1 gk.1 (by dsimp [det] at eq; grind)
  · have y : 0<l.2 := by have := gl.2.2; omega
    obtain ⟨n,a,b⟩ := aux l.2 l.1 k.2 k.1 y gl.1 gk.2.1 (by dsimp [det] at eq; grind)
    exact ⟨n,b,a⟩

/-- Round the two coefficients down using only Euclidean division. Each
residual coordinate is bounded by the sum of the two generator coordinates.
Collinear generators, including a rational cone of dimension one, are allowed. -/
theorem round_rays (l h k : Vec) (gl : Good l) (gh : Good h) (gk : Good k)
    (lk : Before l k) (kh : Before k h) :
    ∃ (n m a b : Nat), (a:Int)≤l.1+h.1 ∧ (b:Int)≤l.2+h.2 ∧
      k=plus (combine n m l h) (a,b) := by
  have lh := before_trans gl gk gh lk kh
  have pack (n m : Nat) (x : 0≤k.1-(n:Int)*l.1-(m:Int)*h.1 ∧
      k.1-(n:Int)*l.1-(m:Int)*h.1≤l.1+h.1) (y : 0≤k.2-(n:Int)*l.2-(m:Int)*h.2 ∧
      k.2-(n:Int)*l.2-(m:Int)*h.2≤l.2+h.2) :
      ∃ a b : Nat, (a:Int)≤l.1+h.1 ∧ (b:Int)≤l.2+h.2 ∧ k=plus (combine n m l h) (a,b) := by
    refine ⟨(k.1-(n:Int)*l.1-(m:Int)*h.1).toNat,(k.2-(n:Int)*l.2-(m:Int)*h.2).toNat,?_⟩
    rw [Int.toNat_of_nonneg x.1,Int.toNat_of_nonneg y.1]
    exact ⟨x.2,y.2,by apply Prod.ext <;> simp [plus,combine] <;> omega⟩
  by_cases co : det l h=0
  · have eq : (k.1+k.2)*det l h = (h.1+h.2)*det l k + (l.1+l.2)*det k h := by
      dsimp [det]; grind
    have b := Int.mul_nonneg (Int.le_of_lt gl.2.2) kh
    have z : det l k=0 := by
      by_cases zero : det l k=0
      · exact zero
      · have a := Int.mul_pos gh.2.2 (show 0<det l k by unfold Before at lk; omega)
        rw [co,Int.mul_zero] at eq; omega
    obtain ⟨n,x,y⟩ := collinear_round l k gl gk z
    refine ⟨n,0,pack n 0 ?_ ?_⟩
    · simp; have := gh.1; omega
    · simp; have := gh.2.1; omega
  · have d : 0<det l h := by unfold Before at lh; omega
    let n := det k h/det l h
    let m := det l k/det l h
    have nn : 0≤n := Int.ediv_nonneg kh lh
    have mm : 0≤m := Int.ediv_nonneg lk lh
    have e := cramer l h k
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    have x := round_component _ _ _ _ _ _ d gl.1 gh.1 ex
    have y := round_component _ _ _ _ _ _ d gl.2.1 gh.2.1 ey
    exact ⟨n.toNat,m.toNat,pack _ _ (by simpa [Int.toNat_of_nonneg nn,Int.toNat_of_nonneg mm] using x)
      (by simpa [Int.toNat_of_nonneg nn,Int.toNat_of_nonneg mm] using y)⟩

end Planar.Paths.Cone
