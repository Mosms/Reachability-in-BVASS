import Planar.Paths.IntegerBase
import Planar.Paths.Cone

namespace Planar.Paths.RayWords
open Plane Contraction CycleBasis IntegerBase Rays

variable {G : Plane.Graph (Fin N)}

def H0 (N W : Nat) := 1+2*(baseBound N W*W)*(N*W)
def rayMax (N W : Nat) := H0 N W*(N*W)
def starBound (N W : Nat) :=
  N+2*(N*W)*(N*W)*baseBound N W+2*(rayMax N W+H0 N W)*N
def fixedBound (N W : Nat) := baseBound N W+4*rayMax N W*N
def totalBound (N W : Nat) := fixedBound N W+2*starBound N W

theorem repeat_effect (t : Path G p p) (k : Nat) :
    effect (repeatTrail t k).word=scale k (effect t.word) := by
  induction k with
  | zero => simp [repeatTrail,Path.word,effect,coord,scale]
  | succ k ih =>
    simp [repeatTrail,Path.word_append,effect_append,ih,plus,scale,Int.add_mul,Int.add_comm]

theorem insert_pair (t : Path G p q) (u v : Loop G) (i j : Nat)
    (hu : visits t u.base) (hv : visits t v.base) :
    ∃ r : Path G p q, r.word.length=t.word.length+i*u.path.word.length+j*v.path.word.length ∧
      effect r.word=plus (effect t.word) (combine i j (label u) (label v)) ∧
      ∀ z, visits t z → visits r z := by
  obtain ⟨a,al,ae,ac⟩ := insert t u i hu
  obtain ⟨r,rl,re,rc⟩ := insert a v j (ac _ hv)
  refine ⟨r,by rw [rl,al],?_,fun z h => rc _ (ac z h)⟩
  apply Prod.ext <;> simp [effect,plus,combine,label,re,ae,Int.add_assoc]

structure Generator (G : Plane.Graph (Fin N)) (p : Fin N) (base : Path G p p)
    (u v : Loop G) (r : Plane.Vec) (W : Nat) where
  factor : Nat
  cycle : Loop G
  positive : 0<factor
  bounded : factor≤H0 N W
  visit : visits base cycle.base
  length : cycle.path.word.length≤starBound N W
  exactEffect : label cycle=combine (factor*r.1) (factor*r.2) (label u) (label v)

/-- A mixed coefficient ray is a genuine closed word at p, formed from a
determinant-many copies of the baseline and integer insertions. An axis ray
retains its simple cycle at its own visited base. -/
theorem generator (base : Path G p p) (u v : Loop G) (W : Nat) (bd : Strip.Bounded G W)
    (bl : base.word.length≤baseBound N W) (U : visits base u.base) (V : visits base v.base)
    (ul : u.path.word.length≤N) (vl : v.path.word.length≤N)
    (un : Sparse.norm (N*W) (label u)) (vn : Sparse.norm (N*W) (label v))
    (ind : det (label u) (label v)≠0)
    (r : Plane.Vec) (good : Cone.Small (N*W) r) : Nonempty (Generator G p base u v r W) := by
  have one : 1≤H0 N W := by unfold H0; omega
  have small : N≤starBound N W := by unfold starBound; omega
  by_cases a0 : r.1=0
  · have b := good.2.2.2.1 a0
    exact ⟨⟨1,v,by omega,one,V,Nat.le_trans vl small,by simp [combine,a0,b]⟩⟩
  by_cases b0 : r.2=0
  · have a := good.2.2.2.2 b0
    exact ⟨⟨1,u,by omega,one,U,Nat.le_trans ul small,by simp [combine,a,b0]⟩⟩
  have ax := good.1.1; have ay := good.1.2.1
  obtain ⟨h,i,j,hp,hb,ib,jb,eq⟩ := mixed_ray_bounded (label u) (label v) (effect base.word)
    r.1 r.2 (by omega) (by omega)
  have baseSmall := effect_bound base bd
  have bw := Nat.mul_le_mul_right W bl
  let J := N*W
  let C := baseBound N W*W
  have bx : (effect base.word).1.natAbs≤C := Nat.le_trans baseSmall.1 bw
  have by' : (effect base.word).2.natAbs≤C := Nat.le_trans baseSmall.2 bw
  have du := det_bound bx by' vn.1 vn.2
  have dv' := det_bound un.1 un.2 bx by'
  have dv : (det (label u) (effect base.word)).natAbs≤2*C*J := by
    simpa [J,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using dv'
  have hcap : h≤H0 N W := Nat.le_trans hb (Nat.add_le_add_left (Nat.max_le.mpr ⟨du,dv⟩) 1)
  have count {n : Nat} {a : Int} (atop : a≤J) (ncap : (n:Int)≤(h:Int)*a+h) :
      n≤rayMax N W+H0 N W := by
    have m := Int.mul_le_mul_of_nonneg_left atop (Int.natCast_nonneg h)
    have m' := Nat.mul_le_mul_right J hcap
    change n≤H0 N W*J+H0 N W; omega
  have ci := count good.2.1 ib
  have cj := count good.2.2.1 jb
  let delta := (det (label u) (label v)).natAbs
  let t := repeatTrail base delta
  have dp : 0<delta := Int.natAbs_pos.mpr ind
  have keep (z) (hz : visits base z) : visits t z := by
    change visits (repeatTrail base delta) z
    generalize ex : delta = k at dp ⊢
    cases k with
    | zero => omega
    | succ k => exact (joined ..).mpr (.inl hz)
  obtain ⟨w,len,net,_⟩ := insert_pair t u v i j (keep _ U) (keep _ V)
  have dc : delta ≤ 2*J*J := det_bound un.1 un.2 vn.1 vn.2
  have sizeT : t.word.length≤2*J*J*baseBound N W := by
    rw [show t.word=(Repeats base.word delta) from repeat_word ..,repeats_length]
    exact Nat.mul_le_mul dc bl
  have ui := Nat.mul_le_mul ci ul
  have vj := Nat.mul_le_mul cj vl
  have size : w.word.length≤starBound N W := by
    unfold starBound; rw [show 2*(rayMax N W+H0 N W)*N =
      (rayMax N W+H0 N W)*N+(rayMax N W+H0 N W)*N by grind]
    dsimp [J] at sizeT; omega
  refine ⟨⟨h,⟨p,w⟩,hp,hcap,starts _,size,?_⟩⟩
  change effect w.word=_
  rw [net,show effect t.word=scale (delta:Int) (effect base.word) from repeat_effect ..,eq]
  apply Prod.ext <;> simp [scale,combine] <;> grind

end Planar.Paths.RayWords
