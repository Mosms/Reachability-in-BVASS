import BoxCut
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}


variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}

def charge (a : Effect d) : Effect (d+1) := Fin.cases 1 a
def meter (V : OrdinaryVASS d) : OrdinaryVASS (d+1) :=
  ⟨V.states,V.edges.map fun e => ⟨e.source,e.target,charge e.update⟩⟩
def record (n : Nat) (x : Vec d) : Vec (d+1) := Fin.cases n x

theorem meter_size (v : PlaneRank.size V ≤ s) (l : d ≤ s) :
    PlaneRank.size (meter V) ≤ s+s+(1+s*((s+1)*(s+1))) := by
  have g := (PlaneRank.room (V := V)).mag
  have t : ((meter V).edges.map fun e => edgeMagnitude e.update).sum ≤
      (meter V).edges.length*((s+1)*(s+1)) := by
    apply PlaneRank.sum_map
    intro e m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
    apply Nat.le_trans (edge_upper _ (M := s+1) ?_) (Nat.mul_le_mul_right _ (Nat.succ_le_succ l))
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [charge]
    simpa [charge] using Nat.le_succ_of_le (Nat.le_trans (edge_abs_le _ j) (Nat.le_trans (g _ b) v))
  have len : (meter V).edges.length ≤ s := by
    simp [meter]; unfold PlaneRank.size at v; omega
  apply Nat.add_le_add _ (Nat.add_le_add_left (Nat.le_trans t (Nat.mul_le_mul_right _ len)) 1)
  exact Nat.add_le_add (Nat.le_trans (PlaneRank.room (V := V)).states v) len

theorem meter_forward (r : Path V.graph p x q y) (n : Nat) :
    ∃ m, Path (meter V).graph p (record n x) q (record m y) := by
  induction r generalizing n with
  | nil => exact ⟨n,.nil⟩
  | cons e _ ih =>
    obtain ⟨a,X,z,h,b,f⟩ := e
    obtain ⟨u,m,g⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    change z = zero _ at b; subst z
    obtain ⟨k,t⟩ := ih (n+1)
    refine ⟨k,.cons ⟨charge a,_,zero _,List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩,rfl,?_⟩ t⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [record,charge,zero]
    simpa [record,charge,zero] using f i

theorem meter_back {a b : Vec (d+1)} (r : Path (meter V).graph p a q b)
    (size : PlaneRank.size V ≤ s) (start : ∀ i : Fin d, a i.succ ≤ n + a 0*s) :
    a 0 ≤ b 0 ∧ Inside (n+b 0*s) V.graph p (fun i => a i.succ) q (fun i => b i.succ) := by
  induction r with
  | nil => exact ⟨Nat.le_refl _,.nil (norm_upper _ start)⟩
  | @cons p r a c q b e _ ih =>
    obtain ⟨u,X,z,h,g,f⟩ := e
    obtain ⟨e,m,l⟩ := List.mem_map.mp h
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨eq,rfl⟩ := Prod.mk.inj l
    obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
    change z = zero _ at g; subst z
    have inc : c 0 = a 0 + 1 := by have t := f 0; simp [charge,zero] at t; omega
    have move (i : Fin d) : (c i.succ : Int) = (a i.succ : Int)+w.update i := by
      simpa [charge,zero] using f i.succ
    have lim (i : Fin d) : c i.succ ≤ n+c 0*s := by
      have mag := Nat.le_trans (edge_abs_le _ i) (Nat.le_trans (PlaneRank.room.mag _ t) size)
      have := start i; have := move i; rw [inc,Nat.succ_mul]; omega
    obtain ⟨le,step⟩ := ih lim
    refine ⟨by omega,?_⟩
    refine .cons ?_ ⟨_,_,zero d,List.mem_map.mpr ⟨w,t,rfl⟩,rfl,fun i => by simp [zero,move]⟩ step
    exact norm_upper _ fun j => Nat.le_trans (start j)
      (Nat.add_le_add_left (Nat.mul_le_mul_right s (by omega)) n)

end AckermannBVASS.ClockTM
