import RayOrder

namespace AckermannBVASS.Dimension
open Charts Siblings Rank Rows Eliminate

variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (solve : Unary.Solver D d) {p : Fin q}

abbrev need := Directions.demand solve C.net C.tour (positive C.net)

def Good (p : Fin q) (x : Vec d) :=
  Cosets.member id H (C.net.base p) x ∧ Actual id T (need C solve) p x ∧ Fair H x

theorem eventual {a s : Vec d} (h : Good C solve p a) (hs : Strict H (intVec s)) :
    ∃ n, Reach (system T) p (add a (nsmul n s)) := by
  obtain ⟨⟨v,lat,eq⟩,hit,_⟩ := h
  have charge : Tail.coset T p H (intVec a) := by
    intro x hx
    have g := C.net.charges C.bin
      (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩) p x hx
    have e : addEffect (intVec a) (negEffect (intVec x)) =
        addEffect v (negEffect (addEffect (intVec x) (negEffect (C.net.base p)))) := by
      funext j
      have := congrFun eq j
      simp only [Tail.mask,id_eq,addEffect,negEffect] at this ⊢
      omega
    rw [e]
    exact lat.add g.neg
  obtain ⟨_,_,_,_,N,hN⟩ := Tail.positive ((directionCone C solve hs).data p) charge rfl
    (actual_project (zerosOf s).get hit) 0
  obtain ⟨_,t,_,_,_,out,_,run⟩ := hN N (Nat.le_refl _)
  have e : t = add a (nsmul N s) := by
    funext j
    have := congrFun out j
    simp only [Tail.shift,scaleEffect,intVec,addEffect,← Int.natCast_mul,add,nsmul] at this ⊢
    omega
  exact ⟨N,e ▸ run⟩

def start (solve : Unary.Solver D d) {T : Table D d q} {p : Fin q} {a s : Vec d}
    (h : ∃ n, Reach (system T) p (add a (nsmul n s))) :
    {n // Reach (system T) p (add a (nsmul n s))} := by
  let L := fun k => (List.range (k+1)).filter fun n =>
    query solve (Height.roots T k p) (add a (nsmul n s))
  have spec (k n) : n ∈ L k ↔ n ≤ k ∧ Height.small (system T) k p (add a (nsmul n s)) := by
    simp [Nat.lt_succ_iff,L,query_spec,Height.roots_spec]
  have hit : ∃ k, (L k).head?.isSome = true := by
    obtain ⟨n,t,rt,vt⟩ := h
    let k := max n t.height
    have mem := (spec k n).mpr ⟨Nat.le_max_left ..,t,rt,vt,Nat.le_max_right ..⟩
    refine ⟨k,?_⟩
    cases e : L k with
    | nil => rw [e] at mem; contradiction
    | cons => simp
  let n := findSome (fun k => (L k).head?) hit 0 (by simp)
  refine ⟨n.val,?_⟩
  obtain ⟨k,eq⟩ := n.property
  obtain ⟨_,t,rt,vt,_⟩ := (spec k _).mp (List.mem_of_mem_head? eq)
  exact ⟨t,rt,vt⟩

end AckermannBVASS.Dimension
