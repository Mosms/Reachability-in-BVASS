import Planar.Paths.Deep
namespace Planar.Paths.Cone
open Rays

theorem many (rows : List Vec) {k : Vec} {J : Nat} (hj : 0<J) (kx : 0<k.1) (ky : 0<k.2)
    (small : ∀ r ∈ rows, r.1.natAbs ≤ J ∧ r.2.natAbs ≤ J) :
    ∃ l h, Small J l ∧ Small J h ∧ Before l k ∧ Before k h ∧
      ∀ z, Good z → Before l z → Before z h →
        ∀ r ∈ rows, 0 ≤ signed (oriented r k) (dot r z) := by
  induction rows with
  | nil =>
    have g : Good k := ⟨by omega,by omega,by omega⟩
    exact ⟨e₁,e₂,(axes J hj).1,(axes J hj).2,(bracket g).1,(bracket g).2,by simp⟩
  | cons r L ih =>
    obtain ⟨l,h,A,B,lk,kh,all⟩ := ih (fun _ m => small _ (List.mem_cons_of_mem _ m))
    obtain ⟨x,y⟩ := small r List.mem_cons_self
    obtain ⟨a,b,U,V,ak,kb,one⟩ := row_interval (row (oriented r k) r) k J hj kx ky
      (by simpa [row,signed_abs] using x) (by simpa [row,signed_abs] using y) (signed_target ..)
    obtain ⟨m,n,M,N,mk,kn,⟨lm,am⟩,⟨nh,nb⟩⟩ := tighter A B U V lk kh ak kb
    refine ⟨m,n,M,N,mk,kn,?_⟩
    intro z gz mz zn t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [← dot_row]
      exact one z gz (before_trans U.1 M.1 gz am mz) (before_trans gz N.1 V.1 zn nb)
    exact all z gz (before_trans A.1 M.1 gz lm mz) (before_trans gz N.1 B.1 zn nh) t mem

theorem simultaneous {u v : Fin d → Int} {k : Vec} {J : Nat}
    (hj : 0<J) (kx : 0<k.1) (ky : 0<k.2)
    (ux : ∀ i, (u i).natAbs ≤ J) (vx : ∀ i, (v i).natAbs ≤ J) :
    ∃ s : Fin d → Bool, ∃ l h, Small J l ∧ Small J h ∧ Before l k ∧ Before k h ∧
      ∀ z, Good z → Before l z → Before z h →
        ∀ i, 0 ≤ signed (s i) (z.1*u i + z.2*v i) := by
  let R := fun i => (u i,v i)
  obtain ⟨l,h,A,B,x,y,g⟩ := many (List.ofFn R) hj kx ky (by
    intro a m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ⟨ux i,vx i⟩)
  refine ⟨fun i => oriented (R i) k,l,h,A,B,x,y,?_⟩
  intro z good lz zh i
  simpa [dot,R,Int.mul_comm] using g z good lz zh (R i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
end Planar.Paths.Cone
