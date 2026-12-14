import LiftWalk

namespace AckermannBVASS.Tail
open Rows Siblings

structure Data (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) (p : Fin q)
    (H : Fin m → Effect d) (w : Vec d) : Prop where
  dir : Direction sel w
  lattice : IntegerEffectSpan H (intVec w)
  walks : TailEffect (edge T) p H (intVec w)
  cycles : ∀ u, EffectWalk (edge T) p p u → IntegerEffectSpan H (wordEffect u)
  pump : Return sel T b p
  cofinal : Cofinal (system T) p

def coset (T : Table D d q) (p : Fin q) (H : Fin m → Effect d) (a : Effect d) :=
  ∀ y, Reach (system T) p y → IntegerEffectSpan H (addEffect a (negEffect (intVec y)))

variable {sel : Fin n → Fin d} {T : Table D d q} {b z : Vec n} {p : Fin q}
    {H : Fin m → Effect d} {w : Vec d} {a : Effect d}

theorem positive (g : Data sel T b p H w) (charge : coset T p H a)
    (eq : mask sel a = intVec z) (hit : Actual sel T b p z) (B : Nat) :
    ∃ y, Reach (system T) p y ∧ ∃ u, EffectWalk (edge T) p p u ∧
    ∃ N : Nat, ∀ k ≥ N, ∃ l t : Vec d, (∀ j, B ≤ l j) ∧
      Executes (edge T) p p y l ∧ Trace (intVec l) u (intVec t) ∧
      intVec t = shift a w k ∧ project sel t = z ∧ Reach (system T) p t := by
  obtain ⟨bank⟩ := CycleBank.exists_of_tail g.walks
  let L := max B bank.buffer
  obtain ⟨x,u,high,path,tr⟩ := closed g.pump hit L
  obtain ⟨y,run,large⟩ := g.cofinal (fun _ => L)
  let delta := addEffect (addEffect a (negEffect (intVec y))) (negEffect (wordEffect u))
  have lat : IntegerEffectSpan H delta := (charge y run).add (g.cycles u path).neg
  obtain ⟨N,hN⟩ := bank.execute_tail g.lattice.to_signed delta lat.to_signed
  refine ⟨y,run,u,path,max N (limit a u L),?_⟩
  intro k hk
  obtain ⟨l,t,hi,proj,out,mid,tr'⟩ := lift g.dir eq tr high (Nat.le_trans (Nat.le_max_right ..) hk)
  have go : Executes (edge T) p p y l := by
    apply hN k (Nat.le_trans (Nat.le_max_left ..) hk)
    · exact fun j => Nat.le_trans (Nat.le_max_right ..) (large j)
    · exact fun j => Nat.le_trans (Nat.le_max_right ..) (hi j)
    · rw [mid]
      funext j
      simp only [delta,shift,addEffect,negEffect]
      omega
  exact ⟨l,t,fun j => Nat.le_trans (Nat.le_max_left ..) (hi j),go,tr',out,proj,
    extend run (go.append ⟨u,path,tr'⟩)⟩

theorem activated (g : Data sel T b p H w)
    (charge : ∃ a, coset T p H a ∧ mask sel a = intVec z) (hit : Actual sel T b p z) :
    projection sel T p z := by
  obtain ⟨a,lat,eq⟩ := charge
  obtain ⟨_,_,_,_,N,hN⟩ := positive g lat eq hit 0
  obtain ⟨_,t,_,_,_,_,proj,r⟩ := hN N (Nat.le_refl _)
  exact ⟨t,r,proj⟩

end AckermannBVASS.Tail
