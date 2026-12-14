import LowerBoundary

namespace AckermannBVASS.Dimension
open Rows Rank Residue Restrict Directions

def Strong (T : Table D d q) := ∀ p r, ∃ w, EffectWalk (Tail.edge T) p r w

variable {T : Table D d q} {H : Fin m → Effect d}

theorem large_at (hx : Cofinal (system T) p) (walk : EffectWalk (Tail.edge T) p r w) :
    Cofinal (system T) r := by
  intro b
  obtain ⟨x,run,dom⟩ := hx (fun i => b i + wordMagnitude w)
  obtain ⟨y,tr⟩ := Residue.large (x := x) (u := w)
    (fun i => Nat.le_trans (Nat.le_add_left ..) (dom i))
  refine ⟨y,Tail.extend run ⟨w,walk,tr⟩,?_⟩
  intro j
  have e := congrFun tr.output j
  simp only [addEffect,intVec] at e
  have a : b j + wordMagnitude w ≤ x j := dom j
  have := wordEffect_abs_le w j
  omega

theorem active_cofinal (solve : Unary.Solver D d) (le : d ≤ D) (bin : Binary (system T))
    (strong : Strong T) (side : Residue.side T p) (hx : Cofinal (system T) p) (r : Fin q) :
    Cofinal (system (Active.table solve le T)) r := by
  obtain ⟨w,path⟩ := strong p r
  rw [← Active.same_edges solve le T bin] at path
  refine large_at ?_ path
  intro b
  obtain ⟨x,h,dom⟩ := hx b
  exact ⟨x,Active.at_side solve le T side (Active.split solve le T bin h),dom⟩

theorem leaves (solve : Unary.Solver D d) (le : d ≤ D) :
    SideLeaves (Active.table solve le T) := by
  intro p x hx
  obtain ⟨⟨s,r,a,e⟩,_⟩ := (Active.leaf solve le T ..).mp hx
  exact ⟨s,r,a,(Active.pair solve le T ..).mpr e⟩

def seed (solve : Unary.Solver D d) (hx : Cofinal (system T) p) :
    {x // Reach (system T) p x} := by
  let f := Store.bounded T p
  have hit : (Height.witness solve f).isSome = true := by
    obtain ⟨x,h,_⟩ := hx (zero d)
    exact (Height.witness_spec ..).mpr (Store.productive solve h)
  match e : Height.witness solve f with
  | none => rw [e] at hit; contradiction
  | some x => exact ⟨x,Store.bounded_sound (Height.witness_sound solve f e)⟩

def network (solve : Unary.Solver D d) (strong : Strong T) (p : Fin q)
    (s : side T p) (hx : Cofinal (system T) p) (gen : Generated T H) : Network T H where
  origin := p
  root := (seed solve hx).val
  binary := s
  run := (seed solve hx).property
  paths r := (route solve (strong p r)).val
  out r := (route solve (strong p r)).property
  back r := strong r p
  cycles p w h := by
    obtain ⟨x,_,eq⟩ := gen p w h
    exact ⟨x,eq⟩
  cofinal r := by
    obtain ⟨_,walk⟩ := strong p r
    exact large_at hx walk

theorem positive (N : Network T H) : Pump.Positive H := by
  obtain ⟨x,hx,dom⟩ := N.cofinal N.origin (fun i => N.root i + 1)
  refine ⟨_,N.equal_side N.binary hx N.run,fun j => ?_⟩
  have h : N.root j + 1 ≤ x j := dom j
  simp only [diff,addEffect,intVec,negEffect]
  omega

end AckermannBVASS.Dimension
