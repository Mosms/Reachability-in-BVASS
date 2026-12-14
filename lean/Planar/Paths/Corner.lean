import Planar.Paths.Strip

namespace Planar.Paths.Corner
open Plane Strip Contraction

variable {Q E : Type} {R : Q → E → Q → Prop}

def Along (P : Q → Prop) (t : Path R p q) : Prop := ∀ z∈t.sources++[q], P z

theorem along_start {P : Q → Prop} {t : Path R p q} (a : Along P t) : P p := by
  apply a; cases t <;> simp [Path.sources]

theorem along_end {P : Q → Prop} {t : Path R p q} (a : Along P t) : P q := a q (by simp)

theorem along_cons {P : Q → Prop} {h : R p e r} {t : Path R r q} :
    Along P (.cons e h t) ↔ P p ∧ Along P t := by simp [Along,Path.sources]

theorem sources_append (a : Path R p r) (b : Path R r q) :
    (a.append b).sources=a.sources++b.sources := by
  induction a with | nil => rfl | cons _ _ _ ih => simp [Path.append,Path.sources,ih]

/-- Splitting at the first marked vertex preserves both vertex and edge sequences. -/
theorem first_mark (mark : Q → Prop) (t : Path R p q) :
    ∃ (c : Q) (a : Path R p c) (b : Path R c q), t.word=a.word++b.word ∧
      t.sources=a.sources++b.sources ∧ (∀ z∈a.sources, ¬mark z) ∧ (mark c ∨ b.word=[]) := by
  induction t with
  | nil p => exact ⟨p,.nil _,.nil _,rfl,rfl,by simp [Path.sources],.inr rfl⟩
  | @cons p r q e ed t ih =>
    by_cases h : mark p
    · exact ⟨p,.nil _,.cons e ed t,rfl,rfl,by simp [Path.sources],.inl h⟩
    · obtain ⟨c,a,b,hw,hs,none,fin⟩ := ih
      exact ⟨c,.cons e ed a,b,by simp [Path.word,hw],by simp [Path.sources,hs],
        by simpa [Path.sources,h] using none,fin⟩

theorem path_last (t : Path R p q) : (p=q ∧ t.word=[]) ∨
    ∃ (r : Q) (e : E) (_ : R r e q) (v : Path R p r),
      t.word=v.word++[e] ∧ t.sources=v.sources++[r] := by
  induction t with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons p r q e ed t ih =>
    rcases ih with ⟨rfl,empty⟩ | ⟨r',e',ed',v,hw,hs⟩
    · cases t with
      | nil => exact .inr ⟨p,e,ed,.nil _,rfl,rfl⟩
      | cons => simp [Path.word] at empty
    · exact .inr ⟨r',e',ed',.cons e ed v,by simp [Path.word,hw],by simp [Path.sources,hs]⟩

def Small (C : Nat) (p : Config (Fin N)) := p.2.1 ≤ C ∧ p.2.2 ≤ C
def Thin (D : Nat) (p : Config (Fin N)) := p.2.1 < D ∨ p.2.2 < D

variable {G : Plane.Graph (Fin N)}

theorem along_valid (t : Path (Step G) p q) (h : nonneg p.2) : Along (fun p => nonneg p.2) t := by
  induction t with
  | nil => simpa [Along,Path.sources] using h
  | cons _ ed _ ih => exact along_cons.mpr ⟨h,ih ed.2.2.2⟩

/-- A path outside the finite corner square stays in one axial strip. -/
theorem side (t : Path (Step G) p q) (D W : Nat) (bd : Bounded G W)
    (ok : Along (Thin D) t) (outside : Along (fun c => ¬Small (D+W) c) t)
    (s : Bool) (start : locked s p.2 < (D:Int)) :
    Along (fun c => locked s c.2 < (D:Int)) t := by
  induction t with
  | nil => simpa [Along,Path.sources] using start
  | @cons p r q e ed t ih =>
    have op := along_start outside
    have tr := along_start (along_cons.mp ok).2
    have step := bd _ _ _ ed.1
    have eq := ed.2.1
    have nxt : locked s r.2 < (D:Int) := by
      unfold Small at op
      unfold Thin at tr
      have h₁ := congrArg Prod.fst eq
      have h₂ := congrArg Prod.snd eq
      dsimp [add] at h₁ h₂
      cases s <;> simp only [locked] at * <;> omega
    exact along_cons.mpr ⟨start,ih (along_cons.mp ok).2 (along_cons.mp outside).2 nxt⟩

def stripBound (N D W : Nat) := ScalarFlat.bound (N*D) W
def writtenBound (N D W : Nat) := stripBound N D W + 2
def actualBound (N D W : Nat) :=
  stripBound N D W + (2*(D+2*W)+stripBound N D W*W)*stripBound N D W + 2

def Segment (G : Plane.Graph (Fin N)) (D W : Nat) (p q : Config (Fin N)) : Prop :=
  ∃ i l a, Plane.Scheme G p q i l a ∧ i≤1 ∧ l≤writtenBound N D W ∧
    (Small (D+W) p → Small (D+W) q → a≤actualBound N D W)

private theorem one (ed : Step G p e q) :
    Plane.Scheme G p q 0 1 1 := ordinary (.cons e ed (.nil _)) ed.2.2.1

private theorem isolated (w : Path (Step G) p q) (D W : Nat) (hd : 0<D) (bd : Bounded G W)
    (th : Along (Thin D) w) (out : Along (fun c => ¬ Small (D+W) c) w) (leg : nonneg p.2) :
    ∃ l a, Plane.Scheme G p q 1 l a ∧ l≤stripBound N D W ∧
      (Small (D+2*W) p → Small (D+2*W) q → a+2≤actualBound N D W) := by
  have h := along_start th
  have chooseSide : ∃ s, locked s p.2 < (D:Int) := by
    rcases h with x|y; exact ⟨true,x⟩; exact ⟨false,y⟩
  obtain ⟨s,sp⟩ := chooseSide
  have ax := side w D W bd th out s sp
  have nv := along_valid w leg
  have conf : Confined s D w :=
    fun z hz => ⟨(coord_nonneg _ _ (nv z hz)).1,ax z hz⟩
  obtain ⟨l,a,sc,sz,num⟩ := strip s hd W (D+2*W) bd w conf leg
  refine ⟨l,a,sc,sz,?_⟩
  intro px qx
  have raw := num (by cases s <;> simp [free] <;> exact ⟨by first | exact px.1 | exact px.2,
    by first | exact qx.1 | exact qx.2⟩)
  have h₁ : 2*(D+2*W)+l*W ≤ 2*(D+2*W)+stripBound N D W*W :=
    Nat.add_le_add_left (Nat.mul_le_mul_right W sz) _
  have h₂ := Nat.mul_le_mul h₁ sz
  unfold actualBound
  exact Nat.add_le_add_right (Nat.le_trans raw (Nat.add_le_add sz h₂)) _

private theorem adjacent {e : Vec} (ed : Step G p e q) (bd : Bounded G W) :
    (Small (D+W) p → Small (D+2*W) q) ∧ (Small (D+W) q → Small (D+2*W) p) := by
  have b := bd _ _ _ ed.1
  have x := congrArg Prod.fst ed.2.1
  have y := congrArg Prod.snd ed.2.1
  dsimp [add] at x y
  unfold Small
  constructor <;> intro h <;> constructor <;> omega

/-- One corner-to-corner excursion, or either exterior piece. Only its first
and last edges may have endpoints outside its chosen strip. -/
theorem segment (ed : Step G p e r) (t : Path (Step G) r q) (D W : Nat)
    (hd : 0<D) (bd : Bounded G W) (th : ∀ z∈t.sources, Thin D z)
    (out : ∀ z∈t.sources, ¬Small (D+W) z) : Segment G D W p q := by
  rcases path_last t with ⟨eq,empty⟩ | ⟨v,f,ed',mid,_,src⟩
  · subst q
    exact ⟨0,1,1,one ed,by omega,by unfold writtenBound; omega,
      by intro _ _; unfold actualBound; omega⟩
  · have th' : Along (Thin D) mid := fun z hz => th z (src ▸ hz)
    have out' : Along (fun c => ¬Small (D+W) c) mid := fun z hz => out z (src ▸ hz)
    obtain ⟨l,a,s,len,cap⟩ := isolated mid D W hd bd th' out' ed.2.2.2
    have combo := ((one ed).append s).append (one ed')
    refine ⟨_,_,_,combo,by omega,by unfold writtenBound; omega,?_⟩
    intro hp hq
    have h := cap ((adjacent ed bd).1 hp) ((adjacent ed' bd).2 hq)
    omega

end Planar.Paths.Corner
