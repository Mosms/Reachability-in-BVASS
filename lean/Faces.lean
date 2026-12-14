import RankEngine

namespace AckermannBVASS.Dimension
open Rows Rank Trees Reindex Residue Restrict Directions Relations
open Eliminate (Separator dot)

structure Face (H : Fin m → Effect d) where
  row : Effect d
  level : Nat
  sep : Separator id H row

def Face.low {H : Fin m → Effect d} (a : Face H) (x : Vec d) := dot a.row (intVec x) ≤ (a.level : Int)

def capForm (h : Effect d) (U : Nat) (F : Form D d) : Form D d :=
  F.join (Form.trivial D 0) (.le (renameRow d h (Fin.castAdd 0)) (-(U : Int))) (Fin.castAdd 0)

theorem cap_spec (h : Effect d) (U : Nat) (F : Form D d) (x : Vec d) :
    (capForm h U F).atVec x ↔ F.atVec x ∧ dot h (intVec x) ≤ (U : Int) := by
  rw [capForm,Form.join_spec]
  simp only [Form.trivial_ok,and_true,Presburger.holds,affine_rename,pack_l]
  have eq (y : Vec d) : affine h (-(U : Int)) y ≤ 0 ↔ dot h (intVec y) ≤ (U : Int) := by
    change -(U : Int) + dot h (intVec y) ≤ 0 ↔ _
    omega
  constructor
  · rintro ⟨u,w,hu,g,rfl⟩
    rw [show project (Fin.castAdd 0) (pack u w) = u from funext fun _ => pack_l ..]
    exact ⟨hu,(eq u).mp g⟩
  · rintro ⟨hx,g⟩
    exact ⟨x,zero 0,hx,(eq x).mpr g,funext fun i => (pack_l ..).symm⟩

structure Core (T : Table D d q) (r : Nat) (H : Fin m → Effect d) where
  bin : Binary (system T)
  side : SideLeaves T
  rank : Bound T (r+1)
  net : Network T H
  tour : Tour net
  gen : Generated T H

variable {T : Table D d q} {H : Fin m → Effect d}
  (solve : Unary.Solver D d) (C : Core T r H) (lower : Lower D d r)

def slice (a : Face H) (p : Fin q) :=
  capForm a.row a.level ((restricted solve C.rank C.net C.tour C.bin C.gen C.side lower
    a.sep a.level).val p)

theorem slice_spec (a : Face H) (p : Fin q) (x : Vec d) :
    (slice solve C lower a p).atVec x ↔ Reach (system T) p x ∧ a.low x := by
  rw [slice,cap_spec]
  exact and_congr_left fun le =>
    (restricted solve C.rank C.net C.tour C.bin C.gen C.side lower a.sep a.level).property p x le

variable (A : Siblings.Output id T b) (L : List (Face H))

def boundaryForm (p : Fin q) :=
  Form.union [A.failure p,Form.union L (fun a => slice solve C lower a p)] id

theorem boundary_spec (p : Fin q) (x : Vec d) :
    (boundaryForm solve C lower A L p).atVec x ↔ Reach (system T) p x ∧
      (¬ Siblings.Actual id T b p x ∨ ∃ a ∈ L, a.low x) := by
  simp only [boundaryForm,Form.union_spec,List.mem_cons,List.not_mem_nil,or_false,id_eq,
    or_and_right,exists_or,exists_eq_left,A.exactAt,slice_spec]
  constructor
  · rintro (⟨run,fail⟩ | ⟨a,m,h,low⟩)
    · exact ⟨run,.inl fail⟩
    · exact ⟨h,.inr ⟨a,m,low⟩⟩
  · rintro ⟨run,fail | ⟨a,m,low⟩⟩
    · exact .inl ⟨run,fail⟩
    · exact .inr ⟨a,m,run,low⟩

end AckermannBVASS.Dimension
