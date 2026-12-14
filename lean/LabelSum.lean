import LabelWord

namespace AckermannBVASS.LabelWord
open Relations Invariant

def sumTerm : (L : Word D d q) → Fin d → AffineTerm (width L)
  | [],_ => .const 0 0
  | t::L,j => ((coord (j.castAdd (width L))).add (.const _ (t.1.update j))).add
      ⟨renameRow _ (sumTerm L j).coefficients (Fin.natAdd d),(sumTerm L j).constant⟩

theorem sum_spec (L : Word D d q) (x : Vec (width L)) (j : Fin d) :
    (sumTerm L j).value x = wordEffect (updates L x) j := by
  induction L with
  | nil =>
    change (AffineTerm.const 0 0).value x = wordEffect [] j
    simp [wordEffect]
  | cons t L ih =>
    obtain ⟨v,w,rfl⟩ := splitVec (show Vec (d+width L) from x)
    have ev (a : AffineTerm (width L)) :
        (AffineTerm.mk (renameRow _ a.coefficients (Fin.natAdd d)) a.constant).value (pack v w)
          = a.value w := by simp [AffineTerm.value,affine_rename]
    rw [sumTerm,update_cons,wordEffect_cons]
    simp only [AffineTerm.value_add,coord_eval,AffineTerm.value_const,pack_l,ev,ih,addEffect,intVec]
    omega

variable (H : Fin m → Effect d) (a : Effect d) (b : Vec d)

def deeper : Presburger d :=
  Presburger.all ((DualBasis.rows H).map fun g =>
      .le (fun i => -g.val i) (Eliminate.dot g.val (intVec b) + 1))

def high (H : Fin m → Effect d) (b : Vec d) (x : Vec d) :=
  ∀ g ∈ DualBasis.rows H, Eliminate.dot g.val (intVec b) < Eliminate.dot g.val (intVec x)

theorem deeper_spec (x : Vec d) : (deeper H b).holds x ↔ high H b x := by
  simp only [deeper,high,Presburger.all_correct,List.forall_mem_map,Presburger.holds,Charts.eval]
  exact forall_congr' fun g => forall_congr' fun _ => by omega

def tally (m : Nat) (L : Word D d q) : Presburger (width L + (d+(m+m))) :=
  zeros (fun j => (DualBasis.liftTerm _ (sumTerm L j)).add
    ((coord ((j.castAdd (m+m)).natAdd (width L))).scale (-1)))

theorem tally_spec (m : Nat) (L : Word D d q) (x : Vec (width L)) (z : Vec (d+(m+m))) :
    (tally m L).holds (pack x z) ↔ wordEffect (updates L x) = intVec (project (Fin.castAdd _) z) := by
  have ev (u : AffineTerm (width L)) :
      (DualBasis.liftTerm _ u).value (pack x z) = u.value x := by
    simp [DualBasis.liftTerm,AffineTerm.value,affine_rename]
  rw [tally,zeros_iff,funext_iff]
  simp only [AffineTerm.value_add,ev,sum_spec,AffineTerm.value_scale,coord_eval,pack_r,
    intVec,project]
  exact forall_congr' fun _ => by omega

def filter (L : Word D d q) : Form D (width L) :=
  (labels L).join (Form.trivial D (d+(m+m))) (.and (tally m L)
    ((Presburger.and (Cosets.equations id H a).formula
      ((deeper H b).rename (Fin.castAdd (m+m)))).rename (Fin.natAdd (width L)))) (Fin.castAdd _)

def Paid (L : Word D d q) (x : Vec (width L)) :=
  (labels L).atVec x ∧ ∃ y, Cosets.member id H a y ∧ high H b y ∧
    wordEffect (updates L x) = intVec y

theorem filter_spec (L : Word D d q) (x : Vec (width L)) :
    (filter H a b L).atVec x ↔ Paid H a b L x := by
  rw [filter,Form.join_spec]
  simp only [Form.trivial_ok,and_true,Presburger.holds,tally_spec,Presburger.rename_correct,
    pack_r,EquationSystem.formula_correct,deeper_spec]
  constructor
  · rintro ⟨v,z,h,⟨eq,lat,hi⟩,rfl⟩
    rw [show project (Fin.castAdd _) (pack v z) = v from funext fun _ => pack_l ..]
    exact ⟨h,_,(Cosets.spec ..).mpr ⟨z,lat,rfl⟩,hi,eq⟩
  · rintro ⟨h,y,lat,hi,eq⟩
    obtain ⟨z,ok,rfl⟩ := (Cosets.spec ..).mp lat
    exact ⟨x,z,h,⟨eq,ok,hi⟩,funext fun _ => (pack_l ..).symm⟩

end AckermannBVASS.LabelWord
