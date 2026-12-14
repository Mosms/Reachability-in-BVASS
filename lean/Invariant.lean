import QESolver
import AckermannBVASS.PresburgerAntichains
import AckermannBVASS.Contexts

namespace AckermannBVASS.Invariant

def coord (j : Fin n) : AffineTerm n := ⟨coordinateRow j,0⟩

@[simp] theorem coord_eval (j : Fin n) (x : Vec n) :
    (coord j).value x = (x j : Int) := by
  simp [coord,AffineTerm.value,affine_coordinateRow]

def push (d : Nat) (a : AffineTerm n) : AffineTerm (n+d) :=
  ⟨renameRow n a.coefficients (rightVars d),a.constant⟩

@[simp] theorem push_eval (a : AffineTerm n) (x : Vec n) (y : Vec d) :
    (push d a).value (prependValues n y x) = a.value x := by
  simp [push,AffineTerm.value,affine_rename,prependValues_right]

def zeros (a : Fin d → AffineTerm n) : Presburger n :=
  Presburger.all ((List.finRange d).map fun j => .equal (a j).coefficients (a j).constant)

theorem zeros_iff (a : Fin d → AffineTerm n) (x : Vec n) :
    (zeros a).holds x ↔ ∀ j, (a j).value x = 0 := by
  simp [zeros,Presburger.all_correct,Presburger.holds,AffineTerm.value]

/-- Each child has its own quantified vector. The accumulators are
    signed and only the output and child roots must be nonnegative. -/
def consume (I : Nat → Presburger d) : List Nat → {n : Nat} →
    (Fin d → AffineTerm n) → Presburger n
  | [],_,a => zeros a
  | p::ps,n,a => Presburger.bind n d (.and ((I p).rename (leftVars n))
      (consume I ps (fun j => (push d (a j)).add (coord (leftVars n j)))))

theorem consume_iff (I : Nat → Presburger d) (ps : List Nat)
    (a : Fin d → AffineTerm n) (x : Vec n) :
    (consume I ps a).holds x ↔ ∃ ys : List (Nat × Vec d),
      ys.map Prod.fst = ps ∧ (∀ y ∈ ys, (I y.1).holds y.2) ∧
      ∀ j, (a j).value x + (sumList (ys.map Prod.snd) j : Int) = 0 := by
  induction ps generalizing n with
  | nil =>
    rw [consume,zeros_iff]
    simp [sumList]
  | cons p ps ih =>
    rw [consume,Presburger.bind_correct]
    simp only [Presburger.holds,Presburger.rename_correct,prependValues_left,ih,
      AffineTerm.value_add,push_eval,coord_eval]
    constructor
    · rintro ⟨y,hy,ys,eq,ok,eff⟩
      refine ⟨(p,y)::ys,by simp [eq],?_,fun j => ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|mem
        · exact hy
        · exact ok z mem
      · simp only [List.map_cons,sumList_cons,add]
        have := eff j
        omega
    · rintro ⟨ys,eq,ok,eff⟩
      cases ys with
      | nil => simp at eq
      | cons y ys =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        refine ⟨y.2,ok y (by simp),ys,rfl,fun z hz => ok z (by simp [hz]),fun j => ?_⟩
        have h := eff j
        simp only [List.map_cons,sumList_cons,add] at h
        omega

def image (I : Nat → Presburger d) (r : Transition Nat d) : Presburger d :=
  consume I r.children fun j =>
    (AffineTerm.const d (r.update j)).add ((coord j).scale (-1))

theorem image_iff (I : Nat → Presburger d) (r : Transition Nat d) (x : Vec d) :
    (image I r).holds x ↔ ∃ ys : List (Nat × Vec d),
      ys.map Prod.fst = r.children ∧ (∀ y ∈ ys, (I y.1).holds y.2) ∧
      equation r.update (zero d) (ys.map Prod.snd) x := by
  rw [image,consume_iff]
  apply exists_congr
  intro ys
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  simp only [AffineTerm.value_add,AffineTerm.value_scale,AffineTerm.value_const,coord_eval,zero]
  omega

def inhabitedFormula (P : Presburger d) : Bool :=
  QE.check (Presburger.bind 0 d (P.rename (leftVars 0))) emptyVector

theorem inhabited_iff (P : Presburger d) :
    inhabitedFormula P = true ↔ ∃ x, P.holds x := by
  simp [inhabitedFormula,QE.check_correct,Presburger.bind_correct,
    Presburger.rename_correct,prependValues_left]

def closed (S : PlainSystem Nat d) (I : Nat → Presburger d) : Bool :=
  S.rules.all fun r => !inhabitedFormula (.and (image I r) (.not (I r.target)))

theorem closed_iff (S : PlainSystem Nat d) (I : Nat → Presburger d) :
    closed S I = true ↔ ∀ r ∈ S.rules, ∀ x, (image I r).holds x → (I r.target).holds x := by
  classical
  simp only [closed,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,inhabited_iff,
    Presburger.holds,not_exists,not_and,Classical.not_not]

theorem invariant {S : PlainSystem Nat d} {I : Nat → Presburger d}
    (ok : closed S I = true) (r : Reach S.labelled p x) : (I p).holds x := by
  refine reach_covered (U := fun q y => (I q).holds y) ?_ r
  intro τ z y ts valid below
  rw [Tree.Valid] at valid
  obtain ⟨⟨X,hX,hz⟩,states,eff,_⟩ := valid
  obtain ⟨a,ha,h⟩ := List.mem_map.mp hX
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  change z = zero d at hz
  subst z
  apply (closed_iff S I).mp ok a ha y
  apply (image_iff ..).mpr
  refine ⟨ts.map Tree.root,by simpa [Function.comp_def] using states,?_,
    by simpa [Function.comp_def] using eff⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact below u hu

def separates (S : PlainSystem Nat d) (p : Nat) (x : Vec d) (I : Nat → Presburger d) :=
  closed S I && !(QE.check (I p) x)

theorem separates_sound {S : PlainSystem Nat d} {I : Nat → Presburger d}
    (h : separates S p x I = true) : ¬ Reach S.labelled p x := by
  intro r
  obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp h
  have yes := (QE.check_correct ..).mpr (invariant ok r)
  simp [yes] at bad

end AckermannBVASS.Invariant
