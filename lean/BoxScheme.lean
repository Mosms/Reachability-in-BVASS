import BoxHigh
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}
open Scheme Invariant

def metered (n : Nat) (x : Effect d) : Effect (d+1) := Fin.cases n x

def charged (b : Block d) : Block (d+1) := ⟨b.word.map charge,b.loop⟩

theorem metered_trace {u v : Effect d} {w : List (Effect d)} (h : AckermannBVASS.Trace u w v) (n : Nat) :
    ∃ m, AckermannBVASS.Trace (metered n u) (w.map charge) (metered m v) := by
  induction h generalizing n with
  | nil h =>
    exact ⟨n,.nil fun i => Fin.cases (by simp [metered]) (fun j => by simpa [metered] using h j) i⟩
  | @cons u a w v h _ ih =>
    obtain ⟨m,g⟩ := ih (n+1)
    have e : metered (n+1) (addEffect u a) = addEffect (metered n u) (charge a) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [metered,addEffect,charge]
    rw [e] at g
    exact ⟨m,.cons (fun i => Fin.cases (by simp [metered]) (fun j => by simpa [metered] using h j) i) g⟩

theorem metered_runs {u v : Effect d} {bs : List (Block d)} (h : Realizes bs u v) (n : Nat) :
    ∃ m, Realizes (bs.map charged) (metered n u) (metered m v) := by
  induction h generalizing n with
  | nil => exact ⟨n,.nil⟩
  | @cons k x y bs z b l t _ ih =>
    obtain ⟨r,e⟩ := metered_trace t n
    obtain ⟨m,g⟩ := ih r
    have eq (j : Nat) : (copies b.word j).map charge = copies (charged b).word j := by
      induction j with
      | zero => rfl
      | succ j h => rw [copies,copies,List.map_append,h]; rfl
    rw [eq] at e
    exact ⟨m,.cons l e g⟩

theorem metered_legal {bs : List (Block d)} (h : legal V p q bs = true) :
    legal (meter V) p q (bs.map charged) = true := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨r,w,e,t⟩ := (legal_cons ..).mp h
    refine (legal_cons ..).mpr ⟨r,?_,e,ih t⟩
    suffices ∀ {p q : Fin V.states} {a}, EffectWalk V.edge p q a →
        EffectWalk (meter V).edge p q (a.map charge) from this w
    intro p q a g
    induction g with
    | nil => exact .nil
    | cons m _ ih => exact .cons (List.mem_map.mpr ⟨_,m,rfl⟩) ih

theorem metered_int (n : Nat) (x : Vec d) : metered n (intVec x) = intVec (record n x) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [metered,intVec,record]

def flatRel (V : OrdinaryVASS d) (p q : Fin V.states) (K : Nat) : Form 2 (d+d) :=
  ⟨[⟨d+d,id,eliminate ⟨d,V,p,q,Fin.castAdd d,Fin.natAdd d⟩ K,[]⟩],by simp [PathFormula.BoundedDimension]⟩

theorem flat_iff (K : Nat) :
    (flatRel V p q K).rel x y ↔
      ∃ bs ∈ options V p q K, Realizes bs (intVec x) (intVec y) := by
  classical
  let t : PathTest (d+d) := ⟨d,V,p,q,Fin.castAdd d,Fin.natAdd d⟩
  have e : (flatRel V p q K).rel x y ↔ (eliminate t K).holds (pack x y) := by
    constructor
    · rintro ⟨c,m,z,a,b,_⟩
      obtain rfl := List.mem_singleton.mp m
      have g : pack x y = z := funext a
      subst z; exact b
    exact fun h => ⟨_,List.mem_cons_self,_,fun _ => rfl,h,by simp⟩
  have a : eval (fun j => coord (t.input j)) (pack x y) = intVec x := by
    funext i; simp only [eval,t,intVec,coord_eval,pack_l]
  have b : eval (fun j => coord (t.output j)) (pack x y) = intVec y := by
    funext i; simp only [eval,t,intVec,coord_eval,pack_r]
  rw [e]
  simp only [eliminate,Presburger.holds,Presburger.all_correct,List.forall_mem_map,encode_spec,a,b]
  exact ⟨fun h => Classical.byContradiction fun no => h fun bs m r => no ⟨bs,m,r⟩,
    fun ⟨bs,m,r⟩ h => h bs m r⟩


theorem flat_sound (h : (flatRel V p q K).rel x y) : Path V.graph p x q y := by
  obtain ⟨bs,m,r⟩ := (flat_iff K).mp h
  apply V.path_executes_iff.mpr
  obtain ⟨w,t | ⟨e,g,_⟩⟩ := Scheme.sound V (List.mem_filter.mp m).2 r
  · exact ⟨w,t⟩
  rw [e,intVec_injective g]
  exact ⟨[],.nil,.nil (fun j => Int.natCast_nonneg _)⟩

theorem flat_meter (g : Complete V K) (h : Path V.graph p x q y) :
    ∃ m, (flatRel (meter V) p q K).rel (record 0 x) (record m y) := by
  obtain ⟨bs,l,b,c,r⟩ := g _ _ _ _ h
  obtain ⟨m,a⟩ := metered_runs r 0
  rw [metered_int,metered_int] at a
  have e := metered_legal l
  refine ⟨m,(flat_iff K).mpr ⟨_,List.mem_filter.mpr ⟨(boundedWords_correct ..).mpr
    ⟨by simpa using b,block_mem _ e ?_⟩,e⟩,a⟩⟩
  intro u m
  obtain ⟨z,v,rfl⟩ := List.mem_map.mp m
  simpa [charged] using c z v

end AckermannBVASS.ClockTM
