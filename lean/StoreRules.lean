import Stores

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

variable (K : Fin m → Key q n) (E : Sets D d q) (sel : Fin n → Fin d) (T : Table D d q)

def choices (m : Nat) := (List.range 3).flatMap (wordsOfLength (List.finRange m))

theorem choices_spec (is : List (Fin m)) : is ∈ choices m ↔ is.length ≤ 2 := by
  simp [choices,wordsOfLength_correct]
  omega

def value (is : List (Fin m)) := sumList (is.map fun i => (K i).val)
def states (is : List (Fin m)) := is.map fun i => (K i).state

def rowsAt (is : List (Fin m)) (r : Fin m) : Table D d m :=
  if (K r).cut then
    if is.isEmpty then [(⟨is,fun _ => 0,r⟩,point D (zero d))] else []
  else (labels T (states K is) (K r).state).map fun t =>
    (⟨is,t.1.update,r⟩,guard sel (K r).val t.1.update (value K is) (attach K E is t.2))

def table := (choices m).flatMap fun is =>
  (List.finRange m).flatMap fun r => rowsAt K E sel T is r

theorem shape {t : Transition (Fin m) d × Form D d}
    (h : t ∈ rowsAt K E sel T is r) : t.1.children = is ∧ t.1.target = r := by
  unfold rowsAt at h
  split at h
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,rfl⟩
    · contradiction
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl⟩

theorem localize (is : List (Fin m)) (r : Fin m) (t : Transition (Fin m) d × Form D d) :
    t ∈ labels (table K E sel T) is r ↔ is.length ≤ 2 ∧ t ∈ rowsAt K E sel T is r := by
  simp only [labels,table,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.mem_flatMap,
    List.mem_finRange,true_and,choices_spec]
  constructor
  · rintro ⟨⟨js,len,s,h⟩,rfl,rfl⟩
    rw [(shape K E sel T h).1,(shape K E sel T h).2]
    exact ⟨len,h⟩
  · rintro ⟨len,h⟩
    exact ⟨⟨is,len,r,h⟩,shape K E sel T h⟩

theorem binary : Binary (system (table K E sel T)) := by
  intro t h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact ((localize K E sel T s.1.children s.1.target s).mp
    (List.mem_filter.mpr ⟨hs,by simp⟩)).1

def Fits (is : List (Fin m)) (r : Fin m) (b : Effect d) :=
  ∀ j, ((K r).val j : Int) = (value K is j : Int) + b (sel j)

theorem live {r : Fin m} (h : (K r).cut = false) (is : List (Fin m)) (b : Effect d) :
    rule (system (table K E sel T)) is r b ↔ is.length ≤ 2 ∧ Fits K sel is r b ∧
    ∃ a, rule (system T) (states K is) (K r).state a ∧ Adds K E is a b := by
  rw [used]
  simp only [localize,rowsAt,h,Bool.false_eq_true,ite_false,List.mem_map]
  constructor
  · rintro ⟨_,⟨len,t,ht,rfl⟩,w,hw0,rfl⟩
    obtain ⟨hw,eq⟩ := (guard_spec ..).mp hw0
    obtain ⟨v,hv,ok⟩ := (attach_spec K E is t.2 t.1.update _).mp ⟨w,hw,rfl⟩
    exact ⟨len,eq,_,(used ..).mpr ⟨t,ht,v,hv,rfl⟩,ok⟩
  · rintro ⟨len,fit,a,ha,ok⟩
    obtain ⟨t,ht,v,hv,rfl⟩ := (used ..).mp ha
    obtain ⟨w,hw,rfl⟩ := (attach_spec K E is t.2 t.1.update _).mpr ⟨v,hv,ok⟩
    exact ⟨_,⟨len,t,ht,rfl⟩,w,(guard_spec ..).mpr ⟨hw,fit⟩,rfl⟩

theorem ghost {r : Fin m} (h : (K r).cut = true) (is : List (Fin m)) (b : Effect d) :
    rule (system (table K E sel T)) is r b ↔ is = [] ∧ b = fun _ => 0 := by
  rw [used]
  cases is <;> simp [localize,rowsAt,h,point_spec]
  rfl

end AckermannBVASS.Store
