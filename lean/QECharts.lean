import QEWeight
namespace AckermannBVASS.QE
open Small Slack Charts

def lists (s : Nat) := (rangeLimit s+1)^(s+(s+s))
def chartCost (s : Nat) := (s+2)^s * lists s + lists s + rangeLimit s

def ChartBound (s : Nat) (L : LinearChart n) :=
  L.2.length ≤ s ∧ (∀ j, L.1 j ≤ s) ∧ ∀ p ∈ L.2, ∀ j, p j ≤ s

theorem boxes (P : Vec n → Bool) (h : K ≤ rangeLimit s) (l : n ≤ s+(s+s)) :
    (minimalBox P K).length ≤ lists s := by
  unfold minimalBox
  apply Nat.le_trans (List.length_filter_le ..)
  apply Nat.le_trans (List.length_filter_le ..)
  rw [box_length]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ h) n)
    (Nat.pow_le_pow_right (Nat.succ_pos _) l)

theorem entry {P : Vec n → Bool} (g : x ∈ minimalBox P K) : ∀ j, x j ≤ K :=
  (boxVectors_correct ..).mp (List.mem_filter.mp (List.mem_filter.mp g).1).1

theorem conjunction {C : Conjunction n} (le : n ≤ s) (len : C.length ≤ s)
    (h : ∀ a ∈ C, Fits s (s+s+1) a) :
    (conj C).length ≤ lists s ∧ ∀ L ∈ conj C, ChartBound (chartCost s) L := by
  have b := range_bound le len h
  have l : n+(C.length+C.length) ≤ s+(s+s) := by omega
  have r : radius (equations C) ≤ chartCost s := by unfold chartCost; omega
  have u : lists s ≤ chartCost s := by unfold chartCost; omega
  constructor
  · unfold conj proj present
    rw [List.length_map,List.length_map]
    exact boxes _ b l
  · intro L m
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp g
    refine ⟨?_,fun i => Nat.le_trans (entry t _) r,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans (boxes _ b l) u
    intro p m j
    obtain ⟨w,f,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans (entry f _) r

theorem compile_bound (P : Presburger n) (h : Input s s P) (le : n ≤ s) :
    let K := chartCost (limit s s)
    (arith P).length ≤ K ∧ ∀ L ∈ arith P, ChartBound K L := by
  let D := QuantifierFree.disjuncts true (solve P)
  let t := limit s s
  have g : Compact t t D := (full P h).2.2.2
  obtain ⟨a,b,_,_⟩ := level s (Nat.le_refl _)
  have u : n ≤ t := by unfold t; omega
  have each (C) (m : C ∈ D) := conjunction u (g.2 _ m).1 (g.2 _ m).2
  have all (A : Disjunction n) (sub : A ⊆ D) :
      (A.flatMap conj).length ≤ A.length*lists t := by
    induction A with
    | nil => simp
    | cons C A ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ m => sub (List.mem_cons_of_mem _ m)))
        (each C (sub List.mem_cons_self)).1
  refine ⟨Nat.le_trans (all D (fun _ m => m)) (Nat.le_trans (Nat.mul_le_mul_right _ g.1)
    (by change _ ≤ chartCost t; unfold chartCost; omega)),?_⟩
  intro L m
  obtain ⟨C,v,r⟩ := List.mem_flatMap.mp m
  exact (each C v).2 L r
end AckermannBVASS.QE
