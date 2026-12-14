import Planar.Paths.Sparse
import Planar.Paths.ScalarFamily

namespace Planar.Paths.Sparse
open Rays

def bump (v : Vec) : List Entry → List Entry
  | [] => [(v,1)]
  | (u,n)::xs => if u=v then (u,n+1)::xs else (u,n)::bump v xs

theorem bump_total (v : Vec) (xs : List Entry) : total (bump v xs)=plus v (total xs) := by
  induction xs with
  | nil => simp [bump,total,plus,scale]
  | cons e xs ih =>
    rcases e with ⟨u,n⟩
    by_cases eq : u=v
    · subst u; apply Prod.ext <;> simp [bump,total,plus,scale,Int.add_mul] <;> omega
    · apply Prod.ext <;> simp [bump,eq,total,plus,scale,ih] <;> omega

theorem bump_keys (v : Vec) (xs : List Entry) (a : Vec) :
    a∈(bump v xs).map Prod.fst ↔ a=v ∨ a∈xs.map Prod.fst := by
  induction xs with
  | nil => simp [bump]
  | cons e xs ih =>
    rcases e with ⟨w,n⟩
    by_cases h : w=v
    · simp [bump,h]
    · simp [bump,h,ih,or_left_comm]

theorem bump_nodup (v : Vec) (xs : List Entry) (nd : (xs.map Prod.fst).Nodup) :
    ((bump v xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [bump]
  | cons e xs ih =>
    rcases e with ⟨u,n⟩
    have h := List.nodup_cons.mp nd
    by_cases eq : u=v
    · simpa [bump,eq] using nd
    · simpa [bump,eq,bump_keys] using And.intro h.1 (ih h.2)

def sumVec : List Vec → Vec | [] => (0,0) | x::xs => plus x (sumVec xs)
def group : List Vec → List Entry
  | [] => []
  | x::xs => if x=(0,0) then group xs else bump x (group xs)

theorem group_spec (vs : List Vec) : total (group vs)=sumVec vs ∧ ((group vs).map Prod.fst).Nodup ∧
    ∀ v∈(group vs).map Prod.fst, v∈vs ∧ v≠(0,0) := by
  induction vs with
  | nil => simp [group,total,sumVec]
  | cons v vs ih =>
    by_cases zero : v=(0,0)
    · simp only [group,zero,ite_true,sumVec,plus,Int.zero_add]
      exact ⟨ih.1,ih.2.1,fun z hz => ⟨List.mem_cons_of_mem _ (ih.2.2 z hz).1,(ih.2.2 z hz).2⟩⟩
    · simp only [group,zero,ite_false,bump_total,sumVec,ih.1,true_and]
      refine ⟨bump_nodup v _ ih.2.1,?_⟩
      intro z hz
      rcases (bump_keys v _ z).mp hz with rfl|ht
      · exact ⟨by simp,zero⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2 z ht).1,(ih.2.2 z ht).2⟩

def low (J : Nat) (xs : List Entry) := xs.filter (fun e => decide (e.2<thresh J))
def count (xs : List Entry) : Nat := (xs.map Prod.snd).sum

theorem split_total (J : Nat) (xs : List Entry) :
    total xs=plus (total (low J xs)) (total (frequent J xs)) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨v,n⟩ := e
    by_cases h : n<thresh J
    · have loweq : low J ((v,n)::xs)=(v,n)::low J xs := by simp [low,h]
      have hieq : frequent J ((v,n)::xs)=frequent J xs := by simp [frequent,show ¬thresh J≤n by omega]
      rw [loweq,hieq,total,total,ih]
      apply Prod.ext <;> simp [plus,Int.add_assoc]
    · have loweq : low J ((v,n)::xs)=low J xs := by simp [low,h]
      have hieq : frequent J ((v,n)::xs)=(v,n)::frequent J xs := by simp [frequent,show thresh J≤n by omega]
      rw [loweq,hieq,total,total,ih]
      apply Prod.ext <;> simp [plus] <;> omega

theorem count_low (J : Nat) (xs : List Entry) : count (low J xs)≤xs.length*thresh J := by
  induction xs with
  | nil => simp [count,low]
  | cons e xs ih =>
    by_cases h : e.2<thresh J
    · have eq : low J (e::xs)=e::low J xs := by simp [low,h]
      rw [eq,List.length_cons,Nat.succ_mul]; change e.2+count (low J xs)≤_; omega
    · have eq : low J (e::xs)=low J xs := by simp [low,h]
      rw [eq,List.length_cons,Nat.succ_mul]; omega

theorem grid (J : Nat) (xs : List Vec) (nd : xs.Nodup) (h : ∀ v∈xs,norm J v) :
    xs.length ≤ (2*J+1)*(2*J+1) := by
  let values := ScalarFlat.weights J
  have mem {a : Int} (ha : a.natAbs≤J) : a∈values := by
    have x := Int.le_natAbs (a:=a); have y := Int.le_natAbs (a:=-a); rw [Int.natAbs_neg] at y
    exact ScalarFlat.mem_weights ⟨by omega,by omega⟩
  have card := nd.length_le_of_subset (l₂:=Height.cart values values) (by
    intro v hv; exact Height.mem_cart (mem (h v hv).1) (mem (h v hv).2))
  simpa [Height.length_cart,values,ScalarFlat.weights] using card

/-- Normalize any raw multiset of cycle effects. Each named type is nonzero and
was present in the original list. The low part consumes only polynomially many cycles. -/
theorem compress (vs : List Vec) (J : Nat) (jp : 0<J) (h : ∀ v∈vs, norm J v) :
    ∃ small large : List Entry,
      sumVec vs=plus (total small) (total large) ∧
      Independent large ∧ count small≤(2*J+1)*(2*J+1)*thresh J ∧
      ∀ e∈small++large, e.1∈vs ∧ e.1≠(0,0) ∧ norm J e.1 := by
  have raw := group_spec vs
  obtain ⟨ys,shape,sum,lex⟩ := minimize ((group vs).map Prod.fst) (group vs) rfl
  have types (e : Entry) (he : e∈ys) : e.1∈vs ∧ e.1≠(0,0) ∧ norm J e.1 := by
    have named := raw.2.2 e.1 (shape ▸ List.mem_map_of_mem he)
    exact ⟨named.1,named.2,h _ named.1⟩
  have parts := split_total J ys
  have ind := sparsity J jp ys lex (fun e he => ⟨(types e he).2.2,(types e he).2.1⟩)
  have size := grid J (ys.map Prod.fst) (shape ▸ raw.2.1) (by
    intro v hv; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv; exact (types e he).2.2)
  rw [List.length_map] at size
  refine ⟨low J ys,frequent J ys,raw.1.symm.trans (sum.symm.trans parts),ind,
    Nat.le_trans (count_low J ys) (Nat.mul_le_mul_right _ size),?_⟩
  intro e he
  rcases List.mem_append.mp he with l|r
  · exact types e (List.mem_filter.mp l).1
  · exact types e (List.mem_filter.mp r).1

end Planar.Paths.Sparse
