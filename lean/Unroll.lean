import Relations

namespace AckermannBVASS.Spine
open Relations

variable {N : Network Q d m}

theorem chain (a : Run N p x k q y) (b : Run N q y l r z) : Run N p x (k+l) r z := by
  induction b with
  | nil => exact a
  | edge _ rule eq ih => exact .edge ih rule eq
  | frozen _ slot eq ih => exact .frozen ih slot eq
  | free _ slot ok eq ih => exact .free ih slot ok eq

def FreeStep (N : Network Q d m) (p : Q) (x : Vec d) (r : Q) (z : Vec d) :=
  ∃ i a v, N.slot i p r a ∧ N.allowed i v ∧ pay x v a z

theorem lastFree (t : Run N p x k r z) (eq : k = n+1) :
    ∃ q u s v, Run N p x n q u ∧ FreeStep N q u s v ∧ Run N s v 0 r z := by
  induction t with
  | nil => omega
  | edge _ rule pay' ih =>
    obtain ⟨q,u,s,v,left,mid,right⟩ := ih eq
    exact ⟨q,u,s,v,left,mid,.edge right rule pay'⟩
  | frozen _ slot pay' ih =>
    obtain ⟨q,u,s,v,left,mid,right⟩ := ih eq
    exact ⟨q,u,s,v,left,mid,.frozen right slot pay'⟩
  | free before slot ok pay' =>
    cases Nat.succ.inj eq
    exact ⟨_,_,_,_,before,⟨_,_,_,slot,ok,pay'⟩,.nil⟩

abbrev Matrix (D d q : Nat) := Fin q → Fin q → Form D (d+d)

def exactCount (B A : Matrix D d q) : Nat → Matrix D d q
  | 0 => B
  | k+1 => fun p r =>
    Form.union (List.finRange q) fun u =>
      Form.union (List.finRange q) fun v =>
        ((exactCount B A k p u).thenRel (A u v)).thenRel (B v r)

variable {B A : Matrix D d q} {M : Network (Fin q) d m}

def Core (M : Network (Fin q) d m) (B : Matrix D d q) :=
  ∀ p r x z, (B p r).rel x z ↔ Run M p x 0 r z

def Actions (M : Network (Fin q) d m) (A : Matrix D d q) :=
  ∀ p r x z, (A p r).rel x z ↔ FreeStep M p x r z

theorem Form_union_rel (l : List α) (f : α → Form D (d+d)) (x y : Vec d) :
    (Form.union l f).rel x y ↔ ∃ i ∈ l, (f i).rel x y := Form.union_spec .. 

theorem exactCount_spec (core : Core M B) (actions : Actions M A) (n : Nat)
    (p r : Fin q) (x z : Vec d) :
    (exactCount B A n p r).rel x z ↔ Run M p x n r z := by
  induction n generalizing p r x z with
  | zero => exact core p r x z
  | succ n ih =>
    rw [exactCount]
    unfold Core at core
    unfold Actions at actions
    simp only [Form_union_rel,List.mem_finRange,true_and,Form.then_spec,core,actions,ih]
    constructor
    · rintro ⟨u,v,y,⟨w,left,⟨_,_,_,slot,ok,eq⟩⟩,right⟩
      exact chain (k := n+1) (l := 0) (.free left slot ok eq) right
    · intro t
      obtain ⟨u,w,v,y,left,mid,right⟩ := lastFree t rfl
      exact ⟨u,v,y,⟨w,left,mid⟩,right⟩

def unroll (B A : Matrix D d q) (K : Nat) : Matrix D d q :=
  fun p r => Form.union (List.range (K+1)) fun n => exactCount B A n p r

theorem unroll_spec (core : Core M B) (actions : Actions M A) (p r : Fin q) (x z : Vec d) :
    (unroll B A (bound M) p r).rel x z ↔ ∃ n, Run M p x n r z := by
  rw [unroll,Form_union_rel]
  simp only [List.mem_range,Nat.lt_succ_iff,exactCount_spec core actions]
  constructor
  · rintro ⟨n,_,t⟩; exact ⟨n,t⟩
  · rintro ⟨_,t⟩; exact compress t

def applyTo (L : Matrix D d q) (I : Fin q → Form D d) (r : Fin q) : Form D d :=
  Form.union (List.finRange q) fun p => (I p).post (L p r)

theorem applyTo_spec (L : Matrix D d q) (I : Fin q → Form D d) (r : Fin q) (z : Vec d) :
    (applyTo L I r).atVec z ↔ ∃ p x, (I p).atVec x ∧ (L p r).rel x z := by
  simp only [applyTo,Form.union_spec,List.mem_finRange,true_and,Form.post_spec]

end AckermannBVASS.Spine
