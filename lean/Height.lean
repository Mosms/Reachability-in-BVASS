import Input
import AckermannBVASS.PruningBound

namespace AckermannBVASS.Height
open Relations Trees Rows

def small (S : System (Fin q) d) (n : Nat) (p : Fin q) (x : Vec d) :=
  ∃ t : Tree d (Fin q), t.root = (p,x) ∧ t.Valid S ∧ t.height ≤ n

def children (F : Sets D d q) : List (Fin q) → Form D d
  | [] => point D (zero d)
  | p::ps => (F p).post ((children F ps).action (fun _ => 0))

theorem children_spec (F : Sets D d q) (S : System (Fin q) d) (n : Nat)
    (ok : ∀ p x, (F p).atVec x ↔ small S n p x) (ps : List (Fin q)) (z : Vec d) :
    (children F ps).atVec z ↔ ∃ ts : List (Tree d (Fin q)),
      ts.map (fun t => t.root.1) = ps ∧ (∀ t ∈ ts, t.Valid S ∧ t.height ≤ n) ∧
      z = sumList (ts.map (fun t => t.root.2)) := by
  induction ps generalizing z with
  | nil =>
    rw [children,point_spec]
    constructor
    · rintro rfl; exact ⟨[],rfl,by simp,by funext j; simp [zero,sumList]⟩
    · rintro ⟨ts,h,_,rfl⟩
      simp at h
      subst ts
      funext j
      simp [zero,sumList]
  | cons p ps ih =>
    simp only [children,Form.post_spec,Form.action_spec,ok,ih]
    constructor
    · rintro ⟨u,⟨t,rt,hv,ht⟩,_,⟨ts,cs,all,rfl⟩,eq⟩
      refine ⟨t::ts,by simp [rt,cs],?_,funext fun j => ?_⟩
      · intro v h
        rcases List.mem_cons.mp h with rfl | mem
        · exact ⟨hv,ht⟩
        · exact all v mem
      · have := eq j
        simp [sumList,rt] at this ⊢
        omega
    · rintro ⟨ts,cs,all,rfl⟩
      cases ts with
      | nil => contradiction
      | cons t ts =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj cs
        refine ⟨_,⟨t,rfl,all t List.mem_cons_self⟩,_,⟨ts,rfl,
          fun u h => all u (List.mem_cons_of_mem _ h),rfl⟩,fun j => ?_⟩
        simp [sumList]
        rfl

def roots (T : Table D d q) : Nat → Sets D d q
  | 0 => fun _ => Form.union ([] : List (Form D d)) id
  | n+1 => fun r =>
    Form.union (T.filter fun t => t.1.target == r) fun t =>
      (children (roots T n) t.1.children).post (t.2.action t.1.update)

theorem roots_spec (T : Table D d q) (n : Nat) (p : Fin q) (x : Vec d) :
    (roots T n p).atVec x ↔ small (system T) n p x := by
  induction n generalizing p x with
  | zero =>
    simp only [roots,Form.union_spec,List.not_mem_nil,false_and,exists_false, false_iff]
    rintro ⟨t,_,_,h⟩
    have := t.height_pos
    omega
  | succ n ih =>
    rw [roots,Form.union_spec]
    simp only [List.mem_filter,beq_iff_eq,Form.post_spec,Form.action_spec,children_spec _ _ _ ih]
    constructor
    · rintro ⟨⟨r,F⟩,⟨mem,rfl⟩,_,⟨ts,cs,all,rfl⟩,v,ok,eq⟩
      refine ⟨.node r v x ts,rfl,Tree.valid_node ⟨_,List.mem_map.mpr ⟨(r,F),mem,rfl⟩,ok⟩
        cs (fun j => ?_) (fun t h => (all t h).1),Tree.height_node_le.mpr (fun t h => (all t h).2)⟩
      have := eq j
      dsimp at this
      omega
    · rintro ⟨⟨r,v,z,ts⟩,rt,hv,ht⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rt
      rw [Tree.Valid] at hv
      obtain ⟨⟨X,mem,ok⟩,cs,eq,all⟩ := hv
      obtain ⟨⟨u,F⟩,hu,h⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨_,⟨hu,rfl⟩,_,⟨ts,cs,fun t h => ⟨all t h,Tree.height_node_le.mp ht t h⟩,
        rfl⟩,v,ok,fun j => ?_⟩
      have := eq j
      omega

end AckermannBVASS.Height
