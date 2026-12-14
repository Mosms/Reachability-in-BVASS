import StoreRank
namespace AckermannBVASS.SideLayers
open Spine Rows Rank Trees Relations
variable (T : Table D d q) (solve : Unary.Solver D d) (le : d ≤ D) (A : Sets D d q)
def Z (p : Fin q) := (A p).atVec
local notation "G" => grammar (system T) (Z A)

def pair (F : Sets D d q) (r : Fin q) :=
  Form.union (List.finRange q) fun s => Form.union (List.finRange q) fun p =>
    ((F p).post ((F s).action (fun _ => 0))).post (pairs T s p r)

theorem pair_spec (F : Sets D d q) (r : Fin q) (z : Vec d) :
    (pair T F r).atVec z ↔ ∃ p s x y a, (F p).atVec x ∧ (F s).atVec y ∧
      ((G).pair p s r a ∨ (G).pair s p r a) ∧
      ∀ j, (z j : Int) = (x j : Int) + y j + a j := by
  have pr := pairs_spec T (Z A)
  unfold PairSpec at pr
  simp only [pair,Form.union_spec,List.mem_finRange,true_and,Form.post_spec,
    Form.action_spec,pr]
  constructor
  · rintro ⟨s,p,u,⟨x,h,y,g,f⟩,a,e,b⟩
    refine ⟨p,s,x,y,a,h,g,e,fun j => ?_⟩
    have := f j
    simp at this
    have := b j
    omega
  · rintro ⟨p,s,x,y,a,h,g,e,b⟩
    exact ⟨s,p,add x y,⟨x,h,y,g,fun j => by simp [add]⟩,a,e,fun j => by simpa [add] using b j⟩

def layer : Nat → Sets D d q
  | 0 => applyTo (Unary.compile solve (singles T) le) (seed T A)
  | n+1 =>
    let F := layer n
    applyTo (Unary.compile solve (singles T) le)
      (fun r => Form.union [true,false] fun b => if b then F r else pair T F r)

local notation "L" => layer T solve le A

theorem next (n : Nat) (r : Fin q) (z : Vec d) :
    (L (n+1) r).atVec z ↔ ∃ p x, ((L n p).atVec x ∨ (pair T (L n) p).atVec x) ∧
      Path (Unary.graph (singles T)) p x r z := by
  rw [layer,close_spec]
  simp [Form.union_spec,or_comm]

theorem grow (h : (L n p).atVec x) : (L (n+1) p).atVec x :=
  (next ..).mpr ⟨_,_,.inl h,.nil⟩

theorem mono (h : (L n p).atVec x) (e : n ≤ m) : (L m p).atVec x := by
  induction e with
  | refl => exact h
  | step _ ih => exact grow _ _ _ _ ih

theorem start (h : (G).base p x) : (L n p).atVec x := by
  apply mono T solve le A (n := 0) _ (Nat.zero_le _)
  exact (initial T (Z A) solve le A (fun _ _ => Iff.rfl) ..).mpr (.start h)

theorem unary (h : (L n p).atVec x) (e : (G).unary p r a)
    (eq : ∀ j, (z j : Int) = (x j : Int) + a j) : (L n r).atVec z := by
  cases n with
  | zero =>
    have init := initial T (Z A) solve le A (fun _ _ => Iff.rfl)
    exact (init ..).mpr (.one e ((init ..).mp h) eq)
  | succ n =>
    obtain ⟨u,v,b,path⟩ := (next ..).mp h
    exact (next ..).mpr ⟨u,v,b,path.trans (.cons ((single_step T (Z A) ..).mpr ⟨_,e,eq⟩) .nil)⟩

theorem sound (safe : ∀ p x, Z A p x → Reach (system T) p x)
    (h : (L n p).atVec x) : Reach (system T) p x := by
  induction n generalizing p x with
  | zero => exact Rank.sound safe ((initial T (Z A) solve le A (fun _ _ => Iff.rfl) ..).mp h)
  | succ n ih =>
    obtain ⟨u,v,hv,path⟩ := (next ..).mp h
    have b : Reach (system T) u v := by
      rcases hv with a | a
      · exact ih a
      obtain ⟨p,s,x,y,a,h,g,e,f⟩ := (pair_spec T A ..).mp a
      exact Rank.sound (Z := Reach (system T)) (fun _ _ h => h)
        (.two e (.up (.start (.inl (ih h)))) (.start (.inl (ih g))) f)
    clear h hv
    induction path with
    | nil => exact b
    | cons e _ step =>
      obtain ⟨a,u,eq⟩ := (single_step T (Z A) ..).mp e
      exact step (Rank.sound (Z := Reach (system T)) (fun _ _ h => h)
        (.one u (.start (.inl b)) eq))
end AckermannBVASS.SideLayers
