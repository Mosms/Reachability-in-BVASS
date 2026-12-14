import Unary

namespace AckermannBVASS.Trees
open Rank Spine Relations

abbrev Sets (D d q : Nat) := Fin q → Form D d
abbrev Pairs (D d q : Nat) := Fin q → Matrix D d q
variable {G : Grammar (Fin q) d} {C : Palette G m}

def PairSpec (G : Grammar (Fin q) d) (P : Pairs D d q) :=
  ∀ s p r u z, (P s p r).rel u z ↔ ∃ a, (G.pair p s r a ∨ G.pair s p r a) ∧
    ∀ j, (z j : Int) = (u j : Int) + a j

def actions (C : Palette G m) (P : Pairs D d q) (F : Sets D d q) : Matrix D d q :=
  fun p r => Form.union (List.finRange m) fun i =>
    ((F (C i).state).action (fun _ => 0)).thenRel (P (C i).state p r)

def Level (G : Grammar (Fin q) d) (h : Nat) (F : Sets D d q) :=
  ∀ p x, (F p).atVec x ↔ AtMost G h p x

variable {P : Pairs D d q} {F I : Sets D d q} {B : Matrix D d q}

theorem act_spec (cover : Covers C) (pair : PairSpec G P) (pos : 1 ≤ h)
    (lower : Level G h F) : Actions (sideNetwork cover h pos) (actions C P F) := by
  intro p r x z
  unfold Level at lower
  unfold PairSpec at pair
  simp only [actions,Form_union_rel,List.mem_finRange,true_and,Form.then_spec,
    Form.action_spec,lower,pair]
  constructor
  · rintro ⟨i,u,⟨v,ok,sum⟩,a,slot,eq⟩
    refine ⟨i,a,v,slot,ok,fun j => ?_⟩
    have hh := sum j
    simp at hh
    have := eq j
    omega
  · rintro ⟨i,a,v,slot,ok,eq⟩
    refine ⟨i,add x v,⟨v,ok,fun j => by simp [add]⟩,a,slot,fun j => ?_⟩
    simpa [add] using eq j

theorem transfer (cover : Covers C) (pos : 1 ≤ h) (pos' : 1 ≤ l)
    (t : Run (sideNetwork cover h pos) p x k r z) (e : k = 0) :
    Run (sideNetwork cover l pos') p x 0 r z := by
  induction t with
  | nil => exact .nil
  | edge _ rule eq ih => exact .edge (ih e) rule eq
  | @frozen _ _ _ i _ _ _ _ slot eq ih => exact .frozen (i := i) (ih e) slot eq
  | free => contradiction

def layers (C : Palette G m) (P : Pairs D d q) (B : Matrix D d q)
    (I F : Sets D d q) : Nat → Sets D d q
  | 0 => F
  | n+1 => applyTo (unroll B (actions C P (layers C P B I F n)) (limit C)) I

theorem layers_spec (cover : Covers C) (pair : PairSpec G P)
    (core : Core (sideNetwork cover 1 (by decide)) B)
    (init : Level G 0 I) (first : Level G 1 F) (n : Nat) :
    Level G (n+1) (layers C P B I F n) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    have pos : 1 ≤ n+1 := by omega
    have fixed : Core (sideNetwork cover (n+1) pos) B := by
      intro p r x z
      rw [core]
      exact ⟨fun t => transfer cover _ _ t rfl,fun t => transfer cover _ _ t rfl⟩
    intro r z
    rw [layers,applyTo_spec]
    have act := act_spec cover pair pos ih
    constructor
    · rintro ⟨p,x,b,path⟩
      obtain ⟨_,t⟩ := (unroll_spec fixed act p r x z).mp path
      exact side_sound ((init p x).mp b) t
    · intro t
      obtain ⟨p,x,k,b,path⟩ := side_trace cover pos t (Nat.le_refl _)
      exact ⟨p,x,(init p x).mpr b,(unroll_spec fixed act p r x z).mpr ⟨k,path⟩⟩

theorem roots {S : System (Fin q) d} {Z : Fin q → Vec d → Prop}
    (bin : Binary S) (zok : ∀ p x, Z p x → Reach S p x)
    {C : Palette (grammar S Z) m} (cover : Covers C)
    (pair : PairSpec (grammar S Z) P) (core : Core (sideNetwork cover 1 (by decide)) B)
    (init : Level (grammar S Z) 0 I) (first : Level (grammar S Z) 1 F)
    (p : Fin q) (x : Vec d) :
    (layers C P B I F (limit C) p).atVec x ↔ Reach S p x := by
  rw [layers_spec cover pair core init first,compression_iff bin zok cover,Nat.add_comm 1]

end AckermannBVASS.Trees
