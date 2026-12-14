import Palette

namespace AckermannBVASS.Rows
open Rank Trees Relations

def restrictTo (F : Form D d) (x : Vec d) : Form D d :=
  F.join (point D x) (Presburger.vectorEq (Fin.castAdd d) (Fin.natAdd d)) (Fin.castAdd d)

theorem restrict_spec (F : Form D d) (x z : Vec d) :
    (restrictTo F x).atVec z ↔ F.atVec x ∧ z = x := by
  rw [restrictTo,Form.join_spec]
  simp only [point_spec,Presburger.vectorEq_correct,pack_l,pack_r]
  constructor
  · rintro ⟨u,v,⟨ok,rfl⟩,eq,rfl⟩
    obtain rfl := funext eq
    exact ⟨ok,funext fun j => pack_l ..⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨z,z,⟨ok,rfl⟩,fun _ => rfl,funext fun j => (pack_l ..).symm⟩

def query (solve : Unary.Solver D d) (F : Form D d) (x : Vec d) : Bool :=
  !(solve (restrictTo F x)).colours.isEmpty

theorem query_spec (solve : Unary.Solver D d) (F : Form D d) (x : Vec d) :
    query solve F x = true ↔ F.atVec x := by
  simp only [query,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro ne
    obtain ⟨c,_⟩ := List.exists_mem_of_ne_nil _ ne
    exact ((restrict_spec F x _).mp c.base_mem).1
  · intro h
    obtain ⟨c,hc,_⟩ := (solve (restrictTo F x)).covers x ((restrict_spec ..).mpr ⟨h,rfl⟩)
    exact List.ne_nil_of_mem hc

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q) (A : Sets D d q)
    (extra : List (Ranked (grammar (system T) (fun u => (A u).atVec))))

def decideRoot (p : Fin q) (x : Vec d) :=
  query solve (compile solve le T A (mix solve (system T) A extra).get p) x

theorem decideRoot_spec (bin : Binary (system T))
    (free : ∀ p x, (A p).atVec x → Reach (system T) p x)
    (cover : outside (system T) A extra) (p : Fin q) (x : Vec d) :
    decideRoot solve le T A extra p x = true ↔ Reach (system T) p x := by
  rw [decideRoot,query_spec]
  exact compile_correct solve le bin free A (fun _ _ => Iff.rfl)
    (mix_cover solve (system T) A extra cover) p x

end AckermannBVASS.Rows
