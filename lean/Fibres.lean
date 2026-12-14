import SiblingStage

namespace AckermannBVASS.Siblings
open Relations Rows Trees

variable (sel : Fin n → Fin d)

def fibre (F : Form D d) (z : Vec n) : Form D d :=
  F.join (point D z) (Presburger.vectorEq (fun j => (sel j).castAdd n)
    (Fin.natAdd d)) (Fin.castAdd n)

theorem fibre_spec (F : Form D d) (z : Vec n) (x : Vec d) :
    (fibre sel F z).atVec x ↔ F.atVec x ∧ project sel x = z := by
  rw [fibre,Form.join_spec]
  simp only [point_spec,Presburger.vectorEq_correct,pack_l,pack_r]
  constructor
  · rintro ⟨u,v,⟨ok,rfl⟩,eq,rfl⟩
    have h : project (Fin.castAdd n) (pack u v) = u := funext fun _ => pack_l ..
    rw [h]
    exact ⟨ok,funext eq⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨x,_,⟨ok,rfl⟩,fun _ => rfl,funext fun j => (pack_l ..).symm⟩

variable (H : Nat) (F : Sets D d q) (test : Fin q → Vec n → Bool)

def selectBox (p : Fin q) :=
  Form.union ((boxVectors H n).filter (test p)) (fibre sel (F p))

theorem select_spec (p : Fin q) (x : Vec d) :
    (selectBox sel H F test p).atVec x ↔
    (F p).atVec x ∧ inside sel H x ∧ test p (project sel x) = true := by
  simp only [selectBox,Form.union_spec,List.mem_filter,boxVectors_correct,fibre_spec]
  constructor
  · rintro ⟨z,⟨le,h⟩,ok,rfl⟩
    exact ⟨ok,le,h⟩
  · rintro ⟨ok,le,h⟩
    exact ⟨_,⟨le,h⟩,ok,rfl⟩

variable (solve : Unary.Solver D d)

def lifts :=
  (box q n H).filterMap fun z =>
    (Height.witness solve (fibre sel (F z.1) z.2)).map (Prod.mk z.1)

def marks := (lifts sel H F solve).map fun u => (u.1, project sel u.2)

theorem lift_sound {u : Mark q d} (h : u ∈ lifts sel H F solve) :
    (F u.1).atVec u.2 ∧ inside sel H u.2 := by
  obtain ⟨z,hz,ok⟩ := List.mem_filterMap.mp h
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨v,eq⟩ := (fibre_spec ..).mp (Height.witness_sound _ _ hx)
  exact ⟨v,show ∀ j, project sel x j ≤ H by rw [eq]; exact (box_mem _).mp hz⟩

theorem marks_spec (p : Fin q) (z : Vec n) :
    (p,z) ∈ marks sel H F solve ↔ ∃ x, (F p).atVec x ∧ inside sel H x ∧ project sel x = z := by
  constructor
  · intro h
    obtain ⟨⟨r,x⟩,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨x,(lift_sound sel H F solve m).1,(lift_sound sel H F solve m).2,rfl⟩
  · rintro ⟨x,hx,le,rfl⟩
    have ok := (Height.witness_spec solve (fibre sel (F p) (project sel x))).mpr
      ⟨x,(fibre_spec ..).mpr ⟨hx,rfl⟩⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ok
    have he := ((fibre_spec ..).mp (Height.witness_sound _ _ hy)).2
    exact List.mem_map.mpr ⟨(p,y),List.mem_filterMap.mpr ⟨(p,project sel x),
      (box_mem _).mpr le,Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩⟩,Prod.ext rfl he⟩

theorem marks_size : (marks sel H F solve).length ≤ q*(H+1)^n := by
  rw [marks,List.length_map,← box_size]
  exact List.length_filterMap_le ..

end AckermannBVASS.Siblings
