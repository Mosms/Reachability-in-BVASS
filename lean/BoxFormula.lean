import WordUpper
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}


inductive Inside (M : Nat) (G : Graph Q d) : Q → Vec d → Q → Vec d → Prop
  | nil {a} : norm a ≤ M → Inside M G p a p a
  | cons {a} : norm a ≤ M → step G p q a y → Inside M G q y r z → Inside M G p a r z

theorem Inside.path {G : Graph Q d} (h : Inside M G p x q y) : Path G p x q y := by
  induction h with
  | nil => exact .nil
  | cons _ e _ ih => exact .cons e ih

def Checks (M : Nat) (t : PathTest d) (x : Vec d) :=
  Inside M t.vass.graph t.source (fun j => x (t.input j)) t.target (fun j => x (t.output j))

def Cut (B M : Nat) (F : Form D d) (x : Vec d) :=
  ∃ c ∈ F.body, ∃ y : Vec c.variables, norm y ≤ B ∧ x = project c.free y ∧
    c.filter.holds y ∧ ∀ t ∈ c.tests, Checks M t y

theorem Cut.sound (h : Cut B M F x) : F.atVec x := by
  obtain ⟨c,m,y,_,rfl,g,a⟩ := h
  exact ⟨c,m,y,fun _ => rfl,g,fun t l => (a t l).path⟩

theorem project_small {y : Vec e} (f : Fin d → Fin e) (l : norm y ≤ B) :
    norm (project f y) ≤ B :=
  norm_upper _ fun i => Nat.le_trans (norm_covers _ (f i)) l

theorem Cut.small (h : Cut B M F x) : norm x ≤ B := by
  obtain ⟨c,_,y,l,rfl,_⟩ := h
  exact project_small _ l

theorem Cut.union {L : List α} {A : α → Form D d} (h : Cut B M (Form.union L A) x) :
    ∃ i ∈ L, Cut B M (A i) x := by
  obtain ⟨c,m,g⟩ := h
  obtain ⟨i,a,b⟩ := List.mem_flatMap.mp m
  exact ⟨i,a,c,b,g⟩

theorem Cut.join {H : Presburger (d+e)} {s : Fin k → Fin (d+e)} {z : Vec k}
    (h : Cut B M (F.join G H s) z) :
    ∃ x y, (Cut B M F x ∧ Cut B M G y) ∧ H.holds (pack x y) ∧ z = project s (pack x y) := by
  obtain ⟨c,m,h⟩ := h
  obtain ⟨c',m',rfl⟩ := List.mem_map.mp m
  obtain ⟨c'',m'',rfl⟩ := List.mem_map.mp m'
  obtain ⟨a,ma,t⟩ := List.mem_flatMap.mp m''
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp t
  obtain ⟨w,l,eq,⟨⟨ga,gb⟩,gh⟩,v⟩ := h
  let u : Fin a.variables → Fin (a.variables+b.variables) := Fin.castAdd b.variables
  let r : Fin b.variables → Fin (a.variables+b.variables) := Fin.natAdd a.variables
  let x := project a.free (project u w)
  let y := project b.free (project r w)
  have rep : pack x y = project (a.product b).free w := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [x,project,Disjunct.product,u]
    · simp [y,project,Disjunct.product,r]
  refine ⟨x,y,⟨⟨a,ma,_,project_small u l,rfl,(Presburger.rename_correct _ u w).mp ga,?_⟩,
    ⟨b,mb,_,project_small r l,rfl,(Presburger.rename_correct _ r w).mp gb,?_⟩⟩,?_,?_⟩
  · intro t m
    exact v (t.rename u) (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  · intro t m
    exact v (t.rename r) (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  · rw [rep]; exact (Presburger.rename_correct H (a.product b).free w).mp gh
  rw [rep]; exact eq

end AckermannBVASS.ClockTM
