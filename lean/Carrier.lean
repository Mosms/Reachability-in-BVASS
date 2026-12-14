import CompactEdges

namespace AckermannBVASS.Compact
open Rows Rank

theorem unique {L : List α} (nodup : L.Nodup) (i j : Fin L.length) (h : L.get i = L.get j) :
    i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nodup
    refine Fin.cases ?_ (fun i => ?_) i h <;> clear h
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · intro eq
        change a = L.get j at eq
        exact (no (eq.symm ▸ List.get_mem L j)).elim
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro eq
        change L.get i = a at eq
        exact (no (eq ▸ List.get_mem L i)).elim
      · intro eq
        exact congrArg Fin.succ (ih nd i j eq)

variable (T : Table D d q) (p : Fin q)

def states := (List.finRange q).filter fun r =>
  r == p || T.any (fun t => !t.1.children.isEmpty && t.1.target == r)

theorem mem (r : Fin q) :
    r ∈ states T p ↔ r = p ∨ ∃ t ∈ T, t.1.children ≠ [] ∧ t.1.target = r := by
  simp [states]

def name := (states T p).get

def index : Fin (states T p).length :=
  ⟨_,List.idxOf_lt_length_iff.mpr ((mem T p p).mpr (.inl rfl))⟩

theorem named : name T p (index T p) = p := List.getElem_idxOf _

theorem injective (i j) (eq : name T p i = name T p j) : i = j :=
  unique ((List.nodup_finRange _).filter _) i j eq

theorem total : Total T (name T p) := by
  intro t ht ne
  exact List.mem_iff_get.mp ((mem ..).mpr (.inr ⟨t,ht,ne,rfl⟩))

theorem included (bin : Binary (system T)) (w : Walk (system T) k p r) :
    ∃ i, name T p i = r := by
  have extend {u r k} (h : Walk (system T) k u r) (start : ∃ i, name T p i = u) :
      ∃ i, name T p i = r := by
    induction h with
    | nil => exact start
    | cons e _ ih => exact ih (lands T _ (total T p) (spine T bin e))
  exact extend w ⟨_,named T p⟩

variable (solve : Unary.Solver D d) (le : d ≤ D)
local notation "U" => table solve le T (name T p)

theorem strong (bin : Binary (system T)) (conn : Component.Connected T p) : Dimension.Strong U := by
  have loop (i) : Walk (system T) (q-1) p (name T p i) ∧ Walk (system T) (q-1) (name T p i) p := by
    rcases (mem T p _).mp (List.get_mem (states T p) i) with eq | ⟨t,ht,ne,eq⟩
    · change name T p i = p at eq
      rw [eq]; exact ⟨.nil,.nil⟩
    · change t.1.target = name T p i at eq
      rw [← eq]
      exact conn t ht ne
  intro i j
  exact walk solve le T _ (total T p) (injective T p) bin
    (Component.concat (loop i).2 (loop j).1) rfl rfl

theorem has_side (bin : Binary (system T)) (f : Fork (system T) k p) :
    ∃ i, Residue.side U i := by
  obtain ⟨i,hi⟩ := included T p bin f.first
  obtain ⟨j,hj⟩ := included T p bin f.second
  have e : rule (system T) [f.left,f.right] f.parent (addEffect f.update (intVec f.choice)) :=
    ⟨_,_,_,f.rule,f.valid,rfl⟩
  obtain ⟨r,hr⟩ := target T _ (total T p) e
  exact ⟨j,i,r,_,.inl ((two solve le T _ ..).mpr (by rw [hi,hj,hr]; exact e))⟩

end AckermannBVASS.Compact
