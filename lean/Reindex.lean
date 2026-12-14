import Restore
namespace AckermannBVASS.Reindex
open Arity Rank Rows Restore Relations Trees

def Compatible (S : System Q d) (T : System R d) (f : Q → R) :=
  ∀ r ∈ S.rules, (rename f r.1,r.2) ∈ T.rules

theorem map_reach {S : System Q d} {T : System R d} (f : Q → R)
    (ok : Compatible S T f) (r : Reach S p x) : Reach T (f p) x := by
  apply reach_covered (U := fun s y => Reach T (f s) y) _ r
  intro a v z ts h ih
  rw [Tree.Valid] at h
  obtain ⟨⟨X,mem,hv⟩,cs,eq,_⟩ := h
  let ys := ts.map fun t => (f t.root.1,t.root.2)
  have valid : ∀ y ∈ ys, Reach T y.1 y.2 := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact ih t ht
  obtain ⟨us,roots,good⟩ := collect ys valid
  have left := congrArg (List.map Prod.fst) roots
  have right := congrArg (List.map Prod.snd) roots
  simp only [ys,List.map_map,Function.comp_def] at left right
  refine ⟨.node (rename f a) v z us,rfl,Tree.valid_node ⟨X,ok (a,X) mem,hv⟩ ?_ ?_ good⟩
  · simp [rename,← cs,Function.comp_def,left]
  · rw [right]; exact eq

variable (rs : List (LabelledRule Q d)) (dim : ∀ r ∈ rs, r.label.BoundedDimension D)

def indexed (f : Q → Fin q) : Table D d q :=
  rs.attach.map fun r => (rename f r.val.transition,⟨r.val.label,by exact dim r.val r.property⟩)

theorem binary (f : Q → Fin q) (h : Binary (labelledSystem rs)) :
    Binary (system (indexed rs dim f)) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  have l : r.val.transition.children.length ≤ 2 :=
    h _ (List.mem_map.mpr ⟨r.val,r.property,rfl⟩)
  simpa [rename] using l

theorem indexed_spec (f : Q → Fin q) (g : Fin q → Q) (inv : ∀ p, g (f p) = p)
    (p : Q) (x : Vec d) :
    Reach (system (indexed rs dim f)) (f p) x ↔ Reach (labelledSystem rs) p x := by
  constructor
  · intro t
    have ok : Compatible (system (indexed rs dim f)) (labelledSystem rs) g := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
      refine List.mem_map.mpr ⟨r.val,r.property,?_⟩
      simp [rename,Function.comp_def,inv,Form.atVec]
    simpa only [inv] using map_reach g ok t
  · apply map_reach f
    intro a h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨⟨u,hu⟩,List.mem_attach ..,rfl⟩,rfl⟩

structure Full (T : Table D d q) where
  form : Sets D d q
  spec : ∀ p x, (form p).atVec x ↔ Reach (system T) p x

abbrev Engine (D d : Nat) := ∀ {q} (T : Table D d q), Binary (system T) → Full T

def lower (engine : Engine D d) : SolveLower D d q B := by
  intro rs dim bin
  let L := (List.finRange q).flatMap fun p => (List.finRange (B+1)).map (Prod.mk p)
  let f := number L
  let A := engine (indexed rs dim f) (binary rs dim f bin)
  refine ⟨fun p => A.form (f p),fun p x => (A.spec _ _).trans
    (indexed_spec rs dim f (readState L p) ?_ p x)⟩
  rintro ⟨u,v⟩
  exact read_num p (List.mem_flatMap.mpr
    ⟨u,List.mem_finRange _,List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩⟩)

end AckermannBVASS.Reindex
