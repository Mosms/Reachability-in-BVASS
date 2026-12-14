import Dependency

namespace AckermannBVASS.Component
open Rank Rows Relations Trees

variable (solve : Unary.Solver D d) (T : Table D d q)
local notation "E" => edges solve T
variable (p : Fin q) (A : Sets D d q)

def Known := ∀ s, (preds E s).length < (preds E p).length →
  ∀ y, (A s).atVec y ↔ Reach (system T) s y

def leaf (s : Fin q) : Rule D d q := (⟨[],fun _ => 0,s⟩,A s)

def component : Table D d q :=
  T.filter (fun t => enabled solve T t && region E p t.1.target) ++
    ((preds E p).filter (fun s => !region E p s)).map (leaf A)

theorem mem (t : Rule D d q) : t ∈ component solve T p A ↔
    (t ∈ T ∧ enabled solve T t = true ∧ region E p t.1.target = true) ∨
    ∃ s, (leads E s p = true ∧ region E p s = false) ∧ leaf A s = t := by
  simp only [component,List.mem_append,List.mem_filter,Bool.and_eq_true,List.mem_map,
    pred_mem,Bool.not_eq_true']

theorem binary (bin : Binary (system T)) : Binary (system (component solve T p A)) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rcases (mem ..).mp ht with ⟨h,_,_⟩ | ⟨s,_,rfl⟩
  · exact bin _ (List.mem_map.mpr ⟨t,h,rfl⟩)
  · simp [leaf]

variable {solve T p A}

theorem external (h : leads (edges solve T) s p = true) (out : region (edges solve T) p s = false)
    (ok : (A s).atVec x) : Reach (system (component solve T p A)) s x := by
  have hm : leaf A s ∈ component solve T p A := (mem ..).mpr (.inr ⟨s,⟨h,out⟩,rfl⟩)
  exact ⟨.node (leaf A s).1 x x [],rfl,Tree.valid_node
    ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,ok⟩ rfl (fun j => by simp [leaf,sumList]) (by simp)⟩

theorem sound (known : Known solve T p A)
    (run : Reach (system (component solve T p A)) s x) : Reach (system T) s x := by
  apply reach_covered _ run
  intro r v y ts hv ih
  rw [Tree.Valid] at hv
  obtain ⟨⟨X,hX,ok⟩,cs,eq,_⟩ := hv
  obtain ⟨t,ht,e⟩ := List.mem_map.mp hX
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rcases (mem ..).mp ht with ⟨h,_,_⟩ | ⟨s,⟨h,out⟩,rfl⟩
  · have aux : ∀ z ∈ ts.map Tree.root, Reach (system T) z.1 z.2 := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      exact ih u hu
    obtain ⟨us,roots,valid⟩ := Arity.collect _ aux
    have left := congrArg (List.map Prod.fst) roots
    have right := congrArg (List.map Prod.snd) roots
    simp only [List.map_map,Function.comp_def] at left right
    exact ⟨.node t.1 v y us,rfl,Tree.valid_node ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,ok⟩
      (left.trans cs) (by rw [right]; exact eq) valid⟩
  · simp [leaf] at cs
    subst ts
    have same : y = v := by
      funext j
      have := eq j
      simp [leaf,sumList] at this
      omega
    subst y
    exact (known s (decrease _ h out) _).mp ok

theorem complete (known : Known solve T p A) (run : Reach (system T) s x)
    (pred : leads (edges solve T) s p = true) :
    Reach (system (component solve T p A)) s x := by
  let U := system (component solve T p A)
  apply reach_covered (U := fun a u => leads (edges solve T) a p = true → Reach U a u) _ run pred
  intro r v y ts hv ih path
  cases inside : region (edges solve T) p r.target with
  | false =>
    exact external path inside ((known _ (decrease _ path inside) _).mpr ⟨_,rfl,hv⟩)
  | true =>
    rw [Tree.Valid] at hv
    obtain ⟨⟨X,hX,ok⟩,cs,eq,valid⟩ := hv
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hX
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have en : enabled solve T t = true := by
      apply (enabled_spec ..).mpr
      refine ⟨⟨v,ok⟩,?_⟩
      intro a ha
      rw [← cs] at ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact ⟨_,u,rfl,valid _ hu⟩
    have h := (mem solve T p A t).mpr (.inl ⟨ht,en,inside⟩)
    have aux : ∀ z ∈ ts.map Tree.root, Reach U z.1 z.2 := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have child : u.root.1 ∈ t.1.children := by rw [← cs]; exact List.mem_map.mpr ⟨u,hu,rfl⟩
      exact ih u hu (trans _ (edge _ ((edge_spec ..).mpr ⟨t,ht,en,rfl,child⟩)) path)
    obtain ⟨us,roots,good⟩ := Arity.collect _ aux
    have left := congrArg (List.map Prod.fst) roots
    have right := congrArg (List.map Prod.snd) roots
    simp only [List.map_map,Function.comp_def] at left right
    exact ⟨.node t.1 v y us,rfl,Tree.valid_node ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,ok⟩
      (left.trans cs) (by rw [right]; exact eq) good⟩

end AckermannBVASS.Component
