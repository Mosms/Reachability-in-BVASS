import RankedProgram
namespace AckermannBVASS.Dimension
open Relations Rows Rank Reindex Restore Arity

variable {T : Table D (d+1) q} {j : Fin (d+1)} {B : Nat}
  {f : Fin q × Fin (B+1) → Fin m} {g : Fin m → Fin q × Fin (B+1)}

def copyAt (T : Table D (d+1) q) (j : Fin (d+1)) (B : Nat)
    (f : Fin q × Fin (B+1) → Fin m) :=
  indexed (projectRules j B (labelsOf T)) (projectRules_dim (dim T) j B) f

theorem copy_compat (inv : ∀ p, g (f p) = p) :
    Compatible (system (copyAt T j B f))
      (labelledSystem (projectRules j B (labelsOf T))) g := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
  refine List.mem_map.mpr ⟨r.val,r.property,?_⟩
  simp [rename,Function.comp_def,inv,Form.atVec]

theorem copy_root (inv : ∀ p, g (f p) = p)
    (h : Reach (system (copyAt T j B f)) p x) :
    ∃ y, Reach (system T) (g p).1 y ∧ dropCoordinate j y = x := by
  obtain ⟨u,eq,v⟩ := map_reach g (copy_compat inv) h
  obtain ⟨t,vt,_,e⟩ := Tree.lift_capped j B u v
  rw [eq] at e
  rw [same] at vt
  exact ⟨_,⟨t,e,vt⟩,drop_insert ..⟩

theorem copy_rule (inv : ∀ p, g (f p) = p)
    (h : rule (system (copyAt T j B f)) ps r a) :
    ∃ b, rule (system T) (ps.map fun p => (g p).1) (g r).1 b ∧ dropCoordinate j b = a := by
  obtain ⟨u,X,v,hx,hv,rfl⟩ := h
  have mem := copy_compat (T := T) (j := j) inv _ hx
  obtain ⟨z,m,eq,valid⟩ := labelledRule_witness.mp ⟨_,mem,hv⟩
  obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp m
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp m
  have len := ((wordsOfLength_correct ..).mp hcs).1
  obtain ⟨_,ok⟩ := (PathFormula.coordinateSlice_correct ..).mp valid
  change Transition.mk (b.transition.children.zip cs) (dropCoordinate j b.transition.update)
    (b.transition.target,p) = Transition.mk (ps.map g) u (g r) at eq
  obtain ⟨ec,eu,er⟩ := Transition.mk.inj eq
  have children := congrArg (List.map Prod.fst) ec
  rw [List.map_fst_zip (Nat.le_of_eq len.symm),List.map_map] at children
  rw [← same T]
  have parent := congrArg Prod.fst er
  have shape : b.transition = ⟨ps.map (fun p => (g p).1),b.transition.update,(g r).1⟩ := by
    rw [← show b.transition.children = ps.map (fun p => (g p).1) from children,
      ← show b.transition.target = (g r).1 from parent]
  obtain ⟨Y,hy,vy⟩ := labelledRule_witness.mpr ⟨b,hb,shape,ok⟩
  refine ⟨_,⟨_,Y,_,hy,vy,rfl⟩,?_⟩
  rw [← eu]
  funext i
  simp only [dropCoordinate,addEffect,intVec]
  exact congrArg (fun x : Nat => b.transition.update (skipCoordinate j i) + (x : Int))
    (congrFun (drop_insert j _ v) i)
end AckermannBVASS.Dimension
