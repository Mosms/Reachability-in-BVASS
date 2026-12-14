import Guides
namespace AckermannBVASS.Executable
open Rows Rank Batch LabelWord Dimension Relations

variable {T : Table D d q} {H : Fin m → Effect d}

def occurrence (C : Core T r H) (solve : Unary.Solver D d) (g : Guide T) (p : Fin q)
    {t : Letter D d q} (m : t ∈ T) (c : CombinationColour (label t).atVec) :
    Occurrence (G T g.k) p c := by
  obtain ⟨⟨cs,a,r⟩,F⟩ := t
  let t : Letter D d q := (⟨cs,a,r⟩,F)
  have ruleAt (y) (hy : (label t).atVec y) :
      rule (system T) cs r (addEffect a (intVec y)) :=
    ⟨a,F.atVec,y,List.mem_map.mpr ⟨t,m,rfl⟩,((label_spec ..).mp hy).1,rfl⟩
  have len : cs.length ≤ 2 := C.bin _ (List.mem_map.mpr ⟨t,m,rfl⟩)
  cases cs with
  | nil =>
    have ok (y) (hy : (label t).atVec y) : ∃ x, (Siblings.roots T).base r x ∧
        intVec x = addEffect a (intVec y) := by
      have le := ((label_spec ..).mp hy).2 rfl
      let x := fun j => (addEffect a (intVec y) j).toNat
      have e : intVec x = addEffect a (intVec y) :=
        funext fun j => Int.toNat_of_nonneg (le j)
      exact ⟨x,.inr ⟨_,ruleAt y hy,congrFun e⟩,e⟩
    have side : Residue.side T r := by
      obtain ⟨x,b,_⟩ := ok _ c.base_mem
      exact C.side r x b
    let f := SideLayers.pickPair solve side
    refine ⟨f.val.1,f.val.2.1,addEffect f.val.2.2 a,_,_,liftShort (g.path p f.val.1).property,
      liftShort (g.path f.val.2.1 p).property,?_⟩
    intro y hy _
    obtain ⟨z,hz,eq⟩ := ok y hy
    rcases hz with no | e
    · contradiction
    exact .inr ⟨r,_,z,f.property,.start (.inr e),by rw [eq]; funext j; simp [addEffect,Int.add_assoc]⟩
  | cons i cs =>
    cases cs with
    | nil => exact ⟨i,r,a,_,_,liftShort (g.path p i).property,liftShort (g.path r p).property,
        fun y hy _ => .inl (ruleAt y hy)⟩
    | cons j rest =>
      have nil : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      let z := g.tree j
      refine ⟨i,r,addEffect a (intVec z.val),_,_,liftShort (g.path p i).property,
        liftShort (g.path r p).property,?_⟩
      intro y hy _
      exact .inr ⟨j,_,z.val,.inl (ruleAt y hy),.start (.inl z.property),
        by funext l; simp only [addEffect]; omega⟩


def sites (C : Core T r H) (solve : Unary.Solver D d) (g : Guide T) (p : Fin q)
    {L : Word D d q} (sub : L ⊆ T) (c : TailColour (LabelWord.labels L).atVec) :
    {cs : List (Site (G T g.k) p) // ∀ z, c.member z →
      ∀ vs, List.length vs = L.length → Matches cs (blocks L z vs) (updates L c.base)} := by
  match L with
  | [] =>
    refine ⟨[],?_⟩
    intro z hz vs len
    have nil := List.length_eq_zero_iff.mp len
    subst vs; exact .nil
  | t::L =>
    let u := (c.project (Fin.castAdd (width L))).mono (Y := (label t).atVec)
      (by rintro _ ⟨x,h,rfl⟩; exact (uncons h).1)
    let v := (c.project (Fin.natAdd d)).mono (Y := (LabelWord.labels L).atVec)
      (by rintro _ ⟨x,h,rfl⟩; exact (uncons h).2)
    let o := occurrence C solve g p (sub List.mem_cons_self) u.toCombinationColour
    let tail := sites C solve g p (List.cons_subset.mp sub).2 v
    let cs := tail.val
    have all := tail.property
    let a : Site (G T g.k) p := ⟨_,u.toCombinationColour,o⟩
    refine ⟨a::cs,?_⟩
    intro z hz vs len
    cases vs with
    | nil => simp at len
    | cons w ws =>
      have ht : a.colour.member (project (Fin.castAdd (width L)) z) := ⟨z,hz,rfl⟩
      have hv : v.member (project (Fin.natAdd d) z) := ⟨z,hz,rfl⟩
      exact Matches.cons (a := t.1.update) (w := w) ht (all _ hv ws (by simpa using len))


end AckermannBVASS.Executable
