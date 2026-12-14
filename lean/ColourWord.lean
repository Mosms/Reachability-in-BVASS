import SpelledLayout

namespace AckermannBVASS.LabelWord
open Rank Rows Marks Eliminate Dimension

variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H} {s : Unary.Solver D d}
  {p : Fin q} (R : Ray C s p)

abbrev admitted (L : Word D d q) :=
  Paid H (C.net.base p) (add R.base R.step) L

structure Bundle where
  word : Word D d q
  sub : word ⊆ T
  colour : TailColour (admitted R word)

def bundles (paths : Family.Paths D) : List (Bundle R) :=
  (boundedWords T (2^R.depth)).attach.flatMap fun u =>
    let F := filter H (C.net.base p) (add R.base R.step) u.val
    let A := (Family.formula paths F).rewriteTo (filter_spec H (C.net.base p) (add R.base R.step) _)
    A.colours.map fun c => ⟨u.val,((boundedWords_correct ..).mp u.property).2,c⟩

def records (B : Bundle R) (t : Run q d) (u : List (Batch.Segment d)) :=
  order t = B.word.map (fun a => a.1.target) ∧
    ∃ x vs, B.colour.member x ∧ vs.length = B.word.length ∧ u = blocks B.word x vs

theorem record (paths : Family.Paths D) {t : Run q d} (rt : t.root.1 = tag p true)
    (vt : t.Valid (Expand.plain T)) (ht : t.height ≤ R.depth)
    (shape : Batch.Layout E t u) (hi : high H (add R.base R.step) t.root.2) :
    ∃ B ∈ bundles R paths, records R B t u := by
  obtain ⟨w,h,eq⟩ := spelling shape vt
  obtain ⟨L,z,vs,sub,valid,ord,len,hu,rfl⟩ := encode h
  have mem : L ∈ boundedWords T (2^R.depth) := by
    refine (boundedWords_correct ..).mpr ⟨?_,sub⟩
    have := length_bound C.bin vt ht
    rw [ord,List.length_map] at this
    omega
  have run := Expand.reachable C.bin vt
  rw [rt,state_tag] at run
  have charge := C.net.charges C.bin
    (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
  have lat : Cosets.member id H (C.net.base p) t.root.2 :=
    (Cosets.check_spec ..).mp (Cosets.charge (sel := id) charge run)
  let F := filter H (C.net.base p) (add R.base R.step) L
  let A := (Family.formula paths F).rewriteTo (filter_spec H (C.net.base p) (add R.base R.step) _)
  obtain ⟨c,hc,hz⟩ := A.covers z ⟨valid,_,lat,hi,eq⟩
  exact ⟨⟨L,sub,c⟩,List.mem_flatMap.mpr ⟨⟨L,mem⟩,List.mem_attach ..,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,
    ord,z,vs,hz,len,hu⟩

def reserve (B : Bundle R) := Residue.diff (wordEffect (updates B.word B.colour.base))
  (intVec (add R.base R.step))

theorem strict (B : Bundle R) : Strict H (reserve R B) := by
  obtain ⟨_,y,⟨v,lat,eq⟩,hi,h⟩ := B.colour.base_mem
  have charge := C.net.charges C.bin
    (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩) p _ R.run
  apply DualBasis.sufficient
  · have same : reserve R B = addEffect v (negEffect (addEffect
        (addEffect (intVec R.base) (negEffect (C.net.base p))) (intVec R.step))) := by
      unfold reserve
      rw [h]
      funext j
      have := congrFun eq j
      simp only [Residue.diff,Tail.mask,id_eq,addEffect,negEffect,intVec,add,Int.natCast_add] at this ⊢
      omega
    rw [same]
    exact lat.add (charge.add R.strict.1).neg
  intro g hg
  have diff : addEffect (reserve R B) (intVec (add R.base R.step)) = intVec y := by
    unfold reserve
    rw [h]
    funext j
    simp only [Residue.diff,addEffect,negEffect]; omega
  have := hi g hg
  rw [← diff,Restrict.eval_add] at this
  omega

end AckermannBVASS.LabelWord
