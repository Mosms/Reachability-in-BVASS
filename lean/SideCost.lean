import TagBounds

namespace AckermannBVASS.Restrict
open Rows Rank Siblings Residue
open Eliminate (dot)

structure Routes (T : Table D d q) where
  path : Fin q → Fin q → List (Effect d)
  valid : ∀ p r, EffectWalk (Tail.edge T) p r (path p r)

variable {T : Table D d q} (routes : Routes T) (h : Effect d)

def fare := ((List.finRange q).flatMap fun p =>
  (List.finRange q).map fun r => (dot h (wordEffect (routes.path p r))).natAbs).sum

theorem fare_bound (p r : Fin q) :
    dot h (wordEffect (routes.path p r)) ≤ (fare routes h : Int) := by
  have le : (dot h (wordEffect (routes.path p r))).natAbs ≤ fare routes h :=
    summand (List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr
      ⟨r,List.mem_finRange _,rfl⟩⟩)
  omega

def Conservative (T : Table D d q) (h : Effect d) :=
  ∀ p w, EffectWalk (Tail.edge T) p p w → 0 ≤ dot h (wordEffect w)

theorem cheap (ok : Conservative T h) (path : EffectWalk (Tail.edge T) p r w) :
    -(fare routes h : Int) ≤ dot h (wordEffect w) :=
  lower_path ok (fun _ _ => fare routes h)
    (fun p r => ⟨_,routes.valid p r,fare_bound routes h p r⟩) path

variable (solve : Unary.Solver D d)
variable (T)

def price (i : Fin q) := (Unary.tags solve (twins T i)).map fun t =>
  (dot h (addEffect t.row.edge.update (intVec t.colour.base))).natAbs

def prices := ((List.finRange q).flatMap (price T h solve)).sum

theorem side_price (s : side T i) :
    ∃ p r a, (rule (system T) [p,i] r a ∨ rule (system T) [i,p] r a) ∧
      dot h a ≤ (prices T h solve : Int) := by
  obtain ⟨p,r,a,e⟩ := s
  obtain ⟨t,mem,rfl,rfl,x,hx,rfl⟩ := (twins_spec ..).mpr e
  obtain ⟨c,hc,_⟩ := (solve t.label).covers x hx
  let b := addEffect t.edge.update (intVec c.base)
  refine ⟨_,_,b,(twins_spec ..).mp ⟨t,mem,rfl,rfl,_,c.base_mem,rfl⟩,?_⟩
  have tag : Unary.Tag.mk t c ∈ Unary.tags solve (twins T i) :=
    List.mem_flatMap.mpr ⟨t,mem,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  have le : (dot h b).natAbs ≤ prices T h solve :=
    summand (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨_,tag,rfl⟩⟩)
  omega

variable {T h}
def SideLeaves (T : Table D d q) := ∀ p x, (roots T).base p x → side T p

theorem under (ok : Conservative T h) (s : side T p) (run : Reach (system T) p x) :
    -((prices T h solve : Int) + fare routes h) ≤ dot h (intVec x) := by
  obtain ⟨i,r,a,e,le⟩ := side_price T h solve s
  have t : Tail.edge T i r (addEffect a (intVec x)) := .inr ⟨p,a,x,e,.start (.inl run),rfl⟩
  have l := ok _ _ (.cons t (routes.valid r i))
  rw [wordEffect_cons,eval_add,eval_add] at l
  have := fare_bound routes h r i
  omega

theorem lower (ok : Conservative T h) (side : SideLeaves T) (bin : Binary (system T))
    (run : Reach (system T) p x) :
    -((prices T h solve : Int) + 2 * fare routes h) ≤ dot h (intVec x) := by
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  have source : ∃ s y w, Residue.side T s ∧ Reach (system T) s y ∧
      EffectWalk (Tail.edge T) s p w ∧ intVec x = addEffect (intVec y) (wordEffect w) := by
    clear run
    induction t with
    | start e =>
      exact ⟨_,_,[],side _ _ e,Rank.sound (Z := fun _ _ => False)
        (fun _ _ h => h.elim) (.start e),.nil,by funext j; simp [addEffect,wordEffect]⟩
    | up _ ih => exact ih
    | @one p r a k x z e _ eq ih =>
      obtain ⟨s,y,w,h,hy,path,he⟩ := ih
      refine ⟨s,y,w++[a],h,hy,path.append (.cons (.inl e) .nil),?_⟩
      rw [show intVec z = addEffect (intVec x) a from funext eq,he,wordEffect_append]
      funext j; simp [addEffect,wordEffect,Int.add_assoc]
    | @two p l r a k x y z e left right eq _ _ =>
      have hx := Rank.sound (fun _ _ h => h.elim) left
      have hy := Rank.sound (fun _ _ h => h.elim) right
      refine ⟨p,x,[addEffect a (intVec y)],⟨l,r,a,e.symm⟩,hx,
        .cons (.inr ⟨_,_,_,e,.start (.inl hy),rfl⟩) .nil,?_⟩
      funext j; have := eq j; simp [addEffect,wordEffect,intVec]; omega
  obtain ⟨s,y,w,hs,hy,path,eq⟩ := source
  have := under routes solve ok hs hy
  have := cheap routes h ok path
  rw [eq,eval_add]
  omega

end AckermannBVASS.Restrict
