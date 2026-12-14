import Invariant
import Spine

namespace AckermannBVASS.Relations
open Invariant Spine

def pack (x : Vec d) (y : Vec e) : Vec (d+e) := Fin.addCases x y
@[simp] theorem pack_l (x : Vec d) (y : Vec e) (i : Fin d) :
    pack x y (i.castAdd e) = x i := by simp [pack]
@[simp] theorem pack_r (x : Vec d) (y : Vec e) (i : Fin e) :
    pack x y (i.natAdd d) = y i := by simp [pack]

theorem splitVec (z : Vec (d+e)) : ∃ x : Vec d, ∃ y : Vec e, z = pack x y := by
  refine ⟨fun j => z (j.castAdd e),fun j => z (j.natAdd d),?_⟩
  funext j
  exact Fin.addCases (fun i => by rw [pack_l]) (fun i => by rw [pack_r]) j

theorem pack_eq {x u : Vec d} {y v : Vec e} :
    pack x y = pack u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (i.castAdd e),
           funext fun i => by simpa using congrFun h (i.natAdd d)⟩
  · rintro ⟨rfl,rfl⟩; rfl

structure Form (D d : Nat) where
  body : PathFormula d
  dim : body.BoundedDimension D

def Form.atVec (F : Form D d) := F.body.holds
def Form.rel (F : Form D (d+d)) (x y : Vec d) := F.atVec (pack x y)

def Form.join (F : Form D d) (G : Form D e) (H : Presburger (d+e)) (s : Fin k → Fin (d+e)) :
    Form D k := ⟨_,PathFormula.join_bounded F.dim G.dim H s⟩

theorem Form.join_spec (F : Form D d) (G : Form D e) (H : Presburger (d+e))
    (s : Fin k → Fin (d+e)) (z : Vec k) :
    (F.join G H s).atVec z ↔ ∃ x y, (F.atVec x ∧ G.atVec y) ∧
      H.holds (pack x y) ∧ z = project s (pack x y) := by
  unfold join atVec
  rw [PathFormula.join_correct]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨x,y,rfl⟩ := splitVec w
    exact ⟨x,y,by simpa only [pack_l,pack_r] using h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨pack x y,by simpa using h⟩

def Form.union (l : List α) (f : α → Form D d) : Form D d where
  body := l.flatMap fun i => (f i).body
  dim := by
    intro c hc
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
    exact (f i).dim c hi

theorem Form.union_spec (l : List α) (f : α → Form D d) (z : Vec d) :
    (Form.union l f).atVec z ↔ ∃ i ∈ l, (f i).atVec z := by
  constructor
  · rintro ⟨c,mem,hc⟩
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp mem
    exact ⟨i,hi,c,mem,hc⟩
  · rintro ⟨i,hi,c,mem,hc⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨i,hi,mem⟩,hc⟩

def Form.trivial (D d : Nat) : Form D d :=
  ⟨[⟨d,id,Presburger.all [],[]⟩],by simp [PathFormula.BoundedDimension]⟩

@[simp] theorem Form.trivial_ok (D : Nat) (z : Vec d) : (Form.trivial D d).atVec z := by
  exact ⟨_,List.mem_cons_self,z,fun _ => rfl,(Presburger.all_correct [] _).mpr (by simp),by simp⟩

def path (V : OrdinaryVASS d) (p q : Fin V.states) (le : d ≤ D) : Form D (d+d) :=
  ⟨[⟨d+d,id,Presburger.all [],[⟨d,V,p,q,Fin.castAdd d,Fin.natAdd d⟩]⟩],
    by simpa [PathFormula.BoundedDimension] using le⟩

theorem path_spec (V : OrdinaryVASS d) (p q : Fin V.states) (le : d ≤ D) (x y : Vec d) :
    (path V p q le).rel x y ↔ Path V.graph p x q y := by
  simp only [Form.rel,Form.atVec,path,PathFormula.holds,List.mem_singleton,exists_eq_left,
    Disjunct.holds,Presburger.all_correct,id_eq,PathTest.holds]
  constructor
  · rintro ⟨w,eq,_,ok⟩
    have he : pack x y = w := funext eq
    subst w
    simpa only [pack_l,pack_r] using ok _ rfl
  · intro h
    exact ⟨pack x y,fun _ => rfl,by simp,by intro t ht; subst t; simpa only [pack_l,pack_r] using h⟩

def Form.action (F : Form D d) (a : Effect d) : Form D (d+d) :=
  (Form.trivial D (d+d)).join F
    (zeros (fun j : Fin d =>
      ((coordinateDiff ((j.natAdd d).castAdd d) ((j.castAdd d).castAdd d)).add
        ((coord (j.natAdd (d+d))).scale (-1))).add (AffineTerm.const _ (-a j))))
    (Fin.castAdd d)

theorem Form.action_spec (F : Form D d) (a : Effect d) (x y : Vec d) :
    (F.action a).rel x y ↔ ∃ v, F.atVec v ∧ pay x v a y := by
  rw [rel,action,join_spec]
  simp only [trivial_ok,true_and]
  constructor
  · rintro ⟨w,v,hv,eq,hw⟩
    have same : pack x y = w := hw.trans (funext fun j => pack_l w v j)
    subst w
    refine ⟨v,hv,fun j => ?_⟩
    have h := (zeros_iff ..).mp eq j
    simp only [AffineTerm.value_add,coordinateDiff_value,AffineTerm.value_scale,coord_eval,
      AffineTerm.value_const,pack_l,pack_r] at h
    omega
  · rintro ⟨v,hv,ok⟩
    refine ⟨pack x y,v,hv,(zeros_iff ..).mpr (fun j => ?_),funext (fun j => (pack_l (pack x y) v j).symm)⟩
    simp only [AffineTerm.value_add,coordinateDiff_value,AffineTerm.value_scale,coord_eval,
      AffineTerm.value_const,pack_l,pack_r]
    have := ok j
    omega

def Form.thenRel (F G : Form D (d+d)) : Form D (d+d) :=
  F.join G (Presburger.vectorEq
    (fun j : Fin d => (j.natAdd d).castAdd (d+d))
    (fun j : Fin d => (j.castAdd d).natAdd (d+d)))
    (Fin.addCases (fun i : Fin d => (i.castAdd d).castAdd (d+d))
      (fun i : Fin d => (i.natAdd d).natAdd (d+d)))

theorem Form.then_spec (F G : Form D (d+d)) (x y : Vec d) :
    (F.thenRel G).rel x y ↔ ∃ z, F.rel x z ∧ G.rel z y := by
  rw [rel,thenRel,join_spec]
  constructor
  · rintro ⟨a,b,⟨hf,hg⟩,eq,out⟩
    obtain ⟨u,v,rfl⟩ := splitVec a
    obtain ⟨w,t,rfl⟩ := splitVec b
    have same : v = w := by
      funext j
      simpa only [pack_l,pack_r] using (Presburger.vectorEq_correct ..).mp eq j
    have first : x = u := by
      funext j
      simpa only [project,Fin.addCases_left,pack_l] using congrFun out (j.castAdd d)
    have last : y = t := by
      funext j
      simpa only [project,Fin.addCases_right,pack_r] using congrFun out (j.natAdd d)
    subst u; subst w; subst t
    exact ⟨v,hf,hg⟩
  · rintro ⟨z,hf,hg⟩
    refine ⟨pack x z,pack z y,⟨hf,hg⟩,(Presburger.vectorEq_correct ..).mpr ?_,?_⟩
    · intro j; simp only [pack_l,pack_r]
    · funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [project,Fin.addCases_left,pack_l]
      · simp only [project,Fin.addCases_right,pack_r]

def Form.post (F : Form D d) (G : Form D (d+d)) : Form D d :=
  F.join G (Presburger.vectorEq (Fin.castAdd (d+d))
    (fun j : Fin d => (j.castAdd d).natAdd d))
    (fun j : Fin d => (j.natAdd d).natAdd d)

theorem Form.post_spec (F : Form D d) (G : Form D (d+d)) (y : Vec d) :
    (F.post G).atVec y ↔ ∃ x, F.atVec x ∧ G.rel x y := by
  rw [post,join_spec]
  constructor
  · rintro ⟨a,b,⟨hf,hg⟩,eq,out⟩
    obtain ⟨w,t,rfl⟩ := splitVec b
    have same : a = w := by
      funext j
      simpa only [pack_l,pack_r] using (Presburger.vectorEq_correct ..).mp eq j
    have last : y = t := by
      funext j
      simpa only [project,pack_r] using congrFun out j
    subst w; subst t
    exact ⟨a,hf,hg⟩
  · rintro ⟨x,hf,hg⟩
    refine ⟨x,pack x y,⟨hf,hg⟩,(Presburger.vectorEq_correct ..).mpr ?_,?_⟩
    · intro j; simp only [pack_l,pack_r]
    · funext j; simp only [project,pack_r]

end AckermannBVASS.Relations
