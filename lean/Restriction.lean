import FindSeparator

namespace AckermannBVASS.Restrict
open Rows Rank Relations
open Eliminate (dot dot_add swap)

def cut (h : Effect d) (a : Int) (F : Form D d) : Form D d :=
  F.join (Form.trivial D 0) (.equal (renameRow d h (Fin.castAdd 0)) (-a)) (Fin.castAdd 0)

theorem cut_spec (h : Effect d) (a : Int) (F : Form D d) (x : Vec d) :
    (cut h a F).atVec x ↔ F.atVec x ∧ dot h (intVec x) = a := by
  rw [cut,Form.join_spec]
  simp only [Form.trivial_ok,and_true,Presburger.holds,affine_rename,pack_l]
  have eq (y : Vec d) : affine h (-a) y = 0 ↔ dot h (intVec y) = a := by
    change -a + dot h (intVec y) = 0 ↔ _
    omega
  constructor
  · rintro ⟨u,w,hu,g,rfl⟩
    rw [show project (Fin.castAdd 0) (pack u w) = u from funext fun _ => pack_l ..]
    exact ⟨hu,(eq u).mp g⟩
  · rintro ⟨hx,g⟩
    exact ⟨x,zero 0,hx,(eq x).mpr g,funext fun i => (pack_l ..).symm⟩

variable (s : Fin m → Fin q) (v : Fin m → Int) (h : Effect d) (T : Table D d q)

def total (is : List (Fin m)) := (is.map v).sum

def localRows (is : List (Fin m)) (r : Fin m) : Table D d m :=
  (labels T (is.map s) (s r)).map fun t =>
    (⟨is,t.1.update,r⟩,cut h (v r - total v is - dot h t.1.update) t.2)

def table := (Store.choices m).flatMap fun is =>
  (List.finRange m).flatMap fun r => localRows s v h T is r

theorem localize (is : List (Fin m)) (r : Fin m) (t : Transition (Fin m) d × Form D d) :
    t ∈ labels (table s v h T) is r ↔ is.length ≤ 2 ∧ t ∈ localRows s v h T is r := by
  simp only [labels,table,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.mem_flatMap,
    List.mem_finRange,true_and,Store.choices_spec]
  constructor
  · rintro ⟨⟨js,len,p,mem⟩,rfl,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨len,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
  · rintro ⟨len,mem⟩
    refine ⟨⟨is,len,r,mem⟩,?_⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩

theorem binary : Binary (system (table s v h T)) := by
  intro t m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  exact ((localize s v h T u.1.children u.1.target u).mp
    (List.mem_filter.mpr ⟨hu,by simp⟩)).1

theorem rule_spec (is : List (Fin m)) (r : Fin m) (a : Effect d) :
    rule (system (table s v h T)) is r a ↔
    is.length ≤ 2 ∧ rule (system T) (is.map s) (s r) a ∧ v r = total v is + dot h a := by
  rw [used,used]
  simp only [localize,localRows,List.mem_map]
  constructor
  · rintro ⟨_,⟨len,t,ht,rfl⟩,x,hx,rfl⟩
    obtain ⟨ok,eq⟩ := (cut_spec ..).mp hx
    refine ⟨len,⟨t,ht,x,ok,rfl⟩,?_⟩
    change v r = total v is + dot h (addEffect t.1.update (intVec x))
    rw [swap h,dot_add,swap _ h,swap (intVec x)]
    omega
  · rintro ⟨len,⟨t,ht,x,hx,rfl⟩,eq⟩
    refine ⟨_,⟨len,t,ht,rfl⟩,x,(cut_spec ..).mpr ⟨hx,?_⟩,rfl⟩
    rw [swap h,dot_add,swap _ h,swap (intVec x)] at eq
    omega

end AckermannBVASS.Restrict
