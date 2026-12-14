import AckermannBVASS.BoundedRunTable
import AckermannBVASS.Encoding

namespace AckermannBVASS.Search

abbrev Entry (d : Nat) := Nat × Vec d

def combine (r : Transition Nat d) (ys : List (Entry d)) : Option (Entry d) :=
  let raw := fun j => r.update j + (sumList (ys.map Prod.snd) j : Int)
  if ys.map Prod.fst = r.children ∧ ∀ j, 0 ≤ raw j then
    some (r.target,fun j => (raw j).toNat)
  else none

def step (S : PlainSystem Nat d) (A : List (Entry d)) : List (Entry d) :=
  S.rules.flatMap fun r => (wordsOfLength A r.children.length).filterMap (combine r)

instance entryEq : DecidableEq (Entry d) := fun x y =>
  decidable_of_iff (x.1 = y.1 ∧ ∀ j, x.2 j = y.2 j)
    ⟨fun h => Prod.ext h.1 (funext h.2),fun h => by cases h; simp⟩

def table (S : PlainSystem Nat d) : Nat → List (Entry d)
  | 0 => []
  | n+1 => (step S (table S n)).eraseDups

theorem raw_guard {r : Transition Nat d} {ys : List (Entry d)} {z : Entry d} :
    combine r ys = some z ↔ ys.map Prod.fst = r.children ∧ r.target = z.1 ∧
      equation r.update (zero d) (ys.map Prod.snd) z.2 := by
  unfold combine
  dsimp only
  constructor
  · split
    · rename_i ok
      intro he
      cases Option.some.inj he
      refine ⟨ok.1,rfl,fun j => ?_⟩
      simp [zero,Int.toNat_of_nonneg (ok.2 j)]
    · simp
  · rintro ⟨eq,state,e⟩
    have out (j : Fin d) : r.update j + (sumList (ys.map Prod.snd) j : Int) = (z.2 j : Int) := by
      simpa [zero] using (e j).symm
    simp [eq,state,out]

theorem step_iff {S : PlainSystem Nat d} {A : List (Entry d)} {z : Entry d} :
    z ∈ step S A ↔ ∃ r ∈ S.rules, ∃ ys : List (Entry d),
      (∀ y ∈ ys, y ∈ A) ∧ ys.map Prod.fst = r.children ∧ r.target = z.1 ∧
        equation r.update (zero d) (ys.map Prod.snd) z.2 := by
  simp only [step,List.mem_flatMap,List.mem_filterMap,wordsOfLength_correct,raw_guard]
  constructor
  · rintro ⟨r,hr,ys,⟨_,hy⟩,rest⟩
    exact ⟨r,hr,ys,hy,rest⟩
  · rintro ⟨r,hr,ys,hy,eq,rest⟩
    exact ⟨r,hr,ys,⟨by simpa using congrArg List.length eq,hy⟩,eq,rest⟩

def Realizes (S : PlainSystem Nat d) (n : Nat) (z : Entry d) :=
  ∃ t : Tree d Nat, t.root = z ∧ t.Valid S.labelled ∧ t.height ≤ n

private theorem collect {S : PlainSystem Nat d} {n : Nat} (ys : List (Entry d))
    (ok : ∀ z ∈ ys, Realizes S n z) :
    ∃ ts : List (Tree d Nat), ts.map Tree.root = ys ∧
      ∀ t ∈ ts, t.Valid S.labelled ∧ t.height ≤ n := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨t,ht,vt,lt⟩ := ok y (by simp)
    obtain ⟨ts,h,e⟩ := ih (fun z hz => ok z (by simp [hz]))
    refine ⟨t::ts,by simp [ht,h],fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | mem
    · exact ⟨vt,lt⟩
    · exact e u mem

theorem table_iff {S : PlainSystem Nat d} {n : Nat} {z : Entry d} :
    z ∈ table S n ↔ Realizes S n z := by
  induction n generalizing z with
  | zero =>
    constructor
    · simp [table]
    · rintro ⟨t,_,_,h⟩
      have := t.height_pos
      omega
  | succ n ih =>
    rw [table,List.mem_eraseDups,step_iff]
    constructor
    · rintro ⟨r,hr,ys,hy,states,eq,eff⟩
      obtain ⟨ts,rfl,all⟩ := collect (S := S) (n := n) ys (fun y mem => ih.mp (hy y mem))
      simp only [List.map_map,Function.comp_def] at states eff
      exact ⟨.node r (zero d) z.2 ts,Prod.ext eq rfl,
        Tree.valid_node ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩ states eff
          (fun t ht => (all t ht).1),
        Tree.height_node_le.mpr (fun t ht => (all t ht).2)⟩
    · rintro ⟨⟨r,v,x,ts⟩,rfl,ok,small⟩
      rw [Tree.Valid] at ok
      obtain ⟨⟨X,hX,hv⟩,states,eff,all⟩ := ok
      obtain ⟨a,ha,h⟩ := List.mem_map.mp hX
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change v = zero d at hv
      subst v
      refine ⟨a,ha,ts.map Tree.root,?_,by simpa [Function.comp_def] using states,rfl,?_⟩
      · intro y hy
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
        exact ih.mpr ⟨t,rfl,all t ht,Tree.height_node_le.mp small t ht⟩
      · simpa [Function.comp_def,Tree.root] using eff

open Encoding

def rawTest (r : RawInstance) (h : Nat) : Bool :=
  match system? r, target? r with
  | some S, some z => decide (z ∈ table S h)
  | _, _ => false

def test (d h : Nat) (w : List Bool) : Bool :=
  match decode w with
  | none => false
  | some r => decide (r.2.1 = d) && rawTest r h

theorem raw_iff (r : RawInstance) (h : Nat) :
    rawTest r h = true ↔ ∃ S z, system? r = some S ∧ target? r = some z ∧ Realizes S h z := by
  unfold rawTest
  cases system? r <;> cases target? r <;> simp [table_iff]

theorem test_iff (d h : Nat) (w : List Bool) :
    test d h w = true ↔ ∃ r, decode w = some r ∧ r.2.1 = d ∧
      ∃ S z, system? r = some S ∧ target? r = some z ∧ Realizes S h z := by
  unfold test
  cases decode w <;> simp [raw_iff]

theorem sound (hit : test d h w = true) : language (some d) w := by
  obtain ⟨r,ok,dim,S,⟨q,x⟩,hs,hz,t,rt,vt,_⟩ := (test_iff ..).mp hit
  exact ⟨r,ok,fun _ he => dim.trans (Option.some.inj he),S,q,x,hs,hz,t,rt,vt⟩

theorem complete (yes : language (some d) w) :
    ∃ H, ∀ h ≥ H, test d h w = true := by
  obtain ⟨r,ok,dim,S,q,x,hs,hz,t,rt,vt⟩ := yes
  exact ⟨t.height,fun h le => (test_iff ..).mpr
    ⟨r,ok,dim d rfl,S,(q,x),hs,hz,t,rt,vt,le⟩⟩

theorem language_iff (d : Nat) (w : List Bool) :
    language (some d) w ↔ ∃ h, test d h w = true := by
  constructor
  · intro yes
    obtain ⟨H,h⟩ := complete yes
    exact ⟨H,h H (Nat.le_refl H)⟩
  · rintro ⟨h,hit⟩
    exact sound hit

end AckermannBVASS.Search
