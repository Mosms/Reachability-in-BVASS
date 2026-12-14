import Crossing

namespace AckermannBVASS.Joint
open Relations

def Express (a : Atom n) (X : Vec n → Prop) :=
  ∃ L : List (Case a), ∀ x, X x ↔ ∃ c ∈ L, c.holds x

variable {a : Atom n} {X Y : Vec n → Prop}

theorem Express.or (hx : Express a X) (hy : Express a Y) :
    Express a (fun x => X x ∨ Y x) := by
  obtain ⟨A,f⟩ := hx
  obtain ⟨B,g⟩ := hy
  exact ⟨A++B,by simp only [f,g,List.mem_append,or_and_right,exists_or,forall_const]⟩

theorem indexed {F : Fin k → Vec n → Prop} (each : ∀ i, Express a (F i)) :
    Express a (fun x => ∃ i, F i x) := by
  let L := fun i => Classical.choose (each i)
  have spec (i x) : F i x ↔ ∃ c ∈ L i, c.holds x := Classical.choose_spec (each i) x
  refine ⟨(List.finRange k).flatMap L,fun x => ?_⟩
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨c,m,e⟩ := (spec i x).mp h
    exact ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,m⟩,e⟩
  · rintro ⟨c,m,e⟩
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
    exact ⟨i,(spec i x).mpr ⟨c,h,e⟩⟩

theorem Express.congr (h : Express a X) (eq : ∀ x, X x ↔ Y x) : Express a Y :=
  (show X = Y from funext fun x => propext (eq x)) ▸ h

theorem guard (P : Prop) (h : Express a X) : Express a (fun x => P ∧ X x) := by
  by_cases b : P
  · exact h.congr (by simp [b])
  exact ⟨[],by simp [b]⟩

theorem single (c : Case a) : Express a c.holds :=
  ⟨[c],by simp⟩

theorem one (b : Atom n) (small : Less b.level a.level) (P : Presburger n) :
    Express a (fun x => P.holds x ∧ b.test.holds x) := by
  let c : Case a := ⟨n,id,P,[b],by simpa using small⟩
  apply (single c).congr
  intro x
  change (∃ z, (P.holds z ∧ tests [b] z) ∧ z = x) ↔ _
  simp [tests]

theorem simple (b : Atom n) (small : Less b.level a.level) : Express a b.test.holds :=
  (one b small (.all [])).congr (by simp [Presburger.all_correct])

theorem two (b c : Atom (n+m)) (hb : Less b.level a.level) (hc : Less c.level a.level)
    (P : Presburger (n+m)) :
    Express a (fun x => ∃ z : Vec m, P.holds (pack x z) ∧
      b.test.holds (pack x z) ∧ c.test.holds (pack x z)) := by
  let e : Case a := ⟨n+m,Fin.castAdd m,P,[b,c],by simp [hb,hc]⟩
  apply (single e).congr
  intro x
  change (∃ y : Vec (n+m), (P.holds y ∧ tests [b,c] y) ∧ project (Fin.castAdd m) y = x) ↔ _
  have eq (y) : tests [b,c] y ↔ b.test.holds y ∧ c.test.holds y := by simp [tests]
  simp only [eq]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨v,w,rfl⟩ := splitVec y
    rw [show project (Fin.castAdd m) (pack v w) = v from funext fun _ => pack_l ..]
    exact ⟨w,h⟩
  · rintro ⟨z,h⟩
    exact ⟨_,h,funext fun j => pack_l ..⟩

end AckermannBVASS.Joint
