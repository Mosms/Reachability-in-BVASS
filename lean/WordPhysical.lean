import WordRepeat
import CountedBound
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}

open Joint.Effective.Geometric Turing

def baseEnv (D k : Nat) : Bool → List Bool → Word
  | true => fun w => unary (bvassTime D k w.length)
  | false => fun w => w.reverse.map symbol

def clockSize (D k : Nat) (w : List Bool) := bvassTime D k w.length

def Recognizes (D k : Nat) (L : Language) :=
  ∃ f, Build (clockSize D k) (baseEnv D k) f ∧
    ∀ w, (f w ≠ [] ↔ L w)

theorem layout (D r : Nat) :
    ∃ m, ∃ A : Allocation m D, ∃ j : Fin m, ∃ L : List (Fin m),
      Free (fun b : Bool => if b then A.out else A.input) (j::L) ∧ r ≤ L.length := by
  let m := 2*D-2+4+r+1
  let P := List.finRange m
  have len : P.length = 2*D-2+4+r+1 := List.length_finRange
  have nd : P.Nodup := List.nodup_finRange m
  match P with
  | i::a::b::c::t =>
    simp only [List.length_cons] at len
    let A : Allocation m D := ⟨i,a,b,c,t.take (2*D-2),by rw [List.length_take]; omega,
      nd.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.take_sublist ..)))))⟩
    have g := List.nodup_cons.mp nd
    have h := List.nodup_cons.mp g.2
    refine ⟨m,A,b,c::t,⟨h.2,?_⟩,by simp; omega⟩
    intro z; cases z
    · exact fun v => g.1 (List.mem_cons_of_mem _ v)
    exact h.1
  | [] | [_] | [_,_] | [_,_,_] => simp at len <;> omega

theorem recognize_clock (h : Recognizes D k L) : Padded D k L := by
  obtain ⟨f,b,ok⟩ := h
  obtain ⟨r,c,code⟩ := b.uniform
  obtain ⟨m,A,j,R,free,len⟩ := layout D r
  let ρ := fun z : Bool => if z then A.out else A.input
  obtain ⟨cmd,run⟩ := code ρ j R free len
  have distinct : A.input ≠ A.out :=
    fun e => (List.nodup_cons.mp A.distinct).1 (List.mem_cons.mpr (.inl e))
  refine ⟨m,A,cmd,present j,budget 2 c,⟨c,fun _ => Nat.le_refl _⟩,?_⟩
  intro w
  have fits : Holds (loaded A k w) ρ (baseEnv D k) w := by
    intro z
    cases z <;> simp [loaded,set,put,ρ,baseEnv,distinct,preload]
  have clean : Clean (loaded A k w) (j::R) := by
    intro i mem
    have ne : i ≠ A.input := by rintro rfl; exact free.2 false mem
    have no : i ≠ A.out := by rintro rfl; exact free.2 true mem
    simp [loaded,set,preload,put,ne,no]
  obtain ⟨n,go,lim⟩ := run w _ fits clean
  exact ⟨n,_,go,lim,by simp [present,tops,ok]⟩

theorem time_bound_of_recognizer (hd : 2 ≤ D) (h : Recognizes D k L) : InFWithIteratedPadding (2*D-1) L :=
  time_bound_of_padded_program hd (recognize_clock h)

end AckermannBVASS.ClockTM
