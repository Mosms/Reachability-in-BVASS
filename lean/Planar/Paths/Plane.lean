import Planar.Paths.Multiplicity
import Planar.Paths.Contraction

namespace Planar.Paths.Plane
open Contraction

abbrev Vec := Int × Int
abbrev Graph (Q : Type) := Q → Vec → Q → Prop
abbrev Config (Q : Type) := Q × Vec

def add (u a : Vec) : Vec := (u.1+a.1,u.2+a.2)
def nonneg (u : Vec) := 0≤u.1 ∧ 0≤u.2

/-- Executability of a fixed word on the two counters. -/
inductive Executes : Vec → List Vec → Vec → Prop
  | nil : nonneg u → Executes u [] u
  | cons : nonneg u → Executes (add u a) rest v → Executes u (a::rest) v

theorem Executes.start (h : Executes u t v) : nonneg u := by cases h <;> assumption
theorem Executes.finish (h : Executes u t v) : nonneg v := by induction h <;> assumption

theorem Executes.append (f : Executes u a v) (g : Executes v b w) : Executes u (a++b) w := by
  induction f with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

def Repeats (u : List Vec) : Nat → List Vec
  | 0 => []
  | k+1 => u ++ Repeats u k

def repeatTrail {G : Graph Q} (t : Path G p p) : (k : Nat) → Path G p p
  | 0 => .nil _
  | k+1 => t.append (repeatTrail t k)

theorem repeat_word {G : Graph Q} (t : Path G p p) (k : Nat) :
    (repeatTrail t k).word = Repeats t.word k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatTrail,Repeats,Path.word_append,ih]

theorem repeats_length (u : List Vec) (k : Nat) : (Repeats u k).length = k*u.length := by
  induction k with
  | zero => simp [Repeats]
  | succ k ih => simp [Repeats,Nat.succ_mul,ih,Nat.add_comm]

/-- A feasible instantiation of a genuine linear path scheme, indexed by the number
of written stars, written length, and actual length, respectively. -/
inductive Scheme (G : Graph Q) : Config Q → Config Q → Nat → Nat → Nat → Prop where
  | fixed (t : Path G p q) : Executes u t.word v →
      Scheme G (p,u) (q,v) 0 t.word.length t.word.length
  | star (t : Path G p p) (k : Nat) : Executes u (Repeats t.word k) v →
      Scheme G (p,u) (p,v) 1 t.word.length (k*t.word.length)
  | append : Scheme G x y i l a → Scheme G y z j m b → Scheme G x z (i+j) (l+m) (a+b)

theorem Scheme.realize {G : Graph Q} (s : Scheme G x y i l a) :
    ∃ t : Path G x.1 y.1, t.word.length=a ∧ Executes x.2 t.word y.2 := by
  induction s with
  | fixed t h => exact ⟨t,rfl,h⟩
  | star t k h => exact ⟨repeatTrail t k,by rw [repeat_word,repeats_length],by rwa [repeat_word]⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨t,tl,h⟩ := ih₁; obtain ⟨v,vl,h'⟩ := ih₂
    exact ⟨t.append v,by simp [Path.word_append,tl,vl],by rw [Path.word_append]; exact h.append h'⟩

theorem Scheme.write_out {G : Graph Q} (s : Scheme G x y i l a) : Scheme G x y 0 a a := by
  obtain ⟨t,eq,h⟩ := s.realize
  subst a
  exact .fixed t h

/-- Configuration path retaining the actual displacement on every edge. -/
def Step (G : Graph Q) (p : Config Q) (a : Vec) (q : Config Q) :=
  G p.1 a q.1 ∧ q.2=add p.2 a ∧ nonneg p.2 ∧ nonneg q.2

def forget {G : Graph Q} : Path (Step G) p q → Path G p.1 q.1
  | .nil _ => .nil _
  | .cons a e t => .cons a e.1 (forget t)

@[simp] theorem forget_word {G : Graph Q} (t : Path (Step G) p q) : (forget t).word=t.word := by
  induction t with
  | nil => rfl
  | cons a e t ih => simp [forget,Path.word,ih]

theorem forget_exec {G : Graph Q} (t : Path (Step G) p q) (h : nonneg p.2) :
    Executes p.2 t.word q.2 := by
  induction t with
  | nil => exact .nil h
  | cons a e t ih => exact .cons h (e.2.1 ▸ ih e.2.2.2)

theorem ordinary {G : Graph Q} (t : Path (Step G) p q) (h : nonneg p.2) :
    Scheme G p q 0 t.word.length t.word.length := by
  have s : Scheme G p q 0 (forget t).word.length (forget t).word.length :=
    .fixed (forget t) (by simpa using forget_exec t h)
  simpa using s

end Planar.Paths.Plane
