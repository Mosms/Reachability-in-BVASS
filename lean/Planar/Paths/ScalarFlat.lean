import Planar.Paths.Residue

namespace Planar.Paths.ScalarFlat
open Height Control

variable {Q : Type} {G : Graph Q}

/-- A fixed pair of paths around one closed path. An empty closed path also
represents an unstarred scheme. Edges retain their actual source and target. -/
structure Scheme (G : Graph Q) (p q : Q) where
  base : Q
  pre : Trail G p base
  loop : Trail G base base
  post : Trail G base q

def Scheme.length (s : Scheme G p q) := s.pre.word.length+s.loop.word.length+s.post.word.length
def Scheme.joins (s : Scheme G p q) (x y : Int) : Prop :=
  ∃ k : Nat, Legal x (s.pre.word ++ copies s.loop.word k ++ s.post.word) ∧
    x+(s.pre.word ++ copies s.loop.word k ++ s.post.word).sum = y

def productSize (N W : Nat) := N*(N*W)
def preSize (N W : Nat) := Residue.localLength N W (productSize N W)+productSize N W
def cutoff (N W : Nat) := (preSize N W+2*productSize N W+1)*W + N*W
def bound (N W : Nat) := N*(cutoff N W+2*((N*N)*(W*W))+1)+preSize N W+N+productSize N W

theorem sum_le (u : Word) : u.sum ≤ (mass u : Int) := by
  have h := legal_end (legal_mass (back u) (Int.le_refl _))
  rw [mass_back,sum_back] at h; omega

theorem gain {G : Graph (Fin N)} (w : Walk G n) (W : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W)
    (big : (cutoff N W : Int) < w.value n-w.value 0) :
    ∃ s : Scheme G (w.state 0) (w.state n), s.length ≤ bound N W ∧ s.joins (w.value 0) (w.value n) := by
  have cut : (N*W : Nat) ≤ cutoff N W := by unfold cutoff; omega
  obtain ⟨r,loop,⟨i,hi,st⟩,len,pos,ok⟩ := Pump.extract w W bd (by omega)
  let d := loop.word.sum.toNat
  have d' : (d:Int)=loop.word.sum := Int.toNat_of_nonneg (by omega)
  have dn : 0<d := by omega
  have dBound : d≤N*W := by
    have := sum_le loop.word
    have := mass_bound loop.word W (loop.bounded W bd)
    have := Nat.mul_le_mul_right W len
    omega
  have sz : N*d≤productSize N W := Nat.mul_le_mul_left N dBound
  let left := w.slice 0 i (by omega) hi
  let right := w.slice i n hi (by omega)
  obtain ⟨a,al,ag,ar⟩ := Residue.prefix_path left W (productSize N W) d dn sz bd
  obtain ⟨c,cl,cr⟩ := Residue.short right d dn
  have cl' := Nat.le_trans cl sz
  have endj : i+(n-i)=n := by omega
  have pre₀ : left.state 0 = w.state 0 := rfl
  have pre₁ : left.state (i-0) = r := by simpa [left,Walk.slice] using st
  let s : Scheme G (w.state 0) (w.state n) :=
    ⟨r,a.retarget pre₀ pre₁,
      loop,c.retarget (by simpa [right,Walk.slice] using st) (by simp [right,Walk.slice,endj])⟩
  have ar' : (w.value 0+a.word.sum)%(d:Int)=w.value i%(d:Int) := by
    simpa [left,Walk.slice] using ar
  have cr' : (w.value i+c.word.sum)%(d:Int)=w.value n%(d:Int) := by
    simpa [right,Walk.slice,endj] using cr
  have mod := (Int.add_emod_eq_add_emod_right c.word.sum ar').trans cr'
  have dv := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp mod.symm)
  have div : loop.word.sum ∣ w.value n-w.value 0-a.word.sum-c.word.sum := by
    rwa [show w.value n-w.value 0-a.word.sum-c.word.sum =
      w.value n-((w.value 0+a.word.sum)+c.word.sum) by omega,← d']
  have aL : a.word.length ≤ preSize N W := al
  have ma := Nat.le_trans (mass_bound a.word W (a.bounded W bd)) (Nat.mul_le_mul_right W aL)
  have mc := Nat.le_trans (mass_bound c.word W (c.bounded W bd)) (Nat.mul_le_mul_right W cl')
  have cap : preSize N W*W + productSize N W*W ≤ cutoff N W := by
    unfold cutoff; rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]; omega
  have x₀ := w.legal 0 (by omega)
  have sa := sum_le a.word
  have sc := sum_le c.word
  have terms := one_star (x:=w.value 0) (y:=w.value n) a.word loop.word c.word ag ok pos div
    (by omega) (by omega)
  have sw₁ : s.pre.word = a.word := Trail.retarget_word a pre₀ pre₁
  have sw₂ : s.post.word = c.word := Trail.retarget_word _ _ _
  have sw₃ : s.loop = loop := rfl
  refine ⟨s,?_,?_⟩
  · rw [Scheme.length,sw₁,sw₂,sw₃]; unfold bound; omega
  · simpa only [Scheme.joins,sw₁,sw₂,sw₃] using terms

def reverseWalk (w : Walk G n) : Walk (Trail.reverseG G) n where
  state i := w.state (n-i)
  value i := w.value (n-i)
  legal _ _ := w.legal _ (by omega)
  step i hi := by
    have s := w.step (n-(i+1)) (by omega)
    rw [show n-(i+1)+1=n-i by omega] at s
    change G _ (-(_-_)) _
    rwa [show -(w.value (n-(i+1))-w.value (n-i))=w.value (n-i)-w.value (n-(i+1)) by omega]

def unreverse (t : Trail (Trail.reverseG G) p q) : Trail G q p :=
  t.reversed.map id (fun _ _ _ h => by simpa [Trail.reverseG] using h)

theorem unreverse_word (t : Trail (Trail.reverseG G) p q) : (unreverse t).word = back t.word := by
  simp [unreverse,Trail.map_word,Trail.reversed_word]

/-- Every reachable pair has an executable one-star scheme. The numerical
written-length bound is a fixed polynomial in the number of states and edge
weight, independently of the number of graph edges and of the endpoint values. -/
theorem scalar_flat {G : Graph (Fin N)} (w : Walk G n) (W : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W) :
    ∃ s : Scheme G (w.state 0) (w.state n), s.length ≤ bound N W ∧ s.joins (w.value 0) (w.value n) := by
  by_cases positive : (cutoff N W : Int)<w.value n-w.value 0
  · exact gain w W bd positive
  by_cases negative : (cutoff N W : Int)<w.value 0-w.value n
  · let v := reverseWalk w
    have vd : ∀ p a q, Trail.reverseG G p a q → -(W:Int)≤a ∧ a≤W := by
      intro p a q e; have := bd q (-a) p e; omega
    obtain ⟨s,len,k,h,e⟩ := gain v W vd (by simpa [v,reverseWalk] using negative)
    have old₁ : v.state n = w.state 0 := by simp [v,reverseWalk]
    have old₂ : v.state 0 = w.state n := by simp [v,reverseWalk]
    let t : Scheme G (w.state 0) (w.state n) :=
      ⟨s.base,(unreverse s.post).retarget old₁ rfl,unreverse s.loop,
        (unreverse s.pre).retarget rfl old₂⟩
    have tw₁ : t.pre.word = back s.post.word :=
      (Trail.retarget_word (unreverse s.post) old₁ rfl).trans (unreverse_word s.post)
    have tw₂ : t.post.word = back s.pre.word :=
      (Trail.retarget_word (unreverse s.pre) rfl old₂).trans (unreverse_word s.pre)
    have tw₃ : t.loop.word = back s.loop.word := unreverse_word _
    refine ⟨t,?_,k,?_⟩
    · simpa [t,Scheme.length,unreverse_word,back,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using len
    · rw [tw₁,tw₂,tw₃]
      simpa [v,reverseWalk] using reverse_one_star h e
  · have small : (w.value n-w.value 0).natAbs ≤ cutoff N W := by
      have h : -(cutoff N W:Int) ≤ w.value n-w.value 0 ∧
          w.value n-w.value 0 ≤ (cutoff N W:Int) := by omega
      generalize w.value n-w.value 0 = x at h ⊢
      cases x <;> simp_all <;> omega
    obtain ⟨m,v,ends,len⟩ := nearby w W (cutoff N W) bd small
    let a := (allLabels v).retarget ends.1 ends.2.2.1
    let s : Scheme G (w.state 0) (w.state n) := ⟨w.state n,a,.nil _,.nil _⟩
    have h := allLabels_spec v
    refine ⟨s,?_,0,?_⟩
    · change a.word.length+0+0≤_
      simp only [a,Trail.retarget_word,h.1,Nat.add_zero]; unfold bound; omega
    · simpa [s,a,Trail.word,copies,ends.2.1,ends.2.2.2] using And.intro h.2.2 h.2.1

end Planar.Paths.ScalarFlat
