import Planar.Paths.Grouping
import Planar.Paths.CycleBasis
import Planar.Paths.Strip

namespace Planar.Paths.IntegerBase
open Plane Contraction CycleBasis

def effect (w : List Vec) : Vec := (coord Prod.fst w,coord Prod.snd w)
def label {G : Plane.Graph (Fin N)} (c : Loop G) := effect c.path.word
def entries {G : Plane.Graph (Fin N)} (cs : List (Loop G × Nat)) : List Sparse.Entry :=
  cs.map fun (c,k) => (label c,k)

theorem effect_append (u v : List Vec) : effect (u++v)=Rays.plus (effect u) (effect v) := by
  simp [effect,Rays.plus]

theorem effect_bound {G : Plane.Graph (Fin N)} (t : Path G p q) (bd : Strip.Bounded G W) :
    Sparse.norm (t.word.length*W) (effect t.word) := by
  induction t with
  | nil => simp [Sparse.norm,effect,coord,Path.word]
  | cons a e t ih =>
    have win {x : Int} (h : -(W:Int)≤x ∧ x≤W) : x.natAbs≤W := by cases x <;> simp_all <;> omega
    have h := bd _ _ _ e
    have x := Int.natAbs_add_le a.1 (effect t.word).1
    have y := Int.natAbs_add_le a.2 (effect t.word).2
    have ax := win ⟨h.1,h.2.1⟩
    have ay := win h.2.2
    obtain ⟨hx,hy⟩ := ih
    change (a.1+(effect t.word).1).natAbs ≤ (t.word.length+1)*W ∧
      (a.2+(effect t.word).2).natAbs ≤ (t.word.length+1)*W
    rw [Nat.succ_mul]; omega

theorem sum_labels {G : Plane.Graph (Fin N)} (cs : List (Loop G)) :
    Sparse.sumVec (cs.map label)=(cost Prod.fst cs,cost Prod.snd cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Sparse.sumVec,ih,label,effect,cost,Rays.plus]

theorem entries_total {G : Plane.Graph (Fin N)} (cs : List (Loop G × Nat)) :
    Sparse.total (entries cs)=(insertionCost Prod.fst cs,insertionCost Prod.snd cs) := by
  induction cs with
  | nil => rfl
  | cons e cs ih =>
    obtain ⟨c,n⟩ := e
    change Rays.plus (Rays.scale n (label c)) (Sparse.total (entries cs))=_
    rw [ih]; simp [label,effect,insertionCost,Rays.plus,Rays.scale]

theorem insertion_count {G : Plane.Graph (Fin N)} (cs : List (Loop G × Nat))
    (h : ∀ e∈cs, e.1.path.word.length≤N) :
    insertionLength cs ≤ Sparse.count (entries cs)*N := by
  induction cs with
  | nil => simp [insertionLength,Sparse.count,entries]
  | cons e cs ih =>
    obtain ⟨c,n⟩ := e
    have a := h (c,n) (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    change n*c.path.word.length+insertionLength cs ≤ (n+Sparse.count (entries cs))*N
    rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left n a) b

private theorem choose_loops {G : Plane.Graph (Fin N)} (cs : List (Loop G)) (es : List Sparse.Entry)
    (h : ∀ e∈es,e.1∈cs.map label) :
    ∃ ls : List (Loop G × Nat), entries ls=es ∧ ∀ l∈ls,l.1∈cs := by
  induction es with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨v,k⟩ := e
    obtain ⟨c,hc,z⟩ := List.mem_map.mp (h (v,k) (by simp))
    obtain ⟨ls,id,keep⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨(c,k)::ls,by change (label c,k)::entries ls=_; rw [z,id],
      by intro x hx; rcases List.mem_cons.mp hx with rfl|v; exact hc; exact keep x v⟩

def baseBound (N W : Nat) :=
  let J := N*W
  N*(N+1)+(2*J+1)*(2*J+1)*Sparse.thresh J*N

/-- A short actual baseline preserves all large-cycle bases, with zero, one or
two independent large displacement types. The balance is an exact vector identity. -/
theorem normalize {G : Plane.Graph (Fin N)} (t : Path G p q) (W : Nat) (jp : 0<N*W)
    (bd : Strip.Bounded G W) :
    ∃ (base : Path G p q) (cs : List (Loop G × Nat)),
      base.word.length≤baseBound N W ∧ Sparse.Independent (entries cs) ∧
      effect t.word = Rays.plus (effect base.word) (Sparse.total (entries cs)) ∧
      ∀ c∈cs, visits base c.1.base ∧ c.1.path.word.length≤N ∧ label c.1≠(0,0) ∧
        Sparse.norm (N*W) (label c.1) := by
  obtain ⟨b,short,visit⟩ := basis t
  let vs := b.cycles.map label
  have sizes (v) (hv : v∈vs) : Sparse.norm (N*W) v := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,y⟩ := effect_bound c.path bd
    have z := Nat.mul_le_mul_right W (b.short c hc)
    exact ⟨Nat.le_trans x z,Nat.le_trans y z⟩
  obtain ⟨lo,hi,sum,ind,lcap,types⟩ := Sparse.compress vs (N*W) jp sizes
  obtain ⟨ls,els,lkeep⟩ := choose_loops b.cycles lo (fun e he => (types e (by simp [he])).1)
  obtain ⟨hs,ehs,hkeep⟩ := choose_loops b.cycles hi (fun e he => (types e (by simp [he])).1)
  obtain ⟨base,len,bal,kept⟩ := insert_all b.spine ls (fun e he => visit _ (lkeep e he))
  have lower := insertion_count ls (fun e he => b.short _ (lkeep e he))
  rw [els] at lower
  have cnt := Nat.mul_le_mul_right N lcap
  refine ⟨base,hs,by rw [len]; exact Nat.add_le_add short (Nat.le_trans lower cnt),ehs ▸ ind,?_,?_⟩
  · have el : Sparse.total lo=(insertionCost Prod.fst ls,insertionCost Prod.snd ls) := els ▸ entries_total ls
    rw [ehs]
    change Sparse.sumVec (b.cycles.map label)=_ at sum
    rw [sum_labels,el] at sum
    have x := b.balance Prod.fst; have y := b.balance Prod.snd
    have a := bal Prod.fst; have c := bal Prod.snd
    have sx := congrArg Prod.fst sum; have sy := congrArg Prod.snd sum
    dsimp [Rays.plus] at sx sy
    apply Prod.ext <;> simp [effect,Rays.plus] <;> omega
  · intro c hc
    have m : (label c.1,c.2)∈hi := ehs ▸ List.mem_map_of_mem hc
    have d := types _ (List.mem_append_right lo m)
    exact ⟨kept _ (visit _ (hkeep c hc)),b.short _ (hkeep c hc),d.2.1,d.2.2⟩

end Planar.Paths.IntegerBase
