import BaselineWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}

theorem visited_path (g : Executes E r p y x)
    (small : ∀ i j a, E i j a → ∃ b, B i j b) :
    ∃ w, w.length ≤ q ∧ EffectWalk (fun i j a => B i j a ∧ ∃ z, Executes E r i y z) r p w := by
  obtain ⟨w,h,tr⟩ := g
  suffices ∃ u, EffectWalk (fun i j a => B i j a ∧ ∃ z, Executes E r i y z) r p u by
    obtain ⟨u,h⟩ := this
    exact Restrict.shorten h
  generalize e : intVec y = z at tr
  have init : ∃ v, EffectWalk E r r v ∧ AckermannBVASS.Trace (intVec y) v z :=
    ⟨[],.nil,by rw [← e]; exact .nil (fun _ => Int.natCast_nonneg _)⟩
  clear e
  suffices ∀ i, EffectWalk E i p w → (∃ v, EffectWalk E r i v ∧ AckermannBVASS.Trace (intVec y) v z) →
      ∃ u, EffectWalk (fun i j a => B i j a ∧ ∃ z, Executes E r i y z) i p u from this r h init
  clear h init
  intro i h init
  induction h generalizing z with
  | nil => exact ⟨[],.nil⟩
  | @cons i j a t w edge tail ih =>
    cases tr with
    | cons ok tr =>
      obtain ⟨v,g,u⟩ := init
      obtain ⟨b,hb⟩ := small _ _ _ edge
      obtain ⟨l,hl⟩ := ih _ tr ⟨v++[a],g.append (.cons edge .nil),
        u.append (.cons ok (.nil tr.start_nonneg))⟩
      exact ⟨_,.cons ⟨hb,fun i => (z i).toNat,v,g,by
        rw [show intVec (fun i => (z i).toNat) = z from funext fun i => Int.toNat_of_nonneg (ok i)]
        exact u⟩ hl⟩



theorem sparse_magnitude {W A : Nat} (wlk : EffectWalk E p r u) (lo : ∀ i j a, E i j a →
    ∀ k, -(W : Int) ≤ a k ∧ a k ≤ (A : Int)) (k : Fin d) :
    -((u.length * W : Nat) : Int) ≤ wordEffect u k ∧
      wordEffect u k ≤ ((u.length * A : Nat) : Int) := by
  induction wlk with
  | nil => simp [wordEffect]
  | cons edge _ ih =>
    have := lo _ _ _ edge k
    rw [wordEffect_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    simp only [addEffect,Int.natCast_add]
    omega

theorem sparse_guard {H : Fin q → Fin q → Effect d → Prop} (rank : Bound T 1) (e : Tail.edge T p r a)
    (h : EffectWalk (Tail.edge T) r p u)
    (reach : ∀ i j b, H i j b → Tail.edge T i j b ∧ ∃ z, Executes (Tail.edge T) r i y z)
    (last : H p r a) (wlk : EffectWalk H r p u) (s : List (Effect d)) (v : List (Effect d))
    (split : u ++ [a] = s ++ v) (j : Fin d) (k : Fin d)
    (pos : 0 < wordEffect (u ++ [a]) j) (zero : wordEffect (u ++ [a]) k = 0) :
    0 ≤ intVec y k + wordEffect s k := by
  have cyc := h.append (.cons e .nil)
  obtain ⟨i,f,g⟩ := (wlk.append (.cons (by assumption : H p r a) .nil)).split_at_length s v split
  cases g with
  | nil =>
    rw [List.append_nil] at split
    rw [← split,zero,Int.add_zero]
    exact Int.natCast_nonneg _
  | @cons i m b _ rest edge tail =>
    obtain ⟨_,z,l,go,tr⟩ := reach _ _ _ edge
    have ret := (EffectWalk.cons edge tail).mono (fun i j b t => (reach i j b t).1)
    have same {w} (path : EffectWalk (Tail.edge T) r i w) :
        wordEffect w k + wordEffect (b::rest) k = 0 := by
      have g := common_line rank (path.append ret) cyc k j
      rw [zero,Int.mul_zero,wordEffect_append] at g
      exact (Int.mul_eq_zero.mp g.symm).resolve_right (by omega)
    have a₁ := same (f.mono (fun i j b t => (reach i j b t).1))
    have a₂ := same go
    have a₃ := congrFun tr.output k
    simp only [addEffect,intVec] at a₃ ⊢
    omega

end AckermannBVASS.Joint.Effective.Geometric
