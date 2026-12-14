import StripReal
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths.Corner
section
open Planar.Paths.Contraction
variable {Q E : Type} {R : Q → E → Q → Prop}

def After (P : Q → Prop) : Planar.Paths.Contraction.Path R p q → Prop
  | .nil _ => True
  | .cons _ _ t => Along P t

private theorem last_mark (mark : Q → Prop) (t : Planar.Paths.Contraction.Path R p q) :
    Along (fun z => ¬mark z) t ∨ ∃ (d : Q) (a : Planar.Paths.Contraction.Path R p d) (b : Planar.Paths.Contraction.Path R d q),
      t.sources=a.sources++b.sources ∧ mark d ∧ After (fun z => ¬mark z) b := by
  induction t with
  | nil p =>
    by_cases h : mark p
    · exact .inr ⟨p,.nil _,.nil _,rfl,h,trivial⟩
    · exact .inl (by simpa [Along,Planar.Paths.Contraction.Path.sources] using h)
  | @cons p r q e ed t ih =>
    rcases ih with none|⟨d,a,b,hs,hd,after⟩
    · by_cases h : mark p
      · exact .inr ⟨p,.nil _,.cons e ed t,rfl,h,none⟩
      · exact .inl (along_cons.mpr ⟨h,none⟩)
    · exact .inr ⟨d,.cons e ed a,b,by simp [Planar.Paths.Contraction.Path.sources,hs],hd,after⟩


end
def total (V : OrdinaryVASS d) (K : Nat) :=
  (2 * amount V (width V (buffer V)) + 1)*K

def high (V : OrdinaryVASS d) (z : Point V) := ∀ i, buffer V ≤ z.2 i

variable {V : OrdinaryVASS (d+1)} {K : Nat} {p q : Point V}
  (rank : Rank V 2) (conn : Strong V) (live : Effective.active V)
  (ok : Ready V (width V (buffer V)) K)
include rank conn live ok

theorem low_part (t : Trail V p q) (th : ∀ z ∈ t.sources, ¬ high V z) :
    Fits V p q (total V K + 1) := by
  rcases path_last t with ⟨eq,_⟩|⟨r,e,ed,v,_,hs⟩
  · subst q; exact same _
  · have low : Along (fun z => ∃ i, z.2 i ≤ buffer V) v := by
      intro z hz
      have h := th z (hs ▸ hz)
      unfold high at h
      obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      exact ⟨i,by omega⟩
    obtain ⟨n,le,c⟩ := thin rank conn live v low
    exact ((chopped ok c).up (Nat.mul_le_mul_right K le)).cat (single ed)

def unitSize (V : OrdinaryVASS d) (K : Nat) := total V K + 1 + loopLength V + 1

theorem controls_real {p q : Point V} (t : Trail V p q) (A : List (Fin V.states))
    (seen : Along (fun z => high V z → z.1∈A) t) :
    Fits V p q ((A.length+1)*unitSize V K) := by
  obtain ⟨c,pre,rest,_,split,no,fin⟩ := first_mark (high V) t
  have pr := low_part rank conn live ok pre no
  have big : total V K + 1 + loopLength V + 1 ≤ (A.length+1)*unitSize V K := by
    rw [Nat.succ_mul]; unfold unitSize; omega
  rcases fin with dc|empty
  · have restSeen : Along (fun z => high V z → z.1∈A) rest := by
      intro z hz; exact seen z (by rw [split,List.append_assoc]; exact List.mem_append_right _ hz)
    let marked (z : Point V) := high V z ∧ z.1=c.1
    rcases last_mark marked rest with none|⟨b,loop,post,split₂,⟨dd,matchState⟩,after⟩
    · exact False.elim (along_start none ⟨dc,rfl⟩)
    · have lr : Fits V c b (loopLength V) := by
        have g : Before V c b := along_end (forward loop)
        unfold Before at g
        unfold Fits
        rw [matchState] at g ⊢
        exact deep rank live 0 g dc dd
      have prl := pr.cat lr
      cases post with
      | nil => exact prl.up (by omega)
      | @cons b r q e ed tail =>
        have tailSeen : Along (fun z => high V z → z.1∈A.erase c.1) tail := by
          intro z hz dz
          have old := restSeen z (by
            rw [split₂,List.append_assoc]; apply List.mem_append_right
            exact List.mem_cons_of_mem _ hz) dz
          have absent := after z hz
          apply (List.mem_erase_of_ne (a:=z.1) (b:=c.1) (fun e => absent ⟨dz,e⟩)).mpr old
        have prev := along_start restSeen dc
        have er := List.length_erase_of_mem prev
        have na : 0<A.length := by cases A <;> simp_all
        have small : (A.erase c.1).length<A.length := by omega

        have tr := controls_real tail (A.erase c.1) tailSeen
        have eq : (A.erase c.1).length+1=A.length := by omega
        rw [eq] at tr
        apply ((prl.cat (single ed)).cat tr).up
        rw [Nat.succ_mul]; unfold unitSize; omega
  · cases rest with
    | nil => exact pr.up (by omega)
    | cons => simp [Planar.Paths.Contraction.Path.word] at empty
termination_by A.length

theorem active_real : Scheme.Complete V ((V.states+1)*unitSize V K) := by
  intro p q x y h
  obtain ⟨t⟩ := trail_of h
  have a := controls_real rank conn live ok t (List.finRange V.states) (by intro z _ _; simp)
  rw [List.length_finRange] at a
  exact a
end AckermannBVASS.Joint.PlaneRank
