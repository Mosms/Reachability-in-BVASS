import Planar.Paths.TwoArm

namespace Planar.Paths.PlanarFlat
open Plane Strip Corner TwoArm Contraction

variable {Q E : Type} {R : Q → E → Q → Prop}

def After (P : Q → Prop) : Path R p q → Prop
  | .nil _ => True
  | .cons _ _ t => Along P t

private theorem last_mark (mark : Q → Prop) (t : Path R p q) :
    Along (fun z => ¬mark z) t ∨ ∃ (d : Q) (a : Path R p d) (b : Path R d q),
      t.sources=a.sources++b.sources ∧ mark d ∧ After (fun z => ¬mark z) b := by
  induction t with
  | nil p =>
    by_cases h : mark p
    · exact .inr ⟨p,.nil _,.nil _,rfl,h,trivial⟩
    · exact .inl (by simpa [Along,Path.sources] using h)
  | @cons p r q e ed t ih =>
    rcases ih with none|⟨d,a,b,hs,hd,after⟩
    · by_cases h : mark p
      · exact .inr ⟨p,.nil _,.cons e ed t,rfl,h,none⟩
      · exact .inl (along_cons.mpr ⟨h,none⟩)
    · exact .inr ⟨d,.cons e ed a,b,by simp [Path.sources,hs],hd,after⟩

def Deep (D : Nat) (c : Config (Fin N)) := (D:Int)≤c.2.1 ∧ (D:Int)≤c.2.2

private theorem thin_of_not_deep {c : Config (Fin N)} (h : ¬Deep D c) : Thin D c := by
  unfold Deep at h; unfold Thin; omega

variable {G : Plane.Graph (Fin N)} {D W F : Nat}

/-- Interface of the deep-loop lemma as used by ordinary nonnegative paths. -/
def DeepLoops (G : Plane.Graph (Fin N)) (D F : Nat) : Prop :=
  ∀ {p q} (_ : Path (Step G) p q), Deep D p → Deep D q → p.1=q.1 → nonneg p.2 →
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤2 ∧ l≤F

private theorem thin_prefix (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (leg : nonneg p.2) (th : ∀ z∈t.sources, Thin D z) :
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤2 ∧ l≤twoArmBound N D W+1 := by
  rcases path_last t with ⟨eq,empty⟩|⟨r,e,ed,v,_,hs⟩
  · subst q; exact ⟨0,0,0,ordinary (.nil _) leg,by omega,by omega⟩
  · have ok : Along (Thin D) v := fun z hz => th z (hs ▸ hz)
    obtain ⟨i,l,a,run,cap,len⟩ := two_arm v hd bd ok leg
    have last : Plane.Scheme G r q 0 1 1 := ordinary (.cons e ed (.nil _)) ed.2.2.1
    exact ⟨_,_,_,run.append last,by omega,by omega⟩

def unitLength (N D W F : Nat) := twoArmBound N D W+F+2

private theorem from_controls (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (deep : DeepLoops G D F) (leg : nonneg p.2) (A : List (Fin N))
    (seen : Along (fun z => Deep D z → z.1∈A) t) :
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤4*A.length+2 ∧ l≤(A.length+1)*unitLength N D W F := by
  obtain ⟨c,pre,rest,_,split,no,fin⟩ := first_mark (Deep D) t
  have th : ∀ z∈pre.sources, Thin D z := fun z hz => thin_of_not_deep (no z hz)
  obtain ⟨ip,lp,ap,pr,ips,lps⟩ := thin_prefix pre hd bd leg th
  have totalUnit : unitLength N D W F ≤ (A.length+1)*unitLength N D W F := by
    rw [Nat.succ_mul]; omega
  rcases fin with dc|empty
  · have restSeen : Along (fun z => Deep D z → z.1∈A) rest := by
      intro z hz; exact seen z (by rw [split,List.append_assoc]; exact List.mem_append_right _ hz)
    have cvalid := (forget_exec pre leg).finish
    let marked (z : Config (Fin N)) := Deep D z ∧ z.1=c.1
    rcases last_mark marked rest with none|⟨d,loop,post,split₂,⟨dd,matchState⟩,after⟩
    · exact False.elim (along_start none ⟨dc,rfl⟩)
    · obtain ⟨il,ll,al,lr,ils,lls⟩ := deep loop dc dd matchState.symm cvalid
      have prefixRun := pr.append lr
      cases post with
      | nil =>
        have ha := along_start restSeen dc
        have na : 0 < A.length := by cases A <;> simp_all
        exact ⟨_,_,_,prefixRun,by omega,Nat.le_trans (by unfold unitLength; omega) totalUnit⟩
      | @cons d r q e ed tail =>
        have edge : Plane.Scheme G d r 0 1 1 := ordinary (.cons e ed (.nil _)) ed.2.2.1
        have tailSeen : Along (fun z => Deep D z → z.1∈A.erase c.1) tail := by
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
        obtain ⟨it,lt,at',tr,its,lts⟩ := from_controls tail hd bd deep ed.2.2.2 (A.erase c.1) tailSeen
        have eq : (A.erase c.1).length+1=A.length := by omega
        rw [eq] at lts
        have plen : lp+ll+1≤unitLength N D W F := by unfold unitLength; omega
        refine ⟨_,_,_,(prefixRun.append edge).append tr,by omega,?_⟩
        rw [Nat.succ_mul]; omega
  · cases rest with
    | nil =>
      exact ⟨_,_,_,pr,by omega,Nat.le_trans (by unfold unitLength; omega) totalUnit⟩
    | cons => simp [Path.word] at empty
termination_by A.length

/-- Complete original-edge assembly, conditional only on the deep-loop statement. -/
theorem from_deep_loops (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (deep : DeepLoops G D F) (leg : nonneg p.2) :
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤4*N+2 ∧ l≤(N+1)*unitLength N D W F := by
  simpa using from_controls t hd bd deep leg (List.finRange N) (by intro z _ _; simp)

end Planar.Paths.PlanarFlat
