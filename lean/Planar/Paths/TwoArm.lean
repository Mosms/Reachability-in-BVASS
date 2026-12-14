import Planar.Paths.Corner

namespace Planar.Paths.TwoArm
open Plane Corner Strip Contraction

variable {G : Plane.Graph (Fin N)} {D W : Nat}

private theorem front (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (th : Along (Thin D) t) (legal : nonneg p.2) :
    Segment G D W p q ∨ ∃ (c : Config (Fin N)) (tail : Path (Step G) c q),
      Small (D+W) c ∧ nonneg c.2 ∧ Segment G D W p c ∧ Along (Thin D) tail ∧
      tail.word.length<t.word.length := by
  cases t with
  | nil =>
    exact .inl ⟨0,0,0,ordinary (.nil _) legal,by omega,by omega,by simp⟩
  | @cons p r q a ed t =>
    obtain ⟨c,u,v,hw,hs,none,fin⟩ := first_mark (Small (D+W)) t
    have old := (along_cons.mp th).2
    have tu : ∀ z∈u.sources, Thin D z :=
      fun z hz => old z (by simp [hs,hz])
    have tv : Along (Thin D) v := fun z hz => old z (by simpa [hs,List.append_assoc] using
      (List.mem_append_right u.sources hz))
    have part := segment ed u D W hd bd tu none
    rcases fin with hc | empty
    · have valid := along_valid t ed.2.2.2
      have vc : nonneg c.2 := by
        apply valid c; rw [hs,List.append_assoc]
        apply List.mem_append_right
        cases v <;> simp [Path.sources]
      exact .inr ⟨c,v,hc,vc,part,tv,by simp [Path.word,hw]; omega⟩
    · cases v with
      | nil => exact .inl part
      | cons => simp [Path.word] at empty

def Middle (G : Plane.Graph (Fin N)) (D W : Nat) (p : Config (Fin N)) (_ : Unit) (q : Config (Fin N)) :=
  Small (D+W) p ∧ nonneg p.2 ∧
    ∃ a, a≤actualBound N D W ∧ Plane.Scheme G p q 0 a a

private theorem inner (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (th : Along (Thin D) t) (legal : nonneg p.2) (hp : Small (D+W) p) :
    ∃ (c : Config (Fin N)) (_ : Path (Middle G D W) p c), Segment G D W c q := by
  rcases front t hd bd th legal with direct | ⟨r,v,hr,vr,pr,tv,size⟩
  · exact ⟨p,.nil _,direct⟩
  · obtain ⟨c,tail,last⟩ := inner v hd bd tv vr hr
    obtain ⟨i,l,a,run,_,_,cap⟩ := pr
    exact ⟨c,.cons () ⟨hp,legal,a,cap hp hr,run.write_out⟩ tail,last⟩
termination_by t.word.length

def smallValues (C : Nat) : List Int := (List.range (C+1)).map fun (n : Nat) => (n:Int)
def corners (N C : Nat) := Height.cart (List.finRange N) (Height.cart (smallValues C) (smallValues C))

theorem mem_corners {p : Config (Fin N)} (small : Small C p) (valid : nonneg p.2) :
    p∈corners N C := by
  have mem {z : Int} (lo : 0≤z) (hi : z≤C) : z∈smallValues C := by
    exact List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩
  exact Height.mem_cart (by simp) (Height.mem_cart (mem valid.1 small.1) (mem valid.2 small.2))

theorem corners_length (N C : Nat) : (corners N C).length=N*((C+1)*(C+1)) := by
  simp [corners,Height.length_cart,smallValues]

private theorem inner_sources (t : Path (Middle G D W) p q) : t.sources ⊆ corners N (D+W) := by
  induction t with
  | nil => simp [Path.sources]
  | cons _ ed _ ih =>
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz
    · exact mem_corners ed.1 ed.2.1
    · exact ih hz

private theorem written_inner (t : Path (Middle G D W) p q) (legal : nonneg p.2) :
    ∃ a, Plane.Scheme G p q 0 a a ∧ a≤t.word.length*actualBound N D W := by
  induction t with
  | nil => exact ⟨0,ordinary (.nil _) legal,by simp [Path.word]⟩
  | cons _ ed t ih =>
    obtain ⟨a,cap,run⟩ := ed.2.2
    obtain ⟨_,_,exec⟩ := run.realize
    obtain ⟨b,v,le⟩ := ih exec.finish
    exact ⟨a+b,run.append v,by change _ ≤ (t.word.length+1)*_; rw [Nat.succ_mul]; omega⟩

def twoArmBound (N D W : Nat) :=
  2*writtenBound N D W + N*((D+W+1)*(D+W+1))*actualBound N D W

/-- Full two-arm lemma, with an explicit numerical polynomial independent of
the total number of edges. The output is a feasible original-edge scheme. -/
theorem two_arm (t : Path (Step G) p q) (hd : 0<D) (bd : Bounded G W)
    (th : Along (Thin D) t) (legal : nonneg p.2) :
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤2 ∧ l≤twoArmBound N D W := by
  rcases front t hd bd th legal with one | ⟨r,v,hr,vr,first,tv,_⟩
  · obtain ⟨i,l,a,run,cap,sz,_⟩ := one
    exact ⟨i,l,a,run,by omega,by unfold twoArmBound; omega⟩
  · obtain ⟨c,mid,last⟩ := inner v hd bd tv vr hr
    obtain ⟨reduced,_,_,nodup⟩ := mid.simple
    have size := nodup.length_le_of_subset (inner_sources reduced)
    rw [Path.length_eq,corners_length] at size
    obtain ⟨m,run,ml⟩ := written_inner reduced vr
    obtain ⟨i,li,ai,ri,ui,si,_⟩ := first
    obtain ⟨j,lj,aj,rj,uj,sj,_⟩ := last
    have cap := Nat.mul_le_mul_right (actualBound N D W) size
    exact ⟨_,_,_,(ri.append run).append rj,by omega,by unfold twoArmBound; omega⟩

end Planar.Paths.TwoArm
