import Planar.Paths.Decorate
import Planar.Paths.PlanarFlat

namespace Planar.Paths.Deep
open Plane Contraction CycleBasis IntegerBase RayWords IntegerLoops Decorate

variable {G : Plane.Graph (Fin N)}

private theorem perm_nat (f : α→Nat) {l r : List α} (h : l.Perm r) :
    (l.map f).sum=(r.map f).sum := by induction h <;> simp_all <;> omega
private theorem perm_int (f : α→Int) {l r : List α} (h : l.Perm r) :
    (l.map f).sum=(r.map f).sum := by induction h <;> simp_all <;> omega

def buffer (N W : Nat) := totalBound N W*W+1
def actualLimit (F W : Nat) (u v : Vec) :=
  F+((v.1-u.1).natAbs+(v.2-u.2).natAbs+2*(F*W))*F

private theorem signed_add (s : Bool) (x y : Int) :
    Cone.signed s (x+y) = Cone.signed s x + Cone.signed s y := by cases s <;> simp [Cone.signed] <;> omega
private theorem signed_mul (s : Bool) (n y : Int) :
    Cone.signed s (n*y) = n*Cone.signed s y := by cases s <;> simp [Cone.signed] <;> grind
private theorem signed_le (s : Bool) (a : Int) : Cone.signed s a ≤ (a.natAbs : Int) := by
  cases s with
  | false => simpa [Cone.signed] using (Int.le_natAbs (a:=-a))
  | true => exact Int.le_natAbs

private theorem count_bound (cs : List (Loop G×Nat)) (sx sy : Bool)
    (ok : ∀ e∈cs, label e.1≠(0,0) ∧ signedOK sx sy (label e.1)) :
    ((cs.map Prod.snd).sum : Int) ≤ Cone.signed sx (insertionCost Prod.fst cs) +
      Cone.signed sy (insertionCost Prod.snd cs) := by
  induction cs with
  | nil => cases sx <;> cases sy <;> simp [insertionCost,Cone.signed]
  | cons e cs ih =>
    obtain ⟨c,n⟩ := e
    obtain ⟨ne,ag⟩ := ok (c,n) (by simp)
    have one : 1≤Cone.signed sx (label c).1+Cone.signed sy (label c).2 := by
      by_cases h : 1≤Cone.signed sx (label c).1+Cone.signed sy (label c).2
      · exact h
      · apply False.elim; apply ne; obtain ⟨a,b⟩ := ag
        apply Prod.ext <;> cases sx <;> cases sy <;> simp [Cone.signed] at * <;> omega
    have mul := Int.mul_nonneg (Int.natCast_nonneg n)
      (show 0≤Cone.signed sx (label c).1+Cone.signed sy (label c).2-1 by omega)
    have tail := ih (fun x hx => ok x (by simp [hx]))
    change ((n+(cs.map Prod.snd).sum : Nat):Int) ≤
      Cone.signed sx ((n:Int)*(label c).1+insertionCost Prod.fst cs) +
      Cone.signed sy ((n:Int)*(label c).2+insertionCost Prod.snd cs)
    rw [signed_add,signed_add,signed_mul,signed_mul,Int.natCast_add]
    rw [Int.mul_sub,Int.mul_add,Int.mul_one] at mul; omega

private theorem inserted_size (cs : List (Loop G×Nat)) (F : Nat)
    (h : ∀ e∈cs, e.1.path.word.length≤F) : insertionLength cs ≤ (cs.map Prod.snd).sum*F := by
  induction cs with
  | nil => simp [insertionLength]
  | cons e cs ih =>
    have len := h e (by simp)
    have tail := ih (fun z hz => h z (by simp [hz]))
    change e.2*e.1.path.word.length+insertionLength cs ≤ (e.2+(cs.map Prod.snd).sum)*F
    rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ len) tail

private theorem member_length (cs : List (Loop G×Nat)) (e) (he : e∈cs) :
    e.1.path.word.length≤starLength cs := by
  induction cs with
  | nil => simp at he
  | cons x xs ih =>
    change _ ≤ x.1.path.word.length+starLength xs
    rcases List.mem_cons.mp he with rfl|h; omega; have := ih h; omega

theorem certify (t : Path G p p) (W : Nat) (bd : Strip.Bounded G W) (cert : Prepared t W)
    (u v : Vec) (net : v=add u (effect t.word))
    (du : (buffer N W:Int)≤u.1 ∧ (buffer N W:Int)≤u.2)
    (dv : (buffer N W:Int)≤v.1 ∧ (buffer N W:Int)≤v.2) :
    ∃ r : Raw G p p, r.spine=cert.fixed ∧ r.stars.Perm cert.stars ∧
      Legal u.1 (expand (r.blocks Prod.fst)) ∧ Legal u.2 (expand (r.blocks Prod.snd)) ∧
      u.1+(expand (r.blocks Prod.fst)).sum=v.1 ∧ u.2+(expand (r.blocks Prod.snd)).sum=v.2 ∧
      Plane.Scheme G (p,u) (p,v) r.stars.length (r.spine.word.length+starLength r.stars)
        (r.spine.word.length+insertionLength r.stars) ∧ r.stars.length≤2 ∧
      r.spine.word.length+starLength r.stars≤totalBound N W ∧
      r.spine.word.length+insertionLength r.stars≤actualLimit (totalBound N W) W u v := by
  obtain ⟨r,sp,pr⟩ := decorate cert.fixed cert.stars (fun e he => (cert.lawful e he).1)
  let F := totalBound N W
  have number : r.stars.length≤2 := pr.length_eq ▸ cert.number
  have written : r.spine.word.length+starLength r.stars≤F := by
    rw [sp,show starLength r.stars=starLength cert.stars from perm_nat _ pr]; exact cert.written
  have final := cert.net
  rw [entries_total] at final
  have bal (f : Vec→Int) := perm_int (fun (c,k) => (k:Int)*coord f c.path.word) pr
  have nx : u.1+(expand (r.blocks Prod.fst)).sum=v.1 := by
    have z := congrArg Prod.fst final; have q:=congrArg Prod.fst net
    change _ = _+insertionCost Prod.fst cert.stars at z
    change _ = u.1+_ at q
    rw [expanded_effect,sp,show insertionCost Prod.fst r.stars=insertionCost Prod.fst cert.stars from bal _]
    rw [z] at q; exact q.symm
  have ny : u.2+(expand (r.blocks Prod.snd)).sum=v.2 := by
    have z := congrArg Prod.snd final; have q:=congrArg Prod.snd net
    change _ = _+insertionCost Prod.snd cert.stars at z
    change _ = u.2+_ at q
    rw [expanded_effect,sp,show insertionCost Prod.snd r.stars=insertionCost Prod.snd cert.stars from bal _]
    rw [z] at q; exact q.symm
  have valid (e) (h : e∈r.stars) := cert.lawful e (pr.mem_iff.mp h)
  have absBound {x : Int} (lo : -(W:Int)≤x) (hi : x≤W) : x.natAbs≤W := by cases x <;> simp_all <;> omega
  have fund (f : Vec→Int) (s : Bool) (x y : Int) (hx : (buffer N W:Int)≤x) (hy : (buffer N W:Int)≤y)
      (endp : x+(expand (r.blocks f)).sum=y)
      (ed : ∀ p a q, G p a q → (f a).natAbs≤W)
      (sign : ∀ e∈r.stars, 0≤Cone.signed s (coord f e.1.path.word)) :
      Legal x (expand (r.blocks f)) := by
    have loss := mass_bound (Paths.written (r.blocks f)) W (written_bounded r f W ed)
    rw [written_length] at loss
    have lim := Nat.mul_le_mul_right W written
    have loss' : mass (Paths.written (r.blocks f)) ≤ F*W := Nat.le_trans loss lim
    have ss := signs r f s sign
    have guard : (F*W : Nat)<buffer N W := Nat.lt_succ_self _
    cases s with
    | true => exact funded_up _ (by simpa using ss) (by omega)
    | false => exact funded_down _ (by simpa using ss) (by omega)
  have hx := fund Prod.fst cert.sx u.1 v.1 du.1 dv.1 nx
    (fun p a q e => absBound (bd p a q e).1 (bd p a q e).2.1) (fun e h => (valid e h).2.2.1)
  have hy := fund Prod.snd cert.sy u.2 v.2 du.2 dv.2 ny
    (fun p a q e => absBound (bd p a q e).2.2.1 (bd p a q e).2.2.2) (fun e h => (valid e h).2.2.2)
  have run := realize r u hx hy
  rw [nx,ny] at run
  refine ⟨r,sp,pr,hx,hy,nx,ny,run,number,written,?_⟩
  have count := count_bound r.stars cert.sx cert.sy (fun e h => (valid e h).2)
  have fixedCap : r.spine.word.length≤F := Nat.le_trans (Nat.le_add_right ..) written
  have fb := effect_bound r.spine bd
  have fw := Nat.mul_le_mul_right W fixedCap
  have absC (s : Bool) (c a b : Int) (eq : c=a-b) (h : b.natAbs≤F*W) :
      Cone.signed s c ≤ (a.natAbs : Int)+(F*W : Nat) := by
    have m := signed_le s c
    have add := Int.natAbs_add_le a (-b)
    rw [Int.natAbs_neg,← Int.sub_eq_add_neg,← eq] at add; omega
  have cut (f : Vec→Int) (x y : Int) (eq : x+(expand (r.blocks f)).sum=y) :
      insertionCost f r.stars=(y-x)-coord f r.spine.word := by rw [expanded_effect] at eq; omega
  have ax := absC cert.sx _ _ _ (cut Prod.fst _ _ nx) (Nat.le_trans fb.1 fw)
  have ay := absC cert.sy _ _ _ (cut Prod.snd _ _ ny) (Nat.le_trans fb.2 fw)
  have num : (r.stars.map Prod.snd).sum ≤ (v.1-u.1).natAbs+(v.2-u.2).natAbs+2*(F*W) := by omega
  have inserted := inserted_size r.stars F (fun e h => Nat.le_trans (member_length _ _ h)
    (Nat.le_trans (Nat.le_add_left ..) written))
  exact Nat.add_le_add fixedCap (Nat.le_trans inserted (Nat.mul_le_mul_right F num))

theorem deep_loop (t : Path G p p) (W : Nat) (jp : 0<N*W) (bd : Strip.Bounded G W)
    (u v : Vec) (net : v=add u (effect t.word))
    (du : (buffer N W:Int)≤u.1 ∧ (buffer N W:Int)≤u.2)
    (dv : (buffer N W:Int)≤v.1 ∧ (buffer N W:Int)≤v.2) :
    ∃ i l a, Plane.Scheme G (p,u) (p,v) i l a ∧ i≤2 ∧ l≤totalBound N W ∧
      a≤actualLimit (totalBound N W) W u v := by
  obtain ⟨c⟩ := prepare t W jp bd
  obtain ⟨_,_,_,_,_,_,_,run,stars,len,actual⟩ := certify t W bd c u v net du dv
  exact ⟨_,_,_,run,stars,len,actual⟩

theorem displacement {u v : Vec} (h : Executes u ds v) : v=add u (effect ds) := by
  induction h with
  | nil => simp [effect,coord,add]
  | cons hu h ih => simpa [effect,coord,add,Int.add_assoc] using ih

theorem deep_loops (W : Nat) (jp : 0<N*W) (bd : Strip.Bounded G W) :
    PlanarFlat.DeepLoops G (buffer N W) (totalBound N W) := by
  rintro ⟨p,u⟩ ⟨q,v⟩ t du dv e legal
  change p=q at e; subst q
  have net := displacement (forget_exec t legal)
  let path : Path G p p := forget (p:=(p,u)) (q:=(p,v)) t
  have target : v=add u (effect path.word) := by change v=add u (effect (forget t).word); rw [forget_word]; exact net
  obtain ⟨i,l,a,s,cap,len,_⟩ := deep_loop path W jp bd u v target du dv
  exact ⟨i,l,a,s,cap,len⟩

/-- The ordinary planar one- and two-counter mechanisms together yield the
paper's unconditional linear-star global scheme bound. -/
theorem planar_flat (w : Path (Step G) p q) (W : Nat) (wp : 0<W) (bd : Strip.Bounded G W) (legal : nonneg p.2) :
    ∃ i l a, Plane.Scheme G p q i l a ∧ i≤4*N+2 ∧
      l≤(N+1)*PlanarFlat.unitLength N (buffer N W) W (totalBound N W) := by
  have pos : 0<N := by have := p.1.isLt; omega
  exact PlanarFlat.from_deep_loops w (Nat.zero_lt_succ _) bd (deep_loops W (Nat.mul_pos pos wp) bd) legal

end Planar.Paths.Deep
