import WordCycle
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}

variable {s : Bank m} {j a r : Fin m}

theorem repeat_body {f : Word} {v : Nat → Word}
    (ja : j ≠ a) (jr : j ≠ r) (ar : a ≠ r) (sr : s r = []) (sa : s a = [])
    (step : ∀ i, i < f.length → ∃ u,
      Run cmd (frame s j a (v i) (f.drop i)) u
        (put (frame s j a (v i) (f.drop i)) r (v (i+1)).reverse) ∧ u ≤ B)
    (i t : Nat) (eq : i+t = f.length) (bound : (v i).length ≤ B) :
    ∃ u, Run (.loop (present a) (cycle cmd j a r)) (frame s j a (v i) (f.drop i)) u
      (put s j (v f.length)) ∧ u ≤ t*(B+B+B+1) := by
  induction t generalizing i with
  | zero =>
    simp only [Nat.add_zero] at eq; subst i
    have e : frame s j a (v f.length) (f.drop f.length) = put s j (v f.length) := by
      rw [frame,List.drop_length]
      have u : put s j (v f.length) a = [] := (put_other _ ja.symm _).trans sa
      rw [← u,put_same]
    rw [e]
    exact ⟨0,.done (by simp [present,tops,put,ja.symm,sa]),Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨u,h,hu⟩ := step i (by omega)
    have z : frame s j a (v i) (f.drop i) r = [] := by simp [frame,put,ar.symm,jr.symm,sr]
    have vb := wrote h z
    rw [List.length_reverse] at vb
    obtain ⟨w,run,hw⟩ := ih (i+1) (by omega) (by omega)
    have g := cycle_run ja jr ar sr h
    rw [List.tail_drop] at g
    refine ⟨_,.more ?_ g run,?_⟩
    · simp [present,tops,frame,put]; omega
    rw [Nat.succ_mul]; omega

theorem Build.iterate (h : Build n G f) {v : X → Nat → Word}
    (init : Build n G (fun x => v x 0))
    (step : Build (tickSize n) (localEnv G f v) (nextValue v)) :
    Build n G (fun x => v x (f x).length) := by
  obtain ⟨k,u,a,e⟩ := h
  obtain ⟨i,w,b,z⟩ := init
  obtain ⟨l,c,g⟩ := step.reverse.uniform
  let B := fun x => w x + budget 2 c (n x)
  have sb : Elementary n B := b.plus ⟨c,fun _ => Nat.le_refl _⟩
  refine ⟨k+i+l+2,_,(b.plus a).plus
    (a.times (((sb.plus sb).plus sb).plus (LinearBVASS.fixed 1))),?_⟩
  intro m ρ j L free len
  match L with
  | [] | [_] => simp at len
  | t::r::L =>
    simp only [List.length_cons] at len
    obtain ⟨p,left⟩ := z ρ j (t::r::L) free (by simp; omega)
    obtain ⟨q,right⟩ := e ρ t (r::L) free.tail (by simp; omega)
    obtain ⟨d,body⟩ := g _ _ _ free.place.place (by omega)
    refine ⟨.seq (.seq p q) (.loop (present t) (cycle d j t r)),?_⟩
    intro x s fits clean
    obtain ⟨y,hy,iy⟩ := left x s fits clean
    obtain ⟨o,ho,io⟩ := right x _ (fits.set free.head _) (clean.set free.1 (v x 0))
    have wf := wrote ho (clean.set free.1 (v x 0)).head
    have vi := wrote hy clean.head
    have st (i) (lt : i < (f x).length) : ∃ u,
        Run d (frame s j t (v x i) ((f x).drop i)) u
          (put (frame s j t (v x i) ((f x).drop i)) r (v x (i+1)).reverse) ∧ u ≤ B x := by
      let time : Tick f := ⟨(x,i),lt⟩
      have o : Holds s ρ (fun i (p : Tick f) => G i (now p)) time := fits
      obtain ⟨u,h,b⟩ := body time _
        ((o.place free.head (fun p => v (now p) (index p))).place free.place.head
          (fun p => (f (now p)).drop (index p)))
        ((clean.set free.1 (v x i)).set free.tail.1 ((f x).drop i))
      exact ⟨u,h,Nat.le_trans b (Nat.le_add_left ..)⟩
    obtain ⟨b,run,lim⟩ := repeat_body free.ne free.dropSecond.ne free.tail.ne clean.tail.tail.head
      clean.tail.head st 0 (f x).length (by simp) (Nat.le_trans vi (Nat.le_trans iy (Nat.le_add_right ..)))
    rw [List.drop_zero] at run
    exact ⟨_,.seq (.seq hy ho) run,Nat.add_le_add (Nat.add_le_add iy io)
      (Nat.le_trans lim (Nat.mul_le_mul_right _ (Nat.le_trans wf io)))⟩

end AckermannBVASS.ClockTM
