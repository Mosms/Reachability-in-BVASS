import WordBuild
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}

open TuringStacks

def extend (G : I → X → Word) (f : X → Word) : Option I → X → Word
  | none => f
  | some i => G i

def place (ρ : I → Fin m) (a : Fin m) : Option I → Fin m
  | none => a
  | some i => ρ i

theorem edited_length {s t : Bank m} (r : Run cmd s u t) (j : Fin m) :
    (t j).length ≤ (s j).length + u := by
  induction r with
  | skip | done => exact Nat.le_refl _
  | @act f s =>
    unfold change; cases f (tops s) j <;> simp [edited] <;> omega
  | seq _ _ l r | more _ _ _ l r => omega
  | yes _ _ h | no _ _ h => exact h

theorem wrote (r : Run cmd s u (put s j w)) (e : s j = []) : w.length ≤ u := by
  simpa [e] using edited_length r j

variable {ρ : I → Fin m} {a j : Fin m} {s : Bank m} {L : List (Fin m)}

theorem Free.place (h : Free ρ (j::L)) : Free (ClockTM.place ρ j) L := by
  refine ⟨h.tail.1,?_⟩
  intro i; cases i
  · exact (List.nodup_cons.mp h.1).1
  exact h.tail.2 _

theorem Holds.place (h : Holds s ρ G x) (ne : ∀ i, ρ i ≠ j) (f : X → Word) :
    Holds (put s j (f x)) (ClockTM.place ρ j) (extend G f) x := by
  intro i; cases i
  · exact put_self ..
  exact h.set ne _ _

theorem clear_second (ne : a ≠ j) (e : s a = []) (u v : Word) :
    Run (clear a) (put (put s a u) j v) u.length (put s j v) := by
  have g := clear_run a (put (put s a u) j v)
  rw [put_other _ ne,put_self,put_comm _ (Ne.symm ne),put_twice,← e,put_same] at g
  exact g

theorem Build.bind (h : Build n G f) (k : Build n (extend G f) g) : Build n G g := by
  obtain ⟨i,u,hu,ex⟩ := h
  obtain ⟨l,v,hv,go⟩ := k
  refine ⟨i+l+1,_,(hu.plus hv).plus hu,?_⟩
  intro m ρ j L free len
  cases L with
  | nil => simp at len
  | cons a L =>
    rw [List.length_cons] at len
    have perm : Free ρ (a::j::L) := by
      refine ⟨?_,?_⟩
      · simpa [List.nodup_cons,and_assoc,and_comm,and_left_comm,free.ne,Ne.symm free.ne] using free.1
      intro i; simpa [or_comm,or_assoc,or_left_comm] using free.2 i
    obtain ⟨p,run⟩ := ex ρ a (j::L) perm (by simp; omega)
    obtain ⟨q,step⟩ := go _ _ _ perm.place (by omega)
    refine ⟨.seq (.seq p q) (clear a),?_⟩
    intro x s fits blank
    have z : Clean s (a::j::L) := by
      intro b r; exact blank b (by simpa [or_comm,or_assoc,or_left_comm] using r)
    obtain ⟨b,r,le⟩ := run x s fits z
    obtain ⟨c,t,lc⟩ := step x _ (fits.place perm.head f) (z.set perm.1 _)
    have := wrote r z.head
    exact ⟨_,.seq (.seq r t) (clear_second perm.ne z.head _ _),by omega⟩

theorem Build.push (h : Build n G f) (z : Sym) : Build n G (fun x => z :: f x) := by
  obtain ⟨i,u,hu,ex⟩ := h
  refine ⟨i,_,hu.plus (LinearBVASS.fixed 1),?_⟩
  intro m ρ j L free len
  obtain ⟨p,run⟩ := ex ρ j L free len
  refine ⟨.seq p (WordProgram.push j z),?_⟩
  intro x s fits blank
  obtain ⟨b,r,le⟩ := run x s fits blank
  have t := Run.seq r (push_run j z _)
  rw [put_self,put_twice] at t
  exact ⟨_,t,Nat.succ_le_succ le⟩

theorem Build.tail (h : Build n G f) : Build n G (fun x => (f x).tail) := by
  obtain ⟨i,u,hu,ex⟩ := h
  refine ⟨i,_,hu.plus (LinearBVASS.fixed 1),?_⟩
  intro m ρ j L free len
  obtain ⟨p,run⟩ := ex ρ j L free len
  refine ⟨.seq p (WordProgram.pop j),?_⟩
  intro x s fits blank
  obtain ⟨b,r,le⟩ := run x s fits blank
  have t := Run.seq r (pop_run j _)
  rw [put_self,put_twice] at t
  exact ⟨_,t,Nat.succ_le_succ le⟩

end AckermannBVASS.ClockTM
