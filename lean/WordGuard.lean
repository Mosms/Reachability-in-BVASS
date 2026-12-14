import WordChoice
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

variable {W V : World} {a b : W → Nat}
variable {P Q : W → Prop}

def guardWorld (W : World) (P : W → Prop) : World :=
  ⟨Subtype P,W.slots,fun x => W.size x.val,fun i x => W.env i x.val⟩

def inclusion (W : World) (P : W → Prop) : Sub (guardWorld W P) W :=
  ⟨Subtype.val,initial fun _ => Nat.le_refl _,fun {_} h =>
    Build.pull h Subtype.val id (initial fun _ => Nat.le_refl _) (fun _ _ => rfl)⟩

def Sub.comp {U : World} (p : Sub V W) (q : Sub U V) : Sub U W :=
  ⟨fun y => p (q y),p.small.compose (p := q.proj) q.small,fun {_} h => q.lift (p.lift h)⟩

theorem PB.guard (h : PB W P)
    (body : ∀ {Y : World} (p : Sub Y W), (∀ y, P (p y)) → PB Y (fun y => Q (p y))) :
    PB W (fun x => P x ∧ Q x) := by
  obtain ⟨k,u,a,e⟩ := h
  obtain ⟨i,c,z⟩ := Build.uniform (body (inclusion W P) (fun y => y.property))
  have b : Elementary W.size (fun x => budget 2 c (W.size x)) := ⟨c,fun _ => Nat.le_refl _⟩
  refine ⟨k+i+1,_,(a.plus b).plus a,?_⟩
  intro m ρ j L free len
  cases L with
  | nil => simp at len
  | cons o L =>
    rw [List.length_cons] at len
    obtain ⟨p,run⟩ := e ρ o L free.tail (by omega)
    obtain ⟨q,left⟩ := z ρ j L free.dropSecond (by omega)
    refine ⟨.seq (.seq p (.branch (fun h => (h o).isSome) q .skip)) (clear o),?_⟩
    intro x s fits blank
    obtain ⟨a,r,u⟩ := run x s fits blank.tail
    have l : (flag (P x)).length ≤ a := wrote r blank.tail.head
    have fs := fits.set free.tail.head (flag (P x))
    have bs := blank.swap.set free.swap.1 (flag (P x))
    by_cases m : P x
    · obtain ⟨b,t,h⟩ := left (⟨x,m⟩ : Subtype P) _ fs bs
      change b ≤ budget 2 c (W.size x) at h
      simp only [m,true_and]
      exact ⟨a+b+(flag (P x)).length,.seq (.seq r (.yes (by simp [tops,flag,m]) t))
        (clear_second free.swap.ne blank.tail.head (flag (P x)) _),by omega⟩
    · have eq : put s j (flag (P x ∧ Q x)) = s := by
        funext i; by_cases t : i = j <;> simp [put,t,flag,m,blank.head]
      rw [eq]
      have e := clear_second free.swap.ne blank.tail.head (flag (P x)) (flag (P x ∧ Q x))
      have y : put (put s o (flag (P x))) j (flag (P x ∧ Q x)) = put s o (flag (P x)) := by
        funext i; by_cases t : i = j <;> simp [put,t,flag,m,blank.head,free.ne]
      rw [y,eq] at e
      exact ⟨a+0+(flag (P x)).length,.seq (.seq r (.no (by simp [tops,flag,m]) .skip)) e,by omega⟩

end AckermannBVASS.ClockTM
