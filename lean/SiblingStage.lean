import ExactDomain

namespace AckermannBVASS.Siblings
open Rank Rows

def minimal (M : List (Mark q n)) :=
  M.filter fun x => M.all (fun y => !y.leB x || x.leB y)

def projection (sel : Fin n → Fin d) (T : Table D d q) (p : Fin q) (z : Vec n) :=
  ∃ x, Reach (system T) p x ∧ project sel x = z

variable {sel : Fin n → Fin d} {T : Table D d q} {M N : List (Mark q n)}

theorem minimal_spec (real : Real sel T M) (all : ∀ p x, Reach (system T) p x → listed sel M p x)
    (p : Fin q) (z : Vec n) : (p,z) ∈ minimal M ↔ Minimal (projection sel T p) z := by
  simp only [minimal,List.mem_filter,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Mark.leB_correct]
  constructor
  · rintro ⟨mem,no⟩
    refine ⟨real _ mem,?_⟩
    rintro y ⟨x,run,rfl⟩ le
    obtain ⟨⟨s,v⟩,hv,eq,dom⟩ := all _ _ run
    change s = p at eq
    subst s
    have below : Mark.le (p,v) (p,z) := ⟨rfl,dominates_trans le dom⟩
    have h := no (p,v) hv
    have rev : dominates v z := (h.resolve_left (fun he => Bool.noConfusion
      (((Mark.leB_correct ..).mpr below).symm.trans he))).2
    funext j
    have a := le j
    have b : v j ≤ project sel x j := dom j
    have c := rev j
    omega
  · rintro ⟨⟨x,run,rfl⟩,low⟩
    obtain ⟨⟨s,v⟩,hv,eq,dom⟩ := all _ _ run
    change s = p at eq
    subst s
    have he : v = project sel x := low v (real _ hv) dom
    subst v
    refine ⟨hv,?_⟩
    rintro ⟨s,w⟩ hw
    cases e : Mark.leB (s,w) (p,project sel x) with
    | false => exact .inl rfl
    | true =>
      obtain ⟨eq,le⟩ := (Mark.leB_correct ..).mp e
      change s = p at eq
      subst s
      have ew : w = project sel x := low w (real _ hw) le
      subst w
      exact .inr ⟨rfl,fun _ => Nat.le_refl _⟩

theorem listed_mono (sub : M ⊆ N) (h : listed sel M p x) : listed sel N p x := by
  obtain ⟨u,hu,le⟩ := h
  exact ⟨u,sub hu,le⟩

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (H : Nat) (stop : Fin q → Vec d → Prop) (eligible : Mark q n → Bool)

def candidates (q n H : Nat) (eligible : Mark q n → Bool) :=
  (box q n H).filter eligible

def compute (M : List (Mark q n)) :=
  loop solve sel T b (q*(H+1)^n) (candidates q n H eligible) M

structure Inputs (M : List (Mark q n)) : Prop where
  real : Real sel T M
  outside : ∀ p x, Reach (system T) p x → ¬ inside sel H x → listed sel M p x
  small : ∀ p x, Reach (system T) p x → Fails solve sel T M b p x → ¬ stop p x → inside sel H x
  charge : ∀ p x, Reach (system T) p x → inside sel H x → eligible (p,project sel x) = true
  init : ∀ p x, inside sel H x → Cut (roots T) stop (fun _ => inside sel H) p x → listed sel M p x
  lifts : Lifts solve sel T b (candidates q n H eligible)
  safe : ∀ p x, stop p x → Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)

variable {solve sel T b H stop eligible}

theorem output (data : Inputs solve sel T b H stop eligible M) (bin : Binary (system T)) :
    let F := compute solve sel T b H eligible M
    F.length ≤ q*(H+1)^n + M.length ∧ Real sel T F ∧
    (∀ p x, Reach (system T) p x → listed sel F p x) ∧
    (∀ p z, (p,z) ∈ minimal F ↔ Minimal (projection sel T p) z) ∧
    (∀ p z, success solve sel T F b p z = true ↔ Actual sel T b p z) ∧
    (∀ p x, Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x) ↔
      Cut (roots T) stop (retained solve sel T b H stop F) p x) := by
  let L := candidates q n H eligible
  let F := compute solve sel T b H eligible M
  have len : L.length ≤ q*(H+1)^n := by
    rw [← box_size]
    exact List.length_filter_le ..
  obtain ⟨sub,real,bound,stable⟩ := loop_spec solve sel T b L M _ len data.lifts data.real
  have stage : Stage solve sel T b H stop L F := by
    refine ⟨stable,fun p x h out => listed_mono sub (data.outside p x h out),?_,?_,
      fun p x h cut => listed_mono sub (data.init p x h cut)⟩
    · intro p x h fail ns
      apply data.small p x h _ ns
      apply Bool.eq_false_iff.mpr
      exact fun hit => Bool.noConfusion ((grow sub hit).symm.trans fail)
    · intro p x h small
      exact List.mem_filter.mpr ⟨(box_mem ..).mpr small,data.charge p x h small⟩
  have all := fun p x h => (all_covered stage bin (p := p) (x := x) h).1
  have exactA (p z) : success solve sel T F b p z = true ↔ Actual sel T b p z :=
    ⟨actual_of_success real,success_of_actual solve all⟩
  refine ⟨Nat.le_trans bound (Nat.add_le_add_right len _),real,all,minimal_spec real all,exactA,?_⟩
  have eq (p x) : ¬ Actual sel T b p (project sel x) ↔ Fails solve sel T F b p x := by
    rw [← exactA,Fails,Bool.eq_false_iff]
  intro p x
  rw [eq]
  exact failure_iff stage bin (fun u y h => ⟨(data.safe u y h).1,(eq u y).mp (data.safe u y h).2⟩)

end AckermannBVASS.Siblings
