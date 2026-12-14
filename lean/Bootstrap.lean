import StoreIndex

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

def bounded (T : Table D d q) := Height.roots T (Height.bound T (zero d))

theorem bounded_sound {T : Table D d q} (h : (bounded T i).atVec x) : Reach (system T) i x := by
  obtain ⟨t,rt,v,_⟩ := (Height.roots_spec ..).mp h
  exact ⟨t,rt,v⟩

theorem productive (solve : Unary.Solver D d) {T : Table D d q}
    (run : Reach (system T) i x) : ∃ y, (bounded T i).atVec y := by
  have h := (Height.cover_spec solve T i (zero d)).mpr ⟨x,run,fun _ => Nat.zero_le _⟩
  rw [Height.cover,Height.witness_spec,Height.above_spec] at h
  obtain ⟨y,hy,_⟩ := h
  exact ⟨y,hy⟩

variable (sel : Fin n → Fin d) (T : Table D d q) (H : Nat) (E : Sets D d q)

def unrestricted (q n : Nat) := fun (_ : Fin q) (_ : Vec n) => true
def sample := answer H (unrestricted q n) E (bounded (compiled H (unrestricted q n) sel T E))
def tree := Cut (Siblings.roots T) (stop E) (fun _ => inside sel H)

theorem sample_sound (p : Fin q) (x : Vec d) (h : (sample sel T H E p).atVec x) :
    tree sel T H E p x := by
  let test := unrestricted q n
  simp only [sample,answer,Form.union_spec,restore,
    List.mem_cons,List.not_mem_nil,or_false] at h
  obtain ⟨b,mem,h⟩ := h
  cases b with
  | true => exact .cut h
  | false =>
    change (restore H test (bounded (compiled H test sel T E)) p).atVec x at h
    obtain ⟨i,hi,hb⟩ := (Form.union_spec ..).mp h
    have ok := back (allowed q n H test) (E := E) (sel := sel) (T := T) (bounded_sound hb)
    obtain ⟨_,hh⟩ := List.mem_filter.mp hi
    obtain ⟨c,r⟩ := Bool.and_eq_true _ _ |>.mp hh
    have no := Bool.not_eq_true' _ |>.mp c
    have hit := beq_iff_eq.mp r
    have t := ok.2
    rw [ite_eq_right (by simp [no]),hit] at t
    exact t.weaken (fun _ _ g => g.1)

variable (solve : Unary.Solver D d)

theorem sample_complete (solve : Unary.Solver D d) (p : Fin q) (x : Vec d) (t : tree sel T H E p x) :
    ∃ y, (sample sel T H E p).atVec y ∧ project sel y = project sel x := by
  let test := unrestricted q n
  have h := forward (included q n H test) (E := E) (sel := sel) (T := T)
    (Cut.weaken t (fun _ _ le => ⟨le,rfl⟩))
  rcases h with e | ⟨i,hi,r⟩
  · exact ⟨x,(Form.union_spec ..).mpr ⟨true,by simp,e⟩,rfl⟩
  obtain ⟨y,hy⟩ := productive solve r
  have eq := (back (allowed q n H test) (E := E) (sel := sel) (T := T) (bounded_sound hy)).1
  rw [hi] at eq
  refine ⟨y,(Form.union_spec ..).mpr ⟨false,by simp,?_⟩,eq⟩
  apply (Form.union_spec ..).mpr
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,by
    change (!(lookup q n H test i).cut && (lookup q n H test i).state == p) = true
    simp [hi]⟩,hy⟩

def initial (M : List (Mark q n)) := augment solve sel H (sample sel T H E) M

theorem initial_spec (M : List (Mark q n)) (real : Real sel T M)
    (safe : ∀ p x, stop E p x → Reach (system T) p x) :
    let N := initial sel T H E solve M
    M ⊆ N ∧ N.length ≤ q*(H+1)^n + M.length ∧ Real sel T N ∧
    ∀ p x, inside sel H x → tree sel T H E p x → listed sel N p x := by
  refine ⟨List.subset_append_right ..,?_,?_,?_⟩
  · rw [initial,augment,List.length_append]
    exact Nat.add_le_add_right (marks_size ..) _
  · rintro ⟨p,z⟩ h
    rcases List.mem_append.mp h with mem | mem
    · obtain ⟨x,hx,_,rfl⟩ := (marks_spec ..).mp mem
      exact ⟨x,Cut.sound (sample_sound sel T H E p x hx) safe,rfl⟩
    · exact real _ mem
  · intro p x le t
    obtain ⟨y,hy,eq⟩ := sample_complete sel T H E solve p x t
    have small : inside sel H y := by
      change ∀ j, project sel y j ≤ H
      rw [eq]; exact le
    exact ⟨(p,project sel x),List.mem_append_left _ ((marks_spec ..).mpr ⟨y,hy,small,eq⟩),
      rfl,fun _ => Nat.le_refl _⟩

end AckermannBVASS.Store
