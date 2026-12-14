import WordSystem
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Encoding Joint.Effective.Geometric
variable {r : RawInstance} {S : PlainSystem Nat r.2.1}

theorem target_read (h : target? r = some (p,x)) :
    r.2.2.2.2.length = r.2.1 ∧ p = r.2.2.2.1 ∧ p < r.1 ∧
    (∀ v B, (∀ i (l : i < r.2.2.2.2.length), digit (B+1) v i = r.2.2.2.2[i]) ↔
      unpack r.2.1 B v = x) := by
  unfold target? at h
  split at h
  · next e =>
      split at h
      · next l =>
          cases h
          refine ⟨e,rfl,l,?_⟩
          intro v B
          exact ⟨fun z => funext fun j => z j.val (by rw [e]; exact j.isLt),
            fun g i a => congrFun g ⟨i,by omega⟩⟩
      contradiction
  contradiction

theorem read_ok : Well r ↔ ∃ S p x, system? r = some S ∧ target? r = some (p,x) := by
  constructor
  · rintro ⟨h,l,u⟩
    obtain ⟨ys,e⟩ := (rows_ok (xs := r.2.2.1) (f := transition? r.1 r.2.1)).mpr (fun x m => legal_read.mp (h x m))
    exact ⟨⟨ys⟩,_,_,by simp [system?,e],by unfold target?; rw [dite_eq_left l,ite_eq_left u]⟩
  rintro ⟨S,p,x,h,g⟩
  obtain ⟨l,rfl,u,_⟩ := target_read g
  obtain ⟨ys,e,_⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun a m => legal_read.mpr (rows_ok.mp ⟨ys,e⟩ a m),l,u⟩

theorem box_read (e : system? r = some S) (g : target? r = some (p,x)) :
    BoxRaw B r ↔ InBox B r.1 S p x := by
  obtain ⟨_,rfl,_,eq⟩ := target_read g
  obtain ⟨ys,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have same (t) := rows_all h (RawClosed r.2.1 B t) (ClosedRow B t) (fun _ _ a => (row_read a).2)
  simp only [BoxRaw,InBox,eq,same]

theorem box_accept (h : Well r) (u : BoxRaw B r) : Accepts r := by
  obtain ⟨S,p,x,e,g⟩ := read_ok.mp h
  refine ⟨S,p,x,e,g,inBox_sound ?_ (target_read g).2.2.1 ((box_read e g).mp u)⟩
  obtain ⟨ys,z,rfl⟩ := Option.map_eq_some_iff.mp e
  intro y m
  obtain ⟨a,_,t⟩ := (option_rows z).2 y m
  exact (row_read (B := 0) (t' := 0) t).1

def BoxLimit (d D k : Nat) :=
  ∀ w r, decode w = some r → r.2.1 = d → Accepts r →
    BoxRaw (bvassTime D k w.length * 2^w.length) r

theorem box_limit_of_node_count (hd : 1 ≤ d) : ∃ k, BoxLimit d (d+1) k := by
  obtain ⟨k,h⟩ := exists_run_with_bounded_node_count hd
  refine ⟨k,?_⟩
  rintro w r dec dim ⟨S,p,x,e,g,a⟩
  subst d
  have u := input_bound dec
  obtain ⟨l,b⟩ := plain_size u e
  obtain ⟨ds,z⟩ := target_size u g
  obtain ⟨t,rt,v,m⟩ := h p x ds l b z a
  have hit := box_complete (q := r.1) (fun y i => (b y i).2) t v (Nat.mul_le_mul_right _ m)
  rw [rt] at hit
  exact (box_read e g).mpr hit

end AckermannBVASS.ClockTM
