import StoreComplete

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

variable (q n H : Nat) (test : Fin q → Vec n → Bool)

def index := (keys q n H).filter fun k => k.cut || test k.state k.val
def lookup (i : Fin (index q n H test).length) := (index q n H test).get i

def allowAt (p : Fin q) (v : Vec n) := (∀ j, v j ≤ H) ∧ test p v = true

theorem included : HasKeys (lookup q n H test) (allowAt q n H test) := by
  constructor
  · intro p
    apply List.mem_iff_get.mp
    exact List.mem_filter.mpr ⟨(key_spec _).mpr (.inl ⟨rfl,rfl⟩),rfl⟩
  · rintro p v ⟨le,h⟩
    apply List.mem_iff_get.mp
    exact List.mem_filter.mpr ⟨(key_spec _).mpr (.inr ⟨rfl,le⟩),h⟩

theorem allowed : Legal (lookup q n H test) (allowAt q n H test) := by
  intro i
  have h : lookup q n H test i ∈ index q n H test := List.get_mem ..
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  rcases (key_spec _).mp a with ⟨e,v⟩ | ⟨e,v⟩
  · rw [ite_eq_left e]; exact v
  · rw [ite_eq_right (by simp [e])]
    exact ⟨v,by simpa [e] using b⟩

theorem index_size : (index q n H test).length ≤ q + q*(H+1)^n := by
  apply Nat.le_trans (List.length_filter_le ..)
  simp [keys,box_size]

variable {q n} (sel : Fin n → Fin d) (T : Table D d q) (E : Sets D d q)

def compiled := table (lookup q n H test) E sel T

def restore (G : Sets D d (index q n H test).length) (p : Fin q) :=
  Form.union ((List.finRange (index q n H test).length).filter fun i =>
    !(lookup q n H test i).cut && (lookup q n H test i).state == p) G

theorem restore_spec (G : Sets D d (index q n H test).length)
    (exactAt : ∀ i x, (G i).atVec x ↔ Reach (system (compiled H test sel T E)) i x)
    (p : Fin q) (x : Vec d) :
    (restore H test G p).atVec x ↔ Present (lookup q n H test) E sel T p x := by
  simp only [restore,Form.union_spec,List.mem_filter,List.mem_finRange,true_and,
    Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,exactAt]
  constructor
  · rintro ⟨i,⟨c,h⟩,run⟩
    have eq := (back (allowed q n H test) (E := E) (T := T) (sel := sel) run).1
    exact ⟨i,by rw [← h,eq,← c],run⟩
  · rintro ⟨i,h,run⟩
    exact ⟨i,by simp [h],run⟩

def answer (G : Sets D d (index q n H test).length) (p : Fin q) :=
  Form.union [true,false] fun i => if i then E p else restore H test G p

theorem answer_spec (G : Sets D d (index q n H test).length)
    (exactAt : ∀ i x, (G i).atVec x ↔ Reach (system (compiled H test sel T E)) i x)
    (p : Fin q) (x : Vec d) :
    (answer H test E G p).atVec x ↔
    Cut (Siblings.roots T) (stop E) (kept sel (allowAt q n H test)) p x := by
  rw [exact_cut (included q n H test) (allowed q n H test),answer,Form.union_spec]
  simp [Found,stop,restore_spec H test sel T E G exactAt,or_comm]

end AckermannBVASS.Store
