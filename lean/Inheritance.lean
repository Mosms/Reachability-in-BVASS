import Representatives

namespace AckermannBVASS.Siblings
open Rows Trees Relations

structure Child (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) where
  k : Nat
  sub : Fin k → Fin n
  data : Output (fun i => sel (sub i)) T (project sub b)

variable (solve : Unary.Solver D d) {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n}

def Child.prior (c : Child sel T b) : Prior D d q n :=
  ⟨c.k,c.sub,c.data.failure,
    success solve (fun i => sel (c.sub i)) T c.data.marks (project c.sub b)⟩

variable (L : List (Child sel T b))

def inherited : List (Mark q n) :=
  L.flatMap fun c => (c.data.lifts solve).map fun z => (z.1,project sel z.2)

def saved : Saved sel T (inherited solve L) where
  entries := L.flatMap fun c => c.data.lifts solve
  valid u m := by
    obtain ⟨c,_,h⟩ := List.mem_flatMap.mp m
    exact c.data.lifts_real solve _ h
  spec := by simp [restrictList,inherited,List.map_flatMap]

def past := L.map (Child.prior solve)

theorem inherit_spec : History sel T b (past solve L) (inherited solve L) := by
  constructor
  · intro u hu
    obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,c.data.lifts_real solve z hz,rfl⟩
  · intro t ht p x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    have real : projection (fun i => sel (c.sub i)) T p
        (project c.sub (project sel x)) := ⟨x,hx,rfl⟩
    obtain ⟨z,m,le⟩ := dominated_minimal real
    obtain ⟨y,hy,eq⟩ := (c.data.lifts_spec solve p z).mpr m
    subst z
    exact ⟨project sel y,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨(p,y),hy,rfl⟩⟩,le⟩
  · intro t ht p x
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact c.data.exactAt p x
  · intro t ht p z
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨actual_of_success c.data.real,success_of_actual solve c.data.cover⟩

def empty (solve : Unary.Solver D d) (sel : Fin 0 → Fin d) (T : Table D d q)
    (b : Vec 0) : Output sel T b := by
  let F := Store.bounded T
  let M := marks sel 0 F solve
  have real : Real sel T M := by
    rintro ⟨p,z⟩ h
    obtain ⟨x,hx,_,eq⟩ := (marks_spec ..).mp h
    exact ⟨x,Store.bounded_sound hx,eq⟩
  have cover (p x) (h : Reach (system T) p x) : listed sel M p x := by
    obtain ⟨y,hy⟩ := Store.productive solve h
    exact ⟨(p,project sel y),(marks_spec ..).mpr ⟨y,hy,fun j => Fin.elim0 j,rfl⟩,
      rfl,fun j => Fin.elim0 j⟩
  refine ⟨M,fun _ => Form.union ([] : List (Form D d)) id,real,cover,minimal_spec real cover,?_,
    lifts sel 0 F solve,fun _ m => Store.bounded_sound (lift_sound sel 0 F solve m).1,
    fun _ m e => False.elim (cache_miss e m)⟩
  intro p x
  have hit : Actual sel T b p (project sel x) := .hit (fun j => Fin.elim0 j)
  simp [Form.union_spec,hit]

end AckermannBVASS.Siblings
