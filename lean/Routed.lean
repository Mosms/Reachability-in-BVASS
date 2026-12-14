import FiniteTags

namespace AckermannBVASS.Restrict
open Rows Siblings Residue Pump

variable (solve : Unary.Solver D d) {T : Table D d q}

def connect (T : Table D d q) (p r : Fin q) (k : Nat) :=
  let V := net solve T k
  (boundedWords (V.edges.map Edge.update) k).filter (V.walk? p r)

theorem connect_spec (p r : Fin q) (k : Nat) (u : List (Effect d)) :
    u ∈ connect solve T p r k ↔ u.length ≤ k ∧ EffectWalk (net solve T k).edge p r u := by
  rw [connect,List.mem_filter,boundedWords_correct]
  have eq := (net solve T k).walk_correct p r u
  exact ⟨fun h => ⟨h.1.1,eq.mp h.2⟩,fun h =>
    ⟨⟨h.1,OrdinaryVASS.walk_symbols _ h.2⟩,eq.mpr h.2⟩⟩

theorem shorten {E : Fin q → Fin q → Effect d → Prop} (walk : EffectWalk E p r u) :
    ∃ w, w.length ≤ q ∧ EffectWalk E p r w := by
  generalize eq : u.length = k
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    obtain ⟨vs,h⟩ := walk.record_sources
    by_cases nd : vs.Nodup
    · refine ⟨u,?_,walk⟩
      rw [h.length]
      simpa using nd.length_le_of_subset (show vs ⊆ List.finRange q from fun _ _ => List.mem_finRange _)
    obtain ⟨_,a,b,c,rfl,ne,_,l,_,t⟩ := h.erase_cycle nd
    apply ih _ _ (l.append t) rfl
    have := List.length_pos_iff.mpr ne
    simp only [List.length_append] at eq ⊢
    omega

def depth (T : Table D d q) := max q (Height.bound T (zero d))

theorem proxy (e : Tail.edge T p r a) :
    ∃ b, (net solve T (depth T)).edge p r b := by
  rcases e with single | ⟨s,v,y,t,side,rfl⟩
  · obtain ⟨b,m,_⟩ := dominated solve id (zero d) ((singles_spec ..).mpr single)
    exact ⟨negEffect b,List.mem_map.mpr ⟨⟨r,p,b⟩,List.mem_append_left _ m,rfl⟩⟩
  · obtain ⟨x,hx⟩ := Store.productive solve (Rank.sound (fun _ _ h => h) side)
    obtain ⟨tree,rt,vt,ht⟩ := (Height.roots_spec ..).mp hx
    obtain ⟨c,hc,_⟩ := (solve (Height.roots T (depth T) s)).covers x
      ((Height.roots_spec ..).mpr ⟨tree,rt,vt,Nat.le_trans ht (Nat.le_max_right ..)⟩)
    have hz : (s,c.base) ∈ samples solve T (depth T) :=
      List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
    obtain ⟨b,m,_⟩ := dominated solve id c.base ((twins_spec ..).mpr t)
    exact ⟨negEffect b,List.mem_map.mpr ⟨⟨r,p,b⟩,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(s,c.base),hz,m⟩),rfl⟩⟩

theorem availableRoute (h : ∃ u, EffectWalk (Tail.edge T) p r u) :
    ∃ u, u ∈ connect solve T p r (depth T) := by
  obtain ⟨u,path⟩ := h
  have ex : ∃ v, EffectWalk (net solve T (depth T)).edge p r v := by
    induction path with
    | nil => exact ⟨_,.nil⟩
    | cons e _ ih =>
      obtain ⟨a,ha⟩ := proxy solve e
      obtain ⟨v,t⟩ := ih
      exact ⟨_,.cons ha t⟩
  obtain ⟨v,t⟩ := ex
  obtain ⟨w,len,g⟩ := shorten (q := q) t
  exact ⟨w,(connect_spec ..).mpr ⟨Nat.le_trans len (Nat.le_max_left ..),g⟩⟩

def route (h : ∃ u, EffectWalk (Tail.edge T) p r u) :
    {u // EffectWalk (Tail.edge T) p r u} := by
  match e : connect solve T p r (depth T) with
  | [] =>
    have h' := availableRoute solve h
    rw [e] at h'
    simp at h'
  | w::_ =>
    have mem : w ∈ connect solve T p r (depth T) := by rw [e]; simp
    exact ⟨w,walk_valid solve T ((connect_spec ..).mp mem).2⟩

def routing (N : Network T H) : Routes T :=
  let go := fun p => route solve (N.back p)
  ⟨fun p r => (go p).val ++ N.paths r,fun p r => (go p).property.append (N.out r)⟩

end AckermannBVASS.Restrict
