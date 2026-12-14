import Scheme

namespace AckermannBVASS.Scheme
open Invariant

variable (V : OrdinaryVASS d)

def legal (p r : Fin V.states) : List (Block d) → Bool
  | [] => p == r
  | b::bs => (List.finRange V.states).any fun s =>
    V.walk? p s b.word && (!b.loop || p == s) && legal s r bs

theorem legal_cons (p r : Fin V.states) (b : Block d) (bs : List (Block d)) :
    legal V p r (b::bs) = true ↔
      ∃ s, EffectWalk V.edge p s b.word ∧ (b.loop = false ∨ p = s) ∧ legal V s r bs = true := by
  simp only [legal,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    OrdinaryVASS.walk_correct,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

theorem sound {p r : Fin V.states} (ok : legal V p r bs = true)
    (t : Realizes bs x y) : ∃ w, EffectWalk V.edge p r w ∧ Trace x w y ∨
      (p = r ∧ x = y ∧ bs = []) := by
  induction t generalizing p with
  | nil =>
    exact ⟨[],.inr ⟨beq_iff_eq.mp ok,rfl,rfl⟩⟩
  | @cons k x y bs z b count tr _ ih =>
    obtain ⟨s,h,loop,tail⟩ := (legal_cons ..).mp ok
    have walk : EffectWalk V.edge p s (copies b.word (k+1)) := by
      rcases count with hc | rfl
      · have he := loop.resolve_left (by simp [hc])
        subst s
        exact closed_copies h _
      · simpa [copies] using h
    obtain ⟨w,⟨hw,tw⟩ | ⟨rfl,rfl,_⟩⟩ := ih tail
    · exact ⟨_,.inl ⟨walk.append hw,tr.append tw⟩⟩
    · exact ⟨_,.inl ⟨walk,tr⟩⟩

def blocks (K : Nat) : List (Block d) :=
  (boundedWords (V.edges.map Edge.update) K).flatMap fun w => [⟨w,false⟩,⟨w,true⟩]

theorem block_mem {p r : Fin V.states} (h : legal V p r bs = true)
    (len : ∀ b ∈ bs, b.word.length ≤ K) : ∀ b ∈ bs, b ∈ blocks V K := by
  induction bs generalizing p with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨s,walk,_,rest⟩ := (legal_cons ..).mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · refine List.mem_flatMap.mpr ⟨a.word,(boundedWords_correct ..).mpr
        ⟨len a List.mem_cons_self,V.walk_symbols walk⟩,?_⟩
      cases a with | mk w l => cases l <;> simp
    · exact ih rest (fun t ht => len t (List.mem_cons_of_mem _ ht)) a mem

def options (p r : Fin V.states) (K : Nat) :=
  (boundedWords (blocks V K) K).filter (legal V p r)

def Complete (K : Nat) :=
  ∀ p r x y, Path V.graph p x r y → ∃ bs, legal V p r bs = true ∧ bs.length ≤ K ∧
    (∀ b ∈ bs, b.word.length ≤ K) ∧ Realizes bs (intVec x) (intVec y)

def eliminate (t : PathTest n) (K : Nat) : Presburger n :=
  .not (Presburger.all ((options t.vass t.source t.target K).map fun bs =>
    .not (encode bs (fun j => coord (t.input j)) (fun j => coord (t.output j)))))

theorem eliminate_spec (t : PathTest n) (K : Nat) (h : Complete t.vass K) (u : Vec n) :
    (eliminate t K).holds u ↔ t.holds u := by
  classical
  simp only [eliminate,Presburger.holds,Presburger.all_correct,List.forall_mem_map,
    encode_spec,options,List.mem_filter]
  have eq (f : Fin t.dimension → Fin n) :
      eval (fun j => coord (f j)) u = intVec (fun j => u (f j)) := by
    funext i; simp [eval,intVec]
  rw [PathTest.holds]
  simp only [eq]
  constructor
  · intro hn
    apply Classical.byContradiction
    intro bad
    apply hn
    rintro bs ⟨_,ok⟩ real
    apply bad
    apply (t.vass.path_executes_iff).mpr
    obtain ⟨w,h | ⟨e,g,_⟩⟩ := sound _ ok real
    · exact ⟨w,h⟩
    · rw [e,intVec_injective g]
      exact ⟨[],.nil,.nil (fun j => Int.natCast_nonneg _)⟩
  · intro path
    obtain ⟨bs,ok,len,short,real⟩ := h _ _ _ _ path
    exact fun hn => hn bs ⟨(boundedWords_correct ..).mpr ⟨len,block_mem _ ok short⟩,ok⟩ real

def conjunction (P : Presburger n) (L : List (PathTest n)) (K : Nat) :=
  P.and (Presburger.all (L.map (fun t => eliminate t K)))

theorem conjunction_spec (P : Presburger n) (L : List (PathTest n)) (K : Nat)
    (ok : ∀ t ∈ L, Complete t.vass K) (x : Vec n) :
    (conjunction P L K).holds x ↔ Family.joint P L x := by
  simp only [conjunction,Presburger.holds,Presburger.all_correct,List.forall_mem_map,Family.joint]
  exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun h => eliminate_spec t K (ok t h) x

def colours (P : Presburger n) (L : List (PathTest n)) (K : Nat)
    (ok : ∀ t ∈ L, Complete t.vass K) : Family (Family.joint P L) :=
  (Family.arithmetic (conjunction P L K)).rewriteTo (conjunction_spec P L K ok)

end AckermannBVASS.Scheme
