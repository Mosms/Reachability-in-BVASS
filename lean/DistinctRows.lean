import Balance
namespace AckermannBVASS.Small
variable {a : AffineTerm n} {b x : Vec n} {ps : List (Vec n)} {M : Nat} {E : EquationSystem n}

def irreducible (E : EquationSystem n) (a : AffineTerm n) (x b : Vec n) :=
  ∀ u v, E.holds u → E.holds v → dominates u b → dominates v u → dominates x v →
    a.value u = a.value v → u = v

theorem distinct (stop : irreducible E a x b) (eq : a.value x = 0)
    (hb : E.holds b) (small : (a.value b).natAbs ≤ M)
    (e : x = add b (sumList ps))
    (bounded : ∀ p ∈ ps, E.cycles.holds p ∧ p ≠ zero n ∧ (a.homogeneous.value p).natAbs ≤ M) :
    ∃ L : List Int, L.Nodup ∧ L.length = ps.length+1 ∧ ∀ z ∈ L,
      z.natAbs ≤ M ∧ ∃ y, E.holds y ∧ dominates y b ∧ dominates x y ∧ a.value y = z := by
  induction size : ps.length using Nat.strongRecOn generalizing ps b with
  | ind k ih =>
    have xb : dominates x b := by rw [e]; exact fun _ => Nat.le_add_right .. 
    have start : ∃ y, E.holds y ∧ dominates y b ∧ dominates x y ∧ a.value y = a.value b :=
      ⟨b,hb,fun _ => Nat.le_refl _,xb,rfl⟩
    by_cases nil : ps = []
    · subst ps; exact ⟨[a.value b],by simp,by simp [← size],by simpa using And.intro small start⟩
    obtain ⟨p,m,hp⟩ := pickRow nil (e ▸ eq : a.value (add b (sumList ps)) = 0) small
      (fun p m => (bounded p m).2.2)
    obtain ⟨qs,sub,len,g⟩ := splitRow m
    have next : x = add (add b p) (sumList qs) := by
      rw [e,g]; funext j; simp [add,Nat.add_assoc]
    have up : dominates (add b p) b := fun _ => Nat.le_add_right ..
    have keep : irreducible E a x (add b p) :=
      fun u v hu hv dom => stop u v hu hv (dominates_trans dom up)
    obtain ⟨L,nd,l,h⟩ := ih qs.length (by omega) keep (EquationSystem.solution_add hb
      (bounded p m).1) hp next (fun q mq => bounded q (sub mq)) rfl
    have fresh : a.value b ∉ L := by
      intro mem
      obtain ⟨_,v,hv,dom,xv,row⟩ := h _ mem
      have same := stop b v hb hv (fun _ => Nat.le_refl _) (dominates_trans dom up) xv row.symm
      apply (bounded p m).2.1
      funext j
      have le := dom j
      rw [← same] at le
      simp only [zero,add] at le ⊢
      omega
    refine ⟨a.value b::L,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [l,len,size],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact ⟨small,start⟩
    obtain ⟨sm,y,hy,dom,xy,r⟩ := h z m
    exact ⟨sm,y,hy,dominates_trans dom up,xy,r⟩

theorem no_repeat (P : Vec n → Prop) (min : Minimal (fun y => EquationSystem.holds (a::E) y ∧ P y) x)
    (up : ∀ y, dominates y b → P y) : irreducible E a x b := by
  intro u v hu hv ub vu xv row
  let z := subtract v u
  have addback : add u z = v := add_subtract_eq vu
  have cycle : EquationSystem.holds (EquationSystem.cycles (a::E)) z := by
    apply (EquationSystem.cycles_holds ..).mpr
    intro c hc
    have h := c.value_add_args u z
    rw [addback] at h
    rcases List.mem_cons.mp hc with rfl | m
    · omega
    rw [hu _ m,hv _ m] at h
    omega
  have lower : dominates x z := fun j => Nat.le_trans (Nat.sub_le ..) (xv j)
  have inside : dominates (subtract x z) b := by
    intro j
    have h := ub j
    have g := xv j
    have := vu j
    simp only [subtract,z]; omega
  have ok : EquationSystem.holds (a::E) (subtract x z) := by
    intro c m
    have h := c.value_add_args (subtract x z) z
    have e : add (subtract x z) z = x := by
      funext j; have := lower j; simp only [subtract,add]; omega
    rw [e,min.1.1 _ m,(EquationSystem.cycles_holds ..).mp cycle c m] at h
    omega
  have same := min.2 _ ⟨ok,up _ inside⟩ (fun _ => Nat.sub_le ..)
  funext j
  have h := congrFun same j
  have g := congrFun addback j
  have := lower j
  simp only [subtract] at h
  simp only [add] at g
  omega

end AckermannBVASS.Small
