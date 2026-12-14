import WordPhysical
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

structure World where
  domain : Type
  slots : Type
  size : domain → Nat
  env : slots → domain → Word

instance : CoeSort World Type := ⟨World.domain⟩
def WB (W : World) (f : W → Word) := Build W.size W.env f
structure NB (W : World) (a : W → Nat) : Prop where
  small : Elementary W.size a
  code : WB W (fun x => unary (a x))

structure Sub (V W : World) where
  proj : V → W
  small : Elementary V.size (fun y => W.size (proj y))
  lift : ∀ {f}, WB W f → WB V (fun y => f (proj y))

instance : CoeFun (Sub V W) (fun _ => V → W) := ⟨Sub.proj⟩

variable {W V : World} {a b : W → Nat}

theorem NB.pull (h : NB W a) (p : Sub V W) : NB V (fun y => a (p y)) :=
  ⟨h.small.compose (p := p.proj) p.small,p.lift h.code⟩

theorem NB.const (c : Nat) : NB W (fun _ => c) := ⟨LinearBVASS.fixed c,Build.const _⟩

theorem NB.succ (h : NB W a) : NB W (fun x => a x+1) :=
  ⟨h.small.plus (LinearBVASS.fixed 1),(Build.push h.code 0).ext fun _ => by simp [unary,List.replicate_succ]⟩

theorem NB.pred (h : NB W a) : NB W (fun x => a x-1) :=
  ⟨h.small.smaller fun _ => Nat.sub_le ..,(Build.tail h.code).ext fun x => by
    cases a x <;> simp [unary,List.replicate_succ]⟩

def inside (W : World) (f : W → Word) (v : W → Nat → Word) : World :=
  ⟨Tick f,Option (Option W.slots),tickSize W.size,localEnv W.env f v⟩

def forget (W : World) (f : W → Word) (v : W → Nat → Word) : Sub (inside W f v) W :=
  ⟨now,initial fun _ => Nat.le_refl _,fun {_} h =>
    Build.pull h now (fun i => some (some i)) (initial fun _ => Nat.le_refl _) (fun _ _ => rfl)⟩

theorem NB.fold (h : NB W a) (v : W → Nat → Nat)
    (init : NB W (fun x => v x 0)) {cap : W → Nat} (c : Elementary W.size cap)
    (lim : ∀ x i, i ≤ a x → v x i ≤ cap x)
    (step : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat),
      NB Y (fun y => v (p y) (i y)) → NB Y (fun y => v (p y) (i y+1))) :
    NB W (fun x => v x (a x)) := by
  let f := fun x => unary (a x)
  let u := fun x i => unary (v x i)
  let p := forget W f u
  have len (x) : (f x).length = a x := by simp [f,unary]
  have s : Elementary (inside W f u).size (fun y => v (p y) (index y)) := by
    apply (c.compose (p := p.proj) p.small).smaller
    intro y
    apply lim
    rw [← len]
    exact Nat.le_of_lt y.property
  have cur : NB (inside W f u) (fun y => v (p y) (index y)) := by
    refine ⟨s, Build.var (G := localEnv W.env f u) (some none) ?_⟩
    change Elementary _ (fun y => (unary (v (p y) (index y))).length)
    simpa [unary] using s
  refine ⟨c.smaller fun x => lim x _ (Nat.le_refl _),?_⟩
  exact (Build.iterate (v := u) h.code init.code (step p index cur).code).ext
    fun x => by simp [u,unary]


theorem NB.add (h : NB W a) (g : NB W b) : NB W (fun x => a x+b x) := by
  apply g.fold (fun x i => a x+i) h (h.small.plus g.small)
  · exact fun _ _ e => Nat.add_le_add_left e _
  exact fun _ _ r => r.succ

theorem NB.sub (h : NB W a) (g : NB W b) : NB W (fun x => a x-b x) := by
  apply g.fold (fun x i => a x-i) h h.small
  · exact fun _ _ _ => Nat.sub_le ..
  intro Y p i r
  simpa only [Nat.sub_sub] using r.pred

theorem NB.mul (h : NB W a) (g : NB W b) : NB W (fun x => a x*b x) := by
  apply g.fold (fun x i => a x*i) (by simpa using (NB.const (W := W) 0)) (h.small.times g.small)
  · exact fun x _ e => Nat.mul_le_mul_left (a x) e
  intro Y p i r
  simp only [Nat.mul_succ]
  exact r.add (h.pull p)

theorem NB.pow (h : NB W a) (g : NB W b) : NB W (fun x => a x^b x) := by
  apply g.fold (fun x i => a x^i) (by simpa using (NB.const (W := W) 1))
    (h.succ.small.power g.small)
  · intro x i e
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) i) (Nat.pow_le_pow_right (Nat.succ_pos _) e)
  intro Y p i r
  simp only [Nat.pow_succ]
  exact r.mul (h.pull p)

end AckermannBVASS.ClockTM
