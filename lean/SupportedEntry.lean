import SiteList

namespace AckermannBVASS.LabelWord
open Batch Rank Rows Dimension Marks

variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {p : Fin q} {s : Unary.Solver D d} {Z : Fin q → Vec d → Prop}

theorem genuine (safe : ∀ r x, Z r x → Reach (system T) r x)
    (path : EffectWalk (edge (grammar (system T) Z) 0) i j w) :
    EffectWalk (Tail.edge T) i j w := by
  induction path with
  | nil => exact .nil
  | cons e _ ih =>
    apply EffectWalk.cons _ ih
    rcases e with u | ⟨r,b,y,slot,t,rfl⟩
    · exact .inl u
    exact .inr ⟨r,b,y,slot,.start (.inl (Rank.sound safe t)),rfl⟩

theorem depositLat (C : Core T r H) (safe : ∀ r x, Z r x → Reach (system T) r x)
    (cs : List (Site (grammar (system T) Z) p)) :
    IntegerEffectSpan H (collect cs).offset := by
  induction cs with
  | nil => exact ⟨_,weightedEffect_zero H⟩
  | cons c cs ih =>
    let o := c.occurrence
    have loop := o.enter.append (.cons (o.vary c.colour.base c.colour.base_mem
      (fun _ => Nat.le_refl _)) o.leave)
    exact (C.net.cycles p _ (genuine safe loop)).add ih

variable (R : Ray C s p) (B : Bundle R)

def FitsAt (k : Nat) :=
  ∀ Z, Covers T k Z → (∀ r x, Z r x → Reach (system T) r x) →
    ∃ e : Entry (grammar (system T) Z), ∀ t u x, records R B t u →
      dominates x (add R.base R.step) → e.fits p x t u

theorem entry : ∃ K, ∀ k ≥ K, FitsAt R B k := by
  let c := B.colour.mono (Y := (labels B.word).atVec) (fun _ h => h.1)
  obtain ⟨A,ha⟩ := deepAnchor C s R.strict R.run R.hit
  obtain ⟨D,hd⟩ := Inventory.finite_tail ((strict R B).tail C.net C.tour p) (strict R B).1
  obtain ⟨F,hf⟩ := sites C p B.sub c
  obtain ⟨G,hg⟩ := ports C p (B.word.map fun t => t.1.target)
  refine ⟨A+D+F+G,?_⟩
  intro k le Z small safe
  obtain ⟨base,anchor⟩ := ha k (by omega) Z small safe
  obtain ⟨cs,matchAll⟩ := hf k (by omega) Z small
  obtain ⟨ps,eq⟩ := hg k (by omega) Z small
  let w := updates B.word B.colour.base
  let recd : Batch.Record (grammar (system T) Z) p R.base R.step :=
    ⟨base,ps,cs,reserve R B,wordMagnitude w,m,H,
      depositLat C safe cs,
      C.net.cycles p _ (genuine safe (PortVisit.connectorWord_closed ps))⟩
  obtain ⟨cert⟩ := certificate_exists recd.data anchor (hd k (by omega) Z small)
  refine ⟨⟨p,R.base,R.step,recd,cert⟩,?_⟩
  rintro t u x ⟨ord,z,vs,hz,len,rfl⟩ dom
  refine ⟨rfl,ord.trans eq.symm,dom,w,matchAll z hz vs len,?_,Nat.le_refl _⟩
  intro j
  change wordEffect w j = (R.base j : Int) + R.step j + reserve R B j
  simp only [w,reserve,Residue.diff,addEffect,negEffect,intVec,add,Int.natCast_add]
  omega

end AckermannBVASS.LabelWord
