import TransferSites
import TreePayment
namespace AckermannBVASS.Executable
open Rows Rank Batch LabelWord Dimension Marks
variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {p : Fin q} {s : Unary.Solver D d}

theorem returns (R : Ray C s p) (B : Nat) :
    ∃ N, ∀ M ≥ N, ∃ z, (∀ j, B ≤ z j) ∧ Reach (system T) p z ∧
      Executes (Tail.edge T) p p z (add R.base (nsmul M R.step)) := by
  obtain ⟨K,h⟩ := deepAnchor C s R.strict R.run R.hit
  have inc : LabelWord.Covers T K (Reach (system T)) := real T K
  obtain ⟨N,f⟩ := (h K (Nat.le_refl _) _ inc (fun _ _ h => h)).2 B
  refine ⟨N,fun M le => ?_⟩
  obtain ⟨z,g,t,u⟩ := f M le
  exact ⟨z,g,Rank.sound (fun _ _ h => h) t,u⟩

structure Plan (R : Ray C s p) (B : Bundle R) where
  height : Nat
  build : ∀ k, height ≤ k → ∀ Z, LabelWord.Covers T k Z →
    (∀ r x, Z r x → Reach (system T) r x) →
    {e : Entry (grammar (system T) Z) // ∀ t u x, records R B t u →
      dominates x (add R.base R.step) → e.fits p x t u}

def plan (g : Guide T) (R : Ray C s p) (B : Bundle R) : Plan R B := by
  let c := B.colour.mono (Y := (LabelWord.labels B.word).atVec) (fun _ h => h.1)
  let a := sites C s g p B.sub c
  let cs := a.val
  let ps := g.visits p (B.word.map fun t => t.1.target)
  let conn := wordEffect (PortVisit.connectorWord ps)
  let D₀ := Batch.collect cs
  let η := reserve R B
  let δ := negEffect (addEffect D₀.offset conn)
  have lat : InEffectLattice H δ := by
    have x := depositLat C (real T g.k) cs
    have y := C.net.cycles p _ (genuine (real T g.k) (PortVisit.connectorWord_closed ps))
    exact (x.add y).neg.to_signed
  let pay := payment s η δ D₀.m D₀.pos ((strict R B).tail C.net C.tour p) lat
  let w := updates B.word B.colour.base
  let buf := wordMagnitude pay.word + D₀.buffer + wordMagnitude (PortVisit.connectorWord ps) +
    pay.n * wordMagnitude w + edgeMagnitude D₀.offset + 1
  let ret := returnAt s R.base R.step pay.n buf pay.pos R.run (returns R buf)
  refine ⟨g.k + pay.k + ret.k,?_⟩
  intro k le Z small safe
  have inc (l) (h : l ≤ k) : LabelWord.Covers T l Z := by
    rintro i x ⟨t,rt,vt,ht⟩
    exact small i x ⟨t,rt,vt,Nat.le_trans ht h⟩
  let f := inc g.k (by omega)
  let cs' := cs.map (changeSite f)
  let ps' := ps.map (changePort f)
  have e := preserve f cs
  have off : (Batch.collect cs').offset = D₀.offset := e.1
  have mul : (Batch.collect cs').m = D₀.m := e.2.1
  have lim : (Batch.collect cs').buffer = D₀.buffer := e.2.2
  have con : PortVisit.connectorWord ps' = PortVisit.connectorWord ps := links f ps
  have base := inc ret.k (by omega) p _ ret.base
  let recd : Batch.Record (grammar (system T) Z) p R.base R.step :=
    ⟨.start (.inl base),ps',cs',η,wordMagnitude w,m,H,depositLat C safe cs',
      C.net.cycles p _ (genuine safe (PortVisit.connectorWord_closed ps'))⟩
  let P : Batch.Payment recd.data :=
    ⟨pay.n,pay.pos,by change (Batch.collect cs').m ∣ pay.n; rw [mul]; exact pay.div,
      pay.word,Inventory.admitWalk (inc pay.k (by omega)) pay.valid,by
        change wordEffect pay.word = addEffect (negEffect (addEffect (Batch.collect cs').offset
          (wordEffect (PortVisit.connectorWord ps')))) (scaleEffect pay.n η)
        rw [off,con]; exact pay.eq⟩
  have size : P.buffer = buf := by
    simp only [Batch.Payment.buffer,P,recd,Record.data,lim,con,off]
    rfl
  let cert : Certificate recd.data := ⟨P,ret.M,ret.large,ret.multiple,by
    obtain ⟨z,hz,h,word,path,tr⟩ := ret.high
    rw [size]
    exact ⟨z,hz,.up (.start (.inl (inc ret.k (by omega) p z h))),
      word,Inventory.admitWalk (inc ret.k (by omega)) path,tr⟩⟩
  refine ⟨⟨p,R.base,R.step,recd,cert⟩,?_⟩
  rintro t u x ⟨ord,z,vs,hz,len,rfl⟩ dom
  have eq : ps'.map PortVisit.state = B.word.map fun t => t.1.target := by
    simp [ps',ps,Guide.visits,changePort,Function.comp_def]
  refine ⟨rfl,ord.trans eq.symm,dom,w,changeMatches f (a.property z hz vs len),?_,Nat.le_refl _⟩
  intro j
  change wordEffect w j = (R.base j : Int) + R.step j + reserve R B j
  simp only [w,LabelWord.reserve,Residue.diff,addEffect,negEffect,intVec,add,Int.natCast_add]
  omega
end AckermannBVASS.Executable
