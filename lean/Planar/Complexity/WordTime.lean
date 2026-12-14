import Planar.Complexity.NetworkMachine
import BoundedOne.Complexity.Applications.Machine.WordProgram

namespace Planar.Time.WordTime
open BoundedOne BoundedOne.WordProgram BoundedOne.StackControl BoundedOne.TuringStacks BoundedOne.Turing
open RoutineNetwork NetworkMachine

theorem unique_run (h:Run cmd s n t) (h':Run cmd s n' t') : n=n' ∧ t=t' := by
  induction h generalizing n' t' with
  | skip => cases h';exact ⟨rfl,rfl⟩
  | act => cases h';exact ⟨rfl,rfl⟩
  | seq _ _ left right =>
    cases h' with | seq p q => obtain ⟨rfl,rfl⟩:=left p;obtain ⟨rfl,rfl⟩:=right q;exact ⟨rfl,rfl⟩
  | yes on _ ih => cases h' with | yes _ h=>exact ih h | no off _=>simp_all
  | no off _ ih => cases h' with | no _ h=>exact ih h | yes on _=>simp_all
  | done off => cases h' with | done _=>exact ⟨rfl,rfl⟩ | more on _ _=>simp_all
  | more on _ _ left right =>
    cases h' with
    | done off=>simp_all
    | more _ p q=>obtain ⟨rfl,rfl⟩:=left p;obtain ⟨rfl,rfl⟩:=right q;exact ⟨rfl,rfl⟩

theorem unchanged (h:Run c s n t) (zero:n=0) : t=s := by
  induction h with
  | skip | done => rfl
  | act => contradiction
  | seq _ _ l r | more _ _ _ l r => exact (r (by omega)).trans (l (by omega))
  | yes _ _ ih | no _ _ ih => exact ih zero

private theorem stagnant (h:Run c s n t) : ∀cond body,c=Cmd.loop cond body →
    cond (tops s)=true → Run body s 0 s → False := by
  induction h with
  | skip | act | seq | yes | no => intros _ _ e;cases e
  | done off => intro _ _ e;cases e;intro on;rw [off] at on;contradiction
  | more on head _ _ tail =>
    intro _ _ eq;cases eq;intro _ fixed
    obtain ⟨_,sEq⟩:=unique_run head fixed
    subst_vars;exact tail _ _ rfl on fixed

theorem loop_progress (on:test (tops s)=true) (body:Run p s n t) (rest:Run (.loop test p) t k u) : 0<n := by
  apply Nat.pos_of_ne_zero;intro zero;cases zero;cases unchanged body rfl
  exact stagnant rest _ _ rfl on body

/-- Costs of the compiler's local stack transitions. A conditional uses
one testing transition and one block transfer. Finishing a loop tests its
guard once. A continuing iteration also transfers into and out of its body. -/
inductive Timed : Cmd m→Bank m→Nat→Bank m→Prop where
  | skip : Timed .skip s 0 s
  | act : Timed (.act f) s 1 (change f s)
  | seq : Timed p s i t → Timed q t j u → Timed (.seq p q) s (i+1+j) u
  | yes : test (tops s)=true → Timed p s i t → Timed (.branch test p q) s (2+i) t
  | no : test (tops s)=false → Timed q s i t → Timed (.branch test p q) s (2+i) t
  | done : test (tops s)=false → Timed (.loop test p) s 1 s
  | more : test (tops s)=true → Timed p s i t → Timed (.loop test p) t j u →
      Timed (.loop test p) s (3+i+j) u

def factor : Cmd m→Nat
  | .skip | .act _=>1
  | .seq p q=>factor p+1+factor q
  | .branch _ p q=>2+max (factor p) (factor q)
  | .loop _ p=>3+2*factor p

theorem timed (h:Run c s n t) : ∃v,Timed c s v t ∧ v≤factor c*(n+1) := by
  induction h with
  | skip=>exact ⟨_,.skip,Nat.zero_le _⟩
  | act=>exact ⟨_,.act,by simp [factor]⟩
  | @seq p s n t q k u _ _ left right =>
    obtain ⟨i,lp,ci⟩:=left;obtain ⟨j,rp,cj⟩:=right
    refine ⟨_,.seq lp rp,?_⟩
    have a:=Nat.le_trans ci (Nat.mul_le_mul_left (factor p) (show n+1≤n+k+1 by omega))
    have b:=Nat.le_trans cj (Nat.mul_le_mul_left (factor q) (show k+1≤n+k+1 by omega))
    simp only [factor,Nat.add_mul,Nat.one_mul];omega
  | @yes _ p s n t q on _ ih =>
    obtain ⟨i,l,le⟩:=ih;refine ⟨_,.yes on l,?_⟩
    have h:=Nat.le_trans le (Nat.mul_le_mul_right (n+1) (Nat.le_max_left (factor p) (factor q)))
    simp only [factor,Nat.add_mul];omega
  | @no _ q s n t p off _ ih =>
    obtain ⟨i,l,le⟩:=ih;refine ⟨_,.no off l,?_⟩
    have h:=Nat.le_trans le (Nat.mul_le_mul_right (n+1) (Nat.le_max_right (factor p) (factor q)))
    simp only [factor,Nat.add_mul];omega
  | done off=>exact ⟨_,.done off,by simp only [factor,Nat.zero_add,Nat.mul_one];omega⟩
  | @more test p s n t k u on body rest left right =>
    obtain ⟨i,lp,ci⟩:=left;obtain ⟨j,rp,cj⟩:=right
    refine ⟨_,.more on lp rp,?_⟩
    have pn:=loop_progress on body rest
    have hh:=Nat.le_trans ci (Nat.mul_le_mul_left (factor p) (show n+1≤n+n by omega))
    change j≤(3+2*factor p)*(k+1) at cj
    change 3+i+j≤(3+2*factor p)*(n+k+1)
    rw [show n+k+1=n+(k+1) by omega,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.mul_add] at hh;omega

structure Block (m:Nat) where
  size : Nat
  code : RoutineNetwork.Routine (Readout m 3) (NetworkMachine.Update m 3) (Fin size)

def network (parts:Fin k→Block m) (route:Fin k→Bool→RoutineNetwork.Route (Fin k)) : Net m 3 k :=
  ⟨fun j=>(parts j).size,fun j=>(parts j).code,route⟩

private def locations (N:Net m 3 k) := (List.finRange k).flatMap fun j=>(List.finRange (N.size j)).map fun q=>(⟨j,q⟩:LinkedPC N)
private theorem member (N:Net m 3 k) (q:LinkedPC N) : q∈locations N := by
  obtain ⟨i,q⟩:=q;exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨q,by simp,rfl⟩⟩
private def label (N:Net m 3 k) (q:LinkedPC N) : Fin ((locations N).length+1) :=
  ⟨(locations N).idxOf q,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩
private def decode (N:Net m 3 k) (i:Fin k) (p:Fin ((locations N).length+1)) :=
  ((locations N)[p.val]?).getD (⟨i,(N.block i).entry⟩:LinkedPC N)
private theorem inverse (N:Net m 3 k) (i:Fin k) (q:LinkedPC N) : decode N i (label N q)=q := by
  have h:=List.idxOf_lt_length_iff.mpr (member N q)
  simp [decode,label,List.getElem?_eq_getElem h,List.getElem_idxOf h]

def idle (m:Nat) : NetworkMachine.Update m 3 := (.stay,fun _=>.keep)
private theorem unchanged_head (hd:h≤w.length+1) (s:Bank m) : act w (idle m) ⟨h,s⟩=⟨h,s⟩ := by
  simp [act,idle,update,move,Nat.min_eq_left hd,edited]

private def emit (N:Net m 3 k) : LinkedPC N→Readout m 3→RoutineNetwork.Action (NetworkMachine.Update m 3) (Fin ((locations N).length+1))
  | ⟨j,q⟩,o=>
    match (N.block j).step q o with
    | .move u r=>.move u (label N ⟨j,r⟩)
    | .halt b=>match N.route j b with
      | .finish a=>.halt a
      | .enter r=>.move (idle m) (label N ⟨r,(N.block r).entry⟩)

def assemble (N:Net m 3 k) (i:Fin k) : Block m :=
  ⟨(locations N).length+1,⟨label N ⟨i,(N.block i).entry⟩,fun pc o=>emit N (decode N i pc) o⟩⟩

private theorem localRun (N:Net m 3 k) (i j:Fin k) (w:List Bool) {q:Fin (N.size j)}
    (h:Runs (N.block j) (observe w) (act w) q x n b y) {last extra out}
    (exit:∀r,(N.block j).step r (observe w y)=.halt b →
      Runs (assemble N i).code (observe w) (act w) (label N ⟨j,r⟩) y extra last out) :
    Runs (assemble N i).code (observe w) (act w) (label N ⟨j,q⟩) x (n+extra) last out := by
  induction h with
  | ret yes=>simpa using exit _ yes
  | @tick q x u r n b y doIt _ ih=>
    rw [Nat.add_right_comm n 1 extra];apply Runs.tick (u:=u) (q':=label N ⟨j,r⟩) _ (ih exit)
    change emit N (decode N i (label N ⟨j,q⟩)) _=_
    rw [inverse];simp [emit,doIt]

private theorem finish (N:Net m 3 k) (i j:Fin k) (w:List Bool)
    (body:Runs (N.block j) (observe w) (act w) (N.block j).entry x n b y) (route:N.route j b=.finish a) :
    Runs (assemble N i).code (observe w) (act w) (label N ⟨j,(N.block j).entry⟩) x n a y := by
  apply localRun N i j w body (extra:=0);intro r stop;apply Runs.ret
  change emit N (decode N i (label N ⟨j,r⟩)) _=_
  rw [inverse];simp [emit,stop,route];rfl

private theorem hop (N:Net m 3 k) (i j d:Fin k) (w:List Bool) {h:Nat} {s:Bank m}
    (localPart:Runs (N.block j) (observe w) (act w) (N.block j).entry x n b ⟨h,s⟩)
    (route:N.route j b=.enter d) (hd:h≤w.length+1)
    (next:Runs (assemble N i).code (observe w) (act w) (label N ⟨d,(N.block d).entry⟩) ⟨h,s⟩ e a y) :
    Runs (assemble N i).code (observe w) (act w) (label N ⟨j,(N.block j).entry⟩) x (n+1+e) a y := by
  rw [Nat.add_right_comm n 1 e,Nat.add_assoc];apply localRun N i j w localPart
  intro r stop;apply Runs.tick (u:=idle m) (q':=label N ⟨d,(N.block d).entry⟩)
  · change emit N (decode N i (label N ⟨j,r⟩)) _=_
    rw [inverse];simp [emit,stop,route]
  · rwa [unchanged_head hd]

def pass (m:Nat) : Block m:=⟨1,⟨0,fun _ _=>.halt true⟩⟩
def edit (f:Edits m) : Block m:=⟨2,⟨0,fun q o=>if q=0 then .move (.stay,f o.2) 1 else .halt true⟩⟩
def guard (t:Test m) : Block m:=⟨3,⟨0,fun q o=>if q=0 then .move (idle m) (if t o.2 then 1 else 2) else .halt (q==1)⟩⟩
def sequence (P Q:Block m) : Net m 3 2 := network (fun j=>if j=0 then P else Q)
  (fun j b=>if j=0 then .enter 1 else .finish b)
def choice (t:Test m) (P Q:Block m) : Net m 3 3 :=network (fun j=>if j=0 then guard t else if j=1 then P else Q)
  (fun j b=>if j=0 then .enter (if b then 1 else 2) else .finish b)
def again (t:Test m) (P:Block m) : Net m 3 2 :=network (fun j=>if j=0 then guard t else P)
  (fun j b=>if j=0 then (if b then .enter 1 else .finish true) else .enter 0)

def block : Cmd m→Block m
  | .skip=>pass m
  | .act f=>edit f
  | .seq p q=>assemble (sequence (block p) (block q)) 0
  | .branch t p q=>assemble (choice t (block p) (block q)) 0
  | .loop t p=>assemble (again t (block p)) 0

abbrev Executes (P:Block m) (w:List Bool) (h:Nat) (s:Bank m) (n:Nat) (t:Bank m) (b:Bool) :=
  Runs P.code (observe w) (act w) P.code.entry ⟨h,s⟩ n b ⟨h,t⟩

theorem guard_time (test:Test m) (hd:h≤w.length+1) (s:Bank m) : Executes (guard test) w h s 1 s (test (tops s)) := by
  cases eq:test (tops s) with
  | false =>
    apply Runs.tick (u:=idle m) (q':=(2:Fin 3))
    · unfold tops at eq; simp [guard,observe,eq]
    · rw [unchanged_head hd];exact .ret rfl
  | true =>
    apply Runs.tick (u:=idle m) (q':=(1:Fin 3))
    · unfold tops at eq; simp [guard,observe,eq]
    · rw [unchanged_head hd];exact .ret rfl

theorem execution (run:Timed c s n t) (w:List Bool) (hd:h≤w.length+1) :
    Executes (block c) w h s n t true := by
  induction run with
  | skip=>exact .ret rfl
  | @act f s=>
    apply Runs.tick (u:=(.stay,f (tops s))) (q':=(1:Fin 2))
    · rfl
    · have eff:act w (.stay,f (tops s)) ⟨h,s⟩=⟨h,change f s⟩:=by
        simp only [act,update,move,Nat.min_eq_left hd];rfl
      rw [eff];exact .ret rfl
  | @seq p s i t q j u _ _ l r =>
    let N:=sequence (block p) (block q)
    exact hop N 0 0 1 w l rfl hd (finish N 0 1 w r rfl)
  | @yes test p s i t q on _ body =>
    let N:=choice test (block p) (block q)
    have chk:=guard_time test hd s;rw [on] at chk
    exact hop N 0 0 1 w chk rfl hd (finish N 0 1 w body rfl)
  | @no test q s i t p off _ body =>
    let N:=choice test (block p) (block q)
    have chk:=guard_time test hd s;rw [off] at chk
    exact hop N 0 0 2 w chk rfl hd (finish N 0 2 w body rfl)
  | @done test p s off =>
    let N:=again test (block p)
    have chk:=guard_time test hd s;rw [off] at chk
    exact finish N 0 0 w chk rfl
  | @more test p s i t j u on _ _ body rest =>
    let N:=again test (block p)
    have chk:=guard_time test hd s;rw [on] at chk
    rw [show 3+i+j=1+1+(i+1+j) by omega]
    exact hop N 0 0 1 w chk rfl hd (hop N 0 1 0 w body rfl hd rest)

/-- The block is independent of the input word and of the surrounding
network. Its output bank is exactly the one in the original Run. -/
theorem block_time (run:Run c s n t) (w:List Bool) (hd:h≤w.length+1) :
    ∃v, v≤factor c*(n+1) ∧ Executes (block c) w h s v t true := by
  obtain ⟨v,clock,bd⟩:=timed run
  exact ⟨v,bd,execution clock w hd⟩

def pipeline (loader:Block m) (c:Cmd m) (accept:Test m) : Net m 3 3 :=
  network (fun j=>if j=0 then loader else if j=1 then block c else guard accept)
    (fun j b=>if j=0 then (if b then .enter 1 else .finish false) else if j=1 then .enter 2 else .finish b)

def machine (loader:Block m) (c:Cmd m) (accept:Test m) :=
  TuringStacks.compile (NetworkMachine.program (pipeline loader c accept) 0)

/-- Physical multitape steps from the standard empty work tapes, including
the loader, both module transfers, every guard and the final acceptance test. -/
theorem physical (loader:Block m) (c:Cmd m) (accept:Test m) (w:List Bool)
    (load:Runs loader.code (observe w) (act w) loader.code.entry (NetworkMachine.empty m 3) k true ⟨h,s⟩)
    (hd:h≤w.length+1) (run:Run c s n t) :
    ∃T,T≤2*(k+factor c*(n+1)+3) ∧ result (machine loader c accept) w T=some (accept (tops t)) := by
  let N:=pipeline loader c accept
  obtain ⟨v,bd,body⟩:=block_time run w hd
  have last:Complete N (observe w) (act w) (2:Fin 3) ⟨h,t⟩ [1] 0 (accept (tops t)) ⟨h,t⟩ :=
    .last (guard_time accept hd t) rfl
  have mid:Complete N (observe w) (act w) (1:Fin 3) ⟨h,s⟩ [v,1] 1 (accept (tops t)) ⟨h,t⟩ :=
    .hop body rfl last
  have done:Complete N (observe w) (act w) (0:Fin 3) (NetworkMachine.empty m 3) [k,v,1] 2 (accept (tops t)) ⟨h,t⟩ :=
    .hop load rfl mid
  exact ⟨_,by simp only [List.sum_cons,List.sum_nil,Nat.add_zero];omega,NetworkMachine.time N 0 w _ done⟩

theorem reject (loader:Block m) (c:Cmd m) (accept:Test m) (w:List Bool)
    (load:Runs loader.code (observe w) (act w) loader.code.entry (NetworkMachine.empty m 3) k false s) :
    result (machine loader c accept) w (2*k)=some false := by
  have done:Complete (pipeline loader c accept) (observe w) (act w) (0:Fin 3) (NetworkMachine.empty m 3) [k] 0 false s :=
    .last load rfl
  simpa only [machine,List.sum_cons,List.sum_nil,Nat.add_zero] using NetworkMachine.time _ 0 w _ done

/-- A front end may reject malformed input or hand its bank to the fixed
word program. The shared budget counts loader ticks and register edits. -/
def DecidesWithin (loader:Block m) (c:Cmd m) (accept:Test m) (L:Language)
    (w:List Bool) (budget:Nat) : Prop :=
  (∃ k y, Runs loader.code (observe w) (act w) loader.code.entry (NetworkMachine.empty m 3) k false y ∧
    k≤budget ∧ ¬L w) ∨
  (∃ k h s edits t, Runs loader.code (observe w) (act w) loader.code.entry (NetworkMachine.empty m 3) k true ⟨h,s⟩ ∧
    h≤w.length+1 ∧ Run c s edits t ∧ k+edits≤budget ∧ (accept (tops t)=true ↔ L w))

private theorem machine_cost (f k n X:Nat) (hx:1≤X) (hn:k+n≤X) :
    2*(k+f*(n+1)+3) ≤ (2*(4+2*f))*X := by
  have small:n+1≤2*X:=by omega
  have b:=Nat.mul_le_mul_left f small
  rw [show f*(2*X)=(2*f)*X by ac_rfl] at b
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  omega

/-- A single-exponential edit bound on every input yields a standard
deterministic multitape EXPTIME decider, with malformed inputs included. -/
theorem upper (loader:Block m) (c:Cmd m) (accept:Test m) (L:Language) (a d:Nat)
    (work:∀w,DecidesWithin loader c accept L w (2^(a*(w.length+1)^d))) : EXPTIME L := by
  let C:=2*(4+2*factor c)
  refine ⟨machine loader c accept,C+a,d,?_⟩
  intro w
  let P:=(w.length+1)^d
  let X:=2^(a*P)
  have xp:1≤X:=Nat.one_le_two_pow
  have pp:0<P:=Nat.pow_pos (by omega) (n:=d)
  have cg:C≤C*P:=Nat.le_mul_of_pos_right _ pp
  have hg:C*X≤2^((C+a)*P) := calc
    C*X ≤ (2^C)*X := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(C+a*P) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul];omega)
  rcases work w with ⟨k,y,load,bd,no⟩ | ⟨k,h,s,n,t,load,hd,run,bd,valid⟩
  · have cost:=machine_cost (factor c) k 0 X xp (by simpa [X,P] using bd)
    exact ⟨2*k,false,Nat.le_trans (by omega) (Nat.le_trans cost hg),reject loader c accept w load,by simp [no]⟩
  · obtain ⟨T,b,answer⟩:=physical loader c accept w load hd run
    exact ⟨T,_,Nat.le_trans b (Nat.le_trans (machine_cost (factor c) k n X xp bd) hg),answer,valid⟩

end Planar.Time.WordTime
