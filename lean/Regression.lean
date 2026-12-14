import Saturation
open AckermannBVASS Joint.Effective LinearBVASS
private abbrev V : OrdinaryVASS 1 := ⟨1,[⟨0,0,fun _ => 1⟩]⟩
#guard !sat ([] : PathFormula 1)
#guard sat [⟨0,id,.all [],[]⟩] (d := 0)
#guard Joint.runs V 0 0 (zero 1) (fun _ => 3) 3
#guard !Joint.runs V 0 0 (zero 1) (fun _ => 3) 2
#guard !(family (.all []) [⟨1,V,0,0,id,id⟩] (n := 1)).colours.isEmpty
#guard !(decideWord 2 [])
#guard !(decideWord 2 (Encoding.codec.put (1,1,[],0,[0])))
private def sample (v : List Nat) : List Bool :=
  Encoding.codec.put (2,2,[([],[1,2],0),([0,0,0],[-2,-1],1)],1,v)
#guard Search.checked 2 2 (sample [1,5])
#guard !Search.checked 2 2 (sample [0,5])
#guard !Search.checked 2 2 (sample [1])
#guard Search.checked 2 4 (Encoding.codec.put (1,2,[([],[0,0],0),([0],[1,0],0)],0,[3,0]))
#guard Joint.meets V 0 id (zero 1,[]) (Joint.target V id (zero 1,[]))
private abbrev stuck : OrdinaryVASS 1 := ⟨1,[]⟩
#guard !Joint.meets stuck 0 id (zero 1,[]) (Joint.target stuck id (zero 1,[]))
