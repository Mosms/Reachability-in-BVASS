import Decider
open AckermannBVASS Encoding

private def sample (v : List Nat) : List Bool :=
  codec.put (2,2,[([],[1,2],0),([0,0,0],[-2,-1],1)],1,v)

#guard Search.stage 2 0 [] == some false
#guard Search.stage 3 0 (sample [1,5]) == some false
#guard Search.stage 2 0 (sample [1]) == some false
#guard !(Search.test 2 1 (sample [1,5]))
#guard Search.test 2 2 (sample [1,5])
#guard Search.stage 2 2 (sample [1,5]) == some true
#guard !(Search.test 2 2 (sample [0,5]))
#guard !(Search.test 2 2 (codec.put (2,2,[([],[1,1],0),([0,0],[-3,0],1)],1,[0,2])))

