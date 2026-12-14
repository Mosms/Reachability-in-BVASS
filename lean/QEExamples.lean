import QESolver
namespace AckermannBVASS.QE.Tests

private def sat (P : Presburger 0) := QE.check P (zero 0)
private def eqn (a b : Int) : Presburger 1 := .equal (fun _ => a) b
private def modn (a b : Int) (m : Nat) : Presburger 1 := .congruent (fun _ => a) b m

#guard sat (.existsNat (eqn 3 (-300)))
#guard !sat (.existsNat (eqn 3 (-301)))
#guard sat (.existsNat (eqn (-7) 700))
#guard !sat (.existsNat (eqn 1 1))
#guard sat (.existsNat (modn 4 (-100) 0))
#guard !sat (.existsNat (modn 4 (-101) 0))
#guard sat (.existsNat (.and (.le (fun _ => -3) 100) (modn 1 (-3) 5)))
#guard !sat (.existsNat (.and (modn 1 (-1) 4) (modn 1 (-2) 6)))
#guard sat (.existsNat (.not (eqn 0 1)))
#guard !sat (.existsNat (.not (eqn 0 0)))
#guard step (solve (.and (modn 1 0 5) (modn 2 1 5))) == 5

private def coeff (a b : Int) : Effect 2 := Fin.cases a (fun _ => b)
private def dividesAll (d : Int) : Presburger 0 :=
  .not (.existsNat (.not (.existsNat (.equal (coeff d (-1)) 0))))
#guard sat (dividesAll 1)
#guard !sat (dividesAll 2)
#guard !sat (dividesAll (-1))
end AckermannBVASS.QE.Tests
