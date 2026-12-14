import Generate

namespace LinearBVASS
open AckermannBVASS

def generatedPipeline (paths : Scheme.Nonzero d) (fill : Dimension.Fill d) :=
  Dimension.pipeline paths (Dimension.branches (Inventory.generate paths) fill)

theorem generated_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d) (fill : Dimension.Fill d)
    (sim : Simulation (generatedPipeline paths fill)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  record_bound_of_simulation hd paths (Inventory.generate paths) fill sim

end LinearBVASS
