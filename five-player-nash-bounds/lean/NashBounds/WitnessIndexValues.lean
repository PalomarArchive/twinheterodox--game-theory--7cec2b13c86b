module

public import NashBounds.BoxDeterminants
public import NashBounds.CubeIncidence
public import NashBounds.Witness

@[expose] public section

namespace NashBounds

open scoped BigOperators

def Box.certifiedIndex (b : Box) : ℤ :=
  if 0 < (-1 : ℚ)^(Face.free b.support).card * b.inverseDet then 1 else -1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem witnessIndexSum : (∑ i : Fin 191, (witnessBoxes i).certifiedIndex) = 1 := by
  decide +kernel

end NashBounds
