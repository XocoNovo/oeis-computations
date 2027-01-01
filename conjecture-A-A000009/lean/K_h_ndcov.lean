import KDefs

namespace A9

set_option maxRecDepth 100000

theorem h_ndcov : (List.range CVL.length).all (fun i ↦
    ndBlocks.any fun p ↦ decide (p.1 ≤ i) && decide (i < p.1 + p.2)) = true := by decide +kernel

end A9
