import KDefs

namespace A9

set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200

theorem h_id0 : (Qp * treeSum pb pk (expsPos pT pK) + treeSum (2 * pb) pk (expsNeg ((pT + 1) / 2) pK)) &&& mk (pb * pT) =
      (Qp * treeSum pb pk (expsNeg pT pK) + treeSum (2 * pb) pk (expsPos ((pT + 1) / 2) pK)) &&& mk (pb * pT) := by
  decide +kernel

end A9
