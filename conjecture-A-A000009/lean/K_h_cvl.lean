import KDefs

namespace A9

set_option maxRecDepth 100000

theorem h_cvl : CVL = tsVals.reverse ++ baseVals := by decide +kernel

end A9
