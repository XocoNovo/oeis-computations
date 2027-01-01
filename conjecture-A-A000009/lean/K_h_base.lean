import KDefs

namespace A9

set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200

theorem h_base : (sb baseVals >>> 148) % 2 ^ 8387 = 2 ^ 8387 - 1 := by decide +kernel

end A9
