import KDefs

namespace A9

set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200

theorem h_small0 : withVal Qp chkSmall = true := by decide +kernel

end A9
