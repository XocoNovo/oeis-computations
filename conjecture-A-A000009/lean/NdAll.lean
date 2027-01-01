import K_nd_0
import K_nd_1
import K_nd_2
import K_nd_3
import K_nd_4
import K_nd_5
import K_nd_6
import K_nd_7
import K_nd_8
import K_nd_9
import K_nd_10
import K_nd_11
import K_nd_12
import K_nd_13

namespace A9

theorem nd_all : (ndBlocks.all fun p => ndBlock p.1 p.2) = true := by
  simp only [ndBlocks, List.all_cons, List.all_nil, nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11, nd_12, nd_13, Bool.and_self]

end A9
