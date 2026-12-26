module

public import Arratia.Box

@[expose] public section

namespace Arratia.Scan

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem range_100000_17 : block 100000 17 2 = true := by decide +kernel

theorem range_100000_19 : block 100000 19 4 = true := by decide +kernel

theorem range_100000_23 : block 100000 23 8 = true := by decide +kernel

theorem range_100000_31 : block 100000 31 12 = true := by decide +kernel

theorem range_100000_43 : block 100000 43 16 = true := by decide +kernel

theorem range_100000_59 : block 100000 59 20 = true := by decide +kernel

theorem range_100000_79 : block 100000 79 24 = true := by decide +kernel

theorem range_100000_103 : block 100000 103 34 = true := by decide +kernel

theorem range_100000_137 : block 100000 137 42 = true := by decide +kernel

theorem range_100000_179 : block 100000 179 60 = true := by decide +kernel

theorem range_100000_239 : block 100000 239 78 = true := by decide +kernel

end Arratia.Scan
