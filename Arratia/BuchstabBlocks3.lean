module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_30 : batches ds 250000 30000001 4 = 58120 := by decide +kernel

theorem block_31 : batches ds 250000 31000001 4 = 57836 := by decide +kernel

theorem block_32 : batches ds 250000 32000001 4 = 57852 := by decide +kernel

theorem block_33 : batches ds 250000 33000001 4 = 57712 := by decide +kernel

theorem block_34 : batches ds 250000 34000001 4 = 57396 := by decide +kernel

theorem block_35 : batches ds 250000 35000001 4 = 57487 := by decide +kernel

theorem block_36 : batches ds 250000 36000001 4 = 57361 := by decide +kernel

theorem block_37 : batches ds 250000 37000001 4 = 57343 := by decide +kernel

theorem block_38 : batches ds 250000 38000001 4 = 57436 := by decide +kernel

theorem block_39 : batches ds 250000 39000001 4 = 57252 := by decide +kernel

end Arratia.Buchstab.Bits
