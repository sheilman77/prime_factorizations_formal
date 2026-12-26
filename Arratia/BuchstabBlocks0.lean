module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_00 : batches ds 250000 1 4 = 77270 := by decide +kernel

theorem block_01 : batches ds 250000 1000001 4 = 70435 := by decide +kernel

theorem block_02 : batches ds 250000 2000001 4 = 67883 := by decide +kernel

theorem block_03 : batches ds 250000 3000001 4 = 66330 := by decide +kernel

theorem block_04 : batches ds 250000 4000001 4 = 65367 := by decide +kernel

theorem block_05 : batches ds 250000 5000001 4 = 64336 := by decide +kernel

theorem block_06 : batches ds 250000 6000001 4 = 63799 := by decide +kernel

theorem block_07 : batches ds 250000 7000001 4 = 63129 := by decide +kernel

theorem block_08 : batches ds 250000 8000001 4 = 62712 := by decide +kernel

theorem block_09 : batches ds 250000 9000001 4 = 62090 := by decide +kernel

end Arratia.Buchstab.Bits
