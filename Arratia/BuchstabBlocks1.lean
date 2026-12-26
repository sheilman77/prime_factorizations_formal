module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_10 : batches ds 250000 10000001 4 = 61938 := by decide +kernel

theorem block_11 : batches ds 250000 11000001 4 = 61543 := by decide +kernel

theorem block_12 : batches ds 250000 12000001 4 = 61192 := by decide +kernel

theorem block_13 : batches ds 250000 13000001 4 = 60825 := by decide +kernel

theorem block_14 : batches ds 250000 14000001 4 = 60627 := by decide +kernel

theorem block_15 : batches ds 250000 15000001 4 = 60426 := by decide +kernel

theorem block_16 : batches ds 250000 16000001 4 = 60184 := by decide +kernel

theorem block_17 : batches ds 250000 17000001 4 = 60053 := by decide +kernel

theorem block_18 : batches ds 250000 18000001 4 = 59683 := by decide +kernel

theorem block_19 : batches ds 250000 19000001 4 = 59557 := by decide +kernel

end Arratia.Buchstab.Bits
