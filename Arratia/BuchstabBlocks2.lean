module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_20 : batches ds 250000 20000001 4 = 59336 := by decide +kernel

theorem block_21 : batches ds 250000 21000001 4 = 59318 := by decide +kernel

theorem block_22 : batches ds 250000 22000001 4 = 58960 := by decide +kernel

theorem block_23 : batches ds 250000 23000001 4 = 58901 := by decide +kernel

theorem block_24 : batches ds 250000 24000001 4 = 58805 := by decide +kernel

theorem block_25 : batches ds 250000 25000001 4 = 58600 := by decide +kernel

theorem block_26 : batches ds 250000 26000001 4 = 58538 := by decide +kernel

theorem block_27 : batches ds 250000 27000001 4 = 58365 := by decide +kernel

theorem block_28 : batches ds 250000 28000001 4 = 58246 := by decide +kernel

theorem block_29 : batches ds 250000 29000001 4 = 58183 := by decide +kernel

end Arratia.Buchstab.Bits
