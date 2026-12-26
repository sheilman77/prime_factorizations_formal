module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_90 : batches ds 250000 90000001 4 = 54705 := by decide +kernel

theorem block_91 : batches ds 250000 91000001 4 = 54578 := by decide +kernel

theorem block_92 : batches ds 250000 92000001 4 = 54444 := by decide +kernel

theorem block_93 : batches ds 250000 93000001 4 = 54423 := by decide +kernel

theorem block_94 : batches ds 250000 94000001 4 = 54645 := by decide +kernel

theorem block_95 : batches ds 250000 95000001 4 = 54452 := by decide +kernel

theorem block_96 : batches ds 250000 96000001 4 = 54364 := by decide +kernel

theorem block_97 : batches ds 250000 97000001 4 = 54431 := by decide +kernel

theorem block_98 : batches ds 250000 98000001 4 = 54127 := by decide +kernel

theorem block_99 : batches ds 250000 99000001 4 = 54332 := by decide +kernel

end Arratia.Buchstab.Bits
