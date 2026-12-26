module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_60 : batches ds 250000 60000001 4 = 55930 := by decide +kernel

theorem block_61 : batches ds 250000 61000001 4 = 55555 := by decide +kernel

theorem block_62 : batches ds 250000 62000001 4 = 55706 := by decide +kernel

theorem block_63 : batches ds 250000 63000001 4 = 55780 := by decide +kernel

theorem block_64 : batches ds 250000 64000001 4 = 55468 := by decide +kernel

theorem block_65 : batches ds 250000 65000001 4 = 55569 := by decide +kernel

theorem block_66 : batches ds 250000 66000001 4 = 55644 := by decide +kernel

theorem block_67 : batches ds 250000 67000001 4 = 55575 := by decide +kernel

theorem block_68 : batches ds 250000 68000001 4 = 55332 := by decide +kernel

theorem block_69 : batches ds 250000 69000001 4 = 55390 := by decide +kernel

end Arratia.Buchstab.Bits
