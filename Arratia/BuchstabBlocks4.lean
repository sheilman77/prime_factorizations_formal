module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_40 : batches ds 250000 40000001 4 = 57102 := by decide +kernel

theorem block_41 : batches ds 250000 41000001 4 = 56864 := by decide +kernel

theorem block_42 : batches ds 250000 42000001 4 = 56915 := by decide +kernel

theorem block_43 : batches ds 250000 43000001 4 = 56849 := by decide +kernel

theorem block_44 : batches ds 250000 44000001 4 = 56776 := by decide +kernel

theorem block_45 : batches ds 250000 45000001 4 = 56893 := by decide +kernel

theorem block_46 : batches ds 250000 46000001 4 = 56640 := by decide +kernel

theorem block_47 : batches ds 250000 47000001 4 = 56451 := by decide +kernel

theorem block_48 : batches ds 250000 48000001 4 = 56387 := by decide +kernel

theorem block_49 : batches ds 250000 49000001 4 = 56603 := by decide +kernel

end Arratia.Buchstab.Bits
