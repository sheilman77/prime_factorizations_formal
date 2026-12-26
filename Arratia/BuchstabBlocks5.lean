module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_50 : batches ds 250000 50000001 4 = 56360 := by decide +kernel

theorem block_51 : batches ds 250000 51000001 4 = 56349 := by decide +kernel

theorem block_52 : batches ds 250000 52000001 4 = 56209 := by decide +kernel

theorem block_53 : batches ds 250000 53000001 4 = 56151 := by decide +kernel

theorem block_54 : batches ds 250000 54000001 4 = 55997 := by decide +kernel

theorem block_55 : batches ds 250000 55000001 4 = 56130 := by decide +kernel

theorem block_56 : batches ds 250000 56000001 4 = 56105 := by decide +kernel

theorem block_57 : batches ds 250000 57000001 4 = 55901 := by decide +kernel

theorem block_58 : batches ds 250000 58000001 4 = 55978 := by decide +kernel

theorem block_59 : batches ds 250000 59000001 4 = 55801 := by decide +kernel

end Arratia.Buchstab.Bits
