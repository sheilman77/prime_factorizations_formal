module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_70 : batches ds 250000 70000001 4 = 55309 := by decide +kernel

theorem block_71 : batches ds 250000 71000001 4 = 55285 := by decide +kernel

theorem block_72 : batches ds 250000 72000001 4 = 55431 := by decide +kernel

theorem block_73 : batches ds 250000 73000001 4 = 55165 := by decide +kernel

theorem block_74 : batches ds 250000 74000001 4 = 55050 := by decide +kernel

theorem block_75 : batches ds 250000 75000001 4 = 55307 := by decide +kernel

theorem block_76 : batches ds 250000 76000001 4 = 54924 := by decide +kernel

theorem block_77 : batches ds 250000 77000001 4 = 55009 := by decide +kernel

theorem block_78 : batches ds 250000 78000001 4 = 54900 := by decide +kernel

theorem block_79 : batches ds 250000 79000001 4 = 54938 := by decide +kernel

end Arratia.Buchstab.Bits
