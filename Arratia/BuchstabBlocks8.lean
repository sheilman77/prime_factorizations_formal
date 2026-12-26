module

public import Arratia.BuchstabTable

@[expose] public section

/-! Ten consecutive blocks of one million positions. -/
namespace Arratia.Buchstab.Bits

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem block_80 : batches ds 250000 80000001 4 = 55027 := by decide +kernel

theorem block_81 : batches ds 250000 81000001 4 = 55021 := by decide +kernel

theorem block_82 : batches ds 250000 82000001 4 = 54887 := by decide +kernel

theorem block_83 : batches ds 250000 83000001 4 = 54822 := by decide +kernel

theorem block_84 : batches ds 250000 84000001 4 = 54592 := by decide +kernel

theorem block_85 : batches ds 250000 85000001 4 = 54739 := by decide +kernel

theorem block_86 : batches ds 250000 86000001 4 = 54710 := by decide +kernel

theorem block_87 : batches ds 250000 87000001 4 = 54652 := by decide +kernel

theorem block_88 : batches ds 250000 88000001 4 = 54733 := by decide +kernel

theorem block_89 : batches ds 250000 89000001 4 = 54389 := by decide +kernel

end Arratia.Buchstab.Bits
