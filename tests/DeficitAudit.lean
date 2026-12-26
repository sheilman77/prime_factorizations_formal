module

public import Arratia.Deficit

@[expose] public section

#print axioms Arratia.Deficit.totalDeficit_eq_zero_iff
#print axioms Arratia.Deficit.compatible_iff_totalDeficit_le_one
#print axioms Arratia.Deficit.sourceLaw_support_pos
#print axioms Arratia.Deficit.arratiaAt_iff_deficitCoupling
#print axioms Arratia.Deficit.factorization_deficit_eq_zipWith
#print axioms Arratia.Deficit.totalDeficit_sourceInteger
#print axioms Arratia.Deficit.compatible_sourceInteger_iff_coordinateDeficit_le_one
#print axioms Arratia.Deficit.arratiaAt_iff_coordinateDeficitCoupling

#check Arratia.Deficit.compatible_iff_totalDeficit_le_one
#check Arratia.Deficit.arratiaAt_iff_coordinateDeficitCoupling
