import LawvereCalm

-- Basic.lean
#print axioms LawvereCalm.ldist_self
#print axioms LawvereCalm.ldist_eq_zero_of_le
#print axioms LawvereCalm.le_of_ldist_eq_zero
#print axioms LawvereCalm.le_of_ldist_le_zero
#print axioms LawvereCalm.ldist_pos_of_not_le
#print axioms LawvereCalm.ldist_pos_of_lt
#print axioms LawvereCalm.ldist_anti_right
#print axioms LawvereCalm.ldist_mono_left
#print axioms LawvereCalm.ldist_inf_right
#print axioms LawvereCalm.ldist_inf_left
#print axioms LawvereCalm.ldist_sup_left
#print axioms LawvereCalm.ldist_sup_right

-- Moduli.lean
#print axioms LawvereCalm.forwardModulus_nonneg
#print axioms LawvereCalm.retractionModulus_nonneg
#print axioms LawvereCalm.scaleRetractionModulus_nonneg
#print axioms LawvereCalm.forwardModulus_le_of_isBound
#print axioms LawvereCalm.retractionModulus_le_of_isBound
#print axioms LawvereCalm.scaleRetractionModulus_le_of_isBound
#print axioms LawvereCalm.forwardModulus_isBound
#print axioms LawvereCalm.retractionModulus_isBound
#print axioms LawvereCalm.scaleRetractionModulus_isBound
#print axioms LawvereCalm.scaleRetractionModulus_le_retractionModulus
#print axioms LawvereCalm.isRetractionBound_zero_iff_monotone
#print axioms LawvereCalm.monotone_iff_retractionModulus_eq_zero
#print axioms LawvereCalm.isForwardBound_zero_iff_antitone
#print axioms LawvereCalm.antitone_iff_forwardModulus_eq_zero
#print axioms LawvereCalm.id_isForwardBound
#print axioms LawvereCalm.id_isRetractionBound

-- MatrixCalculus.lean
#print axioms LawvereCalm.RetractMat.lt_iff_entries
#print axioms LawvereCalm.RetractMat.swap_mul_swap
#print axioms LawvereCalm.RetractMat.mul_le_mul
#print axioms LawvereCalm.RetractMat.eig_plus_mul
#print axioms LawvereCalm.RetractMat.eig_minus_mul
#print axioms LawvereCalm.RetractMat.pow_eig_plus
#print axioms LawvereCalm.RetractMat.pow_eig_minus
#print axioms LawvereCalm.RetractMat.pow_fwd_closed
#print axioms LawvereCalm.RetractMat.pow_ret_closed
#print axioms LawvereCalm.comp_isMatrixBound
#print axioms LawvereCalm.HasFiniteMatrix.comp
#print axioms LawvereCalm.matrixModulus_comp_le
#print axioms LawvereCalm.forwardModulus_comp_le
#print axioms LawvereCalm.retractionModulus_comp_le
#print axioms LawvereCalm.double_negation_cancellation
#print axioms LawvereCalm.iterate_isMatrixBound
#print axioms LawvereCalm.composeList_isMatrixBound

-- CoordinationLaw.lean
#print axioms LawvereCalm.chain_mass_le
#print axioms LawvereCalm.speculative_retraction_le_scale
#print axioms LawvereCalm.speculative_retraction_le_global
#print axioms LawvereCalm.adversarial_two_partition_lower_bound
#print axioms LawvereCalm.uncertainty_product_lower_bound
#print axioms LawvereCalm.coordination_frequency_lower_bound
#print axioms LawvereCalm.boolean_calm_zero_retraction
#print axioms LawvereCalm.boolean_calm_nonmonotone_obstruction
#print axioms LawvereCalm.positive_homogeneous_scale_invariance

-- LPMonus.lean
#print axioms LawvereCalm.LPMonusVec.lpDist_nonneg
#print axioms LawvereCalm.LPMonusVec.lpDist_eq_zero_iff
#print axioms LawvereCalm.LPMonusVec.lpDist_triangle
#print axioms LawvereCalm.negC_antitone
#print axioms LawvereCalm.negC_isMatrixBound
#print axioms LawvereCalm.negC_double_negation_exact

-- Counterexamples.lean
#print axioms LawvereCalm.Counterexamples.DiamondPoset.not_interpSplitting
#print axioms LawvereCalm.Counterexamples.DiamondPoset.Q1_diamond_bounds
#print axioms LawvereCalm.Counterexamples.DiamondPoset.Q2_diamond_bounds
#print axioms LawvereCalm.Counterexamples.DiamondPoset.Q1_diamond_moduli
#print axioms LawvereCalm.Counterexamples.DiamondPoset.Q2_diamond_moduli
#print axioms LawvereCalm.Counterexamples.DiamondPoset.diamond_tenfold_violation
#print axioms LawvereCalm.Counterexamples.Q1_lax_bounds
#print axioms LawvereCalm.Counterexamples.Q2_lax_bounds
#print axioms LawvereCalm.Counterexamples.Q1_lax_moduli
#print axioms LawvereCalm.Counterexamples.Q2_lax_moduli
#print axioms LawvereCalm.Counterexamples.strict_submultiplicativity
#print axioms LawvereCalm.Counterexamples.Q_sat_global_retraction_modulus
#print axioms LawvereCalm.Counterexamples.Q_sat_scale_gap
