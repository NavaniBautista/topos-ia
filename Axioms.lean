/-
Copyright (c) 2026 Jorge Navani Bautista Serrano. All rights reserved.
Released under the GNU GPL, version 3 or later, as described in the file LICENSE.
Authors: Jorge Navani Bautista Serrano
-/
import ToposIA

/-! Axiom audit: every main result may only use `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms Γ.topos_ia
#print axioms Γ.cor_2
#print axioms NetGeneration.J_eq_gen
#print axioms Γ.sectionsEquiv
#print axioms Γ.section_input_unique
#print axioms Γ.activitySheaf
#print axioms Γ.obs_res
#print axioms Γ.states_mono
#print axioms Γ.obs_tang_eq_of_tips
#print axioms Γ.states_tang
#print axioms Γ.entropy_tang_two
#print axioms Γ.mutualInfo_tang
#print axioms Γ.truthEquiv
#print axioms Γ.exists_mixed_eq_undecided
#print axioms Γ.forces_not_mixed_iff
#print axioms Γ.decided_mono
#print axioms Γ.decided_of_coarsening
#print axioms Γ.truth_monotone
#print axioms Γ.classicalShadow
#print axioms Γ.entropy_monotone
#print axioms Γ.mutualInfo_monotone
#print axioms Γ.network_entropy_class_ne_zero
#print axioms Entropy.avg_H_le
#print axioms Γ.run_smul
#print axioms Γ.decided_smul
#print axioms Γ.decided_invariant
#print axioms Γ.decided_iff_semB
#print axioms Γ.decided_loss_approx
#print axioms QLL.semP_contDiff
#print axioms Γ.loss_contDiff
#print axioms Γ.softAtoms_hard
#print axioms Γ.XorNet.nonvacuous
#print axioms Γ.XorNet.decided_tang
#print axioms Γ.XorNet.undecided_nontrivial
#print axioms Γ.product_not_functorial_bool
#print axioms Γ.not_thin
#print axioms Γ.not_irreducible
#print axioms Γ.not_joined_minimal
#print axioms Γ.lemma_1_1
#print axioms Invariance.finrank_invWeights
#print axioms Γ.XorNet.synergy
#print axioms Γ.Loc.ext_layer
#print axioms Γ.Loc.ext_tang
#print axioms Γ.states_layer
#print axioms Γ.TipNet.tang_not_limit
#print axioms Γ.XorNet.excluded_middle_fails
#print axioms DoubleNeg.notMem_sup_compl_Iic
#print axioms Γ.XorNet.excluded_middle_ne_top
#print axioms Γ.decided_iff_le_label
#print axioms Γ.mutualInfo_of_decided
#print axioms Γ.fwd_section
#print axioms Γ.condEnt_of_decided
#print axioms Γ.le_of_condEnt_eq_zero
#print axioms Γ.decided_iff_mutualInfo
#print axioms Γ.same_block_of_Hs_eq_zero
#print axioms Γ.XorNet.merge_destroys_information
#print axioms Γ.XorNet.loss_tang_merge
#print axioms Γ.decidedAlgebra_mono
#print axioms Γ.decided_iff_preimage
#print axioms Γ.decidedLoss_neg_iff
#print axioms Γ.decidedLoss_neg_iff_of_card
#print axioms Γ.not_decided_iff_semB_neg
#print axioms QLL.semP_andAll
#print axioms QLL.abs_semP_andAll_sub_le
#print axioms Γ.XorNet.mutualInfo_xor
#print axioms Γ.sheaf_star
#print axioms Γ.sheaf_star_ext
#print axioms Γ.sheafVal_res
#print axioms Γ.tang_to_star_injective
#print axioms Γ.TipNet.tang_to_star_not_surjective
#print axioms Γ.fwd_contDiff
#print axioms Γ.network_loss_contDiff
#print axioms Γ.run_eq_fwd
#print axioms Γ.states_layer_fwd
#print axioms Γ.existsTruth_eq_range
