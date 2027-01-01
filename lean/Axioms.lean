-- SPDX-License-Identifier: GPL-3.0-or-later
import PruneTree
import GwReach
import GwQ1
import GwQ2
import GwQ4
import GwQ5
import GwQ6
import GwQ7
import GwQ8
import GwQ9
import GWCeiling
import Hitting
import GwExponent

/-! Prints the axioms each main result depends on. Run: `lake env lean Axioms.lean`.
Expected for every line: subset of `[propext, Classical.choice, Quot.sound]` (Lean's standard axioms; no `sorryAx`). -/

-- PruneTree
#print axioms PruneTree.r_detection
#print axioms PruneTree.r_chain_survives
#print axioms PruneTree.markov_cost
#print axioms PruneTree.phase_loss_cos
#print axioms PruneTree.phase_loss_cos_groups
#print axioms PruneTree.phase_loss_cos_sqrt
#print axioms PruneTree.mismatch_minkowski
#print axioms PruneTree.mismatch_split
#print axioms PruneTree.layer_cake_mixture
#print axioms PruneTree.chernoff_pi
#print axioms PruneTree.chernoff_pi_lt
#print axioms PruneTree.mgf_upper_riemann
#print axioms PruneTree.shift_averaged_miss
#print axioms PruneTree.retained_shift_avg
#print axioms PruneTree.cross_expand
#print axioms PruneTree.weighted_cs
#print axioms PruneTree.abs_alpha_le
#print axioms PruneTree.alpha_centred
#print axioms PruneTree.mismatch_cross
#print axioms PruneTree.cosh_le_exp_half_sq
#print axioms PruneTree.mgf_cross_le
#print axioms PruneTree.chernoff_pi_dep
#print axioms PruneTree.chernoff_cross_pi
#print axioms PruneTree.chernoff_cross_uniform
#print axioms PruneTree.layer_cake_values
#print axioms PruneTree.tail_crossY
#print axioms PruneTree.shift_averaged_miss_cross
#print axioms PruneTree.shift_averaged_miss_cross_top
#print axioms PruneTree.em_site_nonneg
#print axioms PruneTree.emCone_exp_sum_nonneg
#print axioms PruneTree.four_copy_cumulant3
#print axioms PruneTree.dyadicPsi3_nonpos
#print axioms PruneTree.concaveOn_dyadicPsi_sqrt
#print axioms PruneTree.tendsto_dyadic_riemann
#print axioms PruneTree.concaveOn_tiltedLogMgf
#print axioms PruneTree.monotoneOn_tiltedLogMgf
#print axioms PruneTree.prod_mgf_cross_le_ly
#print axioms PruneTree.chernoff_cross_uniform_ly
#print axioms PruneTree.tail_crossY_ly
#print axioms PruneTree.shift_averaged_miss_cross_top_ly
#print axioms PruneTree.mgf_cross_ly_upper_riemann

-- GwReach: search, size, detection, random shifts, cost, guarantee, planner & concrete two-stage instance
#print axioms GwReach.rsurv_iff
#print axioms GwReach.fa_section
#print axioms GwReach.size_every_shift
#print axioms GwReach.size_joint
#print axioms GwReach.detection_prod
#print axioms GwReach.miss_eq_avg
#print axioms GwReach.map_offset
#print axioms GwReach.map_offset_unif
-- Per-segment off-bin true-MGF law offbin_seg/3 (Hoelder over orientation vertices, Chernoff, layer-cake staircase)
#print axioms GwReach.OffbinSeg.holder_mgf
#print axioms GwReach.OffbinSeg.chernoff_lower_tail
#print axioms GwReach.OffbinSeg.stair_pointwise
#print axioms GwReach.OffbinSeg.stair_lower
#print axioms GwReach.OffbinSeg.stair_mono
#print axioms GwReach.OffbinSeg.stair_lower_of_le
#print axioms GwReach.OffbinSeg.affine_combo
#print axioms GwReach.OffbinSeg.prod_indep_mgf
-- Mixture over a uniformly drawn lattice offset (N2 law v6)
#print axioms GwReach.mixture_lower
#print axioms GwReach.mixture_lower_mono
#print axioms GwReach.stage_power_mixture
#print axioms GwReach.cellUnif_subcell
#print axioms GwReach.pi_box_weight
#print axioms GwReach.map_offset_coarse
#print axioms GwReach.pi_offsets
#print axioms GwReach.map_skew
#print axioms GwReach.lintegral_offset
#print axioms GwReach.grid_offset_uniform
#print axioms GwReach.strip_residue_uniform
#print axioms GwReach.expected_opCost
#print axioms GwReach.exp_surv_le_eval
#print axioms GwReach.exp_eval_succ_le
#print axioms GwReach.exp_eval_succ_le_indep
#print axioms GwReach.exp_surv_le_tail
#print axioms GwReach.design_guarantee
#print axioms GwReach.rsurv_anc
#print axioms GwReach.surv_witness
#print axioms GwReach.surv_tail_u
#print axioms GwReach.surv_pair_u
#print axioms GwReach.surv_triple_u
#print axioms GwReach.eval_succ_u
#print axioms GwReach.alarm_le_surv_u
#print axioms GwReach.cap_le_u
#print axioms GwReach.joint_le
#print axioms GwReach.surv_chain_u
#print axioms GwReach.r8_offsets_stage0
#print axioms GwReach.r8_offsets_stage1
#print axioms GwReach.r8_hmap
#print axioms GwReach.r8_S2_1e16
#print axioms GwReach.r8_S2_1e16_full
-- GwReach.Lmax: the lmax2 statistic dominates every projection; miss transfer
#print axioms GwReach.rayleigh2_le_lmax2
#print axioms GwReach.sum_proj_eq_rayleigh2
#print axioms GwReach.lmax2_miss_le

-- GwQ1 / GwQ4: noncentral chi^2_4 = ||Z + m||^2, Gaussian cells, Q2 bridge
#print axioms GwQ1.law_norm_sq_add_eq_ncx2
#print axioms GwQ1.law_norm_sq_eq_chi2
#print axioms GwQ1.lamPop_integrable
#print axioms GwQ1.lamPop_integral
#print axioms GwQ1.maxTest_achieves_exact_gauss
#print axioms GwQ1.q1_certified_gauss_std
#print axioms GwQ1.gaussCells_null_Q2
#print axioms GwQ1.altLaw_eq_popPowerG_std

-- GwQ5 / GwQ8: kernel-checked achievable independent-cell ceiling (D = 145.26, 145.263)
#print axioms GwQ5.hpow_kernel
#print axioms GwQ5.hcert_kernel
#print axioms GwQ8.q1_gauss_kernel
#print axioms GwQ8.q1_gauss_kernel_sig
#print axioms GwQ8.q1_gauss_headline
#print axioms GwQ8.q1_gauss_headline_sig

-- GwQ2 / GwQ6: independent-cell NP upper bound (D >= 145.43) and tilted DFT identity
#print axioms GwQ2.q2_D145_6
#print axioms GwQ2.q2_D145_43
#print axioms GwQ2.q2_D145_43_quant
#print axioms GwQ6.bestPower_antitone
#print axioms GwQ6.q2_D90_lt
#print axioms GwQ6.dft_compound
#print axioms GwQ6.cert_identity
#print axioms GwQ6.q2_D90_lt_dft

-- GwQ7 / GwQ9: adaptive oracle bound (Theorem A) and kernel-checked numbers
#print axioms GwQ7.adaptive_reduction
#print axioms GwQ7.theoremA
#print axioms GwQ7.theoremA_point
#print axioms GwQ7.theoremA_iso
#print axioms GwQ7.theoremA'
#print axioms GwQ7.theoremA'_closed
#print axioms GwQ9.Q4_eq_Qtail
#print axioms GwQ9.theoremA_population
#print axioms GwQ9.impossibleA
#print axioms GwQ9.impossibleB
#print axioms GwQ9.impossibleC
#print axioms GwQ9.impossible_lt_nine_tenths

-- GWCeiling: capped second-moment, U3 frame steps, Theorem P, monotonicity, Theorem S2, RAM ops, straight-line, Morgenstern DFT
#print axioms GWCeiling.integral_test_fStat1_le_cap_cov_any
#print axioms GWCeiling.sequential_subspan_expected_cost_lower_bound
#print axioms GWCeiling.tight_frame_frobenius
#print axioms GWCeiling.frame_capped_bound
#print axioms GWCeiling.adaptive_design_power_le
#print axioms GWCeiling.adaptive_design_power_le_sqrt
#print axioms GWCeiling.clamped_count_gapped_ge
#print axioms GWCeiling.frame_bessel
#print axioms GWCeiling.adaptive_poincare_power_le
#print axioms GWCeiling.Q10.gaussian_poincare_1d
#print axioms GWCeiling.Q10.step_poincare
#print axioms GWCeiling.Q10.theoremP_variance
#print axioms GWCeiling.Q10.theoremP_power
#print axioms GWCeiling.Q10.theoremP_power_approx
#print axioms GWCeiling.Q11.theoremP_data
#print axioms GWCeiling.Q11.theoremP_expected_cost
#print axioms GWCeiling.Q11.theoremS1_expected_cost
#print axioms GWCeiling.Q11.theoremS2_expected_cost
#print axioms GWCeiling.Q12.cert_mono_depth
#print axioms GWCeiling.Q12.power_lt_of_cert_region
#print axioms GWCeiling.Q12.certS2_mono_depth
#print axioms GWCeiling.Q12.powerS2_lt_of_cert_region
#print axioms GWCeiling.Q13.Prog.cost_ge
#print axioms GWCeiling.Q13.Prog.lazy_reduction
#print axioms GWCeiling.Q13.ops_power_lt
#print axioms GWCeiling.Q13.opsS2_power_lt
#print axioms GWCeiling.Q13.Prog.cost_ge_straight_line
#print axioms GWCeiling.Q13.Prog.cost_ge_exact_two
#print axioms GWCeiling.Q13.straight_line_prog_power_lt
#print axioms GWCeiling.Q13.SLProg.sl_power_lt
#print axioms GWCeiling.Q13.SLProg.sl_with_dec_power_lt
#print axioms GWCeiling.Morgenstern.morgenstern_dft_complex
#print axioms GWCeiling.Morgenstern.morgenstern_dft_real
#print axioms GWCeiling.Morgenstern.morgenstern_two_detector_fig1
#print axioms GWCeiling.Morgenstern.burgisser_lotz_approx_bank_complex
#print axioms GWCeiling.Morgenstern.burgisser_lotz_approx_bank_real

-- Hitting: adaptive hitting lemma (deterministic, randomised, measure-theoretic, pathwise) & phase-retrieval collapse
#print axioms Hitting.hitProb_le_tail
#print axioms Hitting.hitProbG_le_tail
#print axioms Hitting.test_advantageG_le_tail
#print axioms Hitting.hitProbG_rand_le_tail
#print axioms Hitting.hitProbM_le_tail
#print axioms Hitting.hit_le_tail_rn
#print axioms Pathwise.pathwise_hit
#print axioms Pathwise.test_advantage_path
#print axioms PhaseCollapse.MTree.tree_recovers
#print axioms PhaseCollapse.MTree.collapse
#print axioms PhaseCollapse.MTree.prefix_collapse

-- GwExponent: the depth exponent 12 (Appendix C): footprint, search and jet theorems
#print axioms GwExponent.triple_density
#print axioms GwExponent.pairResponse_sixth
#print axioms GwExponent.gw_footprint
#print axioms GwExponent.search_bound
#print axioms GwExponent.small_window
#print axioms GwExponent.sphere_fiber_card
#print axioms GwExponent.arc_bound
#print axioms GwExponent.stability_quant
#print axioms GwExponent.stability
#print axioms GwExponent.simulate
#print axioms GwExponent.robust_power_work
#print axioms GwExponent.exponent_twelve
#print axioms GwExponent.exponent_twelve_seeded
#print axioms GwExponent.exponent_twelve_gw_footprint
#print axioms GwExponent.exponent_twelve_robust

-- GwExponent.Streaming: streaming lower bound for the Boolean chirp problem (Appendix C)
#print axioms GwExponent.Streaming.pinsker_fin
#print axioms GwExponent.Streaming.weak_block
#print axioms GwExponent.Streaming.stream_transcript
#print axioms GwExponent.Streaming.large_sieve
#print axioms GwExponent.Streaming.chirp_lambda
#print axioms GwExponent.Streaming.streaming_bound
#print axioms GwExponent.Streaming.streaming_bound_seeded
#print axioms GwReach.overlap_antitone
#print axioms GwReach.OffbinSegMix.offbin_seg_mixture
-- GwReach.G2Mixture: per-box shift mixtures (N2 law v6)
#print axioms GwReach.mixture_lower
#print axioms GwReach.mixture_lower_mono
#print axioms GwReach.stage_power_mixture
#print axioms GwReach.cellUnif_subcell
#print axioms GwReach.pi_box_weight
-- GwReach.CrossAnt: antenna-weighted cross-term law cross_ant/1
#print axioms GwReach.CrossAnt.ratio_le_of_vertices
#print axioms GwReach.CrossAnt.mismatch_cross_box
#print axioms GwReach.CrossAnt.proj_ge_inner
#print axioms GwReach.CrossAnt.lmax_perp
#print axioms GwReach.CrossAnt.cross_ant_stage
-- GwReach.IncohAnt: antenna-weighted shift-averaged law incoh_ant/1
#print axioms GwReach.IncohAnt.tail_le_of_vertices
#print axioms GwReach.IncohAnt.cross_absorb
#print axioms GwReach.IncohAnt.tiltedLogMgf_incr_mono
#print axioms GwReach.IncohAnt.sum_tiltedLogMgf_le
