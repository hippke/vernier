-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.All

/-! Prints the axioms of the main results of `GwExponent/Algebra` (paper Appendix C).
Build first with `lake build GwExponent.Algebra.All`, then run `lake env lean AxiomsAlgebra.lean`.
Expected for every line: subset of `[propext, Classical.choice, Quot.sound]` (Lean's standard axioms; no `sorryAx`). -/

open GwExponent.Algebra

-- The exponent for the sampled cubic-chirp family, with no footprint or transfer hypothesis
#print axioms za_exponent_exact
#print axioms za_twelve_robust_uniform
#print axioms za_twelve_segment_powers
#print axioms za_twelve_symmetric
#print axioms yt_transfer_uniform
#print axioms yt_exponent_twelve_gw_uniform
#print axioms yu_upper_gw
#print axioms yu_exponent_exact
#print axioms yg_exponent_twelve_robust_gw

-- Tests that are functions of segment powers; threshold tests of arbitrary symmetric quadratic forms
#print axioms xp_main_til
#print axioms xp_main_footprint
#print axioms xp_main_search_segments
#print axioms xp_main_hough_search
#print axioms xp_main_exponent_twelve_gw
#print axioms xq_main_test
#print axioms xq_main_footprint
#print axioms xq_main_search
#print axioms xq_main_twelve_gw
#print axioms xr_main_true_rate
#print axioms xr_main_footprint
#print axioms xr_main_nsd
#print axioms xr_main_margin
#print axioms xr_main_reverse_chernoff

-- Sign-bit reduction, local-access machines
#print axioms yo_main_sign_to_gauss
#print axioms yo_main_gauss_to_sign
#print axioms yo_main_chirp_equiv
#print axioms yo_main_cost_cap
#print axioms yl_onetape_asymp
#print axioms yl_layout_asymp3
#print axioms fresh_chirp_read_once_exists

-- Boolean chirp problem: frame bound and restricted classes
#print axioms chirp_frame_uncond
#print axioms cor6_chirp_local_uncond
#print axioms cor6_chirp_mono_uncond
#print axioms roabp_chirp_asymp_uncond
#print axioms ordered_lift_chirp_asymp_uncond
#print axioms sq_unary_chirp_n
#print axioms sq_kwise_chirp
#print axioms sq_degree_chirp
#print axioms sq_upper_chirp
#print axioms srRank_lower_asymp
#print axioms srRank_le_size
#print axioms str_lower_asymp
#print axioms ccs_two_sided
#print axioms det_nonvacuous
#print axioms chirp_spike_size
#print axioms spine_lower_asymp
#print axioms circB_lower_asymp
#print axioms spy_lower_half
#print axioms tree_lower_asymp
#print axioms eul_lower_asymp
#print axioms wch_main_chirp_letters
#print axioms dsum_main_chirp_times
#print axioms lw_main_product
#print axioms rsp_main_thmE
#print axioms qf_main_moment8_chirp
#print axioms sg_mlExt_exp_le

-- Barriers and negative statements
#print axioms xd_det_barrier
#print axioms xd_sr_matchfull
#print axioms xe_side_by_side
#print axioms xe_explicit_detector
#print axioms adt_boolean_barrier
#print axioms dbar_flat_rows_rank
#print axioms cjd_thmC
#print axioms rmx_two_term
#print axioms qt_exact3_core
#print axioms neg_ce_ratio
