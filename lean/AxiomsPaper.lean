-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CbMain
import GwPaper.CcMain
import GwPaper.CdMain
import GwPaper.CfMain
import GwPaper.CgMain
import GwPaper.ChMain
import GwPaper.ChNumMain
import GwPaper.CiMain
import GwPaper.CjSupMain
import GwPaper.CkMain
import GwPaper.IaMain
import GwPaper.IbMain
import GwPaper.IcMain
import GwPaper.IcSqMain
import GwPaper.IdMain
import GwPaper.IfMain
import GwPaper.IgMain
import GwPaper.LcMain
import GwPaper.MxMain
import GwPaper.NvMain
import GwPaper.OpCellMain
import GwPaper.OpCrMain
import GwPaper.OpMain
import GwPaper.OpS2Main
import GwPaper.PhMain
import GwPaper.PmMain
import GwPaper.PnMain
import GwPaper.QgMain
import GwPaper.SaMain
import GwPaper.SbMain
import GwPaper.ScMain
import GwPaper.SdMain
import GwPaper.SfMain
import GwPaper.ShMain
import GwPaper.SjMain
import GwPaper.SpKernelDemo
import GwPaper.SpMain
import GwPaper.TaHeadline
import GwPaper.TaMain
import GwPaper.TbMain
import GwPaper.TcMain
import GwPaper.TdMain
import GwPaper.TfInstance
import GwPaper.TfMain
import GwPaper.TgMain
import GwPaper.TmMain
import GwPaper.YwMain
import GwPaper.YxMain

/-! Prints the axioms of the 328 theorems and aliases stated in the 48 headline modules of `GwPaper`
(the `*Main`, `TaHeadline` and `TfInstance` files, plus `SpKernelDemo`). Build first with `lake build GwPaper`, then run
`lake env lean AxiomsPaper.lean`. Expected for every line: subset of `[propext, Classical.choice, Quot.sound]`
(Lean's standard axioms; no `sorryAx`). -/

-- CaMain: Ca: the field model M_IQ — existence, laws, likelihood ratio, jet (frozen interface)
#print axioms GwPaper.Cr.ca_field_exists
#print axioms GwPaper.Cr.ca_nullLaw_isProb
#print axioms GwPaper.Cr.ca_popLaw_isProb
#print axioms GwPaper.Cr.ca_density
#print axioms GwPaper.Cr.ca_twoF_signal_law
#print axioms GwPaper.Cr.ca_jet_gaussian
#print axioms GwPaper.Cr.ca_jet_mean
#print axioms GwPaper.Cr.ca_jet_cov
#print axioms GwPaper.Cr.ca_shift

-- CbMain: Cb: capped second-moment bound on the correlated field and monotonicity in D (frozen interface)
#print axioms GwPaper.Cr.cb_upper_of_bounds
#print axioms GwPaper.Cr.cb_power_antitone

-- CcMain: Cc: radial chaos (Laguerre-Mehler) bound for the pair covariance (frozen interface)
#print axioms GwPaper.Cr.cc_radial_moments
#print axioms GwPaper.Cr.cc_bessel
#print axioms GwPaper.Cr.cc_pair_cov_le

-- CdMain: Cd: overlap moments of the template correlation (frozen interface)
#print axioms GwPaper.Cr.cd_ovMom_le

-- CfMain: Cf: numbers of the upper bound at D = 143 (frozen interface)
#print axioms GwPaper.Cr.cf_muHat_anti
#print axioms GwPaper.Cr.cf_upper_numbers

-- CgMain: Cg: Kac-Rice inequality for the supremum of the 2F field over the box (frozen interface)
#print axioms GwPaper.Cr.cg_kac_rice

-- ChMain: Ch: Rice densities of the 2F field and the size bound at 130.73 (frozen interface)
#print axioms GwPaper.Cr.ch_rice_sum_le

-- ChNumMain: Ch: numeric leaf, interior main term [Nv]
#print axioms GwPaper.Cr.ch_num_main

-- CiMain: Ci: power of the continuum-supremum test and the headline theorems of group Cr (frozen)
#print axioms GwPaper.Cr.ci_power_basic
#print axioms GwPaper.Cr.ci_power_gain
#print axioms GwPaper.Cr.ceiling_size
#print axioms GwPaper.Cr.ceiling_reach
#print axioms GwPaper.Cr.ceiling_upper
#print axioms GwPaper.Cr.ceiling_nonvacuous

-- CjSupMain: CjSupMain: `sup_{cdOut} ‖cdG‖ ≤ 43/50` (package) — proves Cd's frozen `cd_out_sup`
#print axioms GwPaper.Cr.cj_sup_main

-- CkMain: Ck: the local-maximisation gain of the supremum test; headline `ck_reach_141` (frozen)
#print axioms GwPaper.Cr.ck_power_gain
#print axioms GwPaper.Cr.ck_reach_141

-- IaMain: Ia (group Ik): orientation reduction and the single-orientation capped bound
#print axioms GwPaper.Ik.ia_single_capped
#print axioms GwPaper.Ik.ia_garble
#print axioms GwPaper.Ik.ia_pop_decomp
#print axioms GwPaper.Ik.ia_pop_le_nodes
#print axioms GwPaper.Ik.ia_pop_capped

-- IbMain: Ib (group Ik): explicit finite bounds for the capped-bound ingredients
#print axioms GwPaper.Ik.ib_lr_series
#print axioms GwPaper.Ik.ib_lr_bounds
#print axioms GwPaper.Ik.ib_capMean_eq
#print axioms GwPaper.Ik.ib_capSq_eq
#print axioms GwPaper.Ik.ib_cdfLo_le
#print axioms GwPaper.Ik.ib_Qtail_le
#print axioms GwPaper.Ik.ib_sqInt_le
#print axioms GwPaper.Ik.ib_capBound_le

-- IcMain: Ic (group Ik): the numeric leaves (kernel-checked fixed-point evaluation)
#print axioms GwPaper.Ik.ic_capped_nodes
#print axioms GwPaper.Ik.ic_det_lo_D50
#print axioms GwPaper.Ik.ic_det_lo_D95
#print axioms GwPaper.Ik.ic_det_lo_D90a3
#print axioms GwPaper.Ik.ic_det_lo_D90a1
#print axioms GwPaper.Ik.ic_det_hi_D50
#print axioms GwPaper.Ik.ic_det_hi_D90
#print axioms GwPaper.Ik.ic_det_hi_D95
#print axioms GwPaper.Ik.ic_det_hi_D90a3
#print axioms GwPaper.Ik.ic_det_hi_D90a1

-- IcSqMain: Ic: the main part of `sqUp` by the evaluator (`icSqMain`)
#print axioms GwPaper.Ik.ic_sqMain_sound

-- IdMain: Id (group Ik): depth conventions of Sect. 2.1, precise interval versions
#print axioms GwPaper.Ik.id_maxSize_eq
#print axioms GwPaper.Ik.id_sigDet_eq
#print axioms GwPaper.Ik.id_D90
#print axioms GwPaper.Ik.id_D50
#print axioms GwPaper.Ik.id_D95
#print axioms GwPaper.Ik.id_D90a3
#print axioms GwPaper.Ik.id_D90a1
#print axioms GwPaper.Ik.id_ratio_D50
#print axioms GwPaper.Ik.id_ratio_D95
#print axioms GwPaper.Ik.id_ratio_decade_up
#print axioms GwPaper.Ik.id_ratio_decade_down

-- IfMain: If (group Ik): headline theorems of the independent-cell ceiling (Sect. 4.1, Table 1 rows 1-3)
#print axioms GwPaper.Ik.if_capped_headline
#print axioms GwPaper.Ik.if_bestPower_lt
#print axioms GwPaper.Ik.if_bestPower_ge
#print axioms GwPaper.Ik.if_npDepth_bracket

-- IgMain: Sub-part Ig (group Ik): headline theorems — the proved NP lower bound `D90 ≥ 145.40`
#print axioms GwPaper.Ik.ig_maxTest_global_power
#print axioms GwPaper.Ik.ig_maxTest_14540_global
#print axioms GwPaper.Ik.ig_bestPower_ge_14540
#print axioms GwPaper.Ik.ig_np_lower_14540
#print axioms GwPaper.Ik.ig_npDepth_bracket

-- LcMain: Part Lc: headline theorems — real pipelines are members of the formal classes; FDMT exactness (`LcMain`)
#print axioms GwPaper.Lc.lc_main_fdmt_eq_track
#print axioms GwPaper.Lc.lc_main_brady_closed
#print axioms GwPaper.Lc.lc_main_brady_last_of_lt
#print axioms GwPaper.Lc.lc_main_brady_mono
#print axioms GwPaper.Lc.lc_main_brady_dev
#print axioms GwPaper.Lc.lc_main_fdmt_group
#print axioms GwPaper.Lc.lc_main_fdmt_preshift
#print axioms GwPaper.Lc.lc_main_fdmt_preshift_group
#print axioms GwPaper.Lc.lc_main_cs_two_half
#print axioms GwPaper.Lc.lc_main_preshift_cubic_exact
#print axioms GwPaper.Lc.lc_main_fstat_gate
#print axioms GwPaper.Lc.lc_main_gate_of_psd
#print axioms GwPaper.Lc.lc_main_vernier_capRule
#print axioms GwPaper.Lc.lc_main_vernier_capLE
#print axioms GwPaper.Lc.lc_main_ladder_twelve
#print axioms GwPaper.Lc.lc_main_ladder_twelve_gw
#print axioms GwPaper.Lc.lc_main_peakmap_member
#print axioms GwPaper.Lc.lc_main_twelve_segment_powers_mult
#print axioms GwPaper.Lc.lc_main_cross_gate
#print axioms GwPaper.Lc.lc_main_twoDet_exists
#print axioms GwPaper.Lc.lc_main_twelve_cross
#print axioms GwPaper.Lc.lc_main_ladder_search
#print axioms GwPaper.Lc.lc_main_ladder_counts
#print axioms GwPaper.Lc.lc_main_cost_le_work
#print axioms GwPaper.Lc.lc_main_alarmEv_le
#print axioms GwPaper.Lc.lc_main_single_stage

-- MxMain: MxMain — headline theorems for max-plus frequency tracking (paper Sect. 3.1, Sect. 5.3)
#print axioms GwPaper.Mx.mx_maxplus_eq_max_tracks
#print axioms GwPaper.Mx.mx_maxplus_rigid
#print axioms GwPaper.Mx.mx_false_alarm
#print axioms GwPaper.Mx.mx_vdelta_exists_unique
#print axioms GwPaper.Mx.mx_v1
#print axioms GwPaper.Mx.mx_v2
#print axioms GwPaper.Mx.mx_union_dichotomy
#print axioms GwPaper.Mx.mx_trackdepth
#print axioms GwPaper.Mx.mx_trackdepth_identity
#print axioms GwPaper.Mx.mx_saturation_any_threshold
#print axioms GwPaper.Mx.mx_retained_power_lb'
#print axioms GwPaper.Mx.mx_ls_residual_min
#print axioms GwPaper.Mx.mx_brownian_ls_residual
#print axioms GwPaper.Mx.mx_tstar
#print axioms GwPaper.Mx.mx_step_variance

-- NvMain: Nv: interface of the verified numeric toolkit
#print axioms GwPaper.Nv.nv_le
#print axioms GwPaper.Nv.nv_lt
#print axioms GwPaper.Nv.nv_ge
#print axioms GwPaper.Nv.nv_gt
#print axioms GwPaper.Nv.nv_leE
#print axioms GwPaper.Nv.nv_ltE
#print axioms GwPaper.Nv.nv_iv_sound
#print axioms GwPaper.Nv.nv_eval_sumE
#print axioms GwPaper.Nv.nv_eval_sumFromE
#print axioms GwPaper.Nv.nv_eval_chiSfE
#print axioms GwPaper.Nv.nv_eval_poisWE
#print axioms GwPaper.Nv.nv_eval_gaussPdfE
#print axioms GwPaper.Nv.nv_qtail_trunc
#print axioms GwPaper.Nv.nv_riemann_antitone
#print axioms GwPaper.Nv.nv_riemann_monotone
#print axioms GwPaper.Nv.nv_midpoint
#print axioms GwPaper.Nv.nv_orient_monotone
#print axioms GwPaper.Nv.nv_orient_antitone
#print axioms GwPaper.Nv.nv_orient_even
#print axioms GwPaper.Nv.nv_Phi_basic
#print axioms GwPaper.Nv.nv_Phi_bracket
#print axioms GwPaper.Nv.nv_tail_bracket
#print axioms GwPaper.Nv.nv_mills

-- OpCellMain: OpCellMain: independent-cell bounds under the physical prior, for tests of the 2F values
#print axioms GwPaper.Op.op_cell_size
#print axioms GwPaper.Op.op_cell_power
#print axioms GwPaper.Op.op_cell_upper
#print axioms GwPaper.Op.op_cell_reach

-- OpCrMain: OpCrMain: the correlated-field ceiling under the physical prior, for tests of the 2F field
#print axioms GwPaper.Op.op_physPower_eq
#print axioms GwPaper.Op.op_ceiling_upper_phys
#print axioms GwPaper.Op.op_ceiling_reach_phys

-- OpMain: OpMain: headline theorems of part Op (the physical orientation prior)
#print axioms GwPaper.Op.op_transfer_radial
#print axioms GwPaper.Op.op_cells_phys
#print axioms GwPaper.Op.op_field_phys
#print axioms GwPaper.Op.op_s2_phys

-- OpS2Main: OpS2Main: Theorem S2 under the physical prior, from a physical certificate
#print axioms GwPaper.Op.op_s2_phys_of_cert

-- PhMain: Ph: headline theorems -- physical limits on the data-access floor and on parallel work
#print axioms GwPaper.Ph.ph_checkpoint_exponents
#print axioms GwPaper.Ph.ph_rate_only_shift
#print axioms GwPaper.Ph.ph_serial_light_floor
#print axioms GwPaper.Ph.ph_serial_light_floor_expected
#print axioms GwPaper.Ph.ph_parallel_light_floor
#print axioms GwPaper.Ph.ph_parallel_circuit

-- PmMain: PmMain: headline theorems of group Pm (phase metric, template counts, model formulas)
#print axioms GwPaper.Pm.pm_detcoh
#print axioms GwPaper.Pm.pm_semicoherent
#print axioms GwPaper.Pm.pm_cN
#print axioms GwPaper.Pm.pm_metric_is_mismatch_metric
#print axioms GwPaper.Pm.pm_general_s
#print axioms GwPaper.Pm.pm_coherent_doubling
#print axioms GwPaper.Pm.pm_incoherent_factors
#print axioms GwPaper.Pm.pm_twelfth_root
#print axioms GwPaper.Pm.pm_exponents
#print axioms GwPaper.Pm.pm_fddot_threshold
#print axioms GwPaper.Pm.pm_Ncoh
#print axioms GwPaper.Pm.pm_samples
#print axioms GwPaper.Pm.pm_snr_model
#print axioms GwPaper.Pm.pm_prunelaw
#print axioms GwPaper.Pm.pm_amplitude
#print axioms GwPaper.Pm.pm_coherent_merge
#print axioms GwPaper.Pm.pm_sqrt_law

-- PnMain: PnMain: headline theorems of sub-part Pn (necessity half of the sensitivity law `D² ∝ T √N` of incoherent sums)
#print axioms GwPaper.Pm.pn_flipInv_power
#print axioms GwPaper.Pm.pn_sum_power
#print axioms GwPaper.Pm.pn_sum_test_fails_main
#print axioms GwPaper.Pm.pn_segment_test_fails_main
#print axioms GwPaper.Pm.pn_sqrt_law_window

-- QgMain: Group Qg: headline theorems (package `QgMain`)
#print axioms GwPaper.Qg.qg_grover
#print axioms GwPaper.Qg.qg_oracle
#print axioms GwPaper.Qg.qg_bbht_lemma2
#print axioms GwPaper.Qg.qg_bbht_theorem3
#print axioms GwPaper.Qg.qg_fixed_schedule
#print axioms GwPaper.Qg.qg_program_oracle
#print axioms GwPaper.Qg.qg_fft
#print axioms GwPaper.Qg.qg_fixed_rate_search
#print axioms GwPaper.Qg.qg_D7
#print axioms GwPaper.Qg.qg_growing_search
#print axioms GwPaper.Qg.qg_D9

-- SaMain: Sa: the GW data model satisfies the model conditions of Theorem S2 (frozen interface)
#print axioms GwPaper.Sg.wtBox_nonneg
#print axioms GwPaper.Sg.wtBox_sum
#print axioms GwPaper.Sg.signal_ck
#print axioms GwPaper.Sg.Ack_measurable
#print axioms GwPaper.Sg.Ack_smul
#print axioms GwPaper.Sg.netDesign_frame
#print axioms GwPaper.Sg.frame_box
#print axioms GwPaper.Sg.lamBox_le_three
#print axioms GwPaper.Sg.one_le_lamBox
#print axioms GwPaper.Sg.priorGW_map_Ack
#print axioms GwPaper.Sg.lamGW_monotoneOn

-- SbMain: Sb: the isotropic mixture likelihood and admissible smooth caps (frozen interface)
#print axioms GwPaper.Sg.lmix_iso
#print axioms GwPaper.Sg.capH0_nonneg_of
#print axioms GwPaper.Sg.capE_nonneg
#print axioms GwPaper.Sg.cap_exists
#print axioms GwPaper.Sg.capH0_pos_lt_one

-- ScMain: Sc: kernel-checkable enclosures of the cap mass and energy (frozen interface)
#print axioms GwPaper.Sg.edge_checker_exists
#print axioms GwPaper.Sg.capH0_plain

-- SdMain: Sd: Theorem S2 certificates for the GW model at the paper's depths (frozen interface)
#print axioms GwPaper.Sg.cert_1e8
#print axioms GwPaper.Sg.cert_1e9
#print axioms GwPaper.Sg.cert_1e10
#print axioms GwPaper.Sg.cert_knee

-- SfMain: Sf: Theorem S2 for the GW search — headline theorems (frozen)
#print axioms GwPaper.Sg.s2_of_cert
#print axioms GwPaper.Sg.s2_gw_1e8
#print axioms GwPaper.Sg.s2_gw_1e9
#print axioms GwPaper.Sg.s2_gw_1e10
#print axioms GwPaper.Sg.s2_gw_knee
#print axioms GwPaper.Sg.s2_hyps_satisfiable
#print axioms GwPaper.Sg.s2_signal_energy
#print axioms GwPaper.Sg.s2_full_data_lam_knee

-- ShMain: Sh: Theorem S2 for the GW search in elementary RAM operations (frozen interface)
#print axioms GwPaper.Sg.ops_of_cert
#print axioms GwPaper.Sg.ops_whole_of_cert
#print axioms GwPaper.Sg.ops_hyps_satisfiable
#print axioms GwPaper.Sg.usesWhole_example
#print axioms GwPaper.Sg.sparse_example

-- SjMain: Sj: Theorem S2 for the GW search in complex-word RAM operations (headline theorems)
#print axioms GwPaper.Sg.cops_of_cert
#print axioms GwPaper.Sg.cops_both_of_cert
#print axioms GwPaper.Sg.cops_both_1e8
#print axioms GwPaper.Sg.cops_1e8
#print axioms GwPaper.Sg.cops_both_1e9
#print axioms GwPaper.Sg.cops_1e9
#print axioms GwPaper.Sg.cops_both_1e10
#print axioms GwPaper.Sg.cops_1e10
#print axioms GwPaper.Sg.cops_both_knee
#print axioms GwPaper.Sg.cops_knee
#print axioms GwPaper.Sg.cops_hyps_satisfiable
#print axioms GwPaper.Sg.cboth_example
#print axioms GwPaper.Sg.csparse_example

-- SpMain: Sp: Theorem S2 under the physical orientation prior (certificates at 10.7, 31.3, 92.6 and the knee)
#print axioms GwPaper.Sp.sp_phys_1e8
#print axioms GwPaper.Sp.sp_phys_1e9
#print axioms GwPaper.Sp.sp_phys_1e10
#print axioms GwPaper.Sp.sp_phys_kneeC
#print axioms GwPaper.Sp.sp_s2_phys_1e8
#print axioms GwPaper.Sp.sp_s2_phys_1e9
#print axioms GwPaper.Sp.sp_s2_phys_1e10
#print axioms GwPaper.Sp.sp_s2_phys_kneeC
#print axioms GwPaper.Sp.demo_edge_valid

-- TaHeadline: Ta package `TaHeadline`: retained power of the cubic phase (headline of Ta)
#print axioms GwPaper.Ct.ta_latMis_eq
#print axioms GwPaper.Ct.ta_retained_cubic_core

-- TaMain: Ta: retained power of the cubic phase (interface of sub-part Ta, group Ct)
#print axioms GwPaper.Ct.ta_retained_cos2
#print axioms GwPaper.Ct.ta_retained_lin
#print axioms GwPaper.Ct.ta_retCos2_antitone
#print axioms GwPaper.Ct.ta_lin_le_cos2
#print axioms GwPaper.Ct.ta_retCos2_mem
#print axioms GwPaper.Ct.ta_ms_cubic
#print axioms GwPaper.Ct.ta_ms_add
#print axioms GwPaper.Ct.ta_sigmaE
#print axioms GwPaper.Ct.ta_moments_midgrid
#print axioms GwPaper.Ct.ta_nearest_bin
#print axioms GwPaper.Ct.ta_d4_capture
#print axioms GwPaper.Ct.ta_dirichlet_parseval
#print axioms GwPaper.Ct.ta_retained_cubic

-- TbMain: Tb: cell-averaged retained power under a uniform shift (interface of sub-part Tb, group Ct)
#print axioms GwPaper.Ct.tb_exists_fundCell
#print axioms GwPaper.Ct.tb_volume_fundCell
#print axioms GwPaper.Ct.tb_truncOct_sqn
#print axioms GwPaper.Ct.tb_ball_volume
#print axioms GwPaper.Ct.tb_cap_volume
#print axioms GwPaper.Ct.tb_cdf_lower
#print axioms GwPaper.Ct.tb_atoms_le
#print axioms GwPaper.Ct.tb_bccW_nonneg_sum
#print axioms GwPaper.Ct.tb_offset_avg

-- TcMain: Tc: lineage through child maps and bank counts (interface of sub-part Tc, group Ct)
#print axioms GwPaper.Ct.tc_window
#print axioms GwPaper.Ct.tc_lineage
#print axioms GwPaper.Ct.tc_slab
#print axioms GwPaper.Ct.tc_truncOct_support
#print axioms GwPaper.Ct.tc_ellipsoid_sum
#print axioms GwPaper.Ct.tc_ellipsoid_mem
#print axioms GwPaper.Ct.tc_rect_window
#print axioms GwPaper.Ct.tc_window_count
#print axioms GwPaper.Ct.tc_rect_count
#print axioms GwPaper.Ct.tc_parity_count

-- TdMain: Td: statistics of a stage and the ladder power (interface of sub-part Td, group Ct)
#print axioms GwPaper.Ct.td_ncxD_isProb
#print axioms GwPaper.Ct.td_ncxD_two
#print axioms GwPaper.Ct.td_law_ncxD
#print axioms GwPaper.Ct.td_law_proj
#print axioms GwPaper.Ct.td_ncxD_Iio
#print axioms GwPaper.Ct.td_chi2_Ici
#print axioms GwPaper.Ct.td_ncCdf_antitone
#print axioms GwPaper.Ct.td_ncCdf_mem
#print axioms GwPaper.Ct.td_tail_of_law
#print axioms GwPaper.Ct.td_miss_of_law
#print axioms GwPaper.Ct.td_missfun_mono
#print axioms GwPaper.Ct.td_betaLat_antitone
#print axioms GwPaper.Ct.td_left_riemann
#print axioms GwPaper.Ct.td_ladder_power

-- TfInstance: Tf: the atlas certificate `smb-b2500_It_1Ct_wopt` end to end, SECOND design (headline `tf_b2500`) — package
#print axioms GwPaper.Ct.tf_b2500

-- TfMain: Tf: the certificate route end to end (interface of sub-part Tf, group Ct)
#print axioms GwPaper.Ct.tf_route

-- TgMain: Tg: headline theorems of sub-part Tg (model lemmas of the rectangular-grid stage laws)
#print axioms GwPaper.Ct.tg_main_amp_lip_R8
#print axioms GwPaper.Ct.tg_main_amp_lip_N2
#print axioms GwPaper.Ct.tg_main_amp_cubic
#print axioms GwPaper.Ct.tg_main_grid_env
#print axioms GwPaper.Ct.tg_main_ib_window
#print axioms GwPaper.Ct.tg_main_seg_resid
#print axioms GwPaper.Ct.tg_main_interbin
#print axioms GwPaper.Ct.tg_main_rect_cells
#print axioms GwPaper.Ct.tg_main_cell_avg
#print axioms GwPaper.Ct.tg_main_shift_avg
#print axioms GwPaper.Ct.tg_main_level_dom
#print axioms GwPaper.Ct.tg_main_rebin
#print axioms GwPaper.Ct.tg_main_chernoff
#print axioms GwPaper.Ct.tg_main_bernstein
#print axioms GwPaper.Ct.tg_main_tail_comb
#print axioms GwPaper.Ct.tg_main_block_amp
#print axioms GwPaper.Ct.tg_main_phase_amp
#print axioms GwPaper.Ct.tg_main_block_sigma
#print axioms GwPaper.Ct.tg_main_brady_resid
#print axioms GwPaper.Ct.tg_main_brady_residue
#print axioms GwPaper.Ct.tg_main_interval_image_card
#print axioms GwPaper.Ct.tg_main_depth_scale

-- TmMain: Tm: headline theorems — node work of the independent-cell (TAM) surrogate
#print axioms GwPaper.Tm.tam_floor
#print axioms GwPaper.Tm.tam_D100
#print axioms GwPaper.Tm.tam_D135

-- YwMain: Part Yw, headline theorems: the sign-bit reduction with operation counts, lattice and box priors, dictionary
#print axioms GwPaper.Yw.yw_main_sim_map
#print axioms GwPaper.Yw.yw_main_sign_map
#print axioms GwPaper.Yw.yw_main_gw_to_bool
#print axioms GwPaper.Yw.yw_main_dictionary
#print axioms GwPaper.Yw.yw_main_equiv

-- YxMain: Part Yx, headline theorems: the converse sign-bit transfer to the GW BOX prior, and the two-sided equivalence
#print axioms GwPaper.Yw.yx_main_box_explicit
#print axioms GwPaper.Yw.yx_main_converse_box
#print axioms GwPaper.Yw.yx_main_equiv_box
