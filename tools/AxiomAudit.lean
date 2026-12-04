/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-!
# Transitive axiom audit for the whole development, organised by paper section

Run from the repository root:

    lake env lean tools/AxiomAudit.lean >| logs/hk_axioms.txt 2>&1
    python3 tools/check_axioms.py logs/hk_axioms.txt

Every audited declaration may use `propext`, `Classical.choice` and `Quot.sound`.
The checker requires a single report for each canonical declaration named below.

This file replaces the former `AxiomAudit.lean`, `AxiomAuditSec4b.lean`, `AxiomAuditMS.lean`,
`AxiomAuditSec8.lean` (kept in `logs/hk_backup/tools/`); every declaration audited there is
audited here once.
-/

/-! ## Section 2 (`EVIPaper/Sec2/*.lean`): preliminaries — 58 declarations -/

-- Section 2: geodesics
#print axioms EVIPaper.Sec2.IsGeodesic.reparam
#print axioms EVIPaper.Sec2.IsGeodesic.reverse
#print axioms EVIPaper.Sec2.IsGeodesic.continuousOn

-- Section 2: convexity
#print axioms EVIPaper.Sec2.prelim_rem_convexity_i_strong_weak
#print axioms EVIPaper.Sec2.prelim_rem_convexity_i_endpoint_iff
#print axioms EVIPaper.Sec2.isLamConvexAlong_iff_convexOn
#print axioms EVIPaper.Sec2.IsLamConvexAlong.mono
#print axioms EVIPaper.Sec2.IsLamConvexAlong.reverse
#print axioms EVIPaper.Sec2.IsLamConvexAlong.reparam
#print axioms EVIPaper.Sec2.stronglyGeodesicallyConvex_add_coe_iff

-- Section 2: cone
#print axioms EVIPaper.Sec2.MetricCone.dist_scale_same
#print axioms EVIPaper.Sec2.MetricCone.isGeodesic_ray
#print axioms EVIPaper.Sec2.MetricCone.dist_eq_arccos
#print axioms EVIPaper.Sec2.MetricCone.dist_eq_two_arcsin
#print axioms EVIPaper.Sec2.MetricCone.dist_unit_le
#print axioms EVIPaper.Sec2.MetricCone.dist_le_mul_dist_unit
#print axioms EVIPaper.Sec2.MetricCone.prelim_normalise_cone
#print axioms EVIPaper.Sec2.MetricCone.radius_sq_of_isGeodesic

-- Section 2: HK interface
#print axioms EVIPaper.Sec2.HKSpace.scale_scale
#print axioms EVIPaper.Sec2.HKSpace.mass_scale
#print axioms EVIPaper.Sec2.HKSpace.prelim_eq_massbound
#print axioms EVIPaper.Sec2.HKSpace.shkAngle_triangle
#print axioms EVIPaper.Sec2.HKSpace.instMetricSpaceUnitSphere
#print axioms EVIPaper.Sec2.HKSpace.unitSphere
#print axioms EVIPaper.Sec2.HKSpace.Sphere.toMetricCone
#print axioms EVIPaper.Sec2.HKSpace.Sphere.prelim_normalise
#print axioms EVIPaper.Sec2.HKSpace.Sphere.prelim_eq_mass
#print axioms EVIPaper.Sec2.HKSpace.Sphere.prelim_normalisation_mass
#print axioms EVIPaper.Sec2.HKSpace.Sphere.prelim_eq_truncSHK
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_toM_le
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_le_mul_dist_toM
#print axioms EVIPaper.Sec2.HKSpace.prelim_eq_farcut

-- Section 2: energies
#print axioms EVIPaper.Sec2.IsEnergyDensity.prelim_eq_Ebounds
#print axioms EVIPaper.Sec2.IsEnergyDensity.quotient_mono
#print axioms EVIPaper.Sec2.IsEnergyDensity.tendsto_quotient_zero
#print axioms EVIPaper.Sec2.IsEnergyDensity.tendsto_quotient_atTop
#print axioms EVIPaper.Sec2.prelim_normalisation_N
#print axioms EVIPaper.Sec2.prelim_normalisation

-- Section 2: EVI and minimizing movements
#print axioms EVIPaper.Sec2.IsEVISolutionOn.mono_lam
#print axioms EVIPaper.Sec2.IsMMStep.dist_sq_le
#print axioms EVIPaper.Sec2.IsMMScheme.dist_sq_le_init
#print axioms EVIPaper.Sec2.IsMMScheme.sum_dist_sq_le
#print axioms EVIPaper.Sec2.IsMMStep.moreauYosida_eq

-- Section 2 addition: Moreau envelope
#print axioms EVIPaper.Sec2.prelim_envelope_lower
#print axioms EVIPaper.Sec2.moreauYosida_antitone
#print axioms EVIPaper.Sec2.moreauYosida_zero
#print axioms EVIPaper.Sec2.moreauYosida_of_ne_zero
#print axioms EVIPaper.Sec2.metricSlope_of_not_mem_dom
#print axioms EVIPaper.Sec2.mem_dom_of_metricSlope_lt_top
#print axioms EVIPaper.Sec2.metricSlope_eq_of_mem_dom
#print axioms EVIPaper.Sec2.prelim_envelope_tendsto

-- Section 4
#print axioms EVIPaper.Sec2.LMSCondition.dilation

-- Section 2 (added with the Section 6 layer): the exponential form `prelim:eq-expEVI`
#print axioms EVIPaper.Sec2.exp_eq_one_sub_mul_expWeight
#print axioms EVIPaper.Sec2.expEVI_of_evi
#print axioms EVIPaper.Sec2.IsEVISolutionOn.expEVI
#print axioms EVIPaper.Sec2.IsEVISolutionOn.expEVI_zero
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_le_start

-- ReducedConverse: Proposition `ex:reduced`, both directions  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec2.LMSCondition.Bform_nonneg

/-! ## Muratori–Savaré results (`EVIPaper/Sec2/MS/`) — 74 declarations -/

-- Sec2/MS/RealTools.lean (moved from Sec5/Comparison.lean, and new)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.le_add_integral_of_dini
#print axioms EVIPaper.Sec2.gronwall_integral
#print axioms EVIPaper.Sec2.tendsto_intervalIntegral_of_dist_le
#print axioms EVIPaper.Sec2.fatou_intervalIntegral
#print axioms EVIPaper.Sec2.integral_shift_sub
#print axioms EVIPaper.Sec2.exists_delta_average
#print axioms EVIPaper.Sec2.antitoneOn_of_average_le
#print axioms EVIPaper.Sec2.le_exp_mul_of_integral_le
#print axioms EVIPaper.Sec2.exp_mul_sub_le_integral

-- Sec2/MS/Contraction.lean  (MS Thm 3.5: contraction, uniqueness)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.IsEVISolutionOn.congr
#print axioms EVIPaper.Sec2.IsEVISolutionOn.shift
#print axioms EVIPaper.Sec2.evi_pair_integral_le
#print axioms EVIPaper.Sec2.evi_contraction
#print axioms EVIPaper.Sec2.evi_contraction_of_startsAt
#print axioms EVIPaper.Sec2.evi_unique

-- Sec2/MS/Energy.lean  (MS Thm 3.3: monotone energy, exponential form, Dini form)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.IsEVISolutionOn.exists_delta_right
#print axioms EVIPaper.Sec2.IsEVISolutionOn.exists_delta_uniform
#print axioms EVIPaper.Sec2.IsEVISolutionOn.window_antitone
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_antitone
#print axioms EVIPaper.Sec2.IsEVISolutionOn.continuousWithinAt_energy
#print axioms EVIPaper.Sec2.prelim_eq_expEVI
#print axioms EVIPaper.Sec2.prelim_eq_expEVI_start
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_le_of_startsAt
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_le_initial
#print axioms EVIPaper.Sec2.IsEVISolutionOn.isEVISolutionDini

-- Sec2/MS/Convex.lean  (MS Cor 3.12, Thm 3.10(4))  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.ms_cor_3_12
#print axioms EVIPaper.Sec2.prelim_MS_convex

-- Sec2/MS/Flow.lean  (MS Cor 3.8, stability)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.lowerSemicontinuous_of_isComplete_sublevel
#print axioms EVIPaper.Sec2.exists_limit_solution
#print axioms EVIPaper.Sec2.ms_cor_3_8

-- Sec2/MS/Slope.lean  (MS Thm 3.5: finite initial slope, expansion (3.12))  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.eventually_le_of_metricSlope_lt
#print axioms EVIPaper.Sec2.IsEVISolutionOn.dist_le_small_time
#print axioms EVIPaper.Sec2.IsEVISolutionOn.dist_le_of_slope
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_sub_le_of_slope
#print axioms EVIPaper.Sec2.IsEVISolutionOn.energy_drop_le
#print axioms EVIPaper.Sec2.ms_expansion

-- Sec2/MS/Regular.lean  (MS Lemma 5.4, Thm 5.5)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.ms_local_estimate
#print axioms EVIPaper.Sec2.prelim_MS_regular

-- Sec2/MS/Apriori.lean  (MS Lemma 5.3 with η = 0, Prop 2.7 as an inequality)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.IsMMStep.toReal_le
#print axioms EVIPaper.Sec2.IsLamConvexAlong.toReal_le
#print axioms EVIPaper.Sec2.le_metricSlope_of_geodesic
#print axioms EVIPaper.Sec2.metricSlope_le_of_eventually_le
#print axioms EVIPaper.Sec2.ms_step_slope_le
#print axioms EVIPaper.Sec2.ms_slope_inequality
#print axioms EVIPaper.Sec2.ms_step_energy
#print axioms EVIPaper.Sec2.ms_step_dist_le_slope
#print axioms EVIPaper.Sec2.ms_step_slope_mono
#print axioms EVIPaper.Sec2.ms_step_dist_mono

-- Sec2/MS/Error.lean  (MS Thm 5.9 with η = 0)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec2.integral_exp_mul_eq
#print axioms EVIPaper.Sec2.integral_exp_mul_le
#print axioms EVIPaper.Sec2.le_integral_exp_mul
#print axioms EVIPaper.Sec2.integral_exp_mul_mono
#print axioms EVIPaper.Sec2.ms_envelope_ge
#print axioms EVIPaper.Sec2.moreauYosida_toReal_le
#print axioms EVIPaper.Sec2.ms_envelope_tendsto
#print axioms EVIPaper.Sec2.ms_discrete_stability
#print axioms EVIPaper.Sec2.ms_error_scalar
#print axioms EVIPaper.Sec2.one_le_pow_mul_exp_neg
#print axioms EVIPaper.Sec2.ms_restart
#print axioms EVIPaper.Sec2.ms_shift_dist
#print axioms EVIPaper.Sec2.ms_error_estimate
#print axioms EVIPaper.Sec2.prelim_eq_MSerror

-- Sec2/MS/Convex.lean: Cor. 3.12 for one observer (added), Cor. 3.12 (now derived from it)  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec2.ms_cor_3_12_observer

-- Sec2/MS: one-step estimates along one geodesic, real forms of the slope bound, second error estimate, flow contraction (added by the consolidation of 2026-11-13)
#print axioms EVIPaper.Sec2.metricSlope_toReal_le
#print axioms EVIPaper.Sec2.tau_mul_metricSlope_sq_le
#print axioms EVIPaper.Sec2.ms_step_slope_toReal_le
#print axioms EVIPaper.Sec2.ms_slope_inequality_along
#print axioms EVIPaper.Sec2.ms_step_energy_along
#print axioms EVIPaper.Sec2.ms_step_dist_le_slope_along
#print axioms EVIPaper.Sec2.ms_step_slope_mono_along
#print axioms EVIPaper.Sec2.prelim_eq_MSslope
#print axioms EVIPaper.Sec2.evi_flow_contraction
#print axioms EVIPaper.Sec2.continuousOn_dist
#print axioms EVIPaper.Sec2.one_le_one_sub_pow_mul_exp_pow

/-! ## Section 3 (`EVIPaper/Sec3/`) — 26 declarations -/

-- Section 3: planar lemma
#print axioms EVIPaper.Sec3.semiconvexOn_of_cosine_midpoints
#print axioms EVIPaper.Sec3.radial_support
#print axioms EVIPaper.Sec3.rightDerivAtOne_le_of_tendsto
#print axioms EVIPaper.Sec3.chord_point
#print axioms EVIPaper.Sec3.endpointInequality_seg_iff
#print axioms EVIPaper.Sec3.endpointInequality_seg_of_convexOn
#print axioms EVIPaper.Sec3.tr_planar

-- Section 3: transfer
#print axioms EVIPaper.Sec3.dist_sectorMap
#print axioms EVIPaper.Sec3.isGeodesic_sectorMap_comp
#print axioms EVIPaper.Sec3.isGeodesic_sectorMap_seg
#print axioms EVIPaper.Sec3.exists_chord
#print axioms EVIPaper.Sec3.segment_point
#print axioms EVIPaper.Sec3.isGeodesicBetween_lift
#print axioms EVIPaper.Sec3.tr_lift_unique
#print axioms EVIPaper.Sec3.tr_T1
#print axioms EVIPaper.Sec3.tr_T1_of_baseDiam
#print axioms EVIPaper.Sec3.tr_T1_HK

-- Section 3: recession, powers
#print axioms EVIPaper.Sec3.increment_le_slopeInf
#print axioms EVIPaper.Sec3.RadialGrowthBound.radialDeriv_le
#print axioms EVIPaper.Sec3.tr_global
#print axioms EVIPaper.Sec3.tr_global_of_baseDiam
#print axioms EVIPaper.Sec3.tr_powers
#print axioms EVIPaper.Sec3.tr_negpowers

-- Section 3: obstructions (scalar)
#print axioms EVIPaper.Sec3.tr_geo_unique.forced_coordinates
#print axioms EVIPaper.Sec3.tr_geo_unique.cos_sq_add_cos_sq_lt_one
#print axioms EVIPaper.Sec3.tr_rigidity.second_coefficient_nonneg_of_curvature_bound

/-! ## Section 4 (`EVIPaper/Sec4/`) — 126 declarations -/

-- Section 4
#print axioms EVIPaper.Sec4.hessForm_eq_Bform
#print axioms EVIPaper.Sec4.det_Bform
#print axioms EVIPaper.Sec4.Bform_nonneg
#print axioms EVIPaper.Sec4.lW_eq
#print axioms EVIPaper.Sec4.convexOn_Nfun_of_hessForm_nonneg
#print axioms EVIPaper.Sec4.antitoneOn_Nfun_of_R
#print axioms EVIPaper.Sec4.ex_reduced_sufficient
#print axioms EVIPaper.Sec4.Bform_sos
#print axioms EVIPaper.Sec4.ex_Kd
#print axioms EVIPaper.Sec4.Nfun_dilation
#print axioms EVIPaper.Sec4.hasDerivAt_dilation
#print axioms EVIPaper.Sec4.hasDerivWithinAt_dilation
#print axioms EVIPaper.Sec4.slopeZero_dilation
#print axioms EVIPaper.Sec4.slopeInf_dilation
#print axioms EVIPaper.Sec4.dilation_mixture_properties
#print axioms EVIPaper.Sec4.Fq_kernel
#print axioms EVIPaper.Sec4.ex_kernel
#print axioms EVIPaper.Sec4.dilation_kernel
#print axioms EVIPaper.Sec4.ex_bernstein
#print axioms EVIPaper.Sec4.tr_consequences
#print axioms EVIPaper.Sec4.ex_reduced_consequences
#print axioms EVIPaper.Sec4.ex_Kd_consequences
#print axioms EVIPaper.Sec4.Tq_nonneg_of_Qq_pos
#print axioms EVIPaper.Sec4.measurable_dilation_kernel
#print axioms EVIPaper.Sec4.convexOn_kernel
#print axioms EVIPaper.Sec4.slope_bounds
#print axioms EVIPaper.Sec4.bernstein_eq
#print axioms EVIPaper.Sec4.isEnergyDensity_bernstein
#print axioms EVIPaper.Sec4.slopeZero_bernstein
#print axioms EVIPaper.Sec4.slopeInf_bernstein
#print axioms EVIPaper.Sec4.hasDerivAt_bernstein
#print axioms EVIPaper.Sec4.continuousOn_bernsteinSlope
#print axioms EVIPaper.Sec4.hasDerivWithinAt_bernstein
#print axioms EVIPaper.Sec4.contDiffOn_bernstein
#print axioms EVIPaper.Sec4.derivWithin_bernstein_bounds
#print axioms EVIPaper.Sec4.deriv_bernstein_bounds
#print axioms EVIPaper.Sec4.hasDerivWithinAt_bernstein_zero
#print axioms EVIPaper.Sec4.tendsto_deriv_bernstein_atTop
#print axioms EVIPaper.Sec4.bernsteinProfile_eq
#print axioms EVIPaper.Sec4.hasDerivWithinAt_bernsteinProfile_zero
#print axioms EVIPaper.Sec4.bernstein_eq_profile
#print axioms EVIPaper.Sec4.slopeZero_bernstein_eq_neg_profile_deriv
#print axioms EVIPaper.Sec4.lmsCondition_bernstein
#print axioms EVIPaper.Sec4.ex_bernstein_consequences
#print axioms EVIPaper.Sec4.hasDerivAt_Eof
#print axioms EVIPaper.Sec4.hasDerivAt_E1of
#print axioms EVIPaper.Sec4.Eof_eq_pow
#print axioms EVIPaper.Sec4.Qq_ofG
#print axioms EVIPaper.Sec4.Fq_ofG
#print axioms EVIPaper.Sec4.ex_Cd
#print axioms EVIPaper.Sec4.ex_d2

-- ReducedConverse: Proposition `ex:reduced`, both directions  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.second_deriv_nonneg_of_convexOn
#print axioms EVIPaper.Sec4.convexOn_Ioi_iff_second_deriv_nonneg
#print axioms EVIPaper.Sec4.quad_nonneg_iff
#print axioms EVIPaper.Sec4.Bform_nonneg_iff
#print axioms EVIPaper.Sec4.hessForm_nonneg_iff
#print axioms EVIPaper.Sec4.hessForm_zero_one
#print axioms EVIPaper.Sec4.lW_nonneg_of_convexOn
#print axioms EVIPaper.Sec4.hessForm_nonneg_of_convexOn
#print axioms EVIPaper.Sec4.tr_F2
#print axioms EVIPaper.Sec4.Rq_nonneg_of_antitoneOn
#print axioms EVIPaper.Sec4.ex_reduced_a_iff
#print axioms EVIPaper.Sec4.ex_reduced_b_iff
#print axioms EVIPaper.Sec4.ex_reduced_b_iff_three
#print axioms EVIPaper.Sec4.ex_reduced_iff
#print axioms EVIPaper.Sec4.Rq_nonneg_of_convexOn
#print axioms EVIPaper.Sec4.Aq_nonneg_of_convexOn
#print axioms EVIPaper.Sec4.ex_reduced_iff_of_convex
#print axioms EVIPaper.Sec4.ex_reduced_linear

-- ReducedConverse: `ex:Cd`, `ex:d2`  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.ex_Cd_necessary
#print axioms EVIPaper.Sec4.ex_Cd_iff
#print axioms EVIPaper.Sec4.ex_d2_necessary
#print axioms EVIPaper.Sec4.ex_d2_iff
#print axioms EVIPaper.Sec4.hasDerivAt_Gof2
#print axioms EVIPaper.Sec4.hasDerivAt_G1of2
#print axioms EVIPaper.Sec4.Eof_Gof2
#print axioms EVIPaper.Sec4.ex_d2_iff_density

-- NegativePowers: `tr:eq-qrange`, Step 6 of `tr:rigidity`  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.Bform_negPow
#print axioms EVIPaper.Sec4.Bform_negPow_one
#print axioms EVIPaper.Sec4.powerForm_det
#print axioms EVIPaper.Sec4.powerForm_nonneg_iff
#print axioms EVIPaper.Sec4.tr_rigidity_step6
#print axioms EVIPaper.Sec4.lmsCondition_negPow_iff
#print axioms EVIPaper.Sec4.tr_eq_qrange
#print axioms EVIPaper.Sec4.not_lmsCondition_negPow
#print axioms EVIPaper.Sec4.tr_negpowers_zero

-- Slopes  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.slopeZero_eq_of_tendsto
#print axioms EVIPaper.Sec4.slopeInf_eq_of_tendsto
#print axioms EVIPaper.Sec4.slopeZero_eq_of_hasDerivAt

-- ShiftedPowers: `ex:shifted`, `ex:counter`  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.shR_pos
#print axioms EVIPaper.Sec4.shA_gt_mul_shR
#print axioms EVIPaper.Sec4.shR_le_half
#print axioms EVIPaper.Sec4.ex_eq_shiftF
#print axioms EVIPaper.Sec4.lmsCondition_shifted_of_bracket
#print axioms EVIPaper.Sec4.Lstar_eq_iff
#print axioms EVIPaper.Sec4.qd_values
#print axioms EVIPaper.Sec4.one_le_qd
#print axioms EVIPaper.Sec4.ex_shifted_a
#print axioms EVIPaper.Sec4.ex_shifted_b
#print axioms EVIPaper.Sec4.ex_shifted_two_half
#print axioms EVIPaper.Sec4.detRem_nonneg
#print axioms EVIPaper.Sec4.ex_shifted_c
#print axioms EVIPaper.Sec4.isEnergyDensity_shifted
#print axioms EVIPaper.Sec4.slopeZero_shifted
#print axioms EVIPaper.Sec4.slopeInf_shifted
#print axioms EVIPaper.Sec4.ex_shifted_consequences
#print axioms EVIPaper.Sec4.ex_shifted_a_consequences
#print axioms EVIPaper.Sec4.ex_shifted_b_consequences
#print axioms EVIPaper.Sec4.ex_shifted_c_consequences
#print axioms EVIPaper.Sec4.ex_counter_formula
#print axioms EVIPaper.Sec4.ex_counter_neg
#print axioms EVIPaper.Sec4.continuous_Fq_shifted
#print axioms EVIPaper.Sec4.ex_counter
#print axioms EVIPaper.Sec4.ex_counter_tendsto
#print axioms EVIPaper.Sec4.ex_counter_all
#print axioms EVIPaper.Sec4.ex_counter_boundary

-- OneDim: `ex:d1`  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.lmsCondition_one
#print axioms EVIPaper.Sec4.ex_d1_sqrt
#print axioms EVIPaper.Sec4.isEnergyDensity_sqE
#print axioms EVIPaper.Sec4.slopeZero_sqE
#print axioms EVIPaper.Sec4.slopeInf_sqE
#print axioms EVIPaper.Sec4.ex_d1_arctan
#print axioms EVIPaper.Sec4.isEnergyDensity_arcE
#print axioms EVIPaper.Sec4.slopeZero_arcE
#print axioms EVIPaper.Sec4.slopeInf_arcE
#print axioms EVIPaper.Sec4.ex_d1_arctan_consequences
#print axioms EVIPaper.Sec4.ex_d1_sqrt_consequences

-- Composites: kernel, `ex:Cd`, `ex:d2`, `ex:mixture`  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.isEnergyDensity_kernel
#print axioms EVIPaper.Sec4.slopeZero_kernel
#print axioms EVIPaper.Sec4.slopeInf_kernel
#print axioms EVIPaper.Sec4.ex_kernel_consequences
#print axioms EVIPaper.Sec4.ex_Cd_consequences
#print axioms EVIPaper.Sec4.ex_d2_consequences
#print axioms EVIPaper.Sec4.slopeZero_mixture_ge
#print axioms EVIPaper.Sec4.slopeInf_mixture_le
#print axioms EVIPaper.Sec4.ex_mixture
#print axioms EVIPaper.Sec4.ex_mixture_consequences
#print axioms EVIPaper.Sec4.aestronglyMeasurable_dilation
#print axioms EVIPaper.Sec4.ex_mixture_paper
#print axioms EVIPaper.Sec4.ex_eq_dF
#print axioms EVIPaper.Sec4.ex_rem_Kd
#print axioms EVIPaper.Sec4.ex_rem_Kd_four

-- ShiftedPowers: Remark `ex:rem-shifted`(a)  (from the former AxiomAuditSec4b.lean)
#print axioms EVIPaper.Sec4.Qq_shifted
#print axioms EVIPaper.Sec4.ex_rem_shifted_a

/-! ## Section 5 (`EVIPaper/Sec5/`) — 122 declarations -/

-- Section 5: angles and the derivative of the squared distance (`cp:ss-geom`)
#print axioms EVIPaper.Sec5.abs_Theta_le
#print axioms EVIPaper.Sec5.upProd_comm
#print axioms EVIPaper.Sec5.abs_upProd_le
#print axioms EVIPaper.Sec5.DeltaSq_nonneg
#print axioms EVIPaper.Sec5.upProd_eq_cos_upAngle
#print axioms EVIPaper.Sec5.cp_firstvar_eventually
#print axioms EVIPaper.Sec5.cp_firstvar
#print axioms EVIPaper.Sec5.cs_planar
#print axioms EVIPaper.Sec5.cp_CS
#print axioms EVIPaper.Sec5.cp_deriv0_secant
#print axioms EVIPaper.Sec5.cp_deriv_secant
#print axioms EVIPaper.Sec5.cp_deriv0
#print axioms EVIPaper.Sec5.cp_deriv
#print axioms EVIPaper.Sec5.GeomHyp.deriv_secant
#print axioms EVIPaper.Sec5.GeomHyp.deriv
#print axioms EVIPaper.Sec5.sqDist_absolutelyContinuous
#print axioms EVIPaper.Sec5.GeomHyp.toDerivGeomHyp
#print axioms EVIPaper.Sec5.DerivGeomHyp.deriv_secant

-- Section 5: the scheme (`cp:ss-error`)
#print axioms EVIPaper.Sec5.paper_integral_error
#print axioms EVIPaper.Sec5.weighted_integral_error_le
#print axioms EVIPaper.Sec5.ex_error_scalar
#print axioms EVIPaper.Sec5.cp_S1
#print axioms EVIPaper.Sec5.IsAdmissible.reverse
#print axioms EVIPaper.Sec5.IsAdmissible.restrict
#print axioms EVIPaper.Sec5.cp_euler_dir
#print axioms EVIPaper.Sec5.cp_euler_slope
#print axioms EVIPaper.Sec5.cp_euler_energy
#print axioms EVIPaper.Sec5.cp_euler_slope_step
#print axioms EVIPaper.Sec5.Standing.cp_euler_d1
#print axioms EVIPaper.Sec5.Standing.cp_euler_d2
#print axioms EVIPaper.Sec5.Standing.cp_euler_d3
#print axioms EVIPaper.Sec5.Standing.cp_eq_incr_slope
#print axioms EVIPaper.Sec5.Standing.cp_eq_incr_dist
#print axioms EVIPaper.Sec5.Standing.cp_eq_telescope
#print axioms EVIPaper.Sec5.Standing.cp_error
#print axioms EVIPaper.Sec5.Standing.cp_eq_phiu
#print axioms EVIPaper.Sec5.Standing.cp_approxEVI_cell
#print axioms EVIPaper.Sec5.Standing.cp_approxEVI
#print axioms EVIPaper.Sec5.Standing.exists_admInterp
#print axioms EVIPaper.Sec5.ExError.isMMScheme_U
#print axioms EVIPaper.Sec5.ExError.metricSlope_U_zero
#print axioms EVIPaper.Sec5.ExError.Dseq_eq_zero
#print axioms EVIPaper.Sec5.ExError.cp_ex_error

-- Section 5: the abstract generation theorem (`cp:ss-abstract`)
-- codex: the Dini, Grönwall and Fatou exports in Sec5.Comparison are audited under Sec2.
#print axioms EVIPaper.Sec5.pair_dini
#print axioms EVIPaper.Sec5.cauchy_estimate
#print axioms EVIPaper.Sec5.integrated_approxEVI
#print axioms EVIPaper.Sec5.Family.dist_sq_le
#print axioms EVIPaper.Sec5.Family.energy_le
#print axioms EVIPaper.Sec5.Family.evi_regular
#print axioms EVIPaper.Sec5.Horizon.exists_scheme
#print axioms EVIPaper.Sec5.Regular.exists_diag
#print axioms EVIPaper.Sec5.Diag.exists_limit
#print axioms EVIPaper.Sec5.LimitData.evi_dom
#print axioms EVIPaper.Sec5.LimitData.isEVISolution
#print axioms EVIPaper.Sec5.LimitData.convergence
#print axioms EVIPaper.Sec5.cp_abstract_step12
#print axioms EVIPaper.Sec5.cp_abstract_schemes_exist
#print axioms EVIPaper.Sec5.cp_abstract
#print axioms EVIPaper.Sec5.MSContraction.unique
#print axioms EVIPaper.Sec5.MSContraction.flow
#print axioms EVIPaper.Sec5.cp_strong
#print axioms EVIPaper.Sec5.cp_strong_univ
#print axioms EVIPaper.Sec5.cp_strong_of_abstract

-- Section 5: compact domains relative to the measure-level interface (`cp:ss-verify`, `cp:ss-main`)
#print axioms EVIPaper.Sec5.MeasureInterface.cp_invariance
#print axioms EVIPaper.Sec5.MeasureInterface.cp_main
#print axioms EVIPaper.Sec5.MeasureInterface.cp_weakstrong
#print axioms EVIPaper.Sec5.MeasureInterface.exists_scheme
#print axioms EVIPaper.Sec5.MeasureInterface.cp_main_envelope
#print axioms EVIPaper.Sec5.cp_main_error
#print axioms EVIPaper.Sec5.cp_main_HK
#print axioms EVIPaper.Sec5.cp_main_SHK

-- Sec5/MSDischarge.lean  (the interfaces of Sec5/Generation.lean are theorems)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec5.msContraction
#print axioms EVIPaper.Sec5.msUnique
#print axioms EVIPaper.Sec5.msCor312
#print axioms EVIPaper.Sec5.msCor38
#print axioms EVIPaper.Sec5.msThm310
#print axioms EVIPaper.Sec5.msErrorEstimate
#print axioms EVIPaper.Sec5.cp_abstract'
#print axioms EVIPaper.Sec5.cp_strong'
#print axioms EVIPaper.Sec5.cp_strong_univ'
#print axioms EVIPaper.Sec5.cp_strong_of_abstract'
#print axioms EVIPaper.Sec5.MeasureInterface.cp_main'
#print axioms EVIPaper.Sec5.MeasureInterface.cp_weakstrong'
#print axioms EVIPaper.Sec5.cp_main_error'
#print axioms EVIPaper.Sec5.prelim_MS_error_slope
#print axioms EVIPaper.Sec5.MeasureInterface.cp_main_slope'
#print axioms EVIPaper.Sec5.cp_main_HK'
#print axioms EVIPaper.Sec5.cp_main_SHK'

-- Sec5/MSCounterexamples.lean  (why `NeverBot` and lower semicontinuity are needed)  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec5.MSCounterexamples.old_msCor312_false
#print axioms EVIPaper.Sec5.MSCounterexamples.old_msThm310_false
#print axioms EVIPaper.Sec5.MSCounterexamples.old_msErrorEstimate_false

-- Sec5: the convexity hypothesis localised to a set  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec5.isConvexitySet_dom
#print axioms EVIPaper.Sec5.cp_euler_slope_on
#print axioms EVIPaper.Sec5.cp_euler_energy_on
#print axioms EVIPaper.Sec5.Standing.toOn
#print axioms EVIPaper.Sec5.StandingOn.cp_euler_d2
#print axioms EVIPaper.Sec5.StandingOn.cp_eq_incr_slope
#print axioms EVIPaper.Sec5.StandingOn.cp_eq_incr_dist
#print axioms EVIPaper.Sec5.StandingOn.interp_mem
#print axioms EVIPaper.Sec5.StandingOn.cp_eq_telescope
#print axioms EVIPaper.Sec5.StandingOn.cp_error
#print axioms EVIPaper.Sec5.StandingOn.cp_eq_phiu
#print axioms EVIPaper.Sec5.StandingOn.cell_estimate
#print axioms EVIPaper.Sec5.StandingOn.cp_approxEVI_cell
#print axioms EVIPaper.Sec5.StandingOn.cp_approxEVI
#print axioms EVIPaper.Sec5.StandingOn.exists_admInterp
#print axioms EVIPaper.Sec5.slope_lower
#print axioms EVIPaper.Sec5.LimitData.isEVISolutionOn
#print axioms EVIPaper.Sec5.AbstractHyp.regular_on
#print axioms EVIPaper.Sec5.cp_abstract_step12_on
#print axioms EVIPaper.Sec5.cp_abstract_schemes_exist_on
#print axioms EVIPaper.Sec5.MeasureInterface.cp_invariance_of_cset

-- Section 5: names derived from Section 2 by the consolidation of 2026-11-13
#print axioms EVIPaper.Sec5.mmStep_toReal_le
#print axioms EVIPaper.Sec5.le_metricSlope_of_curve
#print axioms EVIPaper.Sec5.metricSlope_le_of_eventually
#print axioms EVIPaper.Sec5.IsAdmissible.toReal_le
#print axioms EVIPaper.Sec5.StandingOn.cp_euler_d1
#print axioms EVIPaper.Sec5.StandingOn.cp_euler_d3
#print axioms EVIPaper.Sec5.StandingOn.one_le_pow_mul_exp
#print axioms EVIPaper.Sec5.continuousOn_dist_curves
#print axioms EVIPaper.Sec5.exists_scheme_of_invariant
#print axioms EVIPaper.Sec5.MSContraction.dist_le

/-! ## Section 6 (`EVIPaper/Sec6/`) — 61 declarations -/

-- Section 6: comparison with truncated observers (`hk:comparison`)
#print axioms EVIPaper.Sec6.young_shift
#print axioms EVIPaper.Sec6.comparison_step
#print axioms EVIPaper.Sec6.recurrence_sum
#print axioms EVIPaper.Sec6.comparison_total
#print axioms EVIPaper.Sec6.hk_comparison
#print axioms EVIPaper.Sec6.rate_choice
#print axioms EVIPaper.Sec6.hk_comparison_rate

-- Section 6: restricted functionals and limits of EVI solutions
#print axioms EVIPaper.Sec6.isEVISolutionOn_of_restrictTo
#print axioms EVIPaper.Sec6.lowerSemicontinuous_restrictTo
#print axioms EVIPaper.Sec6.restrictedFlow_expEVI
#print axioms EVIPaper.Sec6.restrictedFlow_energy_mono
#print axioms EVIPaper.Sec6.isEVIFlow_dist_le
#print axioms EVIPaper.Sec6.exists_lower_on_curve
#print axioms EVIPaper.Sec6.intervalIntegrable_energy
#print axioms EVIPaper.Sec6.eviInequality_of_tendsto_curves
#print axioms EVIPaper.Sec6.eviInequality_of_tendsto_observers

-- Section 6: the exhaustion argument (`hk:cauchy`, `hk:main`)
#print axioms EVIPaper.Sec6.Exhaustion.tendsto_energy_P
#print axioms EVIPaper.Sec6.Exhaustion.cauchy
#print axioms EVIPaper.Sec6.Exhaustion.tendsto_limitCurve
#print axioms EVIPaper.Sec6.Exhaustion.limitCurve_rate
#print axioms EVIPaper.Sec6.Exhaustion.limitCurve_energy
#print axioms EVIPaper.Sec6.Exhaustion.limitCurve_continuousOn
#print axioms EVIPaper.Sec6.Exhaustion.limitCurve_evi_core
#print axioms EVIPaper.Sec6.Exhaustion.limitCurve_isEVISolution
#print axioms EVIPaper.Sec6.Exhaustion.closure_dom_subset
#print axioms EVIPaper.Sec6.Exhaustion.main
#print axioms EVIPaper.Sec6.HKExhaustion.toExhaustion
#print axioms EVIPaper.Sec6.hk_main
#print axioms EVIPaper.Sec6.hk_cauchy

-- Section 6: growth bound and tightness (`hk:growth`, `hk:tight`)
#print axioms EVIPaper.Sec6.growth_scalar
#print axioms EVIPaper.Sec6.ae_le_of_forall_setIntegral
#print axioms EVIPaper.Sec6.hk_growth
#print axioms EVIPaper.Sec6.hk_growth_mass
#print axioms EVIPaper.Sec6.growth_pow_le
#print axioms EVIPaper.Sec6.mass_iterate
#print axioms EVIPaper.Sec6.hk_eq_action
#print axioms EVIPaper.Sec6.transport_cost_ge
#print axioms EVIPaper.Sec6.hk_eq_onestep_scalar
#print axioms EVIPaper.Sec6.hk_eq_cutoff_scalar
#print axioms EVIPaper.Sec6.hk_eq_cutoff
#print axioms EVIPaper.Sec6.hk_eq_tail_scalar
#print axioms EVIPaper.Sec6.hk_eq_KD

-- Section 6: minimisers and the scheme (`hk:minimiser`, `hk:mm`)
#print axioms EVIPaper.Sec6.hk_minimiser_coercive
#print axioms EVIPaper.Sec6.hk_minimiser_mass_bound
#print axioms EVIPaper.Sec6.hk_eq_cutJ
#print axioms EVIPaper.Sec6.hk_minimiser_far
#print axioms EVIPaper.Sec6.far_limsup
#print axioms EVIPaper.Sec6.hk_minimiser
#print axioms EVIPaper.Sec6.hk_exists_scheme
#print axioms EVIPaper.Sec6.sigma_scale_pos
#print axioms EVIPaper.Sec6.hk_moreauYosida_ge
#print axioms EVIPaper.Sec6.hk_envelope_tendsto
#print axioms EVIPaper.Sec6.mm_rate_of_envelope_bound
#print axioms EVIPaper.Sec6.hk_mm

-- users of `MSErrorEstimate`, with and without the hypothesis  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec6.mm_rate_of_envelope_bound'
#print axioms EVIPaper.Sec6.hk_mm'

-- Section 6: truncations and limits of families with a Cauchy rate (shared by `Exhaustion` and Section 8 `SubExhaustion`)
#print axioms EVIPaper.Sec6.dist_le_abs_mul_sqrt
#print axioms EVIPaper.Sec6.tendsto_of_dist_le_abs_mul_sqrt
#print axioms EVIPaper.Sec6.tendsto_limUnder_of_cauchy_rate
#print axioms EVIPaper.Sec6.dist_limUnder_le_of_cauchy_rate
#print axioms EVIPaper.Sec6.exists_approx_of_rate

/-! ## Section 7 (`EVIPaper/Sec7/`) — 29 declarations -/

-- Section 7: energy comparison and growth bound (`shk:energy`, `shk:eq-G`, `shk:growth`)
#print axioms EVIPaper.Sec7.shk_energy_pointwise
#print axioms EVIPaper.Sec7.shk_eq_energy
#print axioms EVIPaper.Sec7.shk_eq_G
#print axioms EVIPaper.Sec7.shk_step_short
#print axioms EVIPaper.Sec7.hasDerivAt_Gam
#print axioms EVIPaper.Sec7.Gam_first_order
#print axioms EVIPaper.Sec7.shk_eq_Gamma
#print axioms EVIPaper.Sec7.shk_growth_first_order
#print axioms EVIPaper.Sec7.shk_growth
#print axioms EVIPaper.Sec7.shk_growth_bound
#print axioms EVIPaper.Sec7.shk_G2_scalar

-- Section 7: normalised far cut and minimisers (`shk:farcut`, `shk:minimiser`)
#print axioms EVIPaper.Sec7.shk_eq_farcut
-- codex: sharp spherical far cut and the counterexamples on the real line.
#print axioms EVIPaper.farCut_preimage_ball_separated
#print axioms EVIPaper.Sec7.farcut_cos_gain
#print axioms EVIPaper.Sec7.SharpFarCut.weighted_affinity_bounds
#print axioms EVIPaper.Sec7.SharpFarCut.squared_distance_gain
#print axioms EVIPaper.Sec7.SharpFarCut.strict_decrease_iff
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball
#print axioms EVIPaper.Sec7.SharpFarCut.sharp_family
#print axioms EVIPaper.Sec7.SharpFarCut.sharp_ratio_tends_to_two
#print axioms EVIPaper.Sec7.SharpFarCut.rawPair_mass
#print axioms EVIPaper.Sec7.SharpFarCut.two_site_affinity
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_sharp
#print axioms EVIPaper.Sec7.fargain_scalar
#print axioms EVIPaper.Sec7.shk_eq_fargain
#print axioms EVIPaper.Sec7.shk_minimiser_a_lt_one
#print axioms EVIPaper.Sec7.shk_minimiser_caseA
#print axioms EVIPaper.Sec7.shk_minimiser_caseB

-- Section 7: exhaustion and the scheme (`shk:tight`, `shk:cauchy`, `shk:main`, `shk:mm`)
#print axioms EVIPaper.Sec7.SHKExhaustion.trunc_dist
#print axioms EVIPaper.Sec7.SHKExhaustion.toExhaustion
#print axioms EVIPaper.Sec7.shk_cauchy
#print axioms EVIPaper.Sec7.shk_main
#print axioms EVIPaper.Sec7.shk_growth_pow_le
#print axioms EVIPaper.Sec7.shk_eq_action
#print axioms EVIPaper.Sec7.shk_eq_mt
#print axioms EVIPaper.Sec7.shk_envelope_bounds
#print axioms EVIPaper.Sec7.shk_envelope_tendsto
#print axioms EVIPaper.Sec7.shk_mm

-- users of `MSErrorEstimate`, with and without the hypothesis  (from the former AxiomAuditMS.lean)
#print axioms EVIPaper.Sec7.shk_mm'

-- Section 7: (G2) with a varying constant
#print axioms EVIPaper.Sec7.shk_G2_scalar_of_tendsto

/-! ## Section 8 (`EVIPaper/Sec8/`) — 80 declarations -/

-- Sec8/Sublevel.lean  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec8.SL.semiconvexOnSublevels
#print axioms EVIPaper.Sec8.SL.endpointInequality
#print axioms EVIPaper.Sec8.intervalIntegrable_energy_of_mem
#print axioms EVIPaper.Sec8.eviInequality_zero_of_pos
#print axioms EVIPaper.Sec8.isBaseSolution_of_isEVISolution
#print axioms EVIPaper.Sec8.IsBaseSolution.isEVISolution
#print axioms EVIPaper.Sec8.IsBaseSolution.isEVISolution_subtype
#print axioms EVIPaper.Sec8.IsBaseSolution.dini
#print axioms EVIPaper.Sec8.IsBaseSolution.expEVI
#print axioms EVIPaper.Sec8.IsBaseSolution.energy_antitone
#print axioms EVIPaper.Sec8.IsBaseSolution.dist_le
#print axioms EVIPaper.Sec8.IsBaseSolution.eq_of_init
#print axioms EVIPaper.Sec8.IsBaseSolution.mono_lam
#print axioms EVIPaper.Sec8.IsBaseSolution.shift
#print axioms EVIPaper.Sec8.sub_restrict
#print axioms EVIPaper.Sec8.IsSublevelSolution.isBaseSolution
#print axioms EVIPaper.Sec8.IsSublevelSolution.dist_le
#print axioms EVIPaper.Sec8.IsSublevelSolution.energy_antitone

-- Sec8/Generation.lean  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec8.SL.weaklyConvexOn
#print axioms EVIPaper.Sec8.SL.isConvexitySet
#print axioms EVIPaper.Sec8.Lam_le
#print axioms EVIPaper.Sec8.Lam_antitone
#print axioms EVIPaper.Sec8.regular_data
#print axioms EVIPaper.Sec8.sub_abstract_schemes_exist
#print axioms EVIPaper.Sec8.finite_energy_of_core
#print axioms EVIPaper.Sec8.finite_energy_data
#print axioms EVIPaper.Sec8.restore_constant
#print axioms EVIPaper.Sec8.exists_sublevelSolution_of_base
#print axioms EVIPaper.Sec8.sub_flow_of_solutions
#print axioms EVIPaper.Sec8.exists_sublevelSolution
#print axioms EVIPaper.Sec8.sub_abstract

-- Sec8/Scheme.lean  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec8.metricSlope_restrictTo_le
#print axioms EVIPaper.Sec8.sub_step_slope
#print axioms EVIPaper.Sec8.sub_step_energy
#print axioms EVIPaper.Sec8.sub_eq_sum
#print axioms EVIPaper.Sec8.scheme_dist_le
#print axioms EVIPaper.Sec8.exists_small_step
#print axioms EVIPaper.Sec8.rate_scalar
#print axioms EVIPaper.Sec8.sub_mm
#print axioms EVIPaper.Sec8.geodesicInterpolant_dist_le
#print axioms EVIPaper.Sec8.sub_mm_geodesic

-- Sec8/Powers.lean  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec8.powerE_scale
#print axioms EVIPaper.Sec8.powerE_le_mul_deriv
#print axioms EVIPaper.Sec8.sub_eq_Mbound
#print axioms EVIPaper.Sec8.rpow_tangent
#print axioms EVIPaper.Sec8.powerE_increment
#print axioms EVIPaper.Sec8.powerE_increment_le
#print axioms EVIPaper.Sec8.sub_growth_energy
#print axioms EVIPaper.Sec8.rpow_le_add
#print axioms EVIPaper.Sec8.tendsto_powerE'_div
#print axioms EVIPaper.Sec8.cut_factor_le
#print axioms EVIPaper.Sec8.sub_eq_cut
#print axioms EVIPaper.Sec8.sub_eq_cut_integral
#print axioms EVIPaper.Sec8.sl_of_tr_powers
#print axioms EVIPaper.Sec8.sub_resolvent_bounds
#print axioms EVIPaper.Sec8.sub_resolvent_step
#print axioms EVIPaper.Sec8.sub_resolvent_I
#print axioms EVIPaper.Sec8.sub_resolvent_a_le
#print axioms EVIPaper.Sec8.sub_resolvent_far
#print axioms EVIPaper.Sec8.sub_resolvent_a_lt_one
#print axioms EVIPaper.Sec8.sub_resolvent_beta
#print axioms EVIPaper.Sec8.sub_resolvent_caseA
#print axioms EVIPaper.Sec8.sub_resolvent_caseB
#print axioms EVIPaper.Sec8.sub_resolvent_tight
#print axioms EVIPaper.Sec8.sub_exists_scheme
#print axioms EVIPaper.Sec8.sub_G1
#print axioms EVIPaper.Sec8.sub_G2_scalar
#print axioms EVIPaper.Sec8.sub_G2

-- Sec8/Main.lean  (from the former AxiomAuditSec8.lean)
#print axioms EVIPaper.Sec8.sub_mm_flow
#print axioms EVIPaper.Sec8.sub_invariance
#print axioms EVIPaper.Sec8.sub_powers_compact
#print axioms EVIPaper.Sec8.PowerSphere.sl
#print axioms EVIPaper.Sec8.SubExhaustion.traj_expEVI
#print axioms EVIPaper.Sec8.SubExhaustion.tendsto_energy_P
#print axioms EVIPaper.Sec8.SubExhaustion.cauchy
#print axioms EVIPaper.Sec8.SubExhaustion.limitCurve_rate
#print axioms EVIPaper.Sec8.SubExhaustion.limitCurve_evi_core
#print axioms EVIPaper.Sec8.SubExhaustion.limitCurve_base
#print axioms EVIPaper.Sec8.SubExhaustion.main
#print axioms EVIPaper.Sec8.sub_powers_unbdd

/- Concrete foundation checkpoint: codex, 2026-11-18. -/
#print axioms EVIPaper.HKMeasure.equiv
#print axioms EVIPaper.SHKMeasure.equiv
#print axioms EVIPaper.SHKMeasure.toHKMeasure
#print axioms EVIPaper.PhysicalCone.measurableEquiv
#print axioms EVIPaper.PhysicalCone.costSq
#print axioms EVIPaper.PhysicalCone.cost
#print axioms EVIPaper.PhysicalCone.radius_nonneg
#print axioms EVIPaper.PhysicalCone.embedding_positive
#print axioms EVIPaper.PhysicalCone.measurable_unitLift
#print axioms EVIPaper.PhysicalCone.measurable_radius
#print axioms EVIPaper.PhysicalCone.costSq_nonneg
#print axioms EVIPaper.PhysicalCone.cost_ne_top
#print axioms EVIPaper.PhysicalCone.cost_toReal
#print axioms EVIPaper.PhysicalCone.costSq_comm
#print axioms EVIPaper.PhysicalCone.measurable_costSq
#print axioms EVIPaper.PhysicalCone.measurable_cost
#print axioms EVIPaper.homogeneousMarginal
#print axioms EVIPaper.homogeneousMarginalAt
#print axioms EVIPaper.AdmissiblePlan
#print axioms EVIPaper.conePlanCost
#print axioms EVIPaper.hkCostInf
#print axioms EVIPaper.homogeneousMarginal_zero
#print axioms EVIPaper.homogeneousMarginal_add
#print axioms EVIPaper.homogeneousMarginal_apex
#print axioms EVIPaper.homogeneousMarginal_unitLift
#print axioms EVIPaper.apexSplitPlan
#print axioms EVIPaper.apexSplitPlan_admissible
#print axioms EVIPaper.admissiblePlan_nonempty
#print axioms EVIPaper.apexSplitPlan_cost_le
#print axioms EVIPaper.hkCostInf_le_mass_add
#print axioms EVIPaper.hkCostInf_ne_top
#print axioms EVIPaper.hkDistance
#print axioms EVIPaper.hkDistance_nonneg
#print axioms EVIPaper.hkDistance_sq
#print axioms EVIPaper.measureDensity
#print axioms EVIPaper.energyPositive
#print axioms EVIPaper.energyNegative
#print axioms EVIPaper.singularMass
#print axioms EVIPaper.relaxedEnergy
#print axioms EVIPaper.measureDensity_measurable
#print axioms EVIPaper.measureDensity_nonneg
#print axioms EVIPaper.measureDensity_ae
#print axioms EVIPaper.measureDensity_decomposition
#print axioms EVIPaper.singularMass_ne_top
#print axioms EVIPaper.relaxedEnergy_ne_bot
#print axioms EVIPaper.relaxedEnergy_of_singularMass_zero

/- Named topology correction after claude review: codex, 2026-11-18. -/
#print axioms EVIPaper.HKMeasure.narrowTopology
#print axioms EVIPaper.SHKMeasure.narrowTopology

/- G2 concrete metric and energy measurability: codex, 2026-11-18. -/
#print axioms EVIPaper.PhysicalCone.angularDist
#print axioms EVIPaper.PhysicalCone.angularDist_nonneg
#print axioms EVIPaper.PhysicalCone.angularDist_sq
#print axioms EVIPaper.PhysicalCone.angularDist_mono
#print axioms EVIPaper.PhysicalCone.angularDist_triangle
#print axioms EVIPaper.PhysicalCone.coneDist
#print axioms EVIPaper.PhysicalCone.coneDist_nonneg
#print axioms EVIPaper.PhysicalCone.coneDist_sq
#print axioms EVIPaper.PhysicalCone.coneDist_apex_left
#print axioms EVIPaper.PhysicalCone.coneDist_apex_right
#print axioms EVIPaper.PhysicalCone.coneDist_comm
#print axioms EVIPaper.PhysicalCone.coneDist_self
#print axioms EVIPaper.PhysicalCone.baseWithDefault
#print axioms EVIPaper.PhysicalCone.coneDist_eq_angularDist
#print axioms EVIPaper.PhysicalCone.truncated_angle_triangle
#print axioms EVIPaper.PhysicalCone.coneDist_triangle_of_base
#print axioms EVIPaper.PhysicalCone.coneDist_triangle
#print axioms EVIPaper.PhysicalCone.eq_of_coneDist_eq_zero
#print axioms EVIPaper.PhysicalCone.dist_eq_coneDist
#print axioms EVIPaper.PhysicalCone.dist_sq
#print axioms EVIPaper.PhysicalCone.dist_apex_left
#print axioms EVIPaper.PhysicalCone.dist_apex_right
#print axioms EVIPaper.PhysicalCone.cost_eq_ofReal_dist_sq
#print axioms EVIPaper.PhysicalCone.dist_positive_of_pi_le
#print axioms EVIPaper.PhysicalCone.dist_positive_same_base
#print axioms EVIPaper.PhysicalCone.continuous_radius
#print axioms EVIPaper.energyDensity_measurable

/- G11 topology/Borel and G2 completeness: codex, 2026-11-18. -/
#print axioms EVIPaper.PhysicalCone.positive_injective
#print axioms EVIPaper.PhysicalCone.radius_eq_zero_iff
#print axioms EVIPaper.PhysicalCone.range_positive
#print axioms EVIPaper.PhysicalCone.dist_positive_lower
#print axioms EVIPaper.PhysicalCone.dist_positive_upper
#print axioms EVIPaper.PhysicalCone.base_dist_lt_of_dist_positive_lt
#print axioms EVIPaper.PhysicalCone.continuous_positive
#print axioms EVIPaper.PhysicalCone.isOpenEmbedding_positive
#print axioms EVIPaper.PhysicalCone.continuous_sum_chart
#print axioms EVIPaper.PhysicalCone.instSecondCountableTopology
#print axioms EVIPaper.PhysicalCone.instBorelSpace
#print axioms EVIPaper.PhysicalCone.lipschitzWith_radius
#print axioms EVIPaper.PhysicalCone.instCompleteSpace

/- M1 finite-plan algebra and narrow topology: codex, 2026-11-18. -/
#print axioms EVIPaper.FiniteMeasureOps.pointMass
#print axioms EVIPaper.FiniteMeasureOps.map_map
#print axioms EVIPaper.FiniteMeasureOps.map_id
#print axioms EVIPaper.FiniteMeasureOps.mass_map
#print axioms EVIPaper.FiniteMeasureOps.restrict_add_compl
#print axioms EVIPaper.FiniteMeasureOps.extend_comap
#print axioms EVIPaper.FiniteMeasureOps.comap_extend
#print axioms EVIPaper.FiniteMeasureOps.extend_supported
#print axioms EVIPaper.FiniteMeasureOps.continuous_pointMass
#print axioms EVIPaper.FiniteMeasureOps.continuous_extend
#print axioms EVIPaper.FiniteMeasureOps.isEmbedding_extend
#print axioms EVIPaper.FiniteMeasureOps.continuousOn_comap_supported
#print axioms EVIPaper.FiniteMeasureOps.not_continuous_restrict_singleton
#print axioms EVIPaper.FinitePlan.first
#print axioms EVIPaper.FinitePlan.second
#print axioms EVIPaper.FinitePlan.mass_first
#print axioms EVIPaper.FinitePlan.mass_second
#print axioms EVIPaper.FinitePlan.first_apply
#print axioms EVIPaper.FinitePlan.second_apply
#print axioms EVIPaper.FinitePlan.first_swap
#print axioms EVIPaper.FinitePlan.second_swap
#print axioms EVIPaper.FinitePlan.first_zero_iff
#print axioms EVIPaper.FinitePlan.second_zero_iff
#print axioms EVIPaper.FinitePlan.continuous_first
#print axioms EVIPaper.FinitePlan.continuous_second
#print axioms EVIPaper.homogeneousMarginalAt_first
#print axioms EVIPaper.homogeneousMarginalAt_second
-- Generated equations for the three concrete definitions (codex).
-- pointMass's generated finite-mass proof is audited transitively via pointMass.
#print axioms EVIPaper.FiniteMeasureOps.pointMass.eq_1
#print axioms EVIPaper.FinitePlan.first.eq_1
#print axioms EVIPaper.FinitePlan.second.eq_1

/- M2 ordinary finite gluing, including empty factors: codex, 2026-11-18. -/
#print axioms EVIPaper.FiniteMeasureOps.map_zero
#print axioms EVIPaper.FiniteMeasureOps.map_compProd_comap
#print axioms EVIPaper.FinitePlan.exists_gluing
#print axioms EVIPaper.FinitePlan.exists_outer

/- Cone scaling and radial-moment finiteness: codex, 2026-11-18.
   scale's unstable auxiliary proof name is audited transitively via scale. -/
#print axioms EVIPaper.AdmissiblePlan.cost_le_two_mass_add
#print axioms EVIPaper.AdmissiblePlan.cost_ne_top
#print axioms EVIPaper.AdmissiblePlan.first_radial_moment
#print axioms EVIPaper.AdmissiblePlan.second_radial_moment
#print axioms EVIPaper.AdmissiblePlan.withDensity_first_finite
#print axioms EVIPaper.AdmissiblePlan.withDensity_second_finite
#print axioms EVIPaper.PhysicalCone.continuous_scale
#print axioms EVIPaper.PhysicalCone.continuous_scale_const
#print axioms EVIPaper.PhysicalCone.continuous_scale_nonneg
#print axioms EVIPaper.PhysicalCone.costSq_scale
#print axioms EVIPaper.PhysicalCone.cost_scale
#print axioms EVIPaper.PhysicalCone.dist_scale
#print axioms EVIPaper.PhysicalCone.dist_scale_same_point
#print axioms EVIPaper.PhysicalCone.measurable_normalize
#print axioms EVIPaper.PhysicalCone.measurable_scale
#print axioms EVIPaper.PhysicalCone.radius_scale
#print axioms EVIPaper.PhysicalCone.scale
#print axioms EVIPaper.PhysicalCone.scale.eq_1
#print axioms EVIPaper.PhysicalCone.scale_apex
#print axioms EVIPaper.PhysicalCone.scale_inv_cancel
#print axioms EVIPaper.PhysicalCone.scale_inv_radius_positive
#print axioms EVIPaper.PhysicalCone.scale_max_zero
#print axioms EVIPaper.PhysicalCone.scale_mul
#print axioms EVIPaper.PhysicalCone.scale_of_nonpos
#print axioms EVIPaper.PhysicalCone.scale_one
#print axioms EVIPaper.PhysicalCone.scale_positive
#print axioms EVIPaper.PhysicalCone.scale_zero
#print axioms EVIPaper.PhysicalCone.unitLift.eq_1
#print axioms EVIPaper.homogeneousMarginalAt_mass
#print axioms EVIPaper.homogeneousMarginal_mass

/- Homogeneous normalization and gluing of the positive parts: codex, 2026-11-18.
   coord's unstable auxiliary proof is audited transitively through coord. -/
#print axioms EVIPaper.AdmissiblePlan.normalizeMeasure_finite
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_add_zero_admissible
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_add_zero_cost
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_cost
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_first
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_homogeneous
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan_second
#print axioms EVIPaper.ConePair.coord
#print axioms EVIPaper.ConePair.coord.eq_1
#print axioms EVIPaper.ConePair.coord_normalize
#print axioms EVIPaper.ConePair.measurable_coord
#print axioms EVIPaper.ConePair.measurable_normalize
#print axioms EVIPaper.ConePair.normalize
#print axioms EVIPaper.ConePair.normalize.eq_1
#print axioms EVIPaper.ConePair.normalizeMeasure
#print axioms EVIPaper.ConePair.normalizeMeasure.eq_1
#print axioms EVIPaper.ConePair.normalizeMeasure_cost
#print axioms EVIPaper.ConePair.normalizeMeasure_homogeneous
#print axioms EVIPaper.ConePair.normalizeMeasure_marginal
#print axioms EVIPaper.PhysicalCone.liftTest
#print axioms EVIPaper.PhysicalCone.liftTest.eq_1
#print axioms EVIPaper.PhysicalCone.liftTest_apex
#print axioms EVIPaper.PhysicalCone.liftTest_positive
#print axioms EVIPaper.PhysicalCone.liftTest_scale
#print axioms EVIPaper.PhysicalCone.liftTest_scale_inv
#print axioms EVIPaper.PhysicalCone.measurable_liftTest
#print axioms EVIPaper.PhysicalCone.weight_normalize_test
#print axioms EVIPaper.conePlanCost_add
#print axioms EVIPaper.exists_gluing_normalized
#print axioms EVIPaper.homogeneousMarginalAt_add
#print axioms EVIPaper.homogeneousMarginal_weighted_scale_inv
#print axioms EVIPaper.lintegral_homogeneousMarginal
#print axioms EVIPaper.normalize_weighted_eq_unitLift

/- Finite homogeneous three-plan gluing and apex restoration: codex, 2026-11-18.
   Includes the generated congruence theorem for normalizedPlan. -/
#print axioms EVIPaper.AdmissiblePlan.add_const_apex
#print axioms EVIPaper.AdmissiblePlan.normalizedPlan.congr_simp
#print axioms EVIPaper.ConePair.ae_apex_on_zero
#print axioms EVIPaper.admissiblePlan_outer_of_adjacent
#print axioms EVIPaper.conePlanCost_const_apex
#print axioms EVIPaper.conePlanCost_map
#print axioms EVIPaper.exists_homogeneous_gluing
#print axioms EVIPaper.homogeneousMarginalAt_const_apex
#print axioms EVIPaper.homogeneousMarginal_const_apex

/- Square-integral bound and concrete HK triangle: codex, 2026-11-18. -/
#print axioms EVIPaper.sqrt_lintegral_sq_le_add
#print axioms EVIPaper.conePlanCost_outer_sqrt_le
#print axioms EVIPaper.hkDistance_le_sqrt_cost
#print axioms EVIPaper.exists_admissiblePlan_sqrt_cost_lt
#print axioms EVIPaper.exists_admissiblePlan_triangle
#print axioms EVIPaper.hkDistance_triangle

/- Self-distance, symmetry and subadditivity: codex, 2026-11-18. -/
#print axioms EVIPaper.AdmissiblePlan.add
#print axioms EVIPaper.AdmissiblePlan.swap
#print axioms EVIPaper.conePlanCost_swap
#print axioms EVIPaper.diagonalPlan_admissible
#print axioms EVIPaper.diagonalPlan_cost
#print axioms EVIPaper.hkCostInf_le_cost
#print axioms EVIPaper.hkCostInf_self
#print axioms EVIPaper.hkDistance_self
#print axioms EVIPaper.hkCostInf_comm
#print axioms EVIPaper.hkDistance_comm
#print axioms EVIPaper.hkCostInf_add_le
#print axioms EVIPaper.hkDistance_sq_add_le

/- Exact zero-endpoint costs and mass bounds under Dist alone: codex, 2026-11-18. -/
#print axioms EVIPaper.PhysicalCone.radius_sub_sq_le_costSq
#print axioms EVIPaper.PhysicalCone.costSq_le_two_radius_sq
#print axioms EVIPaper.abs_sqrt_lintegral_sq_sub_le
#print axioms EVIPaper.ae_coord_apex_of_homogeneous_zero
#print axioms EVIPaper.AdmissiblePlan.cost_le_two_mass_add_of_dist
#print axioms EVIPaper.AdmissiblePlan.cost_ne_top_of_dist
#print axioms EVIPaper.AdmissiblePlan.cost_zero_right
#print axioms EVIPaper.AdmissiblePlan.cost_zero_left
#print axioms EVIPaper.AdmissiblePlan.abs_sqrt_mass_sub_le_sqrt_cost
#print axioms EVIPaper.hkCostInf_zero_right
#print axioms EVIPaper.hkCostInf_zero_left
#print axioms EVIPaper.hkDistance_zero_right
#print axioms EVIPaper.hkDistance_zero_left
#print axioms EVIPaper.hkDistance_zero_right_sq
#print axioms EVIPaper.hkDistance_zero_left_sq
#print axioms EVIPaper.abs_sqrt_mass_sub_le_hkDistance
#print axioms EVIPaper.sqrt_mass_sub_sq_le_hkDistance_sq
#print axioms EVIPaper.hkDistance_sq_le_mass_add

/- Actual finite-measure restriction bounds: codex, 2026-11-18. -/
#print axioms EVIPaper.hkCostInf_restrict_le
#print axioms EVIPaper.hkDistance_restrict_sq_le
#print axioms EVIPaper.hkDistance_restrict_rev_sq_le
#print axioms EVIPaper.hkDistance_restrict_le
#print axioms EVIPaper.hkDistance_restrict_rev_le
#print axioms EVIPaper.hkDistance_restrict_eq_zero_of_compl_null

/- Negative energy guards for the concrete relaxed energy: codex, 2026-11-18. -/
#print axioms EVIPaper.Sec2.IsEnergyDensity.exists_nonpos_affine_minorant
#print axioms EVIPaper.measureDensity_lintegral_le
#print axioms EVIPaper.energyNegative_le_of_linear_bound
#print axioms EVIPaper.energyNegative_le_of_le_slopeZero
#print axioms EVIPaper.energyNegative_ne_top_of_le_slopeZero
#print axioms EVIPaper.energyNegative_ne_top_of_slopeZero_ne_bot
#print axioms EVIPaper.energyNegative_ne_top_of_finite_reference

/- Compiler-generated helper theorems newly exported with this checkpoint: codex. -/
#print axioms EVIPaper.measureDensity.congr_simp
#print axioms EVIPaper.singularMass.eq_1

/- Exact extended-energy shift and lower mass bound: codex, 2026-11-18. -/
#print axioms EVIPaper.measureDensity_mass_decomposition
#print axioms EVIPaper.energyPositive_shift_balance
#print axioms EVIPaper.ereal_sub_eq_of_shift_balance
#print axioms EVIPaper.energyDensity_shift
#print axioms EVIPaper.relaxedEnergy_shift
#print axioms EVIPaper.relaxedEnergy_mass_lower
#print axioms EVIPaper.energyPositive_shift_eq_top_iff

/- Energy of dominated measures and the Section 2 HK truncation estimates. Author: codex. -/
#print axioms EVIPaper.Sec2.IsEnergyDensity.monotoneOn_sub_linear
#print axioms EVIPaper.measureDensity_mono_ae
#print axioms EVIPaper.singularMass_mono
#print axioms EVIPaper.energyPositive_shift_mono
#print axioms EVIPaper.relaxedEnergy_dominated
#print axioms EVIPaper.relaxedEnergy_lt_top_of_dominated
#print axioms EVIPaper.relaxedEnergy_restrict_add_le
#print axioms EVIPaper.relaxedEnergy_restrict_le
#print axioms EVIPaper.Sec2.prelim_eq_truncHK
#print axioms EVIPaper.relaxedEnergy.congr_simp

/- Distance and extended-energy recovery along increasing measurable restrictions. Author: codex. -/
#print axioms EVIPaper.hkDistance_tendsto_restrict
#print axioms EVIPaper.measureDensity_restrict_ae
#print axioms EVIPaper.singularMass_restrict
#print axioms EVIPaper.energyPositive_restrict
#print axioms EVIPaper.energyNegative_restrict_le
#print axioms EVIPaper.energyPositive_tendsto_restrict
#print axioms EVIPaper.tendsto_mul_singularMass_restrict
#print axioms EVIPaper.relaxedEnergy_tendsto_restrict
#print axioms EVIPaper.Sec2.prelim_trunc_recovery
-- codex: equation lemmas generated for the three concrete definitions used by these proofs.
#print axioms EVIPaper.measureDensity.eq_1
#print axioms EVIPaper.energyPositive.eq_1
#print axioms EVIPaper.energyNegative.eq_1

/- codex: additional individual reports for public results first added in checkpoints 2–4d. -/
#print axioms EVIPaper.HKMeasure.mk.inj
#print axioms EVIPaper.HKMeasure.mk.injEq
#print axioms EVIPaper.HKMeasure.mk.sizeOf_spec
#print axioms EVIPaper.PhysicalCone.angularDist.eq_1
#print axioms EVIPaper.PhysicalCone.apex.eq_1
#print axioms EVIPaper.PhysicalCone.baseWithDefault.eq_1
#print axioms EVIPaper.PhysicalCone.coneDist.eq_1
#print axioms EVIPaper.PhysicalCone.cost.eq_1
#print axioms EVIPaper.PhysicalCone.costSq.eq_1
#print axioms EVIPaper.PhysicalCone.costSq_apex_left
#print axioms EVIPaper.PhysicalCone.costSq_apex_right
#print axioms EVIPaper.PhysicalCone.measurable_positive
#print axioms EVIPaper.PhysicalCone.mk.inj
#print axioms EVIPaper.PhysicalCone.mk.injEq
#print axioms EVIPaper.PhysicalCone.mk.sizeOf_spec
#print axioms EVIPaper.PhysicalCone.positive.eq_1
#print axioms EVIPaper.PhysicalCone.radius.eq_1
#print axioms EVIPaper.PhysicalCone.radius_apex
#print axioms EVIPaper.PhysicalCone.radius_positive
#print axioms EVIPaper.PhysicalCone.radius_unitLift
#print axioms EVIPaper.SHKMeasure.mk.inj
#print axioms EVIPaper.SHKMeasure.mk.injEq
#print axioms EVIPaper.SHKMeasure.mk.sizeOf_spec
#print axioms EVIPaper.apexSplitPlan.eq_1
#print axioms EVIPaper.conePlanCost.eq_1
#print axioms EVIPaper.energyNegative.congr_simp
#print axioms EVIPaper.energyPositive.congr_simp
#print axioms EVIPaper.hkDistance.eq_1
#print axioms EVIPaper.homogeneousMarginal.eq_1
#print axioms EVIPaper.homogeneousMarginalAt.eq_1
#print axioms EVIPaper.relaxedEnergy.eq_1
#print axioms EVIPaper.singularMass.congr_simp

section HistoricalAuxiliaries
-- This block deliberately inspects the exact auxiliary names in the archived manifests.
set_option linter.auxLemma false

#print axioms EVIPaper.ConePair.coord._proof_1
#print axioms EVIPaper.FiniteMeasureOps.pointMass._proof_1
#print axioms EVIPaper.HKMeasure.equiv._proof_1
#print axioms EVIPaper.HKMeasure.equiv._proof_2
#print axioms EVIPaper.PhysicalCone.costSq._proof_1
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_1
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_2
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_3
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_4
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_5
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_6
#print axioms EVIPaper.PhysicalCone.instMetricSpace._proof_7
#print axioms EVIPaper.PhysicalCone.measurableEquiv._proof_1
#print axioms EVIPaper.PhysicalCone.measurableEquiv._proof_2
#print axioms EVIPaper.PhysicalCone.measurableEquiv._proof_3
#print axioms EVIPaper.PhysicalCone.measurableEquiv._proof_4
#print axioms EVIPaper.PhysicalCone.scale._proof_1
#print axioms EVIPaper.PhysicalCone.unitLift._proof_1
#print axioms EVIPaper.SHKMeasure.equiv._proof_1
#print axioms EVIPaper.SHKMeasure.equiv._proof_2
#print axioms EVIPaper.Sec2.LMSNecessity._proof_1
#print axioms EVIPaper.homogeneousMarginalAt._proof_1

end HistoricalAuxiliaries

/- codex. Checkpoint 4n covers every new public declaration. -/
#print axioms EVIPaper.energyPositive_ne_top_of_slopeInf_le
#print axioms EVIPaper.energyDensity_integrable_of_slopeInf_le
#print axioms EVIPaper.relaxedEnergy_upper_shift
#print axioms EVIPaper.relaxedEnergy_mass_upper
#print axioms EVIPaper.relaxedEnergy_le_of_dominated
#print axioms EVIPaper.relaxedEnergy_smul_le
#print axioms EVIPaper.SHKMeasure.normalizedRestrict
set_option linter.auxLemma false in
#print axioms EVIPaper.SHKMeasure.normalizedRestrict._proof_1
#print axioms EVIPaper.SHKMeasure.normalizedRestrict_toMeasure
#print axioms EVIPaper.SHKMeasure.restrict_le_normalizedRestrict
#print axioms EVIPaper.SHKMeasure.normalizedRestrict_sub_restrict_mass
#print axioms EVIPaper.relaxedEnergy_normalizedRestrict_le
#print axioms EVIPaper.Sec2.prelim_eq_energybounds
#print axioms EVIPaper.Sec2.prelim_eq_truncEs

/- codex. Checkpoint 4o, including arbitrary singular parts of a signed difference. -/
#print axioms EVIPaper.measure_variation_balance
#print axioms EVIPaper.jordan_mass_eq_of_mass_eq
#print axioms EVIPaper.relaxedEnergy_sub_le_jordan
#print axioms EVIPaper.Sec7.shk_eq_energy_measures

/- codex. Checkpoint 4p covers every new public declaration, including generated proofs. -/
#print axioms EVIPaper.HKMeasure.scaleRadius
#print axioms EVIPaper.ConePair.scaleRadii
#print axioms EVIPaper.ConePair.measurable_scaleRadii
#print axioms EVIPaper.PhysicalCone.costSq_scale_two
#print axioms EVIPaper.PhysicalCone.cost_scale_two
#print axioms EVIPaper.HKMeasure.scaleRadius_zero
#print axioms EVIPaper.HKMeasure.scaleRadius_one
#print axioms EVIPaper.HKMeasure.scaleRadius_mul
#print axioms EVIPaper.HKMeasure.scaleRadius_mass
#print axioms EVIPaper.homogeneousMarginal_map_scale
#print axioms EVIPaper.AdmissiblePlan.scaleRadii
#print axioms EVIPaper.ConePair.map_scaleRadii_inverse
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv
#print axioms EVIPaper.AdmissiblePlan.cost_scaleRadii_balance
#print axioms EVIPaper.hkCostInf_scaleRadius_balance
#print axioms EVIPaper.hkDistance_sq_scaleRadius
#print axioms EVIPaper.hkDistance_scaleRadius_same
#print axioms EVIPaper.AdmissiblePlan.cost_scaleRadii_of_optimal

section ScalingAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.HKMeasure.scaleRadius.eq_1
#print axioms EVIPaper.HKMeasure.scaleRadius._proof_1
#print axioms EVIPaper.HKMeasure.scaleRadius._proof_2
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_1
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_2
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_3
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_4
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_5
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_6
#print axioms EVIPaper.AdmissiblePlan.scaleRadiiEquiv._proof_7
end ScalingAuxiliaries

/- codex. Checkpoint 4q, separation on Borel metric bases and the finite-measure HK structure. -/
#print axioms EVIPaper.PhysicalCone.linearTest
#print axioms EVIPaper.PhysicalCone.measurable_linearTest
#print axioms EVIPaper.PhysicalCone.linearTest_mem
#print axioms EVIPaper.PhysicalCone.abs_linearTest_sub_le
#print axioms EVIPaper.lintegral_linearTest_sq
#print axioms EVIPaper.lintegral_sq_unitTest_ne_top
#print axioms EVIPaper.lintegral_coord_linearTest_sq
#print axioms EVIPaper.AdmissiblePlan.abs_sqrt_test_sub_le
#print axioms EVIPaper.abs_sqrt_test_sub_le_hkDistance
#print axioms EVIPaper.measure_isClosed_eq_of_hkDistance_zero
#print axioms EVIPaper.hkDistance_eq_zero_iff
#print axioms EVIPaper.HKMeasure.instMetricSpace
#print axioms EVIPaper.HKMeasure.dist_eq_hkDistance
#print axioms EVIPaper.HKMeasure.hkSpace

section SeparationAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.PhysicalCone.linearTest.eq_1
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_1
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_2
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_3
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_4
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_5
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_6
#print axioms EVIPaper.HKMeasure.instMetricSpace._proof_7
#print axioms EVIPaper.HKMeasure.hkSpace._proof_1
#print axioms EVIPaper.HKMeasure.hkSpace._proof_2
#print axioms EVIPaper.HKMeasure.hkSpace._proof_3
#print axioms EVIPaper.HKMeasure.hkSpace._proof_4
#print axioms EVIPaper.HKMeasure.hkSpace._proof_5
#print axioms EVIPaper.HKMeasure.hkSpace._proof_6
end SeparationAuxiliaries

/- codex. Checkpoint 4r, the probability sphere, cone and guarded radial energy field. -/
#print axioms EVIPaper.SHKMeasure.instNonempty
#print axioms EVIPaper.SHKMeasure.nonempty_iff
#print axioms EVIPaper.SHKMeasure.equivMassOne
#print axioms EVIPaper.SHKMeasure.normalizedRestrict_toFiniteMeasure
#print axioms EVIPaper.HKMeasure.normalise_toFiniteMeasure
#print axioms EVIPaper.SHKMeasure.instMetricSpace
#print axioms EVIPaper.SHKMeasure.dist_eq_arccos
#print axioms EVIPaper.SHKMeasure.sphere
#print axioms EVIPaper.SHKMeasure.metricCone
#print axioms EVIPaper.SHKMeasure.metricCone_scale
#print axioms EVIPaper.SHKMeasure.radius_sq
#print axioms EVIPaper.SHKMeasure.cos_dist_normalize
#print axioms EVIPaper.Sec2.prelim_eq_mass_measures
#print axioms EVIPaper.Sec2.prelim_eq_truncSHK
#print axioms EVIPaper.Sec3.radialGrowthBound_relaxedEnergy

section SphereAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_1
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_2
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_3
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_4
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_5
#print axioms EVIPaper.SHKMeasure.equivMassOne._proof_6
#print axioms EVIPaper.SHKMeasure.instMetricSpace._proof_1
#print axioms EVIPaper.SHKMeasure.sphere._proof_1
#print axioms EVIPaper.SHKMeasure.sphere._proof_2
#print axioms EVIPaper.SHKMeasure.metricCone.congr_simp
end SphereAuxiliaries

/- codex. Checkpoint 4s, narrow convergence for the concrete HK and SHK distances. -/
#print axioms EVIPaper.tendsto_mass_of_hkDistance_tendsto_zero
#print axioms EVIPaper.hkDistance_zero_tendsto_zero_iff
#print axioms EVIPaper.tendsto_lipschitz_integral_of_hkDistance_tendsto_zero
#print axioms EVIPaper.tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero
#print axioms EVIPaper.HKMeasure.continuous_toFiniteMeasure
#print axioms EVIPaper.HKMeasure.metricTopology_le_narrowTopology
#print axioms EVIPaper.SHKMeasure.lipschitzWith_toHKMeasure
#print axioms EVIPaper.SHKMeasure.continuous_toProbabilityMeasure
#print axioms EVIPaper.SHKMeasure.metricTopology_le_narrowTopology

/- codex. Checkpoint 4t, measurable subdomains and their closed images in HK and SHK. -/
#print axioms EVIPaper.PhysicalCone.subtypeInclusion
#print axioms EVIPaper.ConePair.subtypeInclusion
#print axioms EVIPaper.HKMeasure.extend
#print axioms EVIPaper.SHKMeasure.extend
#print axioms EVIPaper.PhysicalCone.measurableEmbedding_subtypeInclusion
#print axioms EVIPaper.ConePair.measurableEmbedding_subtypeInclusion
#print axioms EVIPaper.homogeneousMarginal_map_subtypeInclusion
#print axioms EVIPaper.homogeneousMarginalAt_map_subtypeInclusion
#print axioms EVIPaper.admissiblePlan_extend_iff
#print axioms EVIPaper.AdmissiblePlan.ae_mem_range_subtypeInclusion
#print axioms EVIPaper.AdmissiblePlan.map_comap_subtypeInclusion
#print axioms EVIPaper.HKMeasure.range_extend
#print axioms EVIPaper.SHKMeasure.range_extend
#print axioms EVIPaper.FiniteMeasureOps.isClosed_concentrated
#print axioms EVIPaper.conePlanCost_map_subtypeInclusion
#print axioms EVIPaper.hkCostInf_extend
#print axioms EVIPaper.hkDistance_extend
#print axioms EVIPaper.shkAngle_extend
#print axioms EVIPaper.HKMeasure.isometry_extend
#print axioms EVIPaper.SHKMeasure.isometry_extend
#print axioms EVIPaper.Sec2.prelim_normalise_subdomain_dist
#print axioms EVIPaper.HKMeasure.isClosedEmbedding_extend
#print axioms EVIPaper.SHKMeasure.isClosedEmbedding_extend

section SubdomainAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.AdmissiblePlan.eq_1
#print axioms EVIPaper.ConePair.subtypeInclusion.eq_1
#print axioms EVIPaper.HKMeasure.extend.eq_1
#print axioms EVIPaper.SHKMeasure.toHKMeasure.eq_1
end SubdomainAuxiliaries

-- codex, checkpoint 4u: intrinsic energies and both directions of EVI observer transport.
#print axioms EVIPaper.sigmaFinite_subdomainReference
#print axioms EVIPaper.measureDensity_extend_outside
#print axioms EVIPaper.measureDensity_extend_inside
#print axioms EVIPaper.lintegral_measureDensity_extend
#print axioms EVIPaper.energyPositive_extend
#print axioms EVIPaper.energyNegative_extend
#print axioms EVIPaper.singularMass_extend
#print axioms EVIPaper.relaxedEnergy_extend
#print axioms EVIPaper.subdomainRelaxedEnergy
#print axioms EVIPaper.subdomainRelaxedEnergy_eq
#print axioms EVIPaper.Sec2.eviInequality_isometry_iff
#print axioms EVIPaper.Sec2.isEVISolutionOn_isometry_iff
#print axioms EVIPaper.Sec2.isEVISolution_isometry_iff
#print axioms EVIPaper.Sec2.prelim_normalise_hk_evi
#print axioms EVIPaper.Sec2.prelim_normalise_shk_evi
section SubdomainEnergyAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.Sec2.EVIInequality.eq_1
#print axioms EVIPaper.relaxedEnergy_extend._proof_1
#print axioms EVIPaper.subdomainRelaxedEnergy._proof_1
end SubdomainEnergyAuxiliaries

/-! codex. Checkpoint 4v, restriction of the target and both far-cut distance statements. -/
#print axioms EVIPaper.PhysicalCone.keepOver
#print axioms EVIPaper.PhysicalCone.radiusOver
#print axioms EVIPaper.PhysicalCone.measurable_keepOver
#print axioms EVIPaper.PhysicalCone.measurable_radiusOver
#print axioms EVIPaper.PhysicalCone.radiusOver_nonneg
#print axioms EVIPaper.homogeneousMarginal_keepOver
#print axioms EVIPaper.AdmissiblePlan.keepTarget
#print axioms EVIPaper.lintegral_coord_radiusOver_sq
#print axioms EVIPaper.PhysicalCone.costSq_keepOver_compl_le
#print axioms EVIPaper.hkCostInf_farCut
#print axioms EVIPaper.hkDistance_farCut_sq
#print axioms EVIPaper.hkDistance_farTarget_sq
#print axioms EVIPaper.hkDistance_farCut_preimage_ball
#print axioms EVIPaper.hkDistance_farCut_ball
#print axioms EVIPaper.hkDistance_sq_of_separated
section FarCutAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.PhysicalCone.keepOver.eq_1
#print axioms EVIPaper.PhysicalCone.radiusOver.eq_1
end FarCutAuxiliaries

/-! codex. Checkpoint 4x, homogeneous endpoints and optimality of both target restrictions. -/
#print axioms EVIPaper.ConePair.targetOver
#print axioms EVIPaper.ConePair.measurableSet_targetOver
#print axioms EVIPaper.AdmissiblePlan.splitTarget
#print axioms EVIPaper.conePlanCost_optimal_parts
#print axioms EVIPaper.AdmissiblePlan.splitTarget_optimal

/-! codex. Checkpoint 4y, equality of the angular cutoff infima and selection at a right angle. -/
#print axioms EVIPaper.PhysicalCone.halfCostSq
#print axioms EVIPaper.ConePair.shortPairs
#print axioms EVIPaper.ConePair.positive_mem_shortPairs_iff
#print axioms EVIPaper.PhysicalCone.halfCostSq_positive
#print axioms EVIPaper.halfConePlanCost
#print axioms EVIPaper.hkHalfCostInf
#print axioms EVIPaper.halfConePlanCost_le
#print axioms EVIPaper.apexLegs
#print axioms EVIPaper.cutoffPlan
#print axioms EVIPaper.ConePair.measurableSet_shortPairs
#print axioms EVIPaper.homogeneousMarginalAt_cutoffPlan
#print axioms EVIPaper.AdmissiblePlan.cutoff
#print axioms EVIPaper.conePlanCost_cutoffPlan
#print axioms EVIPaper.ae_cutoffPlan_short
#print axioms EVIPaper.hkCostInf_eq_hkHalfCostInf
#print axioms EVIPaper.AdmissiblePlan.cutoff_optimal
section AngularCutoffAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.PhysicalCone.halfCostSq.eq_1
#print axioms EVIPaper.apexLegs.eq_1
#print axioms EVIPaper.cutoffPlan.eq_1
end AngularCutoffAuxiliaries

/-! codex. The base-space LET objective and the selected source of Lemma 2.22. -/
#print axioms EVIPaper.LogEntropyTransport.cost
#print axioms EVIPaper.LogEntropyTransport.objective
#print axioms EVIPaper.LogEntropyTransport.restrictedSource
#print axioms EVIPaper.LogEntropyTransport.selectedDensity
#print axioms EVIPaper.LogEntropyTransport.selectedSource
#print axioms EVIPaper.LogEntropyTransport.entropy_formula
#print axioms EVIPaper.LogEntropyTransport.objective_zero
#print axioms EVIPaper.LogEntropyTransport.objective_ne_top_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.marginals_ac_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.restrictedSource_le
#print axioms EVIPaper.LogEntropyTransport.measurable_selectedDensity
#print axioms EVIPaper.LogEntropyTransport.selectedSource_le
#print axioms EVIPaper.LogEntropyTransport.selectedSource_ac_restrictedSource
#print axioms EVIPaper.LogEntropyTransport.selectedSource_withDensity_marginal
#print axioms EVIPaper.LogEntropyTransport.measurable_cost
#print axioms EVIPaper.LogEntropyTransport.ae_dist_lt_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.restrictedSource_compl_thickening
#print axioms EVIPaper.LogEntropyTransport.selectedSource_compl_thickening
#print axioms EVIPaper.LogEntropyTransport.selectedSource_compl_thickening_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.selectedSource_univ_le_of_separated
#print axioms EVIPaper.LogEntropyTransport.selectedSource_farCut_preimage_ball
section LETConcentrationAuxiliaries
set_option linter.auxLemma false
#print axioms EVIPaper.LogEntropyTransport.cost._proof_1
#print axioms EVIPaper.LogEntropyTransport.cost.eq_1
#print axioms EVIPaper.LogEntropyTransport.objective.eq_1
#print axioms EVIPaper.LogEntropyTransport.restrictedSource.eq_1
#print axioms EVIPaper.LogEntropyTransport.selectedDensity.eq_1
#print axioms EVIPaper.LogEntropyTransport.selectedSource.eq_1
end LETConcentrationAuxiliaries

/-! codex. Scaling finite LET plans and the zero-endpoint minimum. -/
#print axioms EVIPaper.LogEntropyTransport.objective_smul_same
#print axioms EVIPaper.LogEntropyTransport.objective_scale
#print axioms EVIPaper.LogEntropyTransport.objective_eq_top_of_zero_endpoint
#print axioms EVIPaper.LogEntropyTransport.minimizes_iff_eq_zero_of_zero_endpoint
#print axioms EVIPaper.LogEntropyTransport.isLeast_hkCostInf_of_zero_endpoint
#print axioms EVIPaper.LogEntropyTransport.minimizes_scale

/-! codex. The attained LET minimum for proportional finite measures. -/
#print axioms EVIPaper.LogEntropyTransport.cost_eq_zero_iff
#print axioms EVIPaper.LogEntropyTransport.objective_diagonal
#print axioms EVIPaper.LogEntropyTransport.objective_self_eq_zero_iff
#print axioms EVIPaper.LogEntropyTransport.minimizes_iff_eq_scaled_diagonal
#print axioms EVIPaper.LogEntropyTransport.objective_scaled_diagonal_eq_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.isLeast_objective_on_ray

/-! codex. Entropy over measurable partitions and exact far-target deletion for ordinary plans. -/
#print axioms EVIPaper.LogEntropyTransport.klDiv_restrict_add_compl
#print axioms EVIPaper.LogEntropyTransport.klDiv_eq_restrict_compl_add
#print axioms EVIPaper.LogEntropyTransport.snd_null_farTarget
#print axioms EVIPaper.LogEntropyTransport.objective_farTarget
#print axioms EVIPaper.LogEntropyTransport.objective_farTarget_of_thickening_null
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_farTarget
#print axioms EVIPaper.LogEntropyTransport.minimizes_farTarget_iff
#print axioms EVIPaper.LogEntropyTransport.objective_eq_hkDistance_sq_farTarget_iff
#print axioms EVIPaper.LogEntropyTransport.isLeast_hkDistance_sq_farTarget_iff
#print axioms EVIPaper.LogEntropyTransport.objective_eq_top_of_separated
#print axioms EVIPaper.LogEntropyTransport.minimizes_iff_eq_zero_of_separated
#print axioms EVIPaper.LogEntropyTransport.isLeast_hkDistance_sq_of_separated

/-! codex. Prescribed splitting of ordinary LET in Lemma 2.22. -/
#print axioms EVIPaper.LogEntropyTransport.selectedFiniteSource
#print axioms EVIPaper.LogEntropyTransport.remainingSource
#print axioms EVIPaper.LogEntropyTransport.remaining_add_selected
#print axioms EVIPaper.LogEntropyTransport.selectedDensity_le_one
#print axioms EVIPaper.LogEntropyTransport.remainingSource_withDensity_marginal
#print axioms EVIPaper.LogEntropyTransport.klDiv_add_of_shared_density
#print axioms EVIPaper.LogEntropyTransport.klDiv_split_selected
#print axioms EVIPaper.LogEntropyTransport.restrict_target_withDensity_marginal
#print axioms EVIPaper.LogEntropyTransport.objective_split_selected
#print axioms EVIPaper.LogEntropyTransport.klDiv_add_le
#print axioms EVIPaper.LogEntropyTransport.objective_add_le
#print axioms EVIPaper.LogEntropyTransport.minimizes_split_selected
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_split_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_split_of_objective_bounds

/-! codex. A finite ordinary LET competitor for every finite admissible cone plan. -/
#print axioms EVIPaper.LogEntropyTransport.weightedEntropy
#print axioms EVIPaper.LogEntropyTransport.measurable_weightedEntropy
#print axioms EVIPaper.LogEntropyTransport.klDiv_withDensity_weights
#print axioms EVIPaper.LogEntropyTransport.matchedWeight
#print axioms EVIPaper.LogEntropyTransport.matchedWeight_nonneg
#print axioms EVIPaper.LogEntropyTransport.matchedWeight_le_sq_add_sq
#print axioms EVIPaper.LogEntropyTransport.matchedWeight_of_far
#print axioms EVIPaper.LogEntropyTransport.weightedEntropy_add_cost
#print axioms EVIPaper.LogEntropyTransport.measurable_baseWithDefault
#print axioms EVIPaper.LogEntropyTransport.map_radial_weight_eq_homogeneous
#print axioms EVIPaper.LogEntropyTransport.basePair
#print axioms EVIPaper.LogEntropyTransport.measurable_basePair
#print axioms EVIPaper.LogEntropyTransport.coneMatch
#print axioms EVIPaper.LogEntropyTransport.halfCostSq_eq_sub_match
#print axioms EVIPaper.LogEntropyTransport.halfConePlanCost_le_masses
#print axioms EVIPaper.LogEntropyTransport.withDensity_coneMatch_finite
#print axioms EVIPaper.LogEntropyTransport.planOfCone
#print axioms EVIPaper.LogEntropyTransport.measurable_coneMatch
#print axioms EVIPaper.LogEntropyTransport.objective_planOfCone_le
#print axioms EVIPaper.LogEntropyTransport.exists_objective_le_halfConePlanCost
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_ac_le_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_le_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_split_of_restricted_bounds

/-! codex. Inverse marginal densities, residual cone legs and the ordinary LET value. -/
#print axioms EVIPaper.LogEntropyTransport.activeSet
#print axioms EVIPaper.LogEntropyTransport.measurableSet_activeSet
#print axioms EVIPaper.LogEntropyTransport.inverseWeight
#print axioms EVIPaper.LogEntropyTransport.inverseWeight_pos
#print axioms EVIPaper.LogEntropyTransport.measurable_inverseWeight
#print axioms EVIPaper.LogEntropyTransport.withDensity_inverseWeight
#print axioms EVIPaper.LogEntropyTransport.measure_compl_activeSet
#print axioms EVIPaper.LogEntropyTransport.klDiv_eq_inverseWeight_add_residual
#print axioms EVIPaper.LogEntropyTransport.positive_cost_le_entropy_add_cost
#print axioms EVIPaper.LogEntropyTransport.inverseLift
#print axioms EVIPaper.LogEntropyTransport.measurable_inverseLift
#print axioms EVIPaper.LogEntropyTransport.homogeneousMarginal_inverseLift
#print axioms EVIPaper.LogEntropyTransport.inversePair
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary_admissible
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary_cost_le
#print axioms EVIPaper.LogEntropyTransport.OrdinaryPlan
#print axioms EVIPaper.LogEntropyTransport.minimizes_on_ordinaryPlans_iff
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_le_objective
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_ac_eq_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.iInf_objective_eq_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.ordinary_attains_iff_cone_attains
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_split_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_farTarget_of_thickening_null

-- codex, checkpoint 4ag. The ordinary optimizer's explicit cone-plan restrictions.
#print axioms EVIPaper.LogEntropyTransport.homogeneousMarginal_map_inverseLift
#print axioms EVIPaper.LogEntropyTransport.restrictedSource_withDensity_inverseWeight
#print axioms EVIPaper.LogEntropyTransport.source_restrict_conePlanOfOrdinary
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary_splitTarget
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary_optimal_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.conePlanOfOrdinary_optimal_parts

-- codex, checkpoint 4ah. Active normalization and projection of a supplied ordinary optimizer.
#print axioms EVIPaper.LogEntropyTransport.positive_cost_eq_entropy_add_cost_iff
#print axioms EVIPaper.LogEntropyTransport.measurable_inversePair
#print axioms EVIPaper.LogEntropyTransport.inversePair_admissible
#print axioms EVIPaper.LogEntropyTransport.inversePairObjective
#print axioms EVIPaper.LogEntropyTransport.objective_eq_inversePairObjective_add_residuals
#print axioms EVIPaper.LogEntropyTransport.measurable_inversePairObjective
#print axioms EVIPaper.LogEntropyTransport.inversePair_cost_comparison
#print axioms EVIPaper.LogEntropyTransport.activeLift_eq_of_decompositions
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost
#print axioms EVIPaper.LogEntropyTransport.hkCostInf_le_relaxedConeCost
#print axioms EVIPaper.LogEntropyTransport.activeLift_relaxedConeCost_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.ae_inversePair_matchedWeight_eq_one
#print axioms EVIPaper.LogEntropyTransport.ae_activeLift_normalized
#print axioms EVIPaper.LogEntropyTransport.planOfCone_conePlanOfOrdinary_measure
#print axioms EVIPaper.LogEntropyTransport.planOfCone_conePlanOfOrdinary_of_minimizes

-- codex, checkpoint 4ai. Active dilation, signed physical cosine and inverse reconstruction.
#print axioms EVIPaper.PhysicalCone.measurable_scale_chart
#print axioms EVIPaper.LogEntropyTransport.matchFactor
#print axioms EVIPaper.LogEntropyTransport.matchFactor_sq_eq_coneMatch
#print axioms EVIPaper.LogEntropyTransport.matchFactor_pos_iff
#print axioms EVIPaper.LogEntropyTransport.dilateMatchedPair
#print axioms EVIPaper.LogEntropyTransport.matchFactor_dilateMatchedPair
#print axioms EVIPaper.LogEntropyTransport.withDensity_matchFactor_finite
#print axioms EVIPaper.LogEntropyTransport.dilatedActivePlan
#print axioms EVIPaper.LogEntropyTransport.measurable_matchFactor
#print axioms EVIPaper.LogEntropyTransport.measurable_dilateMatchedPair
#print axioms EVIPaper.LogEntropyTransport.ae_dilatedActivePlan_matchFactor
#print axioms EVIPaper.LogEntropyTransport.ae_dilatedActivePlan_normalized
#print axioms EVIPaper.LogEntropyTransport.homogeneousMarginalAt_dilatedActivePlan
#print axioms EVIPaper.LogEntropyTransport.conePlanCost_dilatedActivePlan
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost_restrict_shortPairs
#print axioms EVIPaper.LogEntropyTransport.activePlans_relaxed_optimal
#print axioms EVIPaper.LogEntropyTransport.map_dilatedActivePlan_eq_planOfCone
#print axioms EVIPaper.LogEntropyTransport.projection_dilatedActivePlan_optimal
#print axioms EVIPaper.LogEntropyTransport.physicalInteraction
#print axioms EVIPaper.LogEntropyTransport.physicalInteraction_eq_cos
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost_add_integral_physicalInteraction
#print axioms EVIPaper.LogEntropyTransport.physicalInteraction_max_of_relaxed_optimal
#print axioms EVIPaper.LogEntropyTransport.lift_projection_eq_of_unit_match
#print axioms EVIPaper.LogEntropyTransport.lift_projection_dilatedActivePlan
#print axioms EVIPaper.LogEntropyTransport.exists_minimizer_lifting_dilatedActivePlan

-- codex: strict long-pair split and published LMS18 Theorem 7.20(ii).
#print axioms EVIPaper.homogeneousMarginalAt_apexLegs
#print axioms EVIPaper.conePlanCost_apexLegs
#print axioms EVIPaper.ConePair.longPairs
#print axioms EVIPaper.ConePair.positive_mem_longPairs_iff
#print axioms EVIPaper.ConePair.apex_left_notMem_longPairs
#print axioms EVIPaper.ConePair.apex_right_notMem_longPairs
#print axioms EVIPaper.ConePair.measurableSet_longPairs
#print axioms EVIPaper.splitLongPairs
#print axioms EVIPaper.homogeneousMarginalAt_splitLongPairs
#print axioms EVIPaper.longPairs_null_splitLongPairs
#print axioms EVIPaper.splitLongPairs_eq_self_of_null
#print axioms EVIPaper.conePlanCost_splitLongPairs
#print axioms EVIPaper.halfConePlanCost_eq_iff_longPairs_null
#print axioms EVIPaper.AdmissiblePlan.optimal_iff_halfOptimal_and_longPairs_null
#print axioms EVIPaper.ConeCoordinates.project
#print axioms EVIPaper.ConeCoordinates.projectPair
#print axioms EVIPaper.ConeCoordinates.measurable_project
#print axioms EVIPaper.ConeCoordinates.measurable_projectPair
#print axioms EVIPaper.ConeCoordinates.radialMarginal
#print axioms EVIPaper.ConeCoordinates.homogeneousMarginal_project
#print axioms EVIPaper.ConeCoordinates.admissible_project_iff
#print axioms EVIPaper.ConeCoordinates.halfCost
#print axioms EVIPaper.ConeCoordinates.halfConePlanCost_project
#print axioms EVIPaper.ConeCoordinates.optimal_iff_split_project

-- codex: corrected relaxed optimizer equivalence and residual completion.
#print axioms EVIPaper.ConeCoordinates.exists_projecting_plan
#print axioms EVIPaper.ConeCoordinates.homogeneousMarginals_projectPair
#print axioms EVIPaper.ConePair.positivePairs
#print axioms EVIPaper.ConePair.measurableSet_positivePairs
#print axioms EVIPaper.homogeneousMarginalAt_restrict_le
#print axioms EVIPaper.LogEntropyTransport.residualEndpoint
#print axioms EVIPaper.LogEntropyTransport.admissible_add_residual
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost_of_admissible
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost_le_iff_interaction_ge
#print axioms EVIPaper.LogEntropyTransport.relaxedConeOptimal_iff
#print axioms EVIPaper.LogEntropyTransport.relaxedConeCost_restrict_positivePairs
#print axioms EVIPaper.LogEntropyTransport.exact_optimal_iff_positive_relaxed
#print axioms EVIPaper.LogEntropyTransport.residual_hkCostInf_eq_mass
#print axioms EVIPaper.LogEntropyTransport.optimal_add_residual_iff
#print axioms EVIPaper.LogEntropyTransport.optimal_add_apexResidual
#print axioms EVIPaper.ConeCoordinates.includePositive
#print axioms EVIPaper.ConeCoordinates.positiveCoordinates
#print axioms EVIPaper.ConeCoordinates.project_positiveCoordinates
#print axioms EVIPaper.ConeCoordinates.relaxedCost
#print axioms EVIPaper.ConeCoordinates.halfInteraction
#print axioms EVIPaper.ConeCoordinates.IsRelaxedOptimal
#print axioms EVIPaper.ConeCoordinates.relaxedCost_eq_split
#print axioms EVIPaper.ConeCoordinates.relaxedCost_add_integral_halfInteraction
#print axioms EVIPaper.ConeCoordinates.relaxedCost_le_iff_interaction_ge
#print axioms EVIPaper.ConeCoordinates.isRelaxedOptimal_iff_value
#print axioms EVIPaper.ConeCoordinates.longPairs_null_of_relaxed_optimal
#print axioms EVIPaper.ConeCoordinates.relaxed_optimal_iff_positive_coordinates

-- codex. Finite-measure Prokhorov compactness in the narrow topology.
#print axioms EVIPaper.FiniteMeasureOps.isCompact_closure_of_mass_le_of_tight
#print axioms EVIPaper.FiniteMeasureOps.metrizableSpace_finiteMeasure
#print axioms EVIPaper.FiniteMeasureOps.exists_tendsto_subseq_of_mass_le_of_tight
#print axioms EVIPaper.FiniteMeasureOps.isCompact_closure_of_closedBall_tails
#print axioms EVIPaper.FiniteMeasureOps.isCompact_closure_iff_mass_bounded_and_tight
#print axioms EVIPaper.FiniteMeasureOps.isCompact_closure_diracs_iff

-- codex. Probability normalization and the zero endpoints in the finite HK infimum.
#print axioms EVIPaper.ConePair.radiusSqSum
#print axioms EVIPaper.ConePair.radiusSqSum_nonneg
#print axioms EVIPaper.ConePair.radiusSqSum_eq_zero_iff
#print axioms EVIPaper.ConePair.measurable_radiusSqSum
#print axioms EVIPaper.AdmissiblePlan.lintegral_radiusSqSum
#print axioms EVIPaper.IsSphericalPlan
#print axioms EVIPaper.IsSphericalPlan.ae_radius_le
#print axioms EVIPaper.IsSphericalPlan.ae_ne_apex_of_pos
#print axioms EVIPaper.admissiblePlan_zero_zero_iff
#print axioms EVIPaper.IsSphericalPlan.eq_dirac_of_zero
#print axioms EVIPaper.SphericalNormalization.apex_isSphericalPlan
#print axioms EVIPaper.AdmissiblePlan.exists_sphericalPlan
#print axioms EVIPaper.hkCostInf_eq_iInf_sphericalPlan
#print axioms EVIPaper.hkCostInf_eq_iInf_boundedProbability
#print axioms EVIPaper.exists_spherical_minimizing_sequence

-- codex. Uniform cone tightness and attainment of the HK and ordinary LET minima.
#print axioms EVIPaper.PhysicalCone.truncatedOver
#print axioms EVIPaper.PhysicalCone.isCompact_truncatedOver
#print axioms EVIPaper.PhysicalCone.isCompact_iInter_closedBall_union
#print axioms EVIPaper.PhysicalCone.measure_compl_closedBall_union_truncatedOver
#print axioms EVIPaper.isTightMeasureSet_of_homogeneousMarginal_of_radius_le
#print axioms EVIPaper.conePlanCost_le_liminf_of_tendsto
#print axioms EVIPaper.isSphericalPlan_of_tendsto
#print axioms EVIPaper.isTightMeasureSet_sphericalPlans
#print axioms EVIPaper.isCompact_sphericalPlans
#print axioms EVIPaper.exists_sphericalPlan_attaining_hkCostInf
#print axioms EVIPaper.LogEntropyTransport.exists_ordinaryPlan_minimizes

-- codex. Finite atomic approximations, narrow topologies, separability and compact probabilities.
#print axioms EVIPaper.FiniteMeasureOps.exists_small_continuity_partition
#print axioms EVIPaper.FiniteMeasureOps.finite_prefix_small_remainder
#print axioms EVIPaper.FiniteMeasureOps.tendsto_apply_of_null_frontier
#print axioms EVIPaper.hkDistance_smul_sub_sq_le
#print axioms EVIPaper.hkDistance_pointMass_le_of_support_ball
#print axioms EVIPaper.hkDistance_sq_finsetSum_le
#print axioms EVIPaper.weightedAtoms
#print axioms EVIPaper.hkDistance_weightedAtoms_sq_le
#print axioms EVIPaper.hkDistance_weightedAtoms_sq_le_of_cells
#print axioms EVIPaper.tendsto_hkDistance_weightedAtoms
#print axioms EVIPaper.exists_narrow_weightedAtoms_approximation
#print axioms EVIPaper.tendsto_hkDistance_of_tendsto_toFiniteMeasure
#print axioms EVIPaper.dense_weightedAtoms_range
#print axioms EVIPaper.HKMeasure.narrowHomeomorph
#print axioms EVIPaper.HKMeasure.metricTopology_eq_narrowTopology
#print axioms EVIPaper.SHKMeasure.narrowHomeomorph
#print axioms EVIPaper.SHKMeasure.metricTopology_eq_narrowTopology
#print axioms EVIPaper.HKMeasure.instSeparableSpace
#print axioms EVIPaper.SHKMeasure.instSeparableSpace
#print axioms EVIPaper.SHKMeasure.instCompactSpace

-- codex. Compact tails for HK-Cauchy sequences and completeness of the two measure metrics.
#print axioms EVIPaper.sqrt_measure_compl_cthickening_le
#print axioms EVIPaper.isCompact_iInter_cthickening
#print axioms EVIPaper.exists_compact_compl_cthickening_le_of_cauchySeq
#print axioms EVIPaper.isTightMeasureSet_of_cauchySeq_hk
#print axioms EVIPaper.HKMeasure.instCompleteSpace
#print axioms EVIPaper.SHKMeasure.isUniformEmbedding_toHKMeasure
#print axioms EVIPaper.SHKMeasure.isClosed_range_toHKMeasure
#print axioms EVIPaper.SHKMeasure.instCompleteSpace

-- codex. Pure reaction geodesics, moving Diracs and sharpness at the angular cutoff.
#print axioms EVIPaper.Sec2.IsGeodesic.of_dist_le
#print axioms EVIPaper.HKMeasure.radialMixture
#print axioms EVIPaper.HKMeasure.radialMixture_one_zero
#print axioms EVIPaper.HKMeasure.radialMixture_zero_one
#print axioms EVIPaper.HKMeasure.reactionCurve
#print axioms EVIPaper.HKMeasure.reactionCurve_zero
#print axioms EVIPaper.HKMeasure.reactionCurve_one
#print axioms EVIPaper.HKMeasure.hkDistance_sq_radialMixture_le
#print axioms EVIPaper.HKMeasure.isGeodesicBetween_reactionCurve_of_sq
#print axioms EVIPaper.HKMeasure.isGeodesicBetween_reactionCurve_of_separated
#print axioms EVIPaper.SHKMeasure.reactionCurve
#print axioms EVIPaper.SHKMeasure.reactionCurve_toHKMeasure
#print axioms EVIPaper.SHKMeasure.reactionCurve_zero
#print axioms EVIPaper.SHKMeasure.reactionCurve_one
#print axioms EVIPaper.SHKMeasure.dist_reactionCurve_le
#print axioms EVIPaper.SHKMeasure.isGeodesicBetween_reactionCurve_of_dist
#print axioms EVIPaper.SHKMeasure.dist_eq_pi_div_two_of_separated
#print axioms EVIPaper.SHKMeasure.isGeodesicBetween_reactionCurve_of_separated
#print axioms EVIPaper.SHKMeasure.dirac
#print axioms EVIPaper.SHKMeasure.dist_dirac_le
#print axioms EVIPaper.SHKMeasure.dist_dirac_eq_pi_div_two
#print axioms EVIPaper.SHKMeasure.isGeodesicBetween_movingDirac_at_cutoff
#print axioms EVIPaper.SHKMeasure.reaction_midpoint_ne_movingDirac
#print axioms EVIPaper.SHKMeasure.exists_other_hkGeodesic_at_cutoff

-- codex. Strict separation and uniqueness of the concrete reaction geodesics.
#print axioms EVIPaper.exists_measurable_carrier_subset
#print axioms EVIPaper.AdmissiblePlan.ae_apex_of_strictly_separated
#print axioms EVIPaper.exists_optimal_coneTriple
#print axioms EVIPaper.HKMeasure.eqOn_reactionCurve_of_strictly_separated
#print axioms EVIPaper.HKMeasure.reaction_of_separated_carriers
#print axioms EVIPaper.HKMeasure.reaction_of_strictly_separated_supports
#print axioms EVIPaper.SHKMeasure.eqOn_reactionCurve_of_strictly_separated
#print axioms EVIPaper.SHKMeasure.reaction_of_separated_carriers
#print axioms EVIPaper.SHKMeasure.reaction_of_strictly_separated_supports

-- codex. Separated test blocks, their energy and the large-domain necessity theorem.
#print axioms EVIPaper.finiteMeasure_comap_compact
#print axioms EVIPaper.exists_separated_blocks_of_diam
#print axioms EVIPaper.relaxedEnergy_of_disjoint_restrictions
#print axioms EVIPaper.Sec3.reactionEnergyProfile
#print axioms EVIPaper.Sec3.reactionEnergyProfile_second_order
#print axioms EVIPaper.Sec3.lambda_le_of_profile_second_order
#print axioms EVIPaper.SHKMeasure.normalizedBlock
#print axioms EVIPaper.SHKMeasure.relaxedEnergy_reactionCurve_normalizedBlock
#print axioms EVIPaper.SHKMeasure.convexOn_reactionEnergyProfile_of_weak
#print axioms EVIPaper.SHKMeasure.lambda_le_of_separated_blocks
#print axioms EVIPaper.SHKMeasure.necessary_of_unbounded_block_heights
#print axioms EVIPaper.SHKMeasure.necessary_on_compact_convex
#print axioms EVIPaper.SHKMeasure.necessary_on_closed_domain
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_above_sharp_rate

-- codex, checkpoint 4at. The endpoint expansions and measure-level claims of Remark 3.15.
#print axioms EVIPaper.Sec3.fallingBlock_second_order
#print axioms EVIPaper.Sec3.not_convexOn_of_singular_second_order
#print axioms EVIPaper.Sec3.reactionEnergyProfile_singular_slopes
#print axioms EVIPaper.Sec3.isEnergyDensity_rpow
#print axioms EVIPaper.Sec3.rpow_endpoint_slopes
#print axioms EVIPaper.Sec3.rpow_block_rate
#print axioms EVIPaper.Sec3.isEnergyDensity_mul_log
#print axioms EVIPaper.Sec3.mul_log_zero_slopes
#print axioms EVIPaper.Sec3.slopeInf_mul_log
#print axioms EVIPaper.Sec3.isEnergyDensity_neg_rpow
#print axioms EVIPaper.Sec3.slopeInf_neg_rpow
#print axioms EVIPaper.Sec3.neg_rpow_zero_slopes
#print axioms EVIPaper.Sec3.entropy_reaction_expansion
#print axioms EVIPaper.Sec3.neg_rpow_reaction_expansion
#print axioms EVIPaper.Sec3.convexOn_neg_rpow_reaction
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_of_singular_slopes
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_rpow
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_singular_on_compact_convex
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_entropy
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_neg_rpow

-- codex, checkpoint 4au. Positive-power scalar and measure theorems.
#print axioms EVIPaper.Sec4.lmsCondition_positivePower
#print axioms EVIPaper.Sec4.lmsCondition_finset_nonneg
#print axioms EVIPaper.Sec4.lmsCondition_positivePower_sum
#print axioms EVIPaper.Sec8.isEnergyDensity_powerE
#print axioms EVIPaper.Sec8.slopeZero_powerE
#print axioms EVIPaper.Sec8.slopeInf_powerE
#print axioms EVIPaper.Sec8.powerMoment_eq_mul
#print axioms EVIPaper.Sec8.energyPositive_powerE
#print axioms EVIPaper.Sec8.energyNegative_powerE
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_nonneg
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_eq
#print axioms EVIPaper.Sec8.powerMoment_smul
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_mem_dom_iff
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_smul_eq
#print axioms EVIPaper.Sec8.singularMass_zero_iff_ac
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_eq_integral
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_smul_le
#print axioms EVIPaper.Sec8.tendsto_radialQuot_powerRelaxedEnergy
#print axioms EVIPaper.Sec8.radialDeriv_powerRelaxedEnergy
#print axioms EVIPaper.Sec8.radialDeriv_powerRelaxedEnergy_le
#print axioms EVIPaper.Sec8.powerSphere_of_lsc_lms
#print axioms EVIPaper.Sec8.tr_powers_on_measures

-- codex, checkpoint 4av. Fixed-reference lower semicontinuity and its applications.
#print axioms EVIPaper.LSC.exists_weights
#print axioms EVIPaper.LSC.exists_minorants
#print axioms EVIPaper.LSC.lowerSemicontinuous_Fhat
#print axioms EVIPaper.LSC.slopeHat_eq_slopeInf
#print axioms EVIPaper.LSC.slopeHat_eq_slopeInf_sub
#print axioms EVIPaper.LSC.relaxedEnergy_eq_Fhat
#print axioms EVIPaper.LSC.lebesgue_withDensity
#print axioms EVIPaper.LSC.Fhat_eq_iSup_cut
#print axioms EVIPaper.LSC.lowerSemicontinuous_Fhat_of_cutoffs
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_narrow
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_narrow_finite
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_narrow_ball
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_narrow_of_slopeZero_ne_bot
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_hk
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_shk
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_hk_finite
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_shk_finite
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_ball
#print axioms EVIPaper.LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_of_slopeZero_ne_bot
#print axioms EVIPaper.Sec3.tr_global_relaxedEnergy_finite
#print axioms EVIPaper.Sec3.tr_global_relaxedEnergy_ball
#print axioms EVIPaper.Sec8.lowerSemicontinuous_powerRelaxedEnergy
#print axioms EVIPaper.Sec8.lowerSemicontinuous_powerRelaxedEnergy_ball
#print axioms EVIPaper.Sec8.powerSphere_of_lms_ball
#print axioms EVIPaper.Sec8.tr_powers_on_measures_of_lms
#print axioms EVIPaper.Sec8.tr_powers_on_measures_of_lms_ball

-- codex, checkpoint 4aw. The nonsmooth scalar LMS argument on real-valued densities.
#print axioms EVIPaper.Sec2.LMSCurvature.convexOn_of_lowerSupports
#print axioms EVIPaper.Sec2.LMSCurvature.convexOn_curve
#print axioms EVIPaper.Sec2.LMSCurvature.weightedDensity_monotoneOn
#print axioms EVIPaper.Sec2.LMSCurvature.energy_le_ratio_rpow
#print axioms EVIPaper.Sec2.LMSCurvature.slopeInf_nonneg

-- codex, checkpoint 4ax. Transport–growth maps, squared HK cost and the nonsingular area formula.
#print axioms EVIPaper.transportGrowthMeasure
#print axioms EVIPaper.transportGrowthMeasure_congr_ae
#print axioms EVIPaper.lintegral_transportGrowthMeasure
#print axioms EVIPaper.transportGrowth
#print axioms EVIPaper.toMeasure_transportGrowth
#print axioms EVIPaper.transportGrowthMeasure_comp_of_aemeasurable
#print axioms EVIPaper.transportGrowthMeasure_comp
#print axioms EVIPaper.integrable_sq_transportGrowthMeasure_iff
#print axioms EVIPaper.transportGrowth_comp
#print axioms EVIPaper.radialMarginal_transportGrowthMeasure
#print axioms EVIPaper.integrable_transportGrowthCost
#print axioms EVIPaper.hkDistance_sq_le_transportGrowth
#print axioms EVIPaper.hkDistance_sq_le_transportGrowth_of_aemeasurable
#print axioms EVIPaper.hkDistance_sq_le_transportGrowth_signed
#print axioms EVIPaper.hkDistance_sq_le_transportGrowth_split
#print axioms EVIPaper.exists_injective_borel_partition
#print axioms EVIPaper.countable_nonsingular_fibre
#print axioms EVIPaper.weighted_nonsingular_area

-- codex, checkpoint 4ay. Scaled finite and extended Borel weak duality.
#print axioms EVIPaper.dualSourceFactor
#print axioms EVIPaper.dualTargetFactor
#print axioms EVIPaper.measurable_dualSourceFactor
#print axioms EVIPaper.measurable_dualTargetFactor
#print axioms EVIPaper.cos_sq_le_dualFactor_product
#print axioms EVIPaper.ofReal_cos_sq_le_dualFactor_product
#print axioms EVIPaper.ae_positive_mem_of_homogeneousMarginalAt
#print axioms EVIPaper.hkCostInf_ennreal_factor_bound_on
#print axioms EVIPaper.hkCostInf_factor_bound_on
#print axioms EVIPaper.hk_weak_duality
#print axioms EVIPaper.dualSourcePotential
#print axioms EVIPaper.dualTargetPotential
#print axioms EVIPaper.dualSourcePotential_ae_eq_real
#print axioms EVIPaper.dualTargetPotential_ae_eq_real
#print axioms EVIPaper.hk_weak_duality_factors_on
#print axioms EVIPaper.hk_weak_duality_extended

-- codex, checkpoint 4az. Radial maps, the LET gradient and the finite contact fibre.
#print axioms EVIPaper.radialTan
#print axioms EVIPaper.radialArctan
#print axioms EVIPaper.radialTan_zero
#print axioms EVIPaper.radialArctan_zero
#print axioms EVIPaper.norm_radialTan
#print axioms EVIPaper.norm_radialArctan
#print axioms EVIPaper.norm_radialArctan_lt
#print axioms EVIPaper.radialArctan_radialTan
#print axioms EVIPaper.radialTan_radialArctan
#print axioms EVIPaper.bijOn_radialTan
#print axioms EVIPaper.shortLogCosCost
#print axioms EVIPaper.hasGradientAt_shortLogCosCost
#print axioms EVIPaper.shortLogCosCost_eq_letCost
#print axioms EVIPaper.finiteLETContactSet
#print axioms EVIPaper.gradient_eq_of_finite_contact
#print axioms EVIPaper.gradient_and_eq_add_radialArctan_of_contact
#print axioms EVIPaper.finiteLETContactSet_subset_singleton

-- codex, checkpoint 4ba. The forward generalized Hopf–Lax operator, its cone representation and minimizers.
#print axioms EVIPaper.hopfLaxCos
#print axioms EVIPaper.hopfLaxCos_nonneg
#print axioms EVIPaper.hopfLaxCos_le_one
#print axioms EVIPaper.hopfLaxCos_pos
#print axioms EVIPaper.hopfLaxCos_zero
#print axioms EVIPaper.hopfLaxCos_of_far
#print axioms EVIPaper.max_coneCos_zero_eq_hopfLaxCos
#print axioms EVIPaper.hopfLaxKernel
#print axioms EVIPaper.hopfLaxKernel_top
#print axioms EVIPaper.hopfLaxKernel_bot
#print axioms EVIPaper.hopfLaxKernel_regular
#print axioms EVIPaper.hopfLaxKernel_critical_pos
#print axioms EVIPaper.hopfLaxKernel_critical_zero
#print axioms EVIPaper.hopfLaxKernel_negative
#print axioms EVIPaper.hopfLaxKernel_le_cap
#print axioms EVIPaper.forwardHopfLax
#print axioms EVIPaper.forwardHopfLax_zero
#print axioms EVIPaper.forwardHopfLax_of_pos
#print axioms EVIPaper.forwardHopfLax_le_kernel
#print axioms EVIPaper.forwardHopfLax_le_cap
#print axioms EVIPaper.hopfLaxKernel_of_far
#print axioms EVIPaper.forwardHopfLax_eq_iInf_ball
#print axioms EVIPaper.hopfLaxRay
#print axioms EVIPaper.hopfLaxRay_zero
#print axioms EVIPaper.hopfLaxRayMinimizer
#print axioms EVIPaper.hopfLaxRay_at_minimizer
#print axioms EVIPaper.iInf_hopfLaxRay_of_pos
#print axioms EVIPaper.iInf_hopfLaxRay_top
#print axioms EVIPaper.iInf_hopfLaxRay_of_eq_zero_of_pos
#print axioms EVIPaper.iInf_hopfLaxRay_of_eq_zero_of_nonpos
#print axioms EVIPaper.iInf_hopfLaxRay_of_neg
#print axioms EVIPaper.iInf_hopfLaxRay_bot
#print axioms EVIPaper.iInf_hopfLaxRay_one_eq_kernel
#print axioms EVIPaper.iInf_hopfLaxRay_eq_kernel_mul_sq
#print axioms EVIPaper.quadraticActionInf
#print axioms EVIPaper.quadraticActionInf_antitoneOn
#print axioms EVIPaper.quadraticActionInf_upperSemicontinuousAt
#print axioms EVIPaper.quadraticActionInf_tendsto_left
#print axioms EVIPaper.lt_hopfLaxKernel_iff
#print axioms EVIPaper.hopfLaxKernel_posDenom_of_subcritical
#print axioms EVIPaper.lowerSemicontinuous_hopfLaxKernel
#print axioms EVIPaper.lowerSemicontinuous_hopfLaxCandidate
#print axioms EVIPaper.forwardHopfLaxArgmin
#print axioms EVIPaper.forwardHopfLaxArgmin_zero
#print axioms EVIPaper.mem_forwardHopfLaxArgmin_of_pos
#print axioms EVIPaper.forwardHopfLaxArgmin_of_posDenom
#print axioms EVIPaper.forwardHopfLaxArgmin_nonempty_isCompact_subset_ball
#print axioms EVIPaper.hopfLaxKernel_mono
#print axioms EVIPaper.forwardHopfLax_mono
#print axioms EVIPaper.forwardHopfLax_const
#print axioms EVIPaper.hopfLaxKernel_one_regular
#print axioms EVIPaper.hopfLaxKernel_floor
#print axioms EVIPaper.forwardHopfLax_sharp_bounds
#print axioms EVIPaper.forwardHopfLax_real_bounds
#print axioms EVIPaper.forwardHopfLax_ne_top_and_ne_bot
#print axioms EVIPaper.forwardHopfLax_eq_floor_iff
#print axioms EVIPaper.hasDerivAt_hopfLaxCos_sq
#print axioms EVIPaper.lipschitzWith_hopfLaxCos_sq
#print axioms EVIPaper.lipschitzWith_hopfLaxCos_sq_dist
#print axioms EVIPaper.convexOn_hopfLaxCos_sq_add_norm_sq
#print axioms EVIPaper.hopfLaxLambda
#print axioms EVIPaper.lipschitzWith_forwardHopfLax
#print axioms EVIPaper.concaveOn_forwardHopfLax_sub_norm_sq
#print axioms EVIPaper.forwardHopfLax_spatial_regularity
#print axioms EVIPaper.hopfLaxLambda_le_time_bound
#print axioms EVIPaper.forwardHopfLax_spatial_top
#print axioms EVIPaper.metricHopfLaxAction
#print axioms EVIPaper.metricHopfLax
#print axioms EVIPaper.metricHopfLax_le_candidate
#print axioms EVIPaper.metricHopfLaxAction_le_add
#print axioms EVIPaper.metricHopfLaxAction_eq_add_of_split
#print axioms EVIPaper.metricHopfLax_add_le_iterate
#print axioms EVIPaper.metricHopfLax_semigroup
#print axioms EVIPaper.IsMetricHopfLaxMinimizer
#print axioms EVIPaper.IsMetricHopfLaxMinimizer.concat
#print axioms EVIPaper.IsMetricHopfLaxMinimizer.split
#print axioms EVIPaper.PhysicalCone.exists_dist_split_of_base
#print axioms EVIPaper.PhysicalCone.exists_dist_split
#print axioms EVIPaper.le_hopfLaxKernel_coe_iff
#print axioms EVIPaper.hopfLaxKernel_coe_eq_iff
#print axioms EVIPaper.forwardHopfLax_product_of_coe
#print axioms EVIPaper.forwardHopfLax_cone_inequality_of_coe
#print axioms EVIPaper.forwardHopfLax_extended_product_of_lt_cap
#print axioms EVIPaper.forwardHopfLax_product
#print axioms EVIPaper.forwardHopfLax_cone_inequality
#print axioms EVIPaper.forwardHopfLax_extended_product
#print axioms EVIPaper.conePotentialLift
#print axioms EVIPaper.conePotentialLift_apex
#print axioms EVIPaper.conePotentialLift_positive
#print axioms EVIPaper.conePotentialLift_project
#print axioms EVIPaper.coneCoordinates_project_surjective
#print axioms EVIPaper.iInf_physicalCone_eq_iInf_project
#print axioms EVIPaper.costSq_project_eq_cos_pi
#print axioms EVIPaper.halfCostSq_project_eq_cos_half_pi
#print axioms EVIPaper.iInf_conePotentialLift_costSq_eq_iInf_ray
#print axioms EVIPaper.iInf_conePotentialLift_halfCostSq_eq_iInf_ray
#print axioms EVIPaper.forwardHopfLax_eq_quadraticActionInf
#print axioms EVIPaper.forwardHopfLax_mul_sq_eq_coneAction
#print axioms EVIPaper.forwardHopfLax_mul_sq_eq_halfConeAction
#print axioms EVIPaper.forwardHopfLax_antitoneOn
#print axioms EVIPaper.forwardHopfLax_tendsto_left
#print axioms EVIPaper.forwardHopfLax_eq_metricHopfLax
#print axioms EVIPaper.conePotentialLift_forwardHopfLax
#print axioms EVIPaper.forwardHopfLax_floor_le
#print axioms EVIPaper.forwardHopfLax_between_posDenom
#print axioms EVIPaper.forwardHopfLax_semigroup
#print axioms EVIPaper.forwardHopfLax_between
#print axioms EVIPaper.hopfLaxRay_eq_iInf_iff
#print axioms EVIPaper.hopfLaxRay_top_eq_iInf_iff
#print axioms EVIPaper.hopfLaxRadialRatio
#print axioms EVIPaper.hopfLaxRadialRatio_top
#print axioms EVIPaper.hopfLaxRadialRatio_coe
#print axioms EVIPaper.hopfLaxRay_eq_iInf_iff_sq_ratio
#print axioms EVIPaper.coneHopfLaxCandidate
#print axioms EVIPaper.coneHopfLaxCandidate_project
#print axioms EVIPaper.coneHopfLaxCandidate_eq_action_iff_base_and_ray
#print axioms EVIPaper.coneHopfLaxCandidate_eq_action_iff_base_and_sq
#print axioms EVIPaper.coneHopfLaxCandidate_eq_action_iff_exists_coordinates
#print axioms EVIPaper.continuous_forwardHopfLax_subcritical
#print axioms EVIPaper.forwardHopfLax_between_cone_inequality
#print axioms EVIPaper.forwardHopfLax_between_product
#print axioms EVIPaper.forwardHopfLax_between_extended_product
#print axioms EVIPaper.forwardHopfLax_between_argmin
#print axioms EVIPaper.hopfLaxRadialRatio_nonneg
#print axioms EVIPaper.hopfLaxRadialRatio_pos
#print axioms EVIPaper.forwardHopfLax_between_strict_floor
#print axioms EVIPaper.isMetricHopfLaxMinimizer_iff_argmin_and_sq
#print axioms EVIPaper.forwardHopfLaxArgmin_concat_steps
#print axioms EVIPaper.forwardHopfLaxArgmin_concat
#print axioms EVIPaper.forwardHopfLaxArgmin_of_dist_split
#print axioms EVIPaper.forwardHopfLaxArgmin_radius_pos_of_lt_cap
#print axioms EVIPaper.forwardHopfLaxArgmin_of_cone_geodesic
#print axioms EVIPaper.forwardHopfLax_eq_cap_iff
#print axioms EVIPaper.quadraticActionInf_conePotentialLift_apex
#print axioms EVIPaper.coneHopfLaxCandidate_target_apex_iff
#print axioms EVIPaper.coneHopfLaxCandidate_source_apex_of_cap
#print axioms EVIPaper.exists_coneHopfLax_minimizer_project
#print axioms EVIPaper.exists_coneHopfLax_minimizer

-- codex. Checkpoint 4bb, backward generalized Hopf–Lax evolution and terminal ratios.
#print axioms EVIPaper.backwardHopfLax
#print axioms EVIPaper.backwardHopfLaxArgmax
#print axioms EVIPaper.backwardHopfLax_zero
#print axioms EVIPaper.backwardHopfLaxArgmax_zero
#print axioms EVIPaper.neg_backwardHopfLax
#print axioms EVIPaper.neg_terminal_ge_half
#print axioms EVIPaper.lowerSemicontinuous_neg_terminal
#print axioms EVIPaper.backwardHopfLax_const
#print axioms EVIPaper.backwardHopfLax_sharp_bounds
#print axioms EVIPaper.backwardHopfLax_physical_bounds
#print axioms EVIPaper.backwardHopfLax_real_bounds
#print axioms EVIPaper.backwardHopfLax_ne_top_and_ne_bot
#print axioms EVIPaper.backwardHopfLax_eq_ceiling_iff
#print axioms EVIPaper.lipschitzWith_backwardHopfLax
#print axioms EVIPaper.convexOn_backwardHopfLax_add_norm_sq
#print axioms EVIPaper.backwardHopfLax_spatial_regularity
#print axioms EVIPaper.backwardHopfLax_of_forall_eq_bot
#print axioms EVIPaper.backwardHopfLax_spatial_bot
#print axioms EVIPaper.backwardHopfLax_between
#print axioms EVIPaper.backwardHopfLax_antitoneOn
#print axioms EVIPaper.backwardHopfLax_tendsto_right
#print axioms EVIPaper.backwardHopfLaxRadialRatio
#print axioms EVIPaper.backwardHopfLaxRadialRatio_bot
#print axioms EVIPaper.backwardHopfLaxRadialRatio_coe
#print axioms EVIPaper.backwardHopfLaxRadialRatio_between_of_finite
#print axioms EVIPaper.backwardHopfLaxRadialRatio_den_pos
#print axioms EVIPaper.backwardHopfLaxArgmax_concat
#print axioms EVIPaper.backwardHopfLaxArgmax_concat_real
#print axioms EVIPaper.exists_backwardHopfLaxArgmax_concat_infinite_ratio
#print axioms EVIPaper.backwardHopfLax_between_cone_inequality
#print axioms EVIPaper.backwardHopfLax_between_product
#print axioms EVIPaper.backwardHopfLax_between_extended_product
#print axioms EVIPaper.backwardHopfLax_between_argmax

-- codex, checkpoint 4bc. The Hopf–Lax contact set and its common gradient.
#print axioms EVIPaper.hopfLaxExtendedLambda
#print axioms EVIPaper.hopfLaxExtendedLambda_coe
#print axioms EVIPaper.hopfLaxExtendedLambda_top
#print axioms EVIPaper.hopfLaxExtendedLambda_nonneg
#print axioms EVIPaper.hopfLaxExtendedLambda_le_time_bound
#print axioms EVIPaper.forwardHopfLax_extended_regularity
#print axioms EVIPaper.backwardHopfLax_extended_regularity
#print axioms EVIPaper.ContactSandwichAt
#print axioms EVIPaper.ContactSandwichAt.hasGradientAt
#print axioms EVIPaper.exists_subgradient_of_convexOn_univ
#print axioms EVIPaper.exists_quadratic_subgradient_of_convexOn
#print axioms EVIPaper.exists_quadratic_supergradient_of_concaveOn
#print axioms EVIPaper.existsUnique_contactSandwichAt
#print axioms EVIPaper.lipschitzOnWith_contact_gradient_max
#print axioms EVIPaper.lipschitzOnWith_contact_gradient
#print axioms EVIPaper.norm_common_gradient_le_min
#print axioms EVIPaper.backwardHopfLax_le_of_le_forwardHopfLax
#print axioms EVIPaper.backwardHopfLax_le_iff_le_forwardHopfLax
#print axioms EVIPaper.backwardHopfLax_le_forwardHopfLax
#print axioms EVIPaper.hopfLaxContactSet
#print axioms EVIPaper.mem_hopfLaxContactSet
#print axioms EVIPaper.mem_hopfLaxContactSet_iff_toReal
#print axioms EVIPaper.isClosed_hopfLaxContactSet
#print axioms EVIPaper.hopfLaxAnnihilationSet
#print axioms EVIPaper.hopfLaxCreationSet
#print axioms EVIPaper.isClosed_hopfLaxAnnihilationSet
#print axioms EVIPaper.isClosed_hopfLaxCreationSet
#print axioms EVIPaper.forwardHopfLax_of_mem_annihilationSet
#print axioms EVIPaper.forwardHopfLax_one_of_mem_annihilationSet
#print axioms EVIPaper.hopfLaxAnnihilationSet_subset_contactSet
#print axioms EVIPaper.hopfLaxCreationSet_subset_contactSet
#print axioms EVIPaper.hopfLaxAnnihilationSet_eq_contact_floor
#print axioms EVIPaper.hopfLaxCreationSet_eq_contact_ceiling
#print axioms EVIPaper.hopfLaxContactGradient
#print axioms EVIPaper.hopfLaxContactGradient_spec
#print axioms EVIPaper.hopfLaxContactGradient_bounds
#print axioms EVIPaper.lipschitzOnWith_hopfLaxContactGradient
#print axioms EVIPaper.hopfLaxContactGradient_eq_zero_on_static

-- codex. Sharp time-dependent bounds for the common Hopf–Lax gradient.
#print axioms EVIPaper.norm_hopfLaxContactGradient_le_time_bound
#print axioms EVIPaper.HopfLaxCutoff.well
#print axioms EVIPaper.HopfLaxCutoff.initial
#print axioms EVIPaper.HopfLaxCutoff.terminal
#print axioms EVIPaper.HopfLaxCutoff.endpoint_bounds
#print axioms EVIPaper.HopfLaxCutoff.endpoint_semicontinuity
#print axioms EVIPaper.HopfLaxCutoff.neg_terminal_eq_well
#print axioms EVIPaper.HopfLaxCutoff.forward_well_one
#print axioms EVIPaper.HopfLaxCutoff.endpoint_admissible
#print axioms EVIPaper.HopfLaxCutoff.forward_well_subcritical
#print axioms EVIPaper.HopfLaxCutoff.contact_profiles_on_segment
#print axioms EVIPaper.HopfLaxCutoff.segment_subset_contactSet
#print axioms EVIPaper.HopfLaxCutoff.contactGradient_on_segment
#print axioms EVIPaper.HopfLaxCutoff.norm_contactGradient_at_pi_div_four
#print axioms EVIPaper.HopfLaxCutoff.lipschitzOnWith_contactGradient_iff
#print axioms EVIPaper.HopfLaxCutoff.uniform_lipschitzOnWith_contactGradient_iff
#print axioms EVIPaper.HopfLaxCutoff.uniform_norm_contactGradient_iff

-- codex, checkpoint 4bd. Signed Hopf–Lax characteristics, composition and endpoint jumps.
#print axioms EVIPaper.lipschitzWith_radialArctan
#print axioms EVIPaper.forwardHopfLaxArgmin_regular_of_slack
#print axioms EVIPaper.forwardHopfLax_target_of_hasGradientAt
#print axioms EVIPaper.eq_add_radialArctan_of_mem_forwardHopfLaxArgmin
#print axioms EVIPaper.hopfLaxCharFactor
#print axioms EVIPaper.hopfLaxCharTarget
#print axioms EVIPaper.hopfLaxCharGrowth
#print axioms EVIPaper.hopfLaxCharGrowth_sq
#print axioms EVIPaper.hopfLaxCharGrowth_nonneg
#print axioms EVIPaper.hopfLaxCharGrowth_pos
#print axioms EVIPaper.hopfLaxCharTarget_zero
#print axioms EVIPaper.hopfLaxCharGrowth_zero
#print axioms EVIPaper.hopfLaxCharTarget_zero_gradient
#print axioms EVIPaper.hopfLaxCharGrowth_zero_gradient
#print axioms EVIPaper.min_le_hopfLaxCharFactor
#print axioms EVIPaper.hopfLaxCharacteristicMap
#print axioms EVIPaper.hopfLaxCharacteristicGrowth
#print axioms EVIPaper.hopfLaxCharacteristicMap_self
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_self
#print axioms EVIPaper.forwardHopfLax_toReal_bounds
#print axioms EVIPaper.min_le_hopfLaxCharFactor_forward
#print axioms EVIPaper.hopfLaxCharFactor_forward_nonneg
#print axioms EVIPaper.hopfLaxCharFactor_forward_pos
#print axioms EVIPaper.hopfLaxCharFactor_zero_iff_static
#print axioms EVIPaper.hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero
#print axioms EVIPaper.hopfLaxCharacteristic_of_zero_gradient
#print axioms EVIPaper.hopfLaxCharacteristic_static_fibres
#print axioms EVIPaper.radialArctan_real_smul
#print axioms EVIPaper.analyticAt_hopfLaxCharTarget_growth
#print axioms EVIPaper.analyticOn_hopfLaxCharTarget_growth
#print axioms EVIPaper.analyticAt_hopfLaxCharacteristic
#print axioms EVIPaper.analyticAt_hopfLaxCharacteristic_of_noncollapsed
#print axioms EVIPaper.analyticOn_hopfLaxCharacteristic
#print axioms EVIPaper.continuousOn_hopfLaxCharacteristic
#print axioms EVIPaper.lipschitzOnWith_hopfLaxCharTarget_of_factor_ge
#print axioms EVIPaper.lipschitzOnWith_hopfLaxCharGrowth
#print axioms EVIPaper.hopfLaxCharacteristicMapLipBound
#print axioms EVIPaper.lipschitzOnWith_hopfLaxCharacteristicMap_of_factor_ge
#print axioms EVIPaper.lipschitzOnWith_hopfLaxCharacteristicMap
#print axioms EVIPaper.locallyLipschitzOn_hopfLaxCharacteristicMap
#print axioms EVIPaper.locallyLipschitzOn_hopfLaxCharacteristicMap_endpoints
#print axioms EVIPaper.lipschitzOnWith_hopfLaxCharacteristicGrowth
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_sq_le
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_sq_le_of_bounds
#print axioms EVIPaper.exists_uniform_bound_hopfLaxCharacteristicGrowth
#print axioms EVIPaper.hopfLaxCharGrowth_sq_mul_cos_sq
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.mk
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.argmin_eq
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.contact
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.reverse_mem
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.finite
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.short
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.sourceFactor_pos
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.growth_pos
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.product
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.growth_sq
#print axioms EVIPaper.hopfLaxCharacteristic_earlier
#print axioms EVIPaper.hopfLaxContactSet_reflect
#print axioms EVIPaper.hopfLax_reflected_admissible
#print axioms EVIPaper.hopfLaxContactGradient_reflect
#print axioms EVIPaper.hopfLaxCharacteristic_reflect
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.mk
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.argmax_eq
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.contact
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.reverse_mem
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.finite
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.short
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.sourceFactor_pos
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.growth_pos
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.product
#print axioms EVIPaper.IsLaterHopfLaxCharacteristic.growth_sq
#print axioms EVIPaper.hopfLaxCharacteristic_later
#print axioms EVIPaper.IsEarlierHopfLaxCharacteristic.growth_sq_eq_radialRatio
#print axioms EVIPaper.hopfLaxCharacteristic_ordered_decreasing
#print axioms EVIPaper.hopfLaxCharacteristicMap_mem_contactSet
#print axioms EVIPaper.hopfLaxCharacteristic_inverse
#print axioms EVIPaper.hopfLaxCharacteristic_comp_interior
#print axioms EVIPaper.hopfLaxCharacteristic_comp
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_eq_div
#print axioms EVIPaper.hopfLaxCharacteristicMap_mapsTo
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_zero_iff
#print axioms EVIPaper.hopfLaxCharacteristicEquiv
#print axioms EVIPaper.lipschitzWith_hopfLaxCharacteristicEquiv
#print axioms EVIPaper.HopfLaxCutoff.characteristic_to_zero_on_contact
#print axioms EVIPaper.HopfLaxCutoff.characteristic_to_one_on_contact
#print axioms EVIPaper.HopfLaxCutoff.characteristic_endpoints_on_open_segment
#print axioms EVIPaper.HopfLaxCutoff.characteristic_endpoint_discontinuities
#print axioms EVIPaper.HopfLaxCutoff.characteristic_endpoints_not_lipschitzOnWith

-- codex, checkpoint 4be. Density points, relative contact derivatives, symmetry and measurability.
#print axioms EVIPaper.FullDensityAt
#print axioms EVIPaper.ae_fullDensityAt
#print axioms EVIPaper.measure_sdiff_fullDensityAt
#print axioms EVIPaper.FullDensityAt.eventually_exists_direction
#print axioms EVIPaper.FullDensityAt.exists_points_at_scales
#print axioms EVIPaper.FullDensityAt.exists_common_scale
#print axioms EVIPaper.FullDensityAt.tangentConeAt_eq_univ
#print axioms EVIPaper.FullDensityAt.uniqueDiffWithinAt
#print axioms EVIPaper.FullDensityAt.eq_fderivWithin
#print axioms EVIPaper.FullDensityAt.eventually_exists_dist_le_mul
#print axioms EVIPaper.FullDensityAt.hasFDerivAt_of_lipschitzOnWith
#print axioms EVIPaper.FullDensityAt.hasFDerivAt_of_lipschitzWith
#print axioms EVIPaper.FullDensityAt.hasFDerivAt_extension
#print axioms EVIPaper.FullDensityAt.fderivWithin_comp_image
#print axioms EVIPaper.fullDensityAt_iff_openBall
#print axioms EVIPaper.measurableSet_fullDensityAt
#print axioms EVIPaper.CyclicallyMonotoneLinear
#print axioms EVIPaper.CyclicallyMonotoneLinear.isSymmetric
#print axioms EVIPaper.cyclicallyMonotoneLinear_of_support_of_common_scales
#print axioms EVIPaper.FullDensityAt.isSymmetric_fderivWithin_of_support
#print axioms EVIPaper.hopfLaxDensitySet
#print axioms EVIPaper.hopfLaxDifferentiabilitySet
#print axioms EVIPaper.hopfLaxContactDifferential
#print axioms EVIPaper.measurable_hopfLaxContactSet
#print axioms EVIPaper.measure_hopfLaxContactSet_sdiff_densitySet
#print axioms EVIPaper.eq_of_hasFDerivWithinAt_hopfLaxDensitySet
#print axioms EVIPaper.measure_hopfLaxContactSet_sdiff_differentiabilitySet
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxContactGradient
#print axioms EVIPaper.ContactSandwichAt.shifted_lower_support
#print axioms EVIPaper.isSymmetric_of_hasFDerivWithinAt_hopfLaxContactGradient
#print axioms EVIPaper.isSymmetric_hopfLaxContactDifferential
#print axioms EVIPaper.hasFDerivAt_hopfLaxContactGradient_extension
#print axioms EVIPaper.hopfLaxDifferentiabilitySet_eq_inter_extension
#print axioms EVIPaper.measurableSet_hopfLaxDensitySet
#print axioms EVIPaper.measurableSet_hopfLaxDifferentiabilitySet
#print axioms EVIPaper.exists_measurable_hopfLaxContactDifferential

-- codex. R5.6, relative derivatives of the characteristics and their Jacobian determinants.
#print axioms EVIPaper.contDiff_radialArctan
#print axioms EVIPaper.fderiv_radialArctan_zero
#print axioms EVIPaper.isBigO_fderiv_radialArctan_sub_id
#print axioms EVIPaper.contDiff_det_endomorphism
#print axioms EVIPaper.FullDensityAt.norm_le_mul_fderivWithin
#print axioms EVIPaper.FullDensityAt.injective_fderivWithin_of_dist_le
#print axioms EVIPaper.FullDensityAt.exists_continuousLinearEquiv_of_dist_le
#print axioms EVIPaper.FullDensityAt.det_ne_zero_of_dist_le
#print axioms EVIPaper.hopfLaxJacobianOperator
#print axioms EVIPaper.hopfLaxJacobianOperator_zero
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxCharTarget
#print axioms EVIPaper.hopfLaxCharacteristicDifferential
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxCharacteristicMap
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.hopfLaxCharacteristicDifferential_eq_jacobianOperator
#print axioms EVIPaper.hopfLaxCharacteristicDifferential_comp
#print axioms EVIPaper.contDiffAt_hopfLaxJacobianOperator
#print axioms EVIPaper.hopfLaxCharacteristicJacobian
#print axioms EVIPaper.hopfLaxCharacteristicDifferential_self
#print axioms EVIPaper.hopfLaxCharacteristicJacobian_self
#print axioms EVIPaper.contDiffAt_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.contDiffOn_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.norm_le_mul_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.exists_equiv_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.hopfLaxCharacteristicJacobian_pos
#print axioms EVIPaper.hopfLaxCharacteristicJacobian_limit_nonneg
#print axioms EVIPaper.hopfLaxCharacteristicDifferential_regular_target
#print axioms EVIPaper.isBigO_hopfLaxJacobianOperator_sub_quadratic
#print axioms EVIPaper.isBigO_hopfLaxCharacteristicDifferential_sub_quadratic

-- codex, checkpoint 4bg. Full-measure characteristic curvature and scalar energy convexity.
#print axioms EVIPaper.deriv_eq_of_isBigO_sub_quadratic
#print axioms EVIPaper.fderiv_det_endomorphism_one_apply
#print axioms EVIPaper.hasDerivAt_det_endomorphism_at_one
#print axioms EVIPaper.hasDerivAt_deriv_det_endomorphism_at_one
#print axioms EVIPaper.trace_square_eq_sum_norm_sq
#print axioms EVIPaper.sq_trace_le_finrank_mul_trace_square
#print axioms EVIPaper.sq_trace_eq_trace_square_of_finrank_one
#print axioms EVIPaper.normalized_secondDeriv_mul_rpow
#print axioms EVIPaper.characteristicCurvature_of_normalized_derivs
#print axioms EVIPaper.HopfLaxRationalTime
#print axioms EVIPaper.hopfLaxRationalDifferentiabilitySet
#print axioms EVIPaper.hopfLaxCharacteristicMap_mem_differentiabilitySet_of_rational
#print axioms EVIPaper.hopfLaxRationalDifferentiabilitySet_eq_iInter_image
#print axioms EVIPaper.hopfLaxCharacteristicMap_mem_rationalDifferentiabilitySet
#print axioms EVIPaper.measurableSet_hopfLaxRationalDifferentiabilitySet
#print axioms EVIPaper.measure_image_eq_zero_of_lipschitzOnWith
#print axioms EVIPaper.measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet
#print axioms EVIPaper.hasDerivAt_pair_of_recentered_mul
#print axioms EVIPaper.hasDerivAt_pair_hopfLaxCharGrowth_zero
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_pos
#print axioms EVIPaper.hasDerivAt_pair_hopfLaxCharacteristicGrowth
#print axioms EVIPaper.hasDerivAt_pair_det_hopfLaxJacobianOperator_zero
#print axioms EVIPaper.hasDerivAt_pair_hopfLaxCharacteristicJacobian
#print axioms EVIPaper.hopfLaxCharacteristicRho
#print axioms EVIPaper.hopfLaxCharacteristicRho_pos
#print axioms EVIPaper.contDiffAt_hopfLaxCharacteristicRho
#print axioms EVIPaper.hopfLaxCharacteristic_curvature_at_image
#print axioms EVIPaper.hopfLaxCharacteristic_curvature
#print axioms EVIPaper.convexOn_scaled_curve_of_characteristicCurvature
#print axioms EVIPaper.Nfun_scaled_growth_jacobian
#print axioms EVIPaper.hopfLaxCharacteristic_sufficientCurvature
#print axioms EVIPaper.convexOn_hopfLaxCharacteristic_energy
#print axioms EVIPaper.convexOn_hopfLaxCharacteristic_energy_unscaled
#print axioms EVIPaper.convexOn_hopfLaxCharacteristic_densityIntegrand

-- codex. Borel optimality, marginal uniqueness and far support (4bh).
#print axioms EVIPaper.LogEntropyTransport.exists_logDensity_optimalDualPair
#print axioms EVIPaper.LogEntropyTransport.exists_borelOptimalDualPair
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.factors_ae_eq
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.factors_ae_eq_rnDeriv
#print axioms EVIPaper.LogEntropyTransport.isBorelOptimalDualPair_iff_factors_ae_eq_rnDeriv
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_log_densities
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_near_far_values
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_real_contact
#print axioms EVIPaper.LogEntropyTransport.marginal_eq_of_minimizes
#print axioms EVIPaper.mem_prod_measure_support
#print axioms EVIPaper.exists_conull_rectangle_of_ae_closed_relation
#print axioms EVIPaper.LogEntropyTransport.exists_conull_cos_sq_le_mul_of_ae
#print axioms EVIPaper.LogEntropyTransport.densityGraphSupport
#print axioms EVIPaper.LogEntropyTransport.measurableSet_densityGraphSupport
#print axioms EVIPaper.LogEntropyTransport.measure_compl_densityGraphSupport
#print axioms EVIPaper.LogEntropyTransport.exists_violating_rectangle_of_graph_support
#print axioms EVIPaper.LogEntropyTransport.exists_conull_cos_sq_le_mul_of_rectangles
#print axioms EVIPaper.LogEntropyTransport.exists_conull_finite_ennreal_cos_sq_le_mul_of_toReal
#print axioms EVIPaper.LogEntropyTransport.exists_conull_finite_ennreal_cos_sq_le_mul_of_ae
#print axioms EVIPaper.LogEntropyTransport.ae_inversePair_matched_and_short_of_rnDeriv_contact
#print axioms EVIPaper.LogEntropyTransport.objective_add_twice_mass_of_rnDeriv_contact
#print axioms EVIPaper.LogEntropyTransport.minimizes_of_rnDeriv_contact
#print axioms EVIPaper.LogEntropyTransport.minimizes_of_density_contact
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.measurable_left
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.measurable_right
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.integrable_left
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.integrable_right
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.measurableSet_left
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.measurableSet_right
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.full_left
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.full_right
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.nonneg_left
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.nonneg_right
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.product_bound
#print axioms EVIPaper.LogEntropyTransport.DualFactorsOn.mass_sub_sq_le_integrals
#print axioms EVIPaper.LogEntropyTransport.attaining_dualFactors_ae_unique
#print axioms EVIPaper.LogEntropyTransport.dualFactorsOn_of_ennreal_rectangle
#print axioms EVIPaper.LogEntropyTransport.dualFactorsOn_extended
#print axioms EVIPaper.LogEntropyTransport.extended_attains_iff_factor_mass
#print axioms EVIPaper.LogEntropyTransport.activeSupport
#print axioms EVIPaper.LogEntropyTransport.farSupport
#print axioms EVIPaper.LogEntropyTransport.measurableSet_activeSupport
#print axioms EVIPaper.LogEntropyTransport.measurableSet_farSupport
#print axioms EVIPaper.LogEntropyTransport.ae_mem_activeSupports_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.marginals_ac_activeSupport_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.marginals_ac_activeSupport_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.marginals_null_farSupport_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.density_pos_on_activeSupport_of_rectangle
#print axioms EVIPaper.LogEntropyTransport.activeSupport_ac_marginals_of_rectangle
#print axioms EVIPaper.LogEntropyTransport.densitySupportSet
#print axioms EVIPaper.LogEntropyTransport.measurableSet_densitySupportSet
#print axioms EVIPaper.LogEntropyTransport.ae_density_zero_on_farSupport
#print axioms EVIPaper.LogEntropyTransport.ae_mem_densitySupportSet
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.measurableSet
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.conull
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.subset_support
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.finite
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.pos_near
#print axioms EVIPaper.LogEntropyTransport.IsEndpointDensitySet.zero_far
#print axioms EVIPaper.LogEntropyTransport.exists_conull_rnDeriv_product_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.exists_optimal_density_sets
#print axioms EVIPaper.LogEntropyTransport.marginals_equivalent_activeSupport_of_minimizes
#print axioms EVIPaper.dualSourceFactor_log_inverse
#print axioms EVIPaper.dualTargetFactor_log_inverse
#print axioms EVIPaper.dualSourceFactor_injective
#print axioms EVIPaper.dualTargetFactor_injective
#print axioms EVIPaper.LogEntropyTransport.logDensitySourcePotential
#print axioms EVIPaper.LogEntropyTransport.logDensityTargetPotential
#print axioms EVIPaper.LogEntropyTransport.dualSourceFactor_logDensitySourcePotential
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_logDensityTargetPotential
#print axioms EVIPaper.LogEntropyTransport.measurable_logDensitySourcePotential
#print axioms EVIPaper.LogEntropyTransport.measurable_logDensityTargetPotential
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.measurable_source
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.measurable_target
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.sourceFactor_lt_top
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.targetFactor_lt_top
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.admissible
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.sourcePotential_integrable
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.targetPotential_integrable
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.value_eq
#print axioms EVIPaper.LogEntropyTransport.logDensityPotentials_admissible
#print axioms EVIPaper.LogEntropyTransport.isBorelOptimalDualPair_logDensity_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.restrict_compl_activeSupport_eq_farSupport
#print axioms EVIPaper.LogEntropyTransport.singularParts_eq_restrict_farSupport_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.farSupport_eq_empty_of_positive_balls
#print axioms EVIPaper.LogEntropyTransport.singularParts_eq_zero_of_positive_balls
#print axioms EVIPaper.LogEntropyTransport.minimizes_iff_density_contact
#print axioms EVIPaper.LogEntropyTransport.finitePlan_minimizes_iff_density_contact
#print axioms EVIPaper.LogEntropyTransport.ae_rnDeriv_mul_eq_cos_sq_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_add_twice_mass_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_div_eq_integral_rnDeriv_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.optimizerContact_of_objective_eq_hkDistance_sq
#print axioms EVIPaper.LogEntropyTransport.klDiv_add_restrict_increment
#print axioms EVIPaper.LogEntropyTransport.cos_sq_le_mul_of_minimizes_on_rectangle
#print axioms EVIPaper.exists_real_dual_contact_of_factor_eq
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_transformed_contact

-- codex. Tight optimal potentials (4bi), their domains and the optimal-plan converse.
#print axioms EVIPaper.LogEntropyTransport.dualFactor_product_of_logFiniteContact
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.marginals_and_finite_contact
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.support_subset_logContactSet
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.marginals_concentrated_on_open_domains
#print axioms EVIPaper.LogEntropyTransport.ae_logFiniteContact_of_marginals
#print axioms EVIPaper.LogEntropyTransport.minimizes_of_marginals_and_support_logContactSet
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.minimizes_iff_marginals_and_support
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_domains
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.support_subset_closure_domains
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.thickening_support_subset_domains
#print axioms EVIPaper.LogEntropyTransport.exists_borelOptimalDualPair_far_poles_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.monotone_dualSourceFactor
#print axioms EVIPaper.LogEntropyTransport.antitone_dualTargetFactor
#print axioms EVIPaper.LogEntropyTransport.lowerSemicontinuous_dualSourceFactor_comp
#print axioms EVIPaper.LogEntropyTransport.lowerSemicontinuous_dualTargetFactor_comp
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.of_improvement
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_logForward_one
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_logBackward_one
#print axioms EVIPaper.LogEntropyTransport.log_tight_iff_hopfLax_tight
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.toIsBorelOptimalDualPair
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.source_tight
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.target_tight
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.semicontinuous
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.domains
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.tighten
#print axioms EVIPaper.LogEntropyTransport.exists_tightOptimalDualPair_far_poles_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.exists_tightOptimalDualPair
#print axioms EVIPaper.LogEntropyTransport.logFiniteContact
#print axioms EVIPaper.LogEntropyTransport.logContactSet
#print axioms EVIPaper.LogEntropyTransport.logFiniteContact_eq_logContactSet_inter
#print axioms EVIPaper.LogEntropyTransport.exp_eq_hopfLaxCos_of_log_contact
#print axioms EVIPaper.LogEntropyTransport.isClosed_logContactSet_of_admissible
#print axioms EVIPaper.LogEntropyTransport.isClosed_logContactSet_logBackward
#print axioms EVIPaper.LogEntropyTransport.logBackward
#print axioms EVIPaper.LogEntropyTransport.logForward
#print axioms EVIPaper.LogEntropyTransport.sub_cost_le_logBackward
#print axioms EVIPaper.LogEntropyTransport.logForward_le_add_cost
#print axioms EVIPaper.LogEntropyTransport.logBackward_le_iff
#print axioms EVIPaper.LogEntropyTransport.le_logForward_iff
#print axioms EVIPaper.LogEntropyTransport.logBackward_admissible
#print axioms EVIPaper.LogEntropyTransport.logTransforms_galoisConnection
#print axioms EVIPaper.LogEntropyTransport.logBackward_logForward_le
#print axioms EVIPaper.LogEntropyTransport.le_logForward_logBackward
#print axioms EVIPaper.LogEntropyTransport.logBackward_logForward_logBackward
#print axioms EVIPaper.LogEntropyTransport.logForward_logBackward_logForward
#print axioms EVIPaper.LogEntropyTransport.logForward_eq_neg_logBackward_neg
#print axioms EVIPaper.LogEntropyTransport.lowerSemicontinuous_logBackward
#print axioms EVIPaper.LogEntropyTransport.upperSemicontinuous_logForward
#print axioms EVIPaper.LogEntropyTransport.isOpen_logBackward_gt_bot
#print axioms EVIPaper.LogEntropyTransport.isOpen_logForward_lt_top
#print axioms EVIPaper.LogEntropyTransport.bot_lt_logBackward_iff
#print axioms EVIPaper.LogEntropyTransport.logForward_lt_top_iff
#print axioms EVIPaper.LogEntropyTransport.logBackward_domain_eq_thickening
#print axioms EVIPaper.LogEntropyTransport.logForward_domain_eq_thickening
#print axioms EVIPaper.LogEntropyTransport.self_le_logBackward
#print axioms EVIPaper.LogEntropyTransport.logForward_le_self
#print axioms EVIPaper.LogEntropyTransport.logBackward_extrema_bounds
#print axioms EVIPaper.LogEntropyTransport.isOpen_logBackward_finiteInterior
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_one_coe
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_one_coe
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_neg
#print axioms EVIPaper.LogEntropyTransport.continuous_dualTargetPotential
#print axioms EVIPaper.LogEntropyTransport.strictMono_dualTargetPotential_one
#print axioms EVIPaper.LogEntropyTransport.strictMono_dualSourcePotential_one
#print axioms EVIPaper.LogEntropyTransport.continuous_dualSourcePotential
#print axioms EVIPaper.LogEntropyTransport.lowerSemicontinuous_dualSourcePotential_one
#print axioms EVIPaper.LogEntropyTransport.upperSemicontinuous_dualTargetPotential_one
#print axioms EVIPaper.LogEntropyTransport.half_floor_le_dualSourcePotential_one
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_one_le_half_cap
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_one_admissible
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_one_add_shortCost

-- codex. The first-order Monge problem, completed-source competitors and cone-valued uniqueness (4bj).
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_factor_ne_zero_iff_active
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.farTarget_null_iff_factor_ne_zero
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.farTarget_null_iff_lt_top
#print axioms EVIPaper.LogEntropyTransport.ae_mem_source_set_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_sourceFactor_zero_off
#print axioms EVIPaper.LogEntropyTransport.dualSourceFactor_toReal_of_finite
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_toReal_of_finite
#print axioms EVIPaper.LogEntropyTransport.hasGradientAt_dualSourcePotential_toReal
#print axioms EVIPaper.LogEntropyTransport.logMonge_coordinates_dualSourcePotential
#print axioms EVIPaper.LogEntropyTransport.ae_growth_sq_eq_source_mul_inv_target_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.monge_push_and_cost_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.measure_eq_graphMap_of_ae
#print axioms EVIPaper.LogEntropyTransport.integrable_sq_of_transportGrowthMeasure_eq
#print axioms EVIPaper.LogEntropyTransport.integral_sq_of_transportGrowthMeasure_eq
#print axioms EVIPaper.LogEntropyTransport.graphPlan_eq_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.graphPlan_eq_active_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.eq_of_minimizes_on_graph
#print axioms EVIPaper.LogEntropyTransport.LogMongeRegularOn
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_logMongeTarget_of_minimizes
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.existsUnique_minimizing_plan_eq_logMongeGraph
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_logMongeGrowth_sq_eq_ratio
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.isOptimalMongePair_logMonge
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_eq_logMonge_of_optimal
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_cone_eq_logMonge_of_optimal
#print axioms EVIPaper.LogEntropyTransport.integrable_sq_of_transportGrowthMeasure_eq_ae
#print axioms EVIPaper.LogEntropyTransport.mongeCost
#print axioms EVIPaper.LogEntropyTransport.mongeCost_congr_ae
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.aemeasurable_target
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.aemeasurable_growth
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.weightedImage
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.cost_eq
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.integrable_sq
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.of_congr_ae
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.measurableRepresentatives
#print axioms EVIPaper.LogEntropyTransport.integrable_and_hkDistance_sq_le_mongeCost_of_push
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_le_mongeCost_of_push
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.minimizes
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_monge_contact_of_transportGrowth
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.ae_monge_unique_of_calibrated
#print axioms EVIPaper.LogEntropyTransport.logMongeTarget
#print axioms EVIPaper.LogEntropyTransport.logMongeGrowth
#print axioms EVIPaper.LogEntropyTransport.logMongeTarget_of_mem
#print axioms EVIPaper.LogEntropyTransport.logMongeTarget_of_notMem
#print axioms EVIPaper.LogEntropyTransport.logMongeGrowth_coe_of_mem
#print axioms EVIPaper.LogEntropyTransport.logMongeGrowth_of_notMem
#print axioms EVIPaper.LogEntropyTransport.logMongeGrowth_pos
#print axioms EVIPaper.LogEntropyTransport.dist_logMongeTarget_lt
#print axioms EVIPaper.LogEntropyTransport.cos_dist_logMongeTarget
#print axioms EVIPaper.LogEntropyTransport.logMongeGrowth_mul_hopfLaxCos
#print axioms EVIPaper.LogEntropyTransport.eq_logMongeTarget_of_mem_logFiniteContact
#print axioms EVIPaper.LogEntropyTransport.measurable_logMongeGradient
#print axioms EVIPaper.LogEntropyTransport.measurable_logMongeTarget
#print axioms EVIPaper.LogEntropyTransport.measurable_logMongeGrowth

-- codex. LMS23 Theorem 5.1, endpoint integrability and subinterval dual bounds (4bk).
#print axioms EVIPaper.hopfLaxCos_sq_le_factor_product_of_le_forwardHopfLax
#print axioms EVIPaper.hopfLaxCos_sq_le_product_of_admissible
#print axioms EVIPaper.hk_weak_duality_of_le_forwardHopfLax
#print axioms EVIPaper.forwardHopfLax_timeStep_floor
#print axioms EVIPaper.forwardHopfLax_timeStep_cap
#print axioms EVIPaper.backwardHopfLax_timeStep_floor
#print axioms EVIPaper.backwardHopfLax_timeStep_cap
#print axioms EVIPaper.forwardHopfLax_timeStep_order
#print axioms EVIPaper.backwardHopfLax_timeStep_order
#print axioms EVIPaper.hopfLaxContactSet_zero_of_tight
#print axioms EVIPaper.hopfLaxContactSet_one_of_tight
#print axioms EVIPaper.LogEntropyTransport.ProfileIntegralData
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.endpoint_profile_data
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.endpoint_integral_eq
#print axioms EVIPaper.LogEntropyTransport.forwardHopfLax_profile_data
#print axioms EVIPaper.LogEntropyTransport.backwardHopfLax_profile_data
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.profile_data_at
#print axioms EVIPaper.forwardHopfLax_timeStep_factor_product
#print axioms EVIPaper.backwardHopfLax_timeStep_factor_product
#print axioms EVIPaper.Sec2.IsGeodesic.dual_increment_eq
#print axioms EVIPaper.support_subset_hopfLaxContactSet_of_integral_eq
#print axioms EVIPaper.LogEntropyTransport.profileIntegral
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.geodesic_dual_attainment
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.support_subset_hopfLaxContactSet

-- codex. LMS23 Theorem 5.2, characteristic Monge representations and their uniqueness (4bl).
#print axioms EVIPaper.LogEntropyTransport.stepSourceLog
#print axioms EVIPaper.LogEntropyTransport.stepTargetLog
#print axioms EVIPaper.LogEntropyTransport.stepTargetLog_bot
#print axioms EVIPaper.LogEntropyTransport.stepTargetLog_top
#print axioms EVIPaper.LogEntropyTransport.stepTargetLog_coe
#print axioms EVIPaper.LogEntropyTransport.measurable_stepSourceLog
#print axioms EVIPaper.LogEntropyTransport.measurable_stepTargetLog
#print axioms EVIPaper.LogEntropyTransport.dualSourceFactor_stepSourceLog
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_stepSourceLog
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_stepTargetLog_coe
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_stepTargetLog_of_finite
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_stepTargetLog_top
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_stepTargetLog_bot
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_stepTargetLog_ne_zero
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_stepTargetLog
#print axioms EVIPaper.continuous_toReal_backwardHopfLax_monge
#print axioms EVIPaper.coe_toReal_backwardHopfLax_monge
#print axioms EVIPaper.backwardHopfLax_monge_sourceFactor_lower
#print axioms EVIPaper.backwardHopfLax_monge_sourceFactor_nonneg
#print axioms EVIPaper.backwardHopfLax_monge_target_lt_cap
#print axioms EVIPaper.backwardHopfLax_monge_targetFactor_lower
#print axioms EVIPaper.backwardHopfLax_monge_factor_product
#print axioms EVIPaper.LogEntropyTransport.dualSourceFactor_neg
#print axioms EVIPaper.LogEntropyTransport.dualTargetFactor_neg
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_neg
#print axioms EVIPaper.LogEntropyTransport.dualSourcePotential_neg_fun
#print axioms EVIPaper.LogEntropyTransport.dualTargetPotential_neg_fun
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.reflect
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.reflect_geodesicEndpoints
#print axioms EVIPaper.LogEntropyTransport.isBorelOptimalDualPair_stepLog
#print axioms EVIPaper.LogEntropyTransport.IsUniqueMongeSolution
#print axioms EVIPaper.LogEntropyTransport.IsUniqueMongeSolution.of_congr_ae
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.uniqueMongeSolution_logMonge
#print axioms EVIPaper.LogEntropyTransport.isTightOptimalDualPair_zero_self
#print axioms EVIPaper.LogEntropyTransport.uniqueMongeSolution_self
#print axioms EVIPaper.LogEntropyTransport.stepMongeDomain
#print axioms EVIPaper.LogEntropyTransport.measurableSet_stepMongeDomain
#print axioms EVIPaper.LogEntropyTransport.stepMongeDomain_eq_contactSet_of_interior
#print axioms EVIPaper.LogEntropyTransport.stepSourceLog_regularAt
#print axioms EVIPaper.LogEntropyTransport.stepMongeDomain_one_eq_diff_annihilationSet
#print axioms EVIPaper.LogEntropyTransport.logMongeRegularOn_stepSourceLog
#print axioms EVIPaper.LogEntropyTransport.logMonge_eq_characteristic_later
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_mem_hopfLaxContactSet
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.backward_stepLog_optimal
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.step_active_and_far
#print axioms EVIPaper.measurable_hopfLaxContactGradient
#print axioms EVIPaper.measurable_hopfLaxCharacteristicMap
#print axioms EVIPaper.measurable_hopfLaxCharacteristicGrowth
#print axioms EVIPaper.measurable_hopfLaxCharacteristicGrowth_toNNReal
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_monge_later
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_monge
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_weightedImage_and_cost
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_monge_on_contact
#print axioms EVIPaper.LogEntropyTransport.IsUniqueMongeSolution.cone_unique
#print axioms EVIPaper.LogEntropyTransport.IsUniqueMongeSolution.unique_graph_plan

-- codex. Restriction along characteristics and the squared speed in LMS23 Theorem 5.4 (4bm).
#print axioms EVIPaper.Sec2.isGeodesic_of_dist_sq_bounds
#print axioms EVIPaper.exists_bound_hopfLaxCharacteristicData
#print axioms EVIPaper.exists_uniform_bound_hopfLaxCharacteristicGrowth_sq
#print axioms EVIPaper.integrable_hopfLaxCharacteristicEnergy
#print axioms EVIPaper.integrable_sq_hopfLaxCharacteristicGrowth
#print axioms EVIPaper.integrable_sq_hopfLaxCharacteristicGrowth_toNNReal
#print axioms EVIPaper.hopfLaxRestrictionMeasure
#print axioms EVIPaper.toMeasure_hopfLaxRestrictionMeasure
#print axioms EVIPaper.hopfLaxRestrictionMeasure_self
#print axioms EVIPaper.ae_mem_contactSet_hopfLaxRestrictionMeasure
#print axioms EVIPaper.hopfLaxChar_cost_le
#print axioms EVIPaper.hopfLaxCharacteristic_cost_le
#print axioms EVIPaper.hkDistance_sq_hopfLaxRestriction_le
#print axioms EVIPaper.integral_transportGrowthMeasure
#print axioms EVIPaper.hopfLaxCharacteristic_growth_sq_mul_value
#print axioms EVIPaper.hopfLaxRestriction_integral_increment
#print axioms EVIPaper.hopfLaxRestriction_dual_lower
#print axioms EVIPaper.hopfLaxRestriction_isGeodesic
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_isGeodesic_of_support
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_isGeodesic_restrict

-- codex. Interior and endpoint densities along HK geodesics (4bn).
#print axioms EVIPaper.transportGrowthMeasure_ae_pullback
#print axioms EVIPaper.measure_eq_zero_of_transportGrowth_image_eq_zero
#print axioms EVIPaper.density_mul_abs_det_of_map_withDensity
#print axioms EVIPaper.exists_biLipschitz_borel_partition
#print axioms EVIPaper.withDensity_fibreSum_eq_map
#print axioms EVIPaper.withDensity_fibreSum_of_concentrated
#print axioms EVIPaper.measure_image_eq_zero_of_locallyLipschitzOn
#print axioms EVIPaper.restrict_absolutelyContinuous_of_transportGrowth
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.absolutelyContinuous_of_interior
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.absolutelyContinuous_of_initial_creation
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.absolutelyContinuous_of_endpoints
#print axioms EVIPaper.LogEntropyTransport.mem_creationSet_dualTargetPotential_iff
#print axioms EVIPaper.LogEntropyTransport.IsBorelOptimalDualPair.restrict_creation_eq_farSupport
#print axioms EVIPaper.LogEntropyTransport.absolutelyContinuous_of_initial_farTarget
#print axioms EVIPaper.LogEntropyTransport.absolutelyContinuous_of_initial_singularPart
#print axioms EVIPaper.hopfLaxTransportedDensity
#print axioms EVIPaper.hopfLaxInterior_injOn_contact
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxCharacteristicMap_rationalSet
#print axioms EVIPaper.hopfLaxInterior_lintegral_image
#print axioms EVIPaper.hopfLaxInterior_measure_contact_sdiff_image
#print axioms EVIPaper.hopfLaxInterior_density_ae_of_weightedImage
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_density_ae
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_rnDeriv_ae
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_rnDeriv_toReal_ae
#print axioms EVIPaper.hopfLaxZeroGradientSet
#print axioms EVIPaper.hopfLax_staticSets_subset_zeroGradientSet
#print axioms EVIPaper.measurableSet_hopfLaxZeroGradientSet
#print axioms EVIPaper.hopfLaxContactDifferential_eq_zero_of_static_density
#print axioms EVIPaper.hopfLaxCharacteristicJacobian_eq_one_of_static_density
#print axioms EVIPaper.ae_hopfLaxStaticDensity
#print axioms EVIPaper.ae_hopfLaxTransportedDensity_static
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.static_restrict_measure
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.static_rnDeriv_ae
#print axioms EVIPaper.continuousAt_hopfLaxTransportedDensity
#print axioms EVIPaper.tendsto_hopfLaxTransportedDensity_of_regular
#print axioms EVIPaper.hopfLaxTransportedDensity_pos_lt_top
#print axioms EVIPaper.hopfLaxCriticalDensitySet
#print axioms EVIPaper.hopfLaxDensitySource_concentrated
#print axioms EVIPaper.measure_hopfLaxCriticalDensitySet_eq_zero
#print axioms EVIPaper.hopfLaxRegularDensitySet
#print axioms EVIPaper.exists_measurable_hopfLaxCharacteristicDifferential
#print axioms EVIPaper.exists_measurable_hopfLaxCharacteristicJacobian
#print axioms EVIPaper.measurableSet_hopfLaxRegularDensitySet
#print axioms EVIPaper.measurable_hopfLaxTransportedDensity_regularSet
#print axioms EVIPaper.mem_hopfLaxRegularDensitySet_iff_static
#print axioms EVIPaper.hasFDerivWithinAt_hopfLaxRegularDensitySet
#print axioms EVIPaper.hopfLaxRegularDensitySet_biLipschitz_partition
#print axioms EVIPaper.hopfLaxRegularDensitySet_area
#print axioms EVIPaper.hopfLaxEndpoint_withDensity_fibreSum
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_endpoint_density_sum
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_endpoint_rnDeriv_sum

-- codex. Lebesgue decomposition along a given HK geodesic (4bo).
#print axioms EVIPaper.HKMeasure.acPart
#print axioms EVIPaper.HKMeasure.singularPart
#print axioms EVIPaper.transportGrowthMeasure_add
#print axioms EVIPaper.HKMeasure.eq_lebesgueParts_of_add
#print axioms EVIPaper.measure_preimage_hopfLaxCharacteristicMap_inter_contact_eq_zero
#print axioms EVIPaper.hopfLaxCharacteristic_transport_absolutelyContinuous
#print axioms EVIPaper.mutuallySingular_transportGrowthMeasure_of_locallyLipschitzOn
#print axioms EVIPaper.mutuallySingular_hopfLaxTransportGrowth
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_lebesgue_splitting
#print axioms EVIPaper.LogEntropyTransport.exists_geodesic_lebesgue_splitting

-- codex. LMS sufficiency for the concrete relaxed HK energy (4bp).
#print axioms EVIPaper.convexOn_le_endpoint_chord
#print axioms EVIPaper.hkSpecificEnergy
#print axioms EVIPaper.measurable_hkSpecificEnergy
#print axioms EVIPaper.hkSpecificEnergy_of_mem_carrier
#print axioms EVIPaper.hkSpecificEnergy_of_notMem_carrier
#print axioms EVIPaper.hkSpecificEnergy_ne_bot
#print axioms EVIPaper.hkSpecificEnergy_ae_reference
#print axioms EVIPaper.hkSpecificEnergy_ae_singularPart
#print axioms EVIPaper.lintegral_comp_hkSpecificEnergy
#print axioms EVIPaper.lintegral_hkSpecificEnergy_pos
#print axioms EVIPaper.lintegral_hkSpecificEnergy_neg
#print axioms EVIPaper.hkSpecificEnergy_negative_ne_top
#print axioms EVIPaper.relaxedEnergy_eq_integral_hkSpecificEnergy
#print axioms EVIPaper.relaxedEnergy_ne_top_iff_hkSpecificEnergy_positive_ne_top
#print axioms EVIPaper.hkSpecificEnergy_integral_of_finite
#print axioms EVIPaper.relaxedEnergy_le_integral_of_hkSpecificEnergy_le
#print axioms EVIPaper.convexOn_sq_energyDensity
#print axioms EVIPaper.energyDensity_sq_scale_le
#print axioms EVIPaper.measureDensity_scaleRadius
#print axioms EVIPaper.singularMass_scaleRadius
#print axioms EVIPaper.relaxedEnergy_scaleRadius_le
#print axioms EVIPaper.relaxedEnergy_zero
#print axioms EVIPaper.rayEnergy_negative_ne_top
#print axioms EVIPaper.HKMeasure.eq_scaleRadius_of_geodesic_from_zero
#print axioms EVIPaper.HKMeasure.eq_scaleRadius_of_geodesic_to_zero
#print axioms EVIPaper.relaxedEnergy_geodesic_zero_endpoint_of_guards
#print axioms EVIPaper.relaxedEnergy_geodesic_zero_endpoint
#print axioms EVIPaper.energyParts_eq_zero_of_mutuallySingular
#print axioms EVIPaper.relaxedEnergy_of_mutuallySingular
#print axioms EVIPaper.mass_hopfLaxRestrictionMeasure
#print axioms EVIPaper.relaxedEnergy_hopfLaxRestrictionMeasure_of_mutuallySingular
#print axioms EVIPaper.hopfLaxEndpoint_regular_weighted_image
#print axioms EVIPaper.restrict_compl_nullCarrier_eq_withDensity
#print axioms EVIPaper.hopfLaxEndpoint_density_comparison
#print axioms EVIPaper.measure_hopfLaxCriticalDensitySet_eq_zero_of_dominated
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_lebesguePart_images_le
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_acSource_concentrated
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_endpoint_specificEnergy
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_singular_specificEnergy
#print axioms EVIPaper.HopfLaxEndpointEnergyBound
#print axioms EVIPaper.hopfLaxCharacteristic_energy_endpoint_upper
#print axioms EVIPaper.hopfLaxCharacteristic_specificEnergy_chord
#print axioms EVIPaper.half_lms_le_slopeInf
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_chord
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.integral_characteristic_growth
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.integral_characteristic_speed
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_specificEnergy_real_pullback
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_ac_characteristic_endpoint_bound
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristic_specificEnergy_bound
#print axioms EVIPaper.relaxedEnergy_geodesic_chord
#print axioms EVIPaper.lmsSufficiency_relaxedEnergy_subdomain
#print axioms EVIPaper.lmsSufficiency_relaxedEnergy_of_bounded_or_slopeZero

-- codex. Concrete HK and SHK internal-energy applications (checkpoint 4bq).
#print axioms EVIPaper.subdomainReference_closedBall_ne_top
#print axioms EVIPaper.Sec4.isInternalEnergy_relaxedEnergy_subdomain
#print axioms EVIPaper.Sec4.tr_consequences_relaxedEnergy
#print axioms EVIPaper.Sec4.tr_consequences_relaxedEnergy_of_slopeInf_ne_top
#print axioms EVIPaper.Sec4.ex_kernel_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_bernstein_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_reduced_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_Kd_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_d1_arctan_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_d1_sqrt_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_shifted_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_d2_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_mixture_relaxedEnergy
#print axioms EVIPaper.Sec4.negPowerEnergy
#print axioms EVIPaper.Sec4.negPowerEnergy_nonpos
#print axioms EVIPaper.Sec4.integrable_negPowerMoment
#print axioms EVIPaper.Sec4.negPowerEnergy_holder_lower
#print axioms EVIPaper.Sec4.negPowerEnergy_eq_relaxedEnergy
#print axioms EVIPaper.Sec4.negPowerEnergy_smul
#print axioms EVIPaper.Sec4.radialDeriv_negPowerEnergy
#print axioms EVIPaper.Sec4.negPower_endpoint_rate_eq_min
#print axioms EVIPaper.Sec4.tr_negpowers_hk_on_measures
#print axioms EVIPaper.Sec4.tr_negpowers_on_measures
#print axioms EVIPaper.Sec4.tr_negpowers_shk_on_measures
#print axioms EVIPaper.Sec4.tr_negpowers_sublevel_on_measures
#print axioms EVIPaper.Sec8.lmsSufficiency_powerRelaxedEnergy_subdomain
#print axioms EVIPaper.Sec8.powerSphere_subdomain
#print axioms EVIPaper.Sec8.tr_powers_subdomain
#print axioms EVIPaper.Sec8.tr_powers_subdomain_all_dims

#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_kernel_above_neg_two
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_bernstein_above_neg_two_mass
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_shifted_above_neg_two_mul
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_arcE_above_neg_two
#print axioms EVIPaper.SHKMeasure.not_weaklyConvex_sqE_above_neg_two

-- codex. Attainment of compact HK and SHK steps (checkpoint 4br).
#print axioms EVIPaper.Sec5.affine_le_relaxedEnergy_finite
#print axioms EVIPaper.Sec5.cp_exist_hk_bounded_sublevels
#print axioms EVIPaper.Sec5.cp_exist_hk
#print axioms EVIPaper.Sec5.cp_exist_hk_uniform
#print axioms EVIPaper.Sec5.cp_exist_shk

-- codex. Existence of compact exact schemes in Theorem 5.24(ii) (checkpoint 4bs).
#print axioms EVIPaper.Sec5.cp_scheme_shk
#print axioms EVIPaper.Sec5.cp_scheme_hk

-- codex. Absolute continuity, half-angle optimal plans, and transport–growth pairs (checkpoint 4bt).
#print axioms EVIPaper.hkDistance_sq_scaleRadius_lt_of_mass_eq
#print axioms EVIPaper.LogEntropyTransport.selectedFiniteSource_ne_zero_of_target_pos
#print axioms EVIPaper.LogEntropyTransport.exists_closer_of_selected_source_ne_zero
#print axioms EVIPaper.LogEntropyTransport.exists_closer_of_null_source_cut
#print axioms EVIPaper.hkDistance_sq_add_source_ray_lt
#print axioms EVIPaper.LogEntropyTransport.exists_closer_of_null_source_cut_of_ne_zero
#print axioms EVIPaper.AdmissiblePlan.split_restrict
#print axioms EVIPaper.halfConePlanCost_add
#print axioms EVIPaper.AdmissiblePlan.halfCost_eq_of_optimal
#print axioms EVIPaper.halfConePlanCost_optimal_parts
#print axioms EVIPaper.AdmissiblePlan.split_halfOptimal
#print axioms EVIPaper.fractionalReplacement
#print axioms EVIPaper.fractionalReplacement_add_removed
#print axioms EVIPaper.fractionalReplacement_mass
#print axioms EVIPaper.hkDistance_sq_smul_both
#print axioms EVIPaper.hkDistance_sq_fractional_splice_le
#print axioms EVIPaper.hkDistance_fractionalReplacement_lt
#print axioms EVIPaper.AdmissiblePlan.exists_fractionalReplacement_of_cut
#print axioms EVIPaper.LogEntropyTransport.halfConeGraph
#print axioms EVIPaper.LogEntropyTransport.halfConeGraph_congr_ae
#print axioms EVIPaper.LogEntropyTransport.halfConeGraph_admissible
#print axioms EVIPaper.LogEntropyTransport.halfConePlanCost_halfConeGraph
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.halfConeGraph_optimal
#print axioms EVIPaper.homogeneousMarginalAt_restrict_le_restrict
#print axioms EVIPaper.restrict_le_smul_of_density_le
#print axioms EVIPaper.AdmissiblePlan.exists_uphill_bands
#print axioms EVIPaper.AdmissiblePlan.noUphill_congr_ae
#print axioms EVIPaper.LogEntropyTransport.ae_noUphill_of_halfConeGraph
#print axioms EVIPaper.relaxedEnergy_ac_eq_integral
#print axioms EVIPaper.toReal_rnDeriv_add_smul
#print axioms EVIPaper.toReal_rnDeriv_le_smul_restrict
#print axioms EVIPaper.relaxedEnergy_le_of_density_between
#print axioms EVIPaper.relaxedEnergy_le_of_density_band_transfer
#print axioms EVIPaper.exists_relaxedEnergy_le_of_density_band_transfer
#print axioms EVIPaper.Sec5.ne_zero_of_density_pos
#print axioms EVIPaper.Sec5.relaxedEnergy_le_of_replacing_null_set
#print axioms EVIPaper.Sec5.cp_step_energy_lt_top_hk
#print axioms EVIPaper.Sec5.cp_step_energy_lt_top_shk
#print axioms EVIPaper.Sec5.cp_nouphill_ac_hk
#print axioms EVIPaper.Sec5.cp_nouphill_ac_shk
#print axioms EVIPaper.Sec5.NoUphillOnPlan
#print axioms EVIPaper.Sec5.cp_nouphill_plan_hk
#print axioms EVIPaper.Sec5.cp_nouphill_plan_shk
#print axioms EVIPaper.Sec5.cp_nouphill_hk
#print axioms EVIPaper.Sec5.cp_nouphill_shk

-- codex, checkpoint 4bu. HK density bounds and their quadratic refinement.
#print axioms EVIPaper.Sec2.IsEnergyDensity.rightDeriv_supports
#print axioms EVIPaper.Sec2.IsEnergyDensity.exists_supporting_slope_at
#print axioms EVIPaper.AdmissiblePlan.exists_lower_density_cut
#print axioms EVIPaper.AdmissiblePlan.exists_upper_density_cut
#print axioms EVIPaper.mass_add_sub_hkDistance_sq_le
#print axioms EVIPaper.hkDistance_sq_gain_scale_target
#print axioms EVIPaper.hkDistance_sq_gain_scale_source
#print axioms EVIPaper.hkDistance_sq_gain_add_source_of_split
#print axioms EVIPaper.hkDistance_sq_gain_shrink_target_of_split
#print axioms EVIPaper.eventually_price_lt_gain_add_source_of_split
#print axioms EVIPaper.eventually_price_lt_gain_shrink_target_of_split
#print axioms EVIPaper.Sec2.IsEnergySubgradient
#print axioms EVIPaper.Sec2.IsEnergySubgradient.sub_linear_le_of_between
#print axioms EVIPaper.relaxedEnergy_toReal_sub_le_of_density_between
#print axioms EVIPaper.relaxedEnergy_add_low_density_le
#print axioms EVIPaper.relaxedEnergy_remove_high_density_le
#print axioms EVIPaper.Sec5.cp_density_hk_lower_of_noUphill
#print axioms EVIPaper.Sec5.cp_density_hk_upper_of_noUphill
#print axioms EVIPaper.Sec5.cp_density_hk_iterate
#print axioms EVIPaper.Sec5.cp_density_hk_exp_lower
#print axioms EVIPaper.Sec5.cp_density_hk_exp_upper
#print axioms EVIPaper.Sec5.cp_density_hk_quadratic_step
#print axioms EVIPaper.Sec5.cp_density_hk_lower
#print axioms EVIPaper.Sec5.cp_density_hk_ne_zero
#print axioms EVIPaper.Sec5.cp_density_hk_upper
#print axioms EVIPaper.Sec5.cp_density_hk_iter
#print axioms EVIPaper.Sec5.cp_density_hk_quadratic

-- codex, checkpoint 4bv. The exact maximum principle for SHK.
#print axioms EVIPaper.homogeneousMarginalAt_restrict_on_band
#print axioms EVIPaper.Sec5.density_comparison
#print axioms EVIPaper.Sec5.ae_lower_of_level_null
#print axioms EVIPaper.Sec5.ae_upper_of_level_null
#print axioms EVIPaper.hkDistance_mix_lt
#print axioms EVIPaper.measure_smul_le_self_of_le_one
#print axioms EVIPaper.AdmissiblePlan.exists_closer_add_on_low_band
#print axioms EVIPaper.AdmissiblePlan.exists_closer_remove_on_high_band
#print axioms EVIPaper.exists_balanced_closer_mix
#print axioms EVIPaper.Sec5.density_bounds_of_no_separated_gaps
#print axioms EVIPaper.Sec5.density_bounds_of_equal_mass_minimality
#print axioms EVIPaper.Sec5.cp_density_shk
#print axioms EVIPaper.Sec5.cp_density_shk_iter

-- codex, checkpoint 4bw. Variational regularisation in Lemma 5.22.
#print axioms EVIPaper.relaxedEnergy_lt_top_of_bounded_density
#print axioms EVIPaper.Sec5.lowerSemicontinuous_mmFunctional
#print axioms EVIPaper.Sec5.exists_mmStep_of_compact
#print axioms EVIPaper.Sec5.relaxedEnergy_ge_integrated_minorant
#print axioms EVIPaper.Sec5.hk_step_sublevel_mass_bound
#print axioms EVIPaper.Sec5.exists_hk_step_of_compact_mass_sets
#print axioms EVIPaper.Sec5.exists_uniform_hk_steps_of_compact_mass_sets
#print axioms EVIPaper.Sec5.mmStep_dist_sq_le_of_longer_step
#print axioms EVIPaper.Sec5.exists_close_finiteSlope_step
#print axioms EVIPaper.Sec5.tendsto_metric_energy_of_close_below
#print axioms EVIPaper.Sec5.finiteSlope_recovery_of_bounded_steps
#print axioms EVIPaper.Sec5.cp_recovery_displacement_hk
#print axioms EVIPaper.Sec5.cp_recovery_displacement_shk
#print axioms EVIPaper.Sec5.cp_recovery_hk_step_bounds
#print axioms EVIPaper.Sec5.cp_recovery_hk_from_bounded_densities
#print axioms EVIPaper.Sec5.cp_recovery_shk_from_bounded_densities

-- codex, checkpoint 4bx. Cell averages and full finite-slope recovery in Lemma 5.22.
#print axioms EVIPaper.PositiveCellPartition
#print axioms EVIPaper.PositiveCellPartition.weight
#print axioms EVIPaper.PositiveCellPartition.average
#print axioms EVIPaper.PositiveCellPartition.exists_mem_cell
#print axioms EVIPaper.PositiveCellPartition.weight_ne_top
#print axioms EVIPaper.PositiveCellPartition.weight_mul_cell
#print axioms EVIPaper.PositiveCellPartition.simple
#print axioms EVIPaper.PositiveCellPartition.simple_on
#print axioms EVIPaper.PositiveCellPartition.integrable_simple
#print axioms EVIPaper.PositiveCellPartition.integral_simple
#print axioms EVIPaper.PositiveCellPartition.average_cell
#print axioms EVIPaper.PositiveCellPartition.average_mass
#print axioms EVIPaper.PositiveCellPartition.finiteAverage
#print axioms EVIPaper.PositiveCellPartition.average_eq_withDensity
#print axioms EVIPaper.PositiveCellPartition.average_ac
#print axioms EVIPaper.PositiveCellPartition.average_rnDeriv_on_cell
#print axioms EVIPaper.PositiveCellPartition.ae_toReal_rnDeriv_le
#print axioms EVIPaper.exists_positiveCellPartition_small
#print axioms EVIPaper.tendsto_finiteAverage_of_mesh
#print axioms EVIPaper.PositiveCellPartition.averageFunction
#print axioms EVIPaper.PositiveCellPartition.averageFunction_simple
#print axioms EVIPaper.PositiveCellPartition.integral_abs_averageFunction_sub_le
#print axioms EVIPaper.PositiveCellPartition.toReal_rnDeriv_average_ae_averageFunction
#print axioms EVIPaper.PositiveCellPartition.tendsto_integral_abs_averageFunction_sub
#print axioms EVIPaper.PositiveCellPartition.tendsto_integral_abs_rnDeriv_average_sub
#print axioms EVIPaper.finiteMeasureMix
#print axioms EVIPaper.constantDensityFiniteMeasure
#print axioms EVIPaper.finiteMeasureMix_constant_toMeasure
#print axioms EVIPaper.finiteMeasureMix_mass_one
#print axioms EVIPaper.tendsto_finiteMeasureMix
#print axioms EVIPaper.referenceProbabilityDensity
#print axioms EVIPaper.referenceProbabilityDensity_pos
#print axioms EVIPaper.coe_referenceProbabilityDensity
#print axioms EVIPaper.constantDensityFiniteMeasure_reference_mass_one
#print axioms EVIPaper.relaxedEnergy_of_cell_densities
#print axioms EVIPaper.cellAverage_sum_le_relaxedEnergy
#print axioms EVIPaper.relaxedEnergy_cellAverage_eq
#print axioms EVIPaper.relaxedEnergy_cellAverage_le
#print axioms EVIPaper.referenceProbabilityDensity_le_of_density_bound
#print axioms EVIPaper.energyDensity_integrable_of_bounded_density
#print axioms EVIPaper.positiveDensityMix_estimates
#print axioms EVIPaper.recoveryMixWeight
#print axioms EVIPaper.recoveryMixWeight_pos
#print axioms EVIPaper.recoveryMixWeight_lt_one
#print axioms EVIPaper.recoveryMixWeight_le_one
#print axioms EVIPaper.tendsto_recoveryMixWeight
#print axioms EVIPaper.cellWeightBound
#print axioms EVIPaper.weight_le_cellWeightBound
#print axioms EVIPaper.exists_recovery_partitions
#print axioms EVIPaper.cellPreparation
#print axioms EVIPaper.tendsto_relaxedEnergy_finiteAverage_of_mesh
#print axioms EVIPaper.cellPreparation_spec
#print axioms EVIPaper.Sec5.recoveryDensityClass
#print axioms EVIPaper.Sec5.exists_recoveryDensityClass_of_bounds
#print axioms EVIPaper.Sec5.recoveryDensityClass_energy_lt_top
#print axioms EVIPaper.Sec5.dense_of_recovering_sequence
#print axioms EVIPaper.Sec5.recoveryDensityClass_of_isEmpty
#print axioms EVIPaper.Sec5.metricSlope_relaxedEnergy_eq_zero_of_isEmpty
#print axioms EVIPaper.Sec5.cp_recovery_hk
#print axioms EVIPaper.Sec5.cp_recovery_shk
#print axioms EVIPaper.Sec5.cp_recovery_shk_density_cap
#print axioms EVIPaper.Sec5.cp_recovery_hk_dense
#print axioms EVIPaper.Sec5.cp_recovery_shk_dense
#print axioms EVIPaper.Sec5.cp_recovery_hk_domain_closure
#print axioms EVIPaper.Sec5.cp_recovery_shk_domain_closure

-- codex. Concrete parts of Lemma 5.23 and their abstract slope estimates.
#print axioms EVIPaper.Sec5.regularSet
#print axioms EVIPaper.Sec5.RegularSetA2
#print axioms EVIPaper.Sec5.RegularSetA3
#print axioms EVIPaper.Sec5.cp_invariance_mono
#print axioms EVIPaper.Sec5.cp_invariance_subset_dom
#print axioms EVIPaper.Sec5.cp_invariance_slope_fin
#print axioms EVIPaper.Sec5.cp_invariance_mem_of_slope_fin
#print axioms EVIPaper.Sec5.StandingOn.slope_le_exp
#print axioms EVIPaper.Sec5.StandingOn.slope_le_exp_horizon
#print axioms EVIPaper.Sec5.cp_invariance_horizon
#print axioms EVIPaper.Sec5.cp_invariance_horizon_of_weak
#print axioms EVIPaper.Sec5.cp_invariance_A2
#print axioms EVIPaper.Sec5.cp_invariance_A3
#print axioms EVIPaper.Sec5.cp_invariance_assemble
#print axioms EVIPaper.Sec5.recoveryDensityClass_mono
#print axioms EVIPaper.Sec5.cp_invariance_hk_next_step
#print axioms EVIPaper.Sec5.cp_invariance_hk_density_bounds
#print axioms EVIPaper.Sec5.cp_invariance_shk_density_step
#print axioms EVIPaper.Sec5.cp_invariance_shk_threshold
#print axioms EVIPaper.Sec5.cp_invariance_hk_regular_horizon
#print axioms EVIPaper.Sec5.cp_invariance_shk_regular_horizon
#print axioms EVIPaper.Sec5.cp_invariance_hk
#print axioms EVIPaper.Sec5.cp_invariance_shk

-- codex. Characteristic geometry and optimal pairwise cone plans (§124).
#print axioms EVIPaper.hopfLaxCharGrowth_polar
#print axioms EVIPaper.hopfLaxCharAngle
#print axioms EVIPaper.hopfLaxCharAngle_zero_gradient
#print axioms EVIPaper.hopfLaxCharAngle_zero
#print axioms EVIPaper.hopfLaxCharTarget_eq_angle
#print axioms EVIPaper.hopfLaxCharAngle_mem_Ioo
#print axioms EVIPaper.dist_hopfLaxCharTarget_eq_abs
#print axioms EVIPaper.dist_hopfLaxCharTarget_lt_pi
#print axioms EVIPaper.hopfLaxCharFactor_interpolate
#print axioms EVIPaper.hopfLaxCharFactor_pos_interpolate
#print axioms EVIPaper.hopfLaxCharAngle_le
#print axioms EVIPaper.hopfLaxCharAngle_lt
#print axioms EVIPaper.monotoneOn_hopfLaxCharAngle
#print axioms EVIPaper.hopfLaxCharFactor_pos_of_mem_Icc
#print axioms EVIPaper.hopfLaxCharAngle_mem_Icc
#print axioms EVIPaper.hopfLaxCharAngle_interpolate_mem_Icc
#print axioms EVIPaper.dist_hopfLaxCharTarget_eq_sub
#print axioms EVIPaper.hopfLaxCharTarget_mem_segment
#print axioms EVIPaper.hopfLaxCharTarget_interpolate_mem_segment
#print axioms EVIPaper.hopfLaxCharTarget_mem_convex
#print axioms EVIPaper.dist_hopfLaxCharTarget_le_of_mem_Icc
#print axioms EVIPaper.dist_hopfLaxCharTarget_add_dist
#print axioms EVIPaper.hopfLaxCharGrowth_cross_eq
#print axioms EVIPaper.hopfLaxCharGrowth_sq_chord
#print axioms EVIPaper.hopfLaxCharGrowth_sq_chord_lower
#print axioms EVIPaper.hopfLaxCharConePoint
#print axioms EVIPaper.dist_sq_hopfLaxCharConePoint
#print axioms EVIPaper.costSq_hopfLaxCharConePoint
#print axioms EVIPaper.dist_hopfLaxCharConePoint
#print axioms EVIPaper.hopfLaxCharRotatedChord
#print axioms EVIPaper.hopfLaxCharRotatedChord_eq_rotation
#print axioms EVIPaper.hopfLaxCharRotatedChord_coordinates
#print axioms EVIPaper.hopfLaxCharRotatedChord_re_pos
#print axioms EVIPaper.hopfLaxCharRotatedChord_polar
#print axioms EVIPaper.hopfLaxCharRotatedChord_arg_mem
#print axioms EVIPaper.hopfLaxCharTarget_eq_rotatedChord_arg
#print axioms EVIPaper.hopfLaxChar_unit_eq_normalized_target_sub
#print axioms EVIPaper.hopfLaxCharTarget_growth_interpolate_zero_gradient
#print axioms EVIPaper.hopfLaxCharacteristicConePoint
#print axioms EVIPaper.dist_sq_hopfLaxCharacteristicConePoint
#print axioms EVIPaper.hopfLaxCharacteristicConePoint_isGeodesic
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristicConePoint_isGeodesic
#print axioms EVIPaper.measurable_hopfLaxCharacteristicConePoint
#print axioms EVIPaper.hopfLaxCharacteristicPlan
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.characteristicPlan_optimal

-- codex. Singular residuals of optimal cone plans and interior characteristic labels.
#print axioms EVIPaper.lintegral_homogeneousMarginalAt
#print axioms EVIPaper.homogeneousMarginalAt_restrict_of_ae
#print axioms EVIPaper.LogEntropyTransport.weightedSqrtDensity
#print axioms EVIPaper.LogEntropyTransport.ae_weightedSqrtDensity_balance_of_optimal
#print axioms EVIPaper.LogEntropyTransport.homogeneousMarginals_inactive_eq_singularParts_of_optimal
#print axioms EVIPaper.LogEntropyTransport.ae_both_radii_zero_or_shortPairs_of_singularParts_eq_zero
#print axioms EVIPaper.LogEntropyTransport.ae_dist_le_on_shortPairs_of_planOfCone
#print axioms EVIPaper.LogEntropyTransport.ae_dist_le_on_shortPairs_of_optimal
#print axioms EVIPaper.LogEntropyTransport.ae_dist_le_on_shortPairs_of_ordinary_minimizers
#print axioms EVIPaper.radius_hopfLaxCharacteristicConePoint
#print axioms EVIPaper.hopfLaxCharacteristicConePoint_endpoints_not_both_zero
#print axioms EVIPaper.baseWithDefault_hopfLaxCharacteristicConePoint
#print axioms EVIPaper.hopfLaxCharFactor_pos_of_characteristicGrowth_pos
#print axioms EVIPaper.hopfLaxCharacteristic_endpoints_of_short
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_endpoints_of_plan
#print axioms EVIPaper.hopfLaxCharacteristic_interval_of_endpoint_bounds
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_endpoints_of_zero_residual

-- codex: ordinary second derivatives and semiconcavity on every Euclidean cone geodesic.
#print axioms EVIPaper.radialCosineLine_derivatives
#print axioms EVIPaper.PhysicalChord.radius
#print axioms EVIPaper.PhysicalChord.angle
#print axioms EVIPaper.PhysicalChord.radialVelocity
#print axioms EVIPaper.PhysicalChord.angularVelocity
#print axioms EVIPaper.PhysicalChord.radius_nonneg
#print axioms EVIPaper.PhysicalChord.radius_sq
#print axioms EVIPaper.PhysicalChord.re_le_radius
#print axioms EVIPaper.PhysicalChord.radius_pos
#print axioms EVIPaper.PhysicalChord.angularVelocity_eq_det
#print axioms EVIPaper.PhysicalChord.hasDerivAt_radius
#print axioms EVIPaper.PhysicalChord.hasDerivAt_angle
#print axioms EVIPaper.PhysicalChord.velocity_sq
#print axioms EVIPaper.PhysicalChord.hasDerivAt_radialVelocity
#print axioms EVIPaper.PhysicalChord.hasDerivAt_angularVelocity
#print axioms EVIPaper.PhysicalChord.polar_cost_profile
#print axioms EVIPaper.PhysicalChord.concaveOn_polar_cost
#print axioms EVIPaper.PhysicalCone.centeredChord
#print axioms EVIPaper.PhysicalCone.centeredChord_re
#print axioms EVIPaper.PhysicalCone.centeredChord_im
#print axioms EVIPaper.PhysicalCone.centeredChord_re_pos
#print axioms EVIPaper.PhysicalCone.centeredChord_re_lower
#print axioms EVIPaper.PhysicalCone.dist_sq_baseWithDefault
#print axioms EVIPaper.PhysicalCone.geodesic_centeredChord_distances
#print axioms EVIPaper.PhysicalCone.geodesic_centeredChord_coordinates
#print axioms EVIPaper.PhysicalCone.geodesic_centeredChord_base_mem_segment
#print axioms EVIPaper.PhysicalChord.concaveOn_affineComplex_cost
#print axioms EVIPaper.PhysicalChord.affineComplex_cost_profile
#print axioms EVIPaper.PhysicalCone.exists_geodesic_observer_chord
#print axioms EVIPaper.PhysicalCone.concaveOn_half_dist_sq_geodesic
#print axioms EVIPaper.PhysicalCone.dist_sq_interpolation_bound
#print axioms EVIPaper.PhysicalCone.deriv2_dist_sq_geodesic_le

-- codex, checkpoint 4cc. Uniform ball masses and the HK observer inequality.
#print axioms EVIPaper.admissiblePlan_map_pair_of_homogeneousMarginals
#print axioms EVIPaper.integrable_sq_dist_of_admissible_pair
#print axioms EVIPaper.integral_sq_dist_eq_conePlanCost_toReal
#print axioms EVIPaper.hkDistance_sq_le_integral_sq_dist
#print axioms EVIPaper.integral_sq_dist_eq_hkDistance_sq_of_optimal
#print axioms EVIPaper.hkDistance_sq_interpolation_of_integral_label_inequality
#print axioms EVIPaper.hkDistance_sq_interpolation_of_label_inequality
#print axioms EVIPaper.hkDistance_sq_interpolation_of_ballMass
#print axioms EVIPaper.concaveOn_half_hkDistance_sq_of_ballMass
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_ball_bounds
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_bounds_of_ballMass
#print axioms EVIPaper.hopfLaxCharacteristicConePoint_self
#print axioms EVIPaper.hopfLaxCharacteristic_observer_interpolation
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_observer_interpolation_of_ballMass
#print axioms EVIPaper.dist_start_hopfLaxCharacteristicMap_lt
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_density_identities
#print axioms EVIPaper.hopfLaxCharacteristicGrowth_sq_endpoint_lower
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ball_mass_endpoints_ennreal
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ball_mass_left
#print axioms EVIPaper.LogEntropyTransport.IsTightOptimalDualPair.ball_mass_right
#print axioms EVIPaper.measurable_hopfLaxCharacteristicConePoint_fst
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.map_characteristic_pair
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.characteristicPlan_optimal
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.homogeneous_characteristic
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.characteristic_self_cost
#print axioms EVIPaper.LogEntropyTransport.ballDensityLower
#print axioms EVIPaper.LogEntropyTransport.ballDensityLower_pos
#print axioms EVIPaper.LogEntropyTransport.ballDensityLower_le_one
#print axioms EVIPaper.LogEntropyTransport.OptimalDensityBounds
#print axioms EVIPaper.LogEntropyTransport.optimalDensityBounds_of_ballMass
#print axioms EVIPaper.LogEntropyTransport.OptimalDensityBounds.zeroResiduals_displacement
#print axioms EVIPaper.LogEntropyTransport.density_upper_displacement_of_lower
#print axioms EVIPaper.LogEntropyTransport.cos_sq_mul_ball_div_le_of_ae_product
#print axioms EVIPaper.LogEntropyTransport.exists_optimal_density_sets_ball_lower
#print axioms EVIPaper.LogEntropyTransport.ae_rnDeriv_lower_of_minimizes_ball
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.observer
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.measurable_observer
#print axioms EVIPaper.LogEntropyTransport.UnitObserverPlan.homogeneous_observer
#print axioms EVIPaper.LogEntropyTransport.exists_unitObserverPlan_of_minimizes
#print axioms EVIPaper.Sec2.IsGeodesic.concaveOn_of_interior_observer_bounds
#print axioms EVIPaper.BallMassBoundsOn
#print axioms EVIPaper.ballMassInf
#print axioms EVIPaper.ballMassInf_le
#print axioms EVIPaper.ballMassInf_pos
#print axioms EVIPaper.HKMeasure.extend_real_ball
#print axioms EVIPaper.BallMassBoundsOn.extend
#print axioms EVIPaper.HKMeasure.support_extend_subset
#print axioms EVIPaper.transportGrowthMeasure_ball_le_mul
#print axioms EVIPaper.Sec5.isGeodesic_extend_compact
#print axioms EVIPaper.Sec5.ballMassBoundsOn_geodesic_of_symmetricDensityClass
#print axioms EVIPaper.Sec5.exists_ballMassBoundsOn_geodCover_symmetricDensityClass
#print axioms EVIPaper.Sec5.cp_semiconc_hk_observers
#print axioms EVIPaper.Sec5.cp_semiconc_hk_recovery_observers
#print axioms EVIPaper.Sec5.symmetricDensityClass
#print axioms EVIPaper.Sec5.mem_symmetricDensityClass_iff_recovery
#print axioms EVIPaper.Sec5.measureReal_bounds_of_symmetricDensityClass
#print axioms EVIPaper.Sec5.ballMassBoundsOn_of_symmetricDensityClass

-- codex, checkpoint 4cd. Cone-to-sphere transfer and compact SHK observers.
#print axioms EVIPaper.ObserverAngle.psi_monotoneOn
#print axioms EVIPaper.ObserverAngle.psi_sub_le
#print axioms EVIPaper.ObserverAngle.concaveOn_psi_corrected
#print axioms EVIPaper.concaveOn_half_sq_of_one_sub_cos
#print axioms EVIPaper.ObserverAngle.psi
#print axioms EVIPaper.ObserverAngle.slope
#print axioms EVIPaper.ObserverAngle.curvature
#print axioms EVIPaper.ObserverAngle.hasDerivAt_slope
#print axioms EVIPaper.ObserverAngle.hasDerivAt_curvature
#print axioms EVIPaper.ObserverAngle.slope_nonneg
#print axioms EVIPaper.ObserverAngle.curvature_nonneg
#print axioms EVIPaper.ObserverAngle.slope_monotoneOn
#print axioms EVIPaper.ObserverAngle.curvature_monotoneOn
#print axioms EVIPaper.ObserverAngle.one_sub_cos_mem_Ioo
#print axioms EVIPaper.ObserverAngle.one_sub_cos_mem
#print axioms EVIPaper.ObserverAngle.continuous_psi
#print axioms EVIPaper.ObserverAngle.psi_one_sub_cos
#print axioms EVIPaper.ObserverAngle.angle_mem
#print axioms EVIPaper.ObserverAngle.hasDerivAt_angle
#print axioms EVIPaper.ObserverAngle.hasDerivAt_psi
#print axioms EVIPaper.ObserverAngle.hasDerivAt_psiSlope
#print axioms EVIPaper.ObserverAngle.derivative_bounds
#print axioms EVIPaper.UnitChord.concaveOn_cosine_of_cone
#print axioms EVIPaper.UnitChord.concaveOn_half_sq_of_cone
#print axioms EVIPaper.UnitChord.observerBound_pos
#print axioms EVIPaper.UnitChord.observerBound_pi_div_two
#print axioms EVIPaper.UnitChord.concaveOn_radialCorrection
#print axioms EVIPaper.UnitChord.lift
#print axioms EVIPaper.UnitChord.isGeodesicBetween_lift_equal
#print axioms EVIPaper.UnitChord.scaled_chord_point
#print axioms EVIPaper.UnitChord.unit_mem_geodCover_of_endpoint_radii
#print axioms EVIPaper.UnitChord.lift_parameter
#print axioms EVIPaper.UnitChord.coneProfile
#print axioms EVIPaper.UnitChord.one_sub_cos_eq_profile
#print axioms EVIPaper.UnitChord.concaveOn_compensated_profile
#print axioms EVIPaper.UnitChord.abs_sub_observer_cosine_le
#print axioms EVIPaper.UnitChord.angle
#print axioms EVIPaper.UnitChord.radius
#print axioms EVIPaper.UnitChord.parameter
#print axioms EVIPaper.UnitChord.cosineBound
#print axioms EVIPaper.UnitChord.observerBound
#print axioms EVIPaper.UnitChord.cos_half_pos
#print axioms EVIPaper.UnitChord.sin_half_pos
#print axioms EVIPaper.UnitChord.abs_angle_le_half
#print axioms EVIPaper.UnitChord.cos_half_le_cos_angle
#print axioms EVIPaper.UnitChord.cos_angle_pos
#print axioms EVIPaper.UnitChord.radius_pos
#print axioms EVIPaper.UnitChord.radius_le_one
#print axioms EVIPaper.UnitChord.cos_half_le_radius
#print axioms EVIPaper.UnitChord.cosineBound_nonneg
#print axioms EVIPaper.UnitChord.concaveOn_perspective
#print axioms EVIPaper.UnitChord.radialTrigProfile
#print axioms EVIPaper.UnitChord.concaveOn_radialTrigProfile
#print axioms EVIPaper.UnitChord.parameter_div_radius
#print axioms EVIPaper.UnitChord.one_sub_parameter_div_radius
#print axioms EVIPaper.UnitChord.parameter_mem
#print axioms EVIPaper.UnitChord.seg_parameter_eq_polar
#print axioms EVIPaper.Sec5.sphericalDensityClass
#print axioms EVIPaper.Sec5.scaleRadius_mem_half_symmetricDensityClass
#print axioms EVIPaper.Sec5.symmetricDensityClass_subset_half
#print axioms EVIPaper.Sec5.mem_half_symmetricDensityClass_iff_recovery
#print axioms EVIPaper.Sec5.toHK_mem_geodCover_half_sphericalDensityClass
#print axioms EVIPaper.Sec5.cp_semiconc_shk_observers_of_hk
#print axioms EVIPaper.Sec5.cp_semiconc_shk_observers
#print axioms EVIPaper.Sec5.cp_semiconc_shk_recovery_observers

-- codex, 4ce. Scalar, physical-cone, finite-label and actual measure angle theorems.
#print axioms EVIPaper.LogEntropyTransport.exists_commonSource_characteristic_lift
#print axioms EVIPaper.LogEntropyTransport.exists_complete_characteristic_lifts
#print axioms EVIPaper.CommonSourceLift.Labels
#print axioms EVIPaper.CommonSourceLift.law
#print axioms EVIPaper.CommonSourceLift.path
#print axioms EVIPaper.CommonSourceLift.measurable_path
#print axioms EVIPaper.CommonSourceLift.lintegral_homogeneous_pair
#print axioms EVIPaper.CommonSourceLift.ae_law_paths
#print axioms EVIPaper.Sec5.cosine_gram_nonneg_of_hk_lifts
#print axioms EVIPaper.Sec5.integral_sq_dist_zero_eq_of_lift
#print axioms EVIPaper.Sec5.integral_Theta_le_hk_Theta
#print axioms EVIPaper.Sec5.measurable_Theta_lift
#print axioms EVIPaper.Sec5.gramLAC_hk
#print axioms EVIPaper.Sec5.gramLAC_hk_subdomain
#print axioms EVIPaper.Sec5.lac_hk_subdomain
#print axioms EVIPaper.Sec5.upProd_nonneg_at_hk_zero
#print axioms EVIPaper.Sec5.upAngle_le_pi_div_two_at_hk_zero
#print axioms EVIPaper.Sec5.gram_nonneg_at_hk_zero
#print axioms EVIPaper.Sec5.gramLAC_at_hk_zero
#print axioms EVIPaper.Sec5.lac_at_hk_zero
#print axioms EVIPaper.Sec5.comparisonCosine
#print axioms EVIPaper.Sec5.comparisonCosine_eq_speed_formula
#print axioms EVIPaper.Sec5.comparisonCosine_eventuallyEq
#print axioms EVIPaper.Sec5.eventually_comparisonCosine_mem
#print axioms EVIPaper.Sec5.liminf_comparisonCosine_eq
#print axioms EVIPaper.Sec5.isLeast_comparisonCosine_clusterPt
#print axioms EVIPaper.Sec5.comparisonCosineAccumulation
#print axioms EVIPaper.Sec5.mem_comparisonCosineAccumulation_iff
#print axioms EVIPaper.Sec5.upAngle_eq_arccos_sInf_comparisonCosineAccumulation
#print axioms EVIPaper.Sec5.limsup_comparisonAngle_eq
#print axioms EVIPaper.Sec5.map_positive_times
#print axioms EVIPaper.Sec5.liminf_comparisonCosine_reparam
#print axioms EVIPaper.PhysicalCone.cosine_polarization_sinc
#print axioms EVIPaper.PhysicalCone.tendsto_Theta_of_right_coordinate_derivatives
#print axioms EVIPaper.PhysicalCone.tendsto_Theta_at_unitLift
#print axioms EVIPaper.PhysicalCone.exists_short_initial_chord
#print axioms EVIPaper.PhysicalCone.exists_geodesic_right_tangent
#print axioms EVIPaper.PhysicalCone.tangent_norm_eq_speed
#print axioms EVIPaper.PhysicalCone.tendsto_comparisonCos_of_tangents
#print axioms EVIPaper.PhysicalCone.tendsto_Theta_upProd_of_radius_pos
#print axioms EVIPaper.PhysicalCone.sum_upProd_nonneg_of_radius_pos
#print axioms EVIPaper.PhysicalCone.tangent_gram_of_radius_pos
#print axioms EVIPaper.PhysicalCone.gramLAC_of_radius_pos
#print axioms EVIPaper.GramAngleScalar.sum_le_two_pi_of_positive_gram
#print axioms EVIPaper.Sec5.GramLAC
#print axioms EVIPaper.Sec5.Theta_self_eventuallyEq
#print axioms EVIPaper.Sec5.upProd_self_eq_sq
#print axioms EVIPaper.Sec5.upAngle_self_eq_zero
#print axioms EVIPaper.Sec5.weighted_cosine_sum_eq_upProd_sum
#print axioms EVIPaper.Sec5.upProd_comp_isometry
#print axioms EVIPaper.Sec5.upAngle_comp_isometry
#print axioms EVIPaper.Sec5.GramLAC.of_isometry
#print axioms EVIPaper.Sec5.GramLAC.lac
#print axioms EVIPaper.Sec5.integral_tangent_le_upProd
#print axioms EVIPaper.Sec5.integral_gram_eq_integral_norm_sq
#print axioms EVIPaper.Sec5.cosine_gram_nonneg_of_integral_inner_le
#print axioms EVIPaper.Sec5.Theta_eventuallyEq_zero_of_zero_speed
#print axioms EVIPaper.Sec5.single_active_angle_products
#print axioms EVIPaper.SphereAngle.radius_mul_cos
#print axioms EVIPaper.SphereAngle.radius_mul_sin
#print axioms EVIPaper.SphereAngle.parameter_pos
#print axioms EVIPaper.SphereAngle.theta_lift_parameter_eq
#print axioms EVIPaper.SphereAngle.theta_lift_parameter_le
#print axioms EVIPaper.SphereAngle.cosSqrt
#print axioms EVIPaper.SphereAngle.hasDerivAt_cosSqrt
#print axioms EVIPaper.SphereAngle.convexOn_cosSqrt
#print axioms EVIPaper.SphereAngle.sphericalCosine_le_euclideanCosine
#print axioms EVIPaper.SphereAngle.isGeodesic_shorten
#print axioms EVIPaper.SphereAngle.cos_upAngle_shorten_le
#print axioms EVIPaper.SphereAngle.gramLAC_base_of_cone
#print axioms EVIPaper.SphereAngle.lac_base_of_gram_cone
#print axioms EVIPaper.SphereAngle.parameter_zero
#print axioms EVIPaper.SphereAngle.parameter_tendsto_nhdsGT
#print axioms EVIPaper.SphereAngle.upProd_le_affine_of_theta_pullback
#print axioms EVIPaper.SphereAngle.upProd_lift_le
#print axioms EVIPaper.SphereAngle.cos_upAngle_lift_le
#print axioms EVIPaper.FinitePlan.commonSourceKernel
#print axioms EVIPaper.FinitePlan.map_eval_commonSourceKernel
#print axioms EVIPaper.FinitePlan.exists_commonSource_gluing
#print axioms EVIPaper.FinitePlan.IsWeightedSourceGluing
#print axioms EVIPaper.FinitePlan.exists_weightedSourceGluing
#print axioms EVIPaper.FinitePlan.IsWeightedSourceGluing.lintegral_deweight_add_creation
#print axioms EVIPaper.Sec5.gramLAC_at_zero_measure
#print axioms EVIPaper.Sec5.lac_at_zero_measure
#print axioms EVIPaper.Sec5.gramLAC_shk_of_hk
#print axioms EVIPaper.Sec5.gramLAC_shk_subdomain
#print axioms EVIPaper.Sec5.lac_shk_subdomain
#print axioms EVIPaper.Sec5.cp_semiconc_hk
#print axioms EVIPaper.Sec5.cp_semiconc_shk
#print axioms EVIPaper.Sec5.cp_semiconc_hk_indexed
#print axioms EVIPaper.Sec5.cp_semiconc_shk_indexed
#print axioms EVIPaper.PhysicalCone.metricConeOfDiam
#print axioms EVIPaper.PhysicalCone.metricConeOfDiam_scale
#print axioms EVIPaper.PhysicalCone.metricConeOfDiam_apex
#print axioms EVIPaper.PhysicalCone.metricConeOfDiam_radius
#print axioms EVIPaper.PhysicalCone.isometry_subtypeInclusion
#print axioms EVIPaper.PhysicalCone.subtypeInclusion_unitLift
#print axioms EVIPaper.PhysicalCone.subtypeInclusion_apex
#print axioms EVIPaper.PhysicalCone.closedBall_baseDiamLeHalfPi
#print axioms EVIPaper.PhysicalCone.metricConeClosedBall
#print axioms EVIPaper.PhysicalCone.metricConeClosedBall_scale
#print axioms EVIPaper.PhysicalCone.gramLAC_subtype_unitLift
#print axioms EVIPaper.SphereAngle.upAngle_congrOn_unit
#print axioms EVIPaper.SphereAngle.gramLAC_of_closedBall
#print axioms EVIPaper.SphereAngle.gramLAC_base_of_physicalCone
#print axioms EVIPaper.SphereAngle.lac_base_of_gram_physicalCone

-- codex, 4cf. Concrete compact flow, regular sets, contraction and weak-to-strong.
#print axioms EVIPaper.Sec5.HasCompactRegularFlow
#print axioms EVIPaper.Sec5.cp_invariance_hk_abstract
#print axioms EVIPaper.Sec5.cp_invariance_shk_abstract
#print axioms EVIPaper.Sec5.cp_main_hk_flow
#print axioms EVIPaper.Sec5.cp_main_shk_flow
#print axioms EVIPaper.Sec5.zeroEVI_energy_gap
#print axioms EVIPaper.Sec5.sublevel_evi_of_convex
#print axioms EVIPaper.Sec5.eq_of_min_on_convex_sublevel
#print axioms EVIPaper.Sec5.decay_after_sublevel_entry
#print axioms EVIPaper.Sec5.negPowerEnergy_uniform_minimum
#print axioms EVIPaper.Sec5.cp_negpowers_decay
#print axioms EVIPaper.Sec5.cp_weakstrong_hk
#print axioms EVIPaper.Sec5.cp_weakstrong_shk

-- codex, 4cg. Finite-energy approximation of the same compact flow.
#print axioms EVIPaper.Sec2.exists_isGeodesicInterpolant_of_segments
#print axioms EVIPaper.Sec2.exists_isGeodesicInterpolant
#print axioms EVIPaper.Sec2.IsMMScheme.exists_geodesicInterpolant
#print axioms EVIPaper.Sec2.IsGeodesicInterpolant.eq_zero
#print axioms EVIPaper.Sec2.IsGeodesicInterpolant.exists_step_bound
#print axioms EVIPaper.Sec2.IsGeodesicInterpolant.dist_piecewiseConstant_le
#print axioms EVIPaper.Sec2.mmIntegratedTime
#print axioms EVIPaper.Sec2.mmEnvelopeScale
#print axioms EVIPaper.Sec2.mmEnvelopeCoeff
#print axioms EVIPaper.Sec2.mmEnvelopeGap
#print axioms EVIPaper.Sec2.mmFlowDisplacement
#print axioms EVIPaper.Sec2.mmFlowEnergyDrop
#print axioms EVIPaper.Sec2.mmNodeRadius
#print axioms EVIPaper.Sec2.mmStepBudget
#print axioms EVIPaper.Sec2.mmIntegratedTime_pos
#print axioms EVIPaper.Sec2.mmEnvelopeScale_bounds
#print axioms EVIPaper.Sec2.mmEnvelopeCoeff_pos
#print axioms EVIPaper.Sec2.mm_flow_envelope_bounds
#print axioms EVIPaper.Sec2.mmEnvelopeGap_nonneg
#print axioms EVIPaper.Sec2.mmEnvelopeGap_le_flowEnergyDrop
#print axioms EVIPaper.Sec2.mmEnvelopeGap_tendsto
#print axioms EVIPaper.Sec2.mmFlowDisplacement_ge
#print axioms EVIPaper.Sec2.mmFlowDisplacement_nonneg
#print axioms EVIPaper.Sec2.mmFlowEnergyDrop_nonneg
#print axioms EVIPaper.Sec2.mmNodeRadius_nonneg
#print axioms EVIPaper.Sec2.mmStepBudget_nonneg
#print axioms EVIPaper.Sec2.mm_grid_time_le
#print axioms EVIPaper.Sec2.finiteEnergy_constant_error_of_grid_le
#print axioms EVIPaper.Sec2.finiteEnergy_constant_error
#print axioms EVIPaper.Sec2.finiteEnergy_constant_error_any_step
#print axioms EVIPaper.Sec2.finiteEnergy_node_radius
#print axioms EVIPaper.Sec2.finiteEnergy_node_energy_loss
#print axioms EVIPaper.Sec2.finiteEnergy_step_length
#print axioms EVIPaper.Sec2.mmEnvelopeCoeff_sqrt_gap_tendsto
#print axioms EVIPaper.Sec2.finiteEnergy_piecewise_uniform_littleO
#print axioms EVIPaper.Sec2.tendstoUniformlyOn_piecewiseConstant_of_finiteEnergy
#print axioms EVIPaper.Sec2.FiniteEnergyMMConvergence
#print axioms EVIPaper.Sec2.FiniteEnergyMMConvergence.mono_cutoff
#print axioms EVIPaper.Sec2.tendsto_zero_of_quarter_normalized
#print axioms EVIPaper.Sec2.FiniteEnergyMMConvergence.eventually_uniform
#print axioms EVIPaper.Sec2.quarterRateModulus
#print axioms EVIPaper.Sec2.quarterRateModulus_normalized
#print axioms EVIPaper.Sec2.quarterRateModulus_tendsto
#print axioms EVIPaper.Sec2.FiniteEnergyMMConvergence.tendstoUniformlyOn_piecewiseConstant
#print axioms EVIPaper.Sec2.FiniteEnergyMMConvergence.tendstoUniformlyOn_geodesic
#print axioms EVIPaper.Sec2.mmCombinedError
#print axioms EVIPaper.Sec2.mmCombinedError_tendsto
#print axioms EVIPaper.Sec2.finiteEnergy_geodesic_error
#print axioms EVIPaper.Sec2.mmQuarterCutoff_pos
#print axioms EVIPaper.Sec2.finiteEnergy_mm_convergence
#print axioms EVIPaper.Sec5.FiniteEnergyMSError
#print axioms EVIPaper.Sec5.finiteEnergyMSError_of_flow
#print axioms EVIPaper.Sec5.MeasureInterface.finiteEnergy_mm_convergence
#print axioms EVIPaper.Sec5.MeasureInterface.exists_scheme_interpolant
#print axioms EVIPaper.Sec5.MeasureInterface.cp_main_finiteEnergy
#print axioms EVIPaper.Sec5.linear_envelope_guard
#print axioms EVIPaper.Sec5.MeasureInterface.finite_guarded_linear_envelope
#print axioms EVIPaper.Sec5.MeasureInterface.tendsto_linear_envelope_gap
#print axioms EVIPaper.Sec5.MeasureInterface.finiteEnergy_guarded_linear_error
#print axioms EVIPaper.Sec5.IsGeodesicInterpolantUpTo.exists_step_bound
#print axioms EVIPaper.Sec5.finiteEnergy_geodesic_error_upTo
#print axioms EVIPaper.Sec5.cp_scheme_hk_interpolant
#print axioms EVIPaper.Sec5.cp_scheme_shk_interpolant
#print axioms EVIPaper.Sec5.FiniteEnergyMMFlow
#print axioms EVIPaper.Sec5.finiteEnergyMMFlow_of_flow
#print axioms EVIPaper.Sec5.cp_main_hk_finite_energy
#print axioms EVIPaper.Sec5.cp_main_shk_finite_energy
#print axioms EVIPaper.Sec5.finiteEnergy_quadratic_lower
#print axioms EVIPaper.Sec5.finiteEnergy_envelope_of_flow
#print axioms EVIPaper.Sec5.finiteEnergy_slope_error

-- codex, 4ch. Measurable HK geodesics, the completed lift, and the exact cost.
#print axioms EVIPaper.clippedConvexSegment
#print axioms EVIPaper.continuous_clippedConvexSegment
#print axioms EVIPaper.isGeodesicBetween_clippedConvexSegment
#print axioms EVIPaper.PhysicalCone.shortPlanarChord
#print axioms EVIPaper.PhysicalCone.shortGeodesicRayEval
#print axioms EVIPaper.PhysicalCone.shortGeodesicCore
#print axioms EVIPaper.PhysicalCone.shortGeodesicEval
#print axioms EVIPaper.PhysicalCone.shortGeodesicEval_zero
#print axioms EVIPaper.PhysicalCone.shortGeodesicEval_one
#print axioms EVIPaper.PhysicalCone.isGeodesicBetween_shortGeodesicEval
#print axioms EVIPaper.PhysicalCone.measurable_shortGeodesicEval_joint
#print axioms EVIPaper.PhysicalCone.measurable_shortGeodesicEval
#print axioms EVIPaper.LogEntropyTransport.ae_conePlanOfOrdinary_apex_or_short_of_objective_ne_top
#print axioms EVIPaper.LogEntropyTransport.ae_conePlanOfOrdinary_apex_or_short
#print axioms EVIPaper.PhysicalCone.radius_sq_le_of_isGeodesicBetween
#print axioms EVIPaper.finite_homogeneousMarginal_of_ae_coneGeodesics
#print axioms EVIPaper.conePlanCost_map_coneGeodesics
#print axioms EVIPaper.isGeodesicBetween_of_optimal_conePaths
#print axioms EVIPaper.exists_hkGeodesic_of_optimal_conePaths
#print axioms EVIPaper.exists_hkGeodesic_of_ordinary_minimizer
#print axioms EVIPaper.hk_geodesicSpace_of_measurable_short_segments
#print axioms EVIPaper.hk_geodesicSpace_closed_convex
#print axioms EVIPaper.Sec2.prelim_HKfacts_closed_convex

-- codex, statement audit of the right side of Theorem 2.18(a).
#print axioms EVIPaper.Sec2.mmGridError
#print axioms EVIPaper.Sec2.mmGridError_le_of_grid_le
#print axioms EVIPaper.Sec2.tendstoUniformlyOn_mmGridError

-- codex, 4ci. Dini and integrated EVI on the same trajectories and semigroup.
#print axioms EVIPaper.Sec2.exists_lipschitz_minorants_of_isCompact
#print axioms EVIPaper.Sec2.exists_continuous_minorants_Icc
#print axioms EVIPaper.Sec2.IsEVISolutionDini.lowerSemicontinuousOn_energy_toReal
#print axioms EVIPaper.Sec2.eventually_slope_lt_of_upperRightDini_lt
#print axioms EVIPaper.Sec2.le_add_integral_of_upperRightDini
#print axioms EVIPaper.Sec2.dini_le_twice_sub_of_half_mul_add_le
#print axioms EVIPaper.Sec2.IsEVISolutionDini.continuous_minorant_integral
#print axioms EVIPaper.Sec2.IsEVISolutionDini.integral_minorant_le
#print axioms EVIPaper.Sec2.integrable_and_tendsto_integral_of_monotone_bounded
#print axioms EVIPaper.Sec2.upperRightDini_const_mul
#print axioms EVIPaper.Sec2.IsEVISolutionDini.evi_all_observers
#print axioms EVIPaper.Sec2.IsEVISolutionDini.continuousOn_Ici
#print axioms EVIPaper.Sec2.isEVISolutionDini_and_startsAt_iff_all_observers
#print axioms EVIPaper.Sec2.IsEVISolutionDini.intervalIntegrable_and_evi
#print axioms EVIPaper.Sec2.IsEVISolutionDini.isEVISolution
#print axioms EVIPaper.Sec2.isEVISolutionDini_iff_isEVISolution
#print axioms EVIPaper.Sec2.isEVIFlow_iff_dini_trajectories
#print axioms EVIPaper.Sec2.IsEVIFlow.unique_dini

-- codex, 4cj. All public declarations of the plan variation and growth proof.
#print axioms EVIPaper.halfCostSq_add_twice_match
#print axioms EVIPaper.halfCostSq_scale_target
#print axioms EVIPaper.targetRadiusPlan
#print axioms EVIPaper.integrable_radiusSq_moment
#print axioms EVIPaper.AdmissiblePlan.halfCost_integrals
#print axioms EVIPaper.AdmissiblePlan.halfCost_scale_target
#print axioms EVIPaper.AdmissiblePlan.targetRadius_competitor
#print axioms EVIPaper.Sec6.hk_step_mem_dom_of_lower_slope
#print axioms EVIPaper.Sec6.hk_step_match_bound
#print axioms EVIPaper.Sec6.hk_growth_optimal_plan
#print axioms EVIPaper.Sec6.hk_growth_mass_of_step
#print axioms EVIPaper.Sec6.hk_growth_zero_source
#print axioms EVIPaper.Sec6.hk_growth_monge_step
#print axioms EVIPaper.SHKMeasure.cos_dist_eq_integral_match
#print axioms EVIPaper.SHKMeasure.targetRadius_normalization

-- codex, 4ck. Spherical growth and the exact one-step cutoff.
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.exists_source_target_variation
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.growth_of_halfConeGraph
#print axioms EVIPaper.LogEntropyTransport.exists_restrict_halfConeGraph_eq_weightedImage
#print axioms EVIPaper.LogEntropyTransport.halfConeGraph_integral_target_radius_sq
#print axioms EVIPaper.LogEntropyTransport.halfConeGraph_target_eq_transportGrowthMeasure
#print axioms EVIPaper.Sec6.hk_eq_onestep_of_step
#print axioms EVIPaper.Sec6.hk_eq_onestep_plan
#print axioms EVIPaper.Sec6.hk_eq_onestep_plan_of_clipped_growth
#print axioms EVIPaper.Sec6.radius_bound_of_match
#print axioms EVIPaper.Sec6.shk_eq_onestep_plan
#print axioms EVIPaper.Sec6.shk_eq_onestep_plan_of_clipped_growth
#print axioms EVIPaper.Sec7.HasPlanGrowthVariation
#print axioms EVIPaper.Sec7.HasSourceGrowthVariation
#print axioms EVIPaper.Sec7.IsTargetRadiusFamily
#print axioms EVIPaper.Sec7.boundedSlopeSHKEnergy
#print axioms EVIPaper.Sec7.boundedSlopeSHKEnergy.congr_simp
#print axioms EVIPaper.Sec7.hasPlanGrowthVariation_of_domination
#print axioms EVIPaper.Sec7.hasPlanGrowthVariation_of_source
#print axioms EVIPaper.Sec7.shk_G1_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_G2_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_energy_bounds_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_energy_sub_le_of_probability_domination
#print axioms EVIPaper.Sec7.shk_eq_onestep_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_eq_onestep_uniform_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_growth_monge_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_growth_monge_of_source_variation
#print axioms EVIPaper.Sec7.shk_growth_monge_step
#print axioms EVIPaper.Sec7.shk_growth_optimal_plan
#print axioms EVIPaper.Sec7.shk_growth_plan_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_plan_variation_of_bounded_slopes
#print axioms EVIPaper.Sec7.shk_step_match_bound
#print axioms EVIPaper.Sec8.powerGrowthEnergy
#print axioms EVIPaper.Sec8.powerGrowth_G1
#print axioms EVIPaper.Sec8.powerGrowth_G2
#print axioms EVIPaper.Sec8.powerGrowth_density_step
#print axioms EVIPaper.Sec8.powerGrowth_energy_eq_integral
#print axioms EVIPaper.Sec8.powerGrowth_gap_of_le_smul
#print axioms EVIPaper.Sec8.powerGrowth_plan_variation
#print axioms EVIPaper.Sec8.sub_growth_monge_step
#print axioms EVIPaper.Sec8.sub_growth_optimal_plan

-- codex. Domain and normalized truncation for sums of powers.
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_mem_dom_iff_memLp
#print axioms EVIPaper.Sec8.powerEnergy_normalizedRestrict_eq_integral
#print axioms EVIPaper.Sec8.powerEnergy_normalizedRestrict_le
#print axioms EVIPaper.Sec8.sub_eq_cut_measure

-- codex. Concrete minimisers on proper metric spaces.
#print axioms EVIPaper.Sec6.exists_mmStep_of_precompact_approx
#print axioms EVIPaper.Sec6.tightInterface_measure
#print axioms EVIPaper.Sec6.hk_minimiser_measure
#print axioms EVIPaper.Sec6.hk_minimiser_measure_mem_dom
#print axioms EVIPaper.Sec6.hk_minimiser_measure_subdomain
#print axioms EVIPaper.HKMeasure.ballTail
#print axioms EVIPaper.HKMeasure.ballTail_nonneg
#print axioms EVIPaper.HKMeasure.tendsto_ballTail
#print axioms EVIPaper.HKMeasure.exists_subseq_of_ballTail
#print axioms EVIPaper.SHKMeasure.exists_subseq_of_ballTail
#print axioms EVIPaper.Sec7.SharpFarCut.ballTail_lt_one_of_dist_sq_lt
#print axioms EVIPaper.Sec7.shk_minimiser_measure
#print axioms EVIPaper.Sec7.shk_minimiser_measure_subdomain
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_pos_probability
#print axioms EVIPaper.Sec8.sub_resolvent_minimiser_measure
#print axioms EVIPaper.Sec8.sub_resolvent_scheme_measure
#print axioms EVIPaper.Sec8.sub_resolvent_extend_measure
#print axioms EVIPaper.Sec8.sub_resolvent_measure
#print axioms EVIPaper.Sec8.sub_resolvent_measure_subdomain

-- codex. 4cn, subdomain transport and the action of sublevel flows.
#print axioms EVIPaper.Sec6.eviInequality_congr_energy
#print axioms EVIPaper.Sec6.isEVISolutionOn_congr_energy
#print axioms EVIPaper.Sec6.isEVISolution_restrictTo_iff
#print axioms EVIPaper.Sec6.isEVISolution_isometry_restrictTo_iff
#print axioms EVIPaper.Sec6.extendFlow
#print axioms EVIPaper.Sec6.extendFlow_apply_image
#print axioms EVIPaper.Sec6.extendFlow_apply_of_preimage
#print axioms EVIPaper.Sec6.isEVIFlow_extendFlow
#print axioms EVIPaper.Sec6.eviFlows_eqOn
#print axioms EVIPaper.Sec8.sublevel_restrictTo_range
#print axioms EVIPaper.Sec8.isBaseSolution_isometry_restrictTo_iff
#print axioms EVIPaper.Sec8.isSublevelSolution_isometry_restrictTo_iff
#print axioms EVIPaper.Sec8.sublevelFlow_extendFlow
#print axioms EVIPaper.HKMeasure.extendFlow_supportedComap
#print axioms EVIPaper.SHKMeasure.extendFlow_supportedComap
#print axioms EVIPaper.Sec6.prelim_normalise_hk_flow
#print axioms EVIPaper.Sec6.prelim_normalise_shk_flow
#print axioms EVIPaper.Sec8.LipschitzOnPositiveIntervals
#print axioms EVIPaper.Sec8.metricSpeed
#print axioms EVIPaper.Sec8.metricSpeed_nonneg
#print axioms EVIPaper.Sec8.eventually_forward_metric_quotient_le
#print axioms EVIPaper.Sec8.metricSpeed_le_of_lipschitzOnWith
#print axioms EVIPaper.Sec8.metricSpeed_measurable
#print axioms EVIPaper.Sec8.ae_tendsto_metricSpeed
#print axioms EVIPaper.Sec8.ae_tendsto_forward_metricSpeed
#print axioms EVIPaper.Sec8.metricSpeed_intervalIntegrable
#print axioms EVIPaper.Sec8.dist_le_integral_metricSpeed
#print axioms EVIPaper.Sec8.ae_metricSpeed_le_of_upperGradient
#print axioms EVIPaper.Sec8.integral_increment_comparison
#print axioms EVIPaper.Sec8.IsBaseSolution.realEnergy_antitoneOn
#print axioms EVIPaper.Sec8.IsBaseSolution.realEnergy_continuousWithinAt_right
#print axioms EVIPaper.Sec8.IsBaseSolution.integral_increment_dist_sq_le
#print axioms EVIPaper.Sec8.sublevelLipschitzBound
#print axioms EVIPaper.Sec8.lipschitzOnWith_of_integral_increment
#print axioms EVIPaper.Sec8.action_of_integral_increment
#print axioms EVIPaper.Sec8.dist_zero_le_integral_of_pos
#print axioms EVIPaper.Sec8.absolutelyContinuousOnInterval_of_integral_bound
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_lipschitzOn
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_locallyLipschitzOn
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_lipschitzOn_Ici
#print axioms EVIPaper.Sec8.IsBaseSolution.lipschitzOnPositiveIntervals
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_ae_metricSpeed
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_action
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_intervalIntegrable_metricSpeed
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_dist_le_integral
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_ac2
#print axioms EVIPaper.Sec8.IsBaseSolution.sub_restrict_metricSpeed_minimal
#print axioms EVIPaper.Sec8.IsSublevelSolution.isBaseSolution_initial
#print axioms EVIPaper.Sec8.IsSublevelSolution.locallyLipschitzOn
#print axioms EVIPaper.Sec8.IsSublevelSolution.action_le_energyDrop
#print axioms EVIPaper.Sec8.IsSublevelSolution.ac2
#print axioms EVIPaper.Sec8.isBaseSolution_of_finiteEnergyEVI
#print axioms EVIPaper.Sec8.evi_locallyLipschitzOn
#print axioms EVIPaper.Sec8.evi_action_le_energyDrop
#print axioms EVIPaper.Sec8.evi_ac2
#print axioms EVIPaper.Sec8.sub_abstract_regularity
#print axioms EVIPaper.Sec8.prelim_normalise_power_sublevel_flow

/-! codex. Exact-time HK flow tightness, positive tail radius and concrete exhaustion fields. -/
#print axioms EVIPaper.radialTailCutoff
#print axioms EVIPaper.radialTailCutoff_nonneg
#print axioms EVIPaper.radialTailCutoff_le_one
#print axioms EVIPaper.radialTailCutoff_eq_zero
#print axioms EVIPaper.radialTailCutoff_eq_one
#print axioms EVIPaper.radialTailCutoff_lipschitzWith
#print axioms EVIPaper.radialTailCutoffBCF
#print axioms EVIPaper.radialTailCutoffBCF_apply
#print axioms EVIPaper.real_outerMass_le_integral_radialTailCutoff
#print axioms EVIPaper.continuous_integral_radialTailCutoff
#print axioms EVIPaper.tendsto_integral_radialTailCutoff
#print axioms EVIPaper.real_preimage_compl_ball_le_integral_radialTailCutoff
#print axioms EVIPaper.real_compl_ball_le_integral_radialTailCutoff
#print axioms EVIPaper.integral_radialTailCutoff_eq_zero_of_ae
#print axioms EVIPaper.integral_radialTailCutoff_eq_zero_of_preimage_closedBall
#print axioms EVIPaper.integral_radialTailCutoff_eq_zero_of_closedBall
#print axioms EVIPaper.integral_radialTailCutoff_eq_zero_of_support_subset_closedBall
#print axioms EVIPaper.Sec5.FiniteEnergyMMFlow.exists_exact_node_near
#print axioms EVIPaper.Sec5.FiniteEnergyMMFlow.mem_closed_of_scheme_nodes
#print axioms EVIPaper.Sec6.hkTightK
#print axioms EVIPaper.Sec6.hkTightD
#print axioms EVIPaper.Sec6.hk_scheme_constants
#print axioms EVIPaper.Sec6.hk_scheme_mass_le
#print axioms EVIPaper.Sec6.hk_scheme_energy_bounds
#print axioms EVIPaper.Sec6.hk_scheme_action_le
#print axioms EVIPaper.Sec6.hk_scheme_cutoff_le
#print axioms EVIPaper.Sec6.HKFlowTightBounds
#print axioms EVIPaper.Sec6.hk_tight_of_finiteEnergyMMFlow
#print axioms EVIPaper.Sec6.hkExhaustionSet
#print axioms EVIPaper.Sec6.hkExhaustionSet_mono
#print axioms EVIPaper.Sec6.iUnion_hkExhaustionSet
#print axioms EVIPaper.Sec6.isClosed_hkExhaustionSet
#print axioms EVIPaper.Sec6.hkExhaustionXR
#print axioms EVIPaper.Sec6.hkExhaustionP
#print axioms EVIPaper.Sec6.hkExhaustionTail
#print axioms EVIPaper.Sec6.hkExhaustionXR_mono
#print axioms EVIPaper.Sec6.hkExhaustionP_mem
#print axioms EVIPaper.Sec6.hkExhaustionTail_nonneg
#print axioms EVIPaper.Sec6.tendsto_hkExhaustionTail
#print axioms EVIPaper.Sec6.isClosed_hkExhaustionXR
#print axioms EVIPaper.Sec6.dist_hkExhaustionP_sq_le
#print axioms EVIPaper.Sec6.energy_hkExhaustionP_le
#print axioms EVIPaper.Sec6.hkMeasureExhaustion
#print axioms EVIPaper.Sec6.hkExhaustionTailConstant
#print axioms EVIPaper.Sec6.hkExhaustion_ae_of_extend_mem
#print axioms EVIPaper.Sec6.hkExhaustionTail_extend_le
#print axioms EVIPaper.Sec6.hkExhaustion_bounds_of_intrinsic
#print axioms EVIPaper.Sec6.hkMeasureExhaustion_of_intrinsic
#print axioms EVIPaper.Sec6.isOpenPosMeasure_comap_convex
#print axioms EVIPaper.Sec6.hk_tight_compact_measure
#print axioms EVIPaper.Sec6.hk_compact_subdomain_hypotheses
#print axioms EVIPaper.Sec6.hk_tight_compact_subdomain
#print axioms EVIPaper.Sec6.exists_hk_ball_subdomain_interior
#print axioms EVIPaper.Sec6.hk_ball_subdomain_geometry
#print axioms EVIPaper.Sec6.hk_ball_subdomain_hypotheses
#print axioms EVIPaper.Sec6.hk_subdomain_norm_lipschitz
#print axioms EVIPaper.Sec6.hk_subdomain_norm_outer_eq
#print axioms EVIPaper.Sec6.hk_subdomain_norm_cutoff_zero
#print axioms EVIPaper.Sec6.hk_tight_ball_subdomain

/-! codex. Unit geodesics, normalized ball restrictions and the HK and SHK flows on unbounded domains. -/
#print axioms EVIPaper.Sec2.MetricCone.project_unit_geodesic
#print axioms EVIPaper.Sec2.MetricCone.base_geodesicSpace_of_lt_pi
#print axioms EVIPaper.Sec2.shk_project_hk_geodesic
#print axioms EVIPaper.Sec2.shk_lift_to_hk_geodesic
#print axioms EVIPaper.Sec2.shk_geodesicSpace_of_hk
#print axioms EVIPaper.Sec2.shk_geodesicSpace_closed_convex
#print axioms EVIPaper.Sec6.Exhaustion.closure_dom_eq_univ
#print axioms EVIPaper.Sec6.hkExhaustionXR_iff_support
#print axioms EVIPaper.Sec6.hkExhaustionP_eq_self_of_mem
#print axioms EVIPaper.Sec6.Exhaustion.dist_le_of_tail_energy
#print axioms EVIPaper.Sec6.hkExhaustionRateConstant
#print axioms EVIPaper.Sec6.HKExhaustion.dist_le_of_mass_tail
#print axioms EVIPaper.Sec6.hkNestedBaseEquiv
#print axioms EVIPaper.Sec6.hkNestedBaseEquiv_isometry
#print axioms EVIPaper.Sec6.hkNestedMap
#print axioms EVIPaper.Sec6.hkNestedMap_surjective
#print axioms EVIPaper.Sec6.hkNestedMap_extend
#print axioms EVIPaper.Sec6.hkNestedSet_isClosed
#print axioms EVIPaper.Sec6.hkNestedMap_isometry
#print axioms EVIPaper.Sec6.hkNestedMap_energy
#print axioms EVIPaper.Sec6.hk_nested_flow_of_compact
#print axioms EVIPaper.Sec6.hkEuclideanEnergy
#print axioms EVIPaper.Sec6.hkEuclideanRmin
#print axioms EVIPaper.Sec6.hkEuclideanRmin_spec
#print axioms EVIPaper.Sec6.hk_intrinsic_ball_family
#print axioms EVIPaper.Sec6.hkEuclideanExhaustion
#print axioms EVIPaper.Sec6.hkEuclideanExhaustion_parameters
#print axioms EVIPaper.Sec6.lowerSemicontinuous_hkEuclideanEnergy
#print axioms EVIPaper.Sec6.hk_cauchy_euclidean
#print axioms EVIPaper.Sec6.hk_main_euclidean
#print axioms EVIPaper.Sec7.shkTightK
#print axioms EVIPaper.Sec7.shk_scheme_cutoff_of_onestep
#print axioms EVIPaper.Sec7.shk_scheme_action_le
#print axioms EVIPaper.Sec7.shk_scheme_cutoff_le
#print axioms EVIPaper.Sec7.SHKFlowTightBounds
#print axioms EVIPaper.Sec7.shk_flow_cutoff_of_finiteEnergyMMFlow
#print axioms EVIPaper.Sec7.shk_tight_of_finiteEnergyMMFlow
#print axioms EVIPaper.Sec7.shkExhaustionXR
#print axioms EVIPaper.Sec7.shkExhaustionTail
#print axioms EVIPaper.Sec7.shkExhaustionCut
#print axioms EVIPaper.Sec7.shkExhaustionTrunc
#print axioms EVIPaper.Sec7.shkExhaustionTail_lt_one_iff
#print axioms EVIPaper.Sec7.shkExhaustionTail_le_one
#print axioms EVIPaper.Sec7.shkExhaustionXR_mono
#print axioms EVIPaper.Sec7.shkExhaustionTrunc_mem
#print axioms EVIPaper.Sec7.shkExhaustionTrunc_of_tail_lt_one
#print axioms EVIPaper.Sec7.shkExhaustionTrunc_of_zero_retained
#print axioms EVIPaper.Sec7.shkExhaustionCut_mass
#print axioms EVIPaper.Sec7.shkExhaustionTrunc_toHKMeasure
#print axioms EVIPaper.Sec7.energy_shkExhaustionTrunc_le
#print axioms EVIPaper.Sec7.shkMeasureExhaustion
#print axioms EVIPaper.Sec7.shkExhaustion_bounds_of_intrinsic
#print axioms EVIPaper.Sec7.shkMeasureExhaustion_of_intrinsic
#print axioms EVIPaper.Sec7.shkNestedBaseMeasurableEquiv
#print axioms EVIPaper.Sec7.shkNestedBase_measurableEmbedding
#print axioms EVIPaper.Sec7.shkNestedMap
#print axioms EVIPaper.Sec7.shkNestedMap_surjective
#print axioms EVIPaper.Sec7.shkNestedMap_toHKMeasure
#print axioms EVIPaper.Sec7.shkNestedMap_extend
#print axioms EVIPaper.Sec7.shkNestedMap_range_extend
#print axioms EVIPaper.Sec7.shkNestedMap_normalizedRestrict
#print axioms EVIPaper.Sec7.shkNestedReference_map
#print axioms EVIPaper.Sec7.shkNestedMap_ac_iff
#print axioms EVIPaper.Sec7.shkNestedMap_densityBound_iff
#print axioms EVIPaper.Sec7.shkNestedMap_isometry
#print axioms EVIPaper.Sec7.shkNestedMap_energy
#print axioms EVIPaper.Sec7.shkNestedMap_tight
#print axioms EVIPaper.Sec7.shk_nested_flow_of_compact
#print axioms EVIPaper.Sec7.shk_tight_compact_measure
#print axioms EVIPaper.Sec7.shk_tight_compact_subdomain
#print axioms EVIPaper.Sec7.shk_tight_ball_subdomain
#print axioms EVIPaper.Sec7.shkEuclideanEnergy
#print axioms EVIPaper.Sec7.lowerSemicontinuous_shkEuclideanEnergy
#print axioms EVIPaper.Sec7.stronglyConvex_shkEuclideanEnergy
#print axioms EVIPaper.Sec7.shk_intrinsic_ball_family
#print axioms EVIPaper.Sec7.shk_first_ball_nonempty
#print axioms EVIPaper.Sec7.shkEuclideanExhaustion
#print axioms EVIPaper.Sec7.shkEuclideanExhaustion_parameters
#print axioms EVIPaper.Sec7.shkEuclideanExhaustion_eventually_normalized
#print axioms EVIPaper.Sec7.shkExhaustionRateConstant
#print axioms EVIPaper.Sec7.shk_cauchy_euclidean
#print axioms EVIPaper.Sec7.shk_main_euclidean
#print axioms EVIPaper.Sec2.subsingleton_shkMeasure
#print axioms EVIPaper.Sec2.stronglyGeodesicallyConvex_of_subsingleton
#print axioms EVIPaper.Sec2.weaklyGeodesicallyConvex_of_subsingleton
#print axioms EVIPaper.Sec2.convexOn_sq_energyDensity_zeroDim
#print axioms EVIPaper.Sec2.stronglyGeodesicallyConvex_shk_of_subsingleton
#print axioms EVIPaper.Sec2.weaklyGeodesicallyConvex_shk_of_subsingleton
#print axioms EVIPaper.Sec2.stronglyGeodesicallyConvex_hk_of_subsingleton
#print axioms EVIPaper.Sec6.hk_compact_subdomain_hypotheses_all_dimensions
#print axioms EVIPaper.Sec6.hk_tight_compact_subdomain_all_dimensions
#print axioms EVIPaper.Sec6.hk_tight_ball_subdomain_all_dimensions

/-! codex. The actual Section 6–8 exact schemes, power flows, core and uniform rates. -/
#print axioms EVIPaper.Sec5.compactSHKMeasureInterface
#print axioms EVIPaper.Sec5.ExactMMSchemeBounds
#print axioms EVIPaper.Sec5.stronglyGeodesicallyConvex_of_univ_flow
#print axioms EVIPaper.Sec5.exactMMSchemeBounds_of_flow
#print axioms EVIPaper.Sec5.ExactMMSchemeBounds.slope_uniform
#print axioms EVIPaper.Sec5.PreparedMMData
#print axioms EVIPaper.Sec5.FiniteEnergyMMFlow.prepared
#print axioms EVIPaper.Sec8.sublevel_mem_closed_of_scheme_nodes
#print axioms EVIPaper.Sec8.SubExhaustion.compare_at_level
#print axioms EVIPaper.half_lms_le_slopeZero
#print axioms EVIPaper.Sec6.hk_exists_scheme_euclidean
#print axioms EVIPaper.Sec6.hk_envelope_euclidean
#print axioms EVIPaper.Sec6.hk_mm_euclidean
#print axioms EVIPaper.Sec6.hk_mm_quarter_bound_euclidean
#print axioms EVIPaper.Sec7.shkEuclideanEnergy_bounds
#print axioms EVIPaper.Sec7.shk_exists_scheme_euclidean
#print axioms EVIPaper.Sec7.shk_envelope_euclidean
#print axioms EVIPaper.Sec7.shk_mm_euclidean_of_flow
#print axioms EVIPaper.Sec7.shk_mm_quarter_bound_euclidean
#print axioms EVIPaper.Sec7.shk_mm_euclidean
#print axioms EVIPaper.Sec8.sub_scheme_cutoff_le
#print axioms EVIPaper.Sec8.powerGrowth_energy_le_of_cap
#print axioms EVIPaper.Sec8.sub_flow_cutoff_of_density_band
#print axioms EVIPaper.Sec8.sub_flow_cutoff_le
#print axioms EVIPaper.Sec8.sub_eq_tight
#print axioms EVIPaper.Sec8.CompactPowerTightFlow
#print axioms EVIPaper.Sec8.sub_powerSL_subdomain
#print axioms EVIPaper.Sec8.sub_powers_compact_tight
#print axioms EVIPaper.Sec8.sub_powers_ball_tight
#print axioms EVIPaper.Sec8.power_extend_ac_iff
#print axioms EVIPaper.Sec8.power_extend_density_cap_iff
#print axioms EVIPaper.Sec8.boundedPowerCore
#print axioms EVIPaper.Sec8.powerSHKEnergy
#print axioms EVIPaper.Sec8.powerSHKEnergy_le_of_supported_cap
#print axioms EVIPaper.Sec8.boundedPowerCore_subset_dom
#print axioms EVIPaper.Sec8.normalized_power_trunc_recovery
#print axioms EVIPaper.Sec8.locallyRegularPowerCore
#print axioms EVIPaper.Sec8.boundedPowerCore_regular_recovery
#print axioms EVIPaper.Sec8.boundedPowerCore_recovery
#print axioms EVIPaper.Sec8.shkNested_compactSpace
#print axioms EVIPaper.Sec8.shkNested_finiteMeasure
#print axioms EVIPaper.Sec8.shkNested_isOpenPosMeasure
#print axioms EVIPaper.Sec8.shkNestedMap_powerEnergy
#print axioms EVIPaper.Sec8.sub_powers_nested_tight
#print axioms EVIPaper.Sec8.IntrinsicPowerTightFlow
#print axioms EVIPaper.Sec8.IntrinsicPowerTightFlow.tail_extend
#print axioms EVIPaper.Sec8.dist_sq_shkExhaustionTrunc
#print axioms EVIPaper.Sec8.power_shkExhaustionTrunc_energy_le
#print axioms EVIPaper.Sec8.powerMeasureExhaustion
#print axioms EVIPaper.Sec8.powerEuclideanEnergy
#print axioms EVIPaper.Sec8.powerEuclideanEnergy_mem_dom_iff_memLp
#print axioms EVIPaper.Sec8.sub_powers_intrinsic_ball_family
#print axioms EVIPaper.Sec8.powerEuclideanExhaustion
#print axioms EVIPaper.Sec8.powerEuclideanExhaustion_parameters
#print axioms EVIPaper.Sec8.sub_powers_core_recovery
#print axioms EVIPaper.Sec8.sub_powers_unbdd_euclidean
#print axioms EVIPaper.Sec8.powerTailConstant
#print axioms EVIPaper.Sec8.powerFlowRateRadius
#print axioms EVIPaper.Sec8.powerFlowRateConstant
#print axioms EVIPaper.Sec8.sub_powers_cauchy_euclidean
#print axioms EVIPaper.Sec8.sub_powers_unbdd_rate_euclidean
#print axioms EVIPaper.Sec8.sub_powers_compact_euclidean
#print axioms EVIPaper.Sec6.hkEuclideanRmin_le_of_nonempty_ball

-- codex. The deterministic lift and its common Borel set of confined paths (R8).
#print axioms EVIPaper.CharacteristicConfinement.exists_confined_labels
#print axioms EVIPaper.CharacteristicConfinement.exists_confined_characteristic_lift

-- codex. Proposition 2.15 from the integrated inequality and local integrability.
#print axioms EVIPaper.Sec2.continuousOn_of_integrated_evi
#print axioms EVIPaper.Sec2.prelim_EVIprop_iff_integrated_evi

-- codex. G3 at positive endpoint radii and normalization of actual finite measures.
#print axioms EVIPaper.PositiveChord.coordinates
#print axioms EVIPaper.PositiveChord.parameter_ends
#print axioms EVIPaper.PositiveChord.inverse_parameter
#print axioms EVIPaper.PositiveChord.parameter_strictMonoOn
#print axioms EVIPaper.PositiveChord.parameter_bijOn
#print axioms EVIPaper.Sec2.MetricCone.project_chord_by_angle
#print axioms EVIPaper.Sec2.MetricCone.scale_injective_of_pos
#print axioms EVIPaper.Sec2.MetricCone.project_positive_geodesic
#print axioms EVIPaper.Sec2.MetricCone.positiveGeodesicLift_at_angle
#print axioms EVIPaper.Sec2.MetricCone.positiveGeodesicLift_bijective
#print axioms EVIPaper.Sec2.MetricCone.positiveGeodesicEquiv
#print axioms EVIPaper.Sec2.MetricCone.positiveGeodesicEquiv_symm_at_angle
#print axioms EVIPaper.Sec2.shkPositiveGeodesicEquiv
#print axioms EVIPaper.Sec2.shkPositiveGeodesicEquiv_normalize

-- codex. Endpoint limits, admissible LMS rates and the affine equality case of Theorem 4.3.
#print axioms EVIPaper.Sec4.ex_d2_lms_iff_inf
#print axioms EVIPaper.Sec4.ex_d2_greatest_lms
#print axioms EVIPaper.Sec4.ex_d2_recession_limit
#print axioms EVIPaper.Sec4.ex_d2_endpoint_limits
#print axioms EVIPaper.Sec4.G1of2_bdd_of_lipschitzOn
#print axioms EVIPaper.Sec4.ex_d2_lipschitz_endpoints
#print axioms EVIPaper.Sec4.ex_d2_zero_iff_affine
#print axioms EVIPaper.Sec4.ex_d2_zero_iff_sqrt_density
#print axioms EVIPaper.Sec4.ex_d2_relaxedEnergy_endpoints

-- codex, source Theorem 6.6 and its endpoint repair.
#print axioms LaM22BlockOptimality.decoupledPlan_eq_geometric_mean
#print axioms LaM22BlockOptimality.decoupled_optimal
#print axioms LaM22BlockOptimality.ae_endpointPair
#print axioms LaM22BlockOptimality.distance_bounds_of_decoupled_mass
#print axioms LaM22MidpointSupport.cone_midpoint_dist_target_le
#print axioms LaM22MidpointSupport.hk_midpoint_supported
#print axioms LaM22Normalization.tendsto_originalQuotient
#print axioms LaM22Normalization.tendsto_originalSecant
#print axioms LaM22Normalization.original_negative_finite
#print axioms LaM22Normalization.normalized_relaxedEnergy_eq
#print axioms LaM22Normalization.originalEnergy_mem_dom_of_bounded_density
#print axioms LaM22Normalization.originalEnergy_const
#print axioms LaM22Normalization.compactReference_conditions
#print axioms LaM22Normalization.compactLebesgue_conditions
#print axioms LaM22Normalization.OriginalCompactFlow.unique_complete
#print axioms LaM22Normalization.raw_evi_sub_real_iff
#print axioms LaM22Normalization.scheme_sub_real_iff
#print axioms LaM22Normalization.originalHK_of_continuousAtZero
#print axioms LaM22Normalization.originalSHK_of_continuousAtZero
#print axioms LaM22Normalization.exists_relaxedEnergy_vacuum_decomposition
#print axioms LaM22Normalization.originalEnergy_vacuum_indicator
#print axioms LaM22Normalization.jump_eq_zero_of_midpoint_vacuum_gap
#print axioms LaM22OriginalCompact.shk_midpointsSupportedOn
#print axioms LaM22OriginalCompact.continuousWithinAt_zero_hk_of_supportedTestBlocks
#print axioms LaM22OriginalCompact.continuousWithinAt_zero_shk_of_supportedTestBlocks
#print axioms LaM22OriginalCompact.exists_supported_test_blocks
#print axioms LaM22OriginalCompact.continuousWithinAt_zero
#print axioms LaM22OriginalCompact.originalHK
#print axioms LaM22OriginalCompact.originalSHK
#print axioms LaM22SmallComponent.smallComponent_density_bounds
#print axioms LaM22SmallComponent.shk_midpoint_as_hk_midpoint
#print axioms LaM22EndpointGeometry.eventually_radius_conditions
#print axioms LaM22EndpointGeometry.RadiusConditions.eventually_cross_slack
#print axioms LaM22EndpointGeometry.exists_test_balls
#print axioms LaM22EndpointGeometry.closedBall_volume_lt_half
#print axioms LaM22TestMeasures.endpoint_energy
#print axioms LaM22TestMeasures.endpoint_density
#print axioms LaM22TestMeasures.endpoint_original_energy
#print axioms LaM22TestMeasures.endpoint_vacuum
#print axioms LaM22TestMeasures.endpoint_energy_limit
#print axioms LaM22TestMeasures.mixture_tendsto
#print axioms LaM22TestMeasures.exists_test_blocks
#print axioms LaM22TestMeasures.Blocks.vacuum_excess
#print axioms LaM22TestMeasures.exists_test_weights
#print axioms LaM22TestMeasures.Blocks.exists_test_sequences
#print axioms LaM22Normalization.transfer_compact_flow
#print axioms LaM22OriginalCompact.Theorem66Flow.boundedDensity
#print axioms LaM22OriginalCompact.Theorem66Flow.closureUnique

-- codex, 4cx. The angle and the full printed cone-to-sphere lemma.
#print axioms EVIPaper.Sec3.tr_lift_chord_angle
#print axioms EVIPaper.Sec3.tr_lift_measures

-- codex, 4cy. Radial test data, midpoint lifts and the reservoir energy for Theorem 3.16.
#print axioms EVIPaper.exists_separated_interior_points
#print axioms EVIPaper.exists_separated_interior_balls
#print axioms EVIPaper.exists_optimal_midpoint_coneTriple
#print axioms EVIPaper.Sec4.Rigidity.F0_eq
#print axioms EVIPaper.Sec4.Rigidity.F0_zero
#print axioms EVIPaper.Sec4.Rigidity.exists_neg_F0
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_radial_profile
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_radial_data
#print axioms EVIPaper.RadialContact.rankOne_radial_det
#print axioms EVIPaper.RadialContact.hasFDerivAt_radialScale
#print axioms EVIPaper.RadialContact.det_fderiv_radialScale
#print axioms EVIPaper.RadialContact.radial_contact_strict
#print axioms EVIPaper.PhysicalCone.cone_midpoint_unique
#print axioms EVIPaper.PhysicalCone.cone_midpoint_unique_subtype
#print axioms EVIPaper.Sec3.RigidityDilution.shk_midpoint_asymptotics
#print axioms EVIPaper.Sec3.RigidityDilution.dilution_contradiction
#print axioms EVIPaper.Sec4.negPowerEnergy_restrict_add_compl
#print axioms EVIPaper.Sec4.negPowerEnergy_add_of_mutuallySingular
#print axioms EVIPaper.Sec4.negPowerEnergy_normalize
#print axioms EVIPaper.Sec4.negPowerEnergy_normalized_reservoir

-- codex, 4cz. Proposition B.5 on finite measures, including the zero-reservoir case.
#print axioms EVIPaper.QuadraticTest.hasFDerivAt_transport_center
#print axioms EVIPaper.QuadraticTest.exists_uniform_transport_fderiv_bound
#print axioms EVIPaper.QuadraticTest.exists_common_chart
#print axioms EVIPaper.QuadraticTest.logCos_radialArctan_support
#print axioms EVIPaper.QuadraticTest.strict_contact
#print axioms EVIPaper.QuadraticTest.cos_sq_transport_contact
#print axioms EVIPaper.CalibratedGraph.weightedImage_eq_withDensity
#print axioms EVIPaper.CalibratedGraph.weightedImageOn_density
#print axioms EVIPaper.CalibratedGraph.weightedImageOn_energy
#print axioms EVIPaper.QuadraticTest.slice_properties
#print axioms EVIPaper.calibratedGraphPlan_admissible
#print axioms EVIPaper.calibratedGraphPlan_cost
#print axioms EVIPaper.integrable_calibratedGraphCost
#print axioms EVIPaper.calibratedGraph_optimal
#print axioms EVIPaper.QuadraticTest.graphMeasure_end_toMeasure
#print axioms EVIPaper.QuadraticTest.graphMeasure_start_eq_transportGrowth
#print axioms EVIPaper.QuadraticTest.graph_optimal
#print axioms EVIPaper.PhysicalCone.midpoint_of_radius_ratio
#print axioms EVIPaper.hk_midpoint_eq_calibratedGraph
#print axioms EVIPaper.QuadraticTest.midpoint_coordinates
#print axioms EVIPaper.QuadraticTest.hk_midpoint_eq_weightedImageOn
#print axioms EVIPaper.QuadraticTest.graph_conclusions
#print axioms EVIPaper.QuadraticTest.GraphConclusions.midpoint_realized
#print axioms EVIPaper.QuadraticTest.graph_midpoint_realized
#print axioms EVIPaper.QuadraticTest.nc_engine_openBand
#print axioms EVIPaper.QuadraticTest.nc_engine

-- codex, 4da. The full three-way rigidity theorem on actual SHK measures.
#print axioms EVIPaper.Sec3.RigidityDilution.normalized_cone_distance
#print axioms EVIPaper.Sec3.RigidityDilution.weak_chord_at_common_midpoint
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_reservoir
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_integrated_defect
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_not_weak_on_measures
#print axioms EVIPaper.Sec4.Rigidity.tr_rigidity_on_measures

-- codex, 4db. The shared small-ball integral test and Appendix C, Lemma C.2.
#print axioms EVIPaper.QuadraticTest.exists_small_closedBall_integral_neg
#print axioms EVIPaper.QuadraticTest.centerEnergyTerm
#print axioms EVIPaper.QuadraticTest.centerEnergyTerm_one
#print axioms EVIPaper.QuadraticTest.nc_center_contradiction

-- codex, 4dc. Appendix C and the full measure-level statement of Theorem 2.11.
#print axioms EVIPaper.QuadraticTest.exists_center_test_ball
#print axioms EVIPaper.QuadraticTest.shearExcess
#print axioms EVIPaper.QuadraticTest.nc_clause2
#print axioms EVIPaper.QuadraticTest.exists_unit_shear
#print axioms EVIPaper.QuadraticTest.nc_LMS_pointwise_shear
#print axioms EVIPaper.Sec4.isotropicExcess
#print axioms EVIPaper.Sec4.isotropicExcess_zero
#print axioms EVIPaper.Sec4.nc_clause1_derivatives
#print axioms EVIPaper.Sec4.nc_clause1_exists_neg
#print axioms EVIPaper.Sec4.nc_LMS_pointwise_Bform
#print axioms EVIPaper.Sec2.convexOn_shifted_radius_of_weakHK_subsingleton
#print axioms EVIPaper.Sec2.prelim_lms_necessity_zeroDim
#print axioms EVIPaper.relaxedEnergy_ac_eq_integral_of_guard
#print axioms EVIPaper.relaxedEnergy_agreesOnInteriorDensities
#print axioms EVIPaper.prelim_LMS_relaxedEnergy_subdomain
#print axioms EVIPaper.prelim_LMS_relaxedEnergy_of_bounded_or_slopeZero
#print axioms EVIPaper.lmsNecessity_relaxedEnergy_subdomain

-- codex, 4dd. A1, Theorem 4.7. Short separation, the shrinking reservoir, and necessity.
#print axioms EVIPaper.calibratedGraph_optimal_of_cross_slack
#print axioms EVIPaper.QuadraticTest.graph_optimal_of_short_separation
#print axioms EVIPaper.QuadraticTest.graph_conclusions_of_short_separation
#print axioms EVIPaper.QuadraticTest.cross_block_strict_calibration
#print axioms EVIPaper.QuadraticTest.nc_engine_short_separation
#print axioms EVIPaper.QuadraticTest.integrated_cost_pos_of_nonzero
#print axioms EVIPaper.QuadraticTest.exists_separated_interior_test_balls
#print axioms EVIPaper.QuadraticTest.exists_reservoir_volume_threshold
#print axioms EVIPaper.CalibratedGraph.AgreesOnInteriorDensities.toProbability
#print axioms EVIPaper.QuadraticTest.uniformReservoir_apply_self
#print axioms EVIPaper.QuadraticTest.SlicePropertiesOn.measure_disjoint_image
#print axioms EVIPaper.QuadraticTest.normalized_reservoir_energy
#print axioms EVIPaper.QuadraticTest.normalized_reservoir_energy_real
#print axioms EVIPaper.QuadraticTest.graphMeasure_mass_limits
#print axioms EVIPaper.QuadraticTest.testCost_div_volume_tendsto
#print axioms EVIPaper.QuadraticTest.graphMeasure_energy_div_volume_tendsto
#print axioms EVIPaper.Sec3.RigidityDilution.reservoir_midpoint_chord
#print axioms EVIPaper.Sec3.SHKCharacterisation.shrinking_ball_reservoir_limit
#print axioms EVIPaper.Sec3.SHKCharacterisation.shk_center_transfer
#print axioms EVIPaper.Sec3.SHKCharacterisation.centerDefect_eq_Nfun_midpoint
#print axioms EVIPaper.Sec3.SHKCharacterisation.lmsCondition_of_shk_defect_family
#print axioms EVIPaper.shkchar_nec_of_endpoint_geodesics
#print axioms EVIPaper.shkchar_nec
#print axioms EVIPaper.shkchar_nec_relaxedEnergy

-- codex, D2–D3. Pressure gradient, superquadratic dissipation and positive-time extension.
#print axioms EVIPaper.Sec8.sublevel_mem_closed_of_terminal_nodes
#print axioms EVIPaper.Sec8.PowerExtension.metricSlope_restrictTo_sublevel_eq
#print axioms EVIPaper.Sec8.PowerExtension.dissipation_threshold_algebra
#print axioms EVIPaper.Sec8.PowerExtension.odi_universal_energy_bound
#print axioms EVIPaper.Sec8.PowerExtension.contractionFactor
#print axioms EVIPaper.Sec8.PowerExtension.contractionFactor_mono
#print axioms EVIPaper.Sec8.PowerExtension.integrable_sublevel_contraction
#print axioms EVIPaper.Sec8.PowerExtension.sublevel_flow_extension_unique
#print axioms EVIPaper.Sec8.HasPowerDissipation
#print axioms EVIPaper.Sec8.mm_inverse_energy_bound
#print axioms EVIPaper.Sec8.sublevel_smoothing_of_power_dissipation
#print axioms EVIPaper.Sec8.IsRegularizingExtension
#print axioms EVIPaper.Sec8.IsRegularizingExtension.unique_map
#print axioms EVIPaper.Sec8.sublevel_extension_of_power_dissipation
#print axioms EVIPaper.Sec8.hk_sq_le_integral_displacement
#print axioms EVIPaper.Sec8.pressure_drop_le_slope_mul
#print axioms EVIPaper.Sec8.IsInteriorPressureTest
#print axioms EVIPaper.Sec8.pressurePairing
#print axioms EVIPaper.Sec8.HasPressureFirstVariation
#print axioms EVIPaper.Sec8.PressureVariationLE
#print axioms EVIPaper.Sec8.pressure_pairing_le_shk_slope
#print axioms EVIPaper.Sec8.pressure_variation_le_shk_slope
#print axioms EVIPaper.Sec8.domainSobolevExponent
#print axioms EVIPaper.Sec8.HasDomainSobolev
#print axioms EVIPaper.Sec8.sobolev_density_test
#print axioms EVIPaper.Sec8.moment_le_dual_pressure
#print axioms EVIPaper.Sec8.powerPressure
#print axioms EVIPaper.Sec8.powerPressure_eq
#print axioms EVIPaper.Sec8.power_dissipation_of_pressure
#print axioms EVIPaper.Sec8.pressureJac
#print axioms EVIPaper.Sec8.eventually_pressure_deformation
#print axioms EVIPaper.Sec8.hasDerivAt_integral_pressureJac
#print axioms EVIPaper.Sec8.pressure_pushforward_moments
#print axioms EVIPaper.Sec8.power_pressure_jacobian_derivative
#print axioms EVIPaper.Sec8.integrable_mul_pressureJac
#print axioms EVIPaper.Sec8.pressure_weak_gradient_le_shk_slope
#print axioms EVIPaper.Sec8.powerGrowth_measure_eq_density
#print axioms EVIPaper.Sec8.powerGrowth_finite_density_data
#print axioms EVIPaper.Sec8.powerGrowth_pressure_first_variation
#print axioms EVIPaper.Sec8.powerGrowth_pressure_weak_gradient
#print axioms EVIPaper.Sec8.sub_powers_compact_regularizing_extension

-- codex, 4df. Linear-sublevel extension and its two probability-space applications.
#print axioms EVIPaper.Sec8.linearSublevelEnergyBound
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn
#print axioms EVIPaper.Sec8.antitone_step_sum_le_integral
#print axioms EVIPaper.Sec8.linear_sublevel_local_energy_bound
#print axioms EVIPaper.Sec8.linear_sublevel_local_lipschitz
#print axioms EVIPaper.Sec8.linear_sublevel_extension_unique
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.shift_solution
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.continuous_unique_map
-- codex, 4fi. Theorem 8.12 on the closure of the finite-energy domain.
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.continuousOn_unique_map
#print axioms EVIPaper.Sec8.linear_sublevel_extension_of_powerLam
#print axioms EVIPaper.Sec8.sub_powers_unbdd_regularizing_extension
#print axioms EVIPaper.Sec8.sub_powers_compact_regularizing_extension_of_linear_sublevels

-- codex, 4dg. All positive times and the boundary of the smaller observer ball.
#print axioms EVIPaper.Sec8.linear_sublevel_all_time_energy_bound
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.energy_all_time
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.energy_closed_ball
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.power_energy_all_time

-- codex, 4dh. Observer descent and explicit Lipschitz stability on the closed ball.
#print axioms EVIPaper.Sec8.linear_sublevel_observer_descent
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.observer_descent
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.initial_observer_descent
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.stability_closed_ball
#print axioms EVIPaper.Sec8.IsLinearSublevelExtensionOn.power_stability_closed_ball

-- codex, 4dj. Nonsmooth HK necessity and the A1 characterisation on actual measures.
#print axioms EVIPaper.Sec3.SHKCharacterisation.midpoint_Nfun_of_center_defect
#print axioms EVIPaper.hkchar_nec
#print axioms EVIPaper.Sec4.shkchar_tfae_relaxedEnergy

-- codex, 4dk. Stieltjes representations and Bernstein examples, proofs by antigravity.
#print axioms EVIPaper.Sec4.Stieltjes.integrableOn_beta_power
#print axioms EVIPaper.Sec4.Stieltjes.integral_Ioo_beta_power
#print axioms EVIPaper.Sec4.Stieltjes.integrableOn_power_shifted
#print axioms EVIPaper.Sec4.Stieltjes.integral_Ioi_power_shifted
#print axioms EVIPaper.Sec4.Stieltjes.integrableOn_stieltjesPowerDensity
#print axioms EVIPaper.Sec4.Stieltjes.integral_Ioi_stieltjesPowerDensity
#print axioms EVIPaper.Sec4.Stieltjes.isFiniteMeasure_stieltjesPowerMeasure
#print axioms EVIPaper.Sec4.Stieltjes.stieltjesPowerMeasure_real_univ
#print axioms EVIPaper.Sec4.Stieltjes.ae_pos_stieltjesPowerMeasure
#print axioms EVIPaper.Sec4.Stieltjes.stieltjes_power_integral
#print axioms EVIPaper.Sec4.Stieltjes.stieltjes_power_measure
#print axioms EVIPaper.Sec4.Stieltjes.integrableOn_inv_sq_Ioi
#print axioms EVIPaper.Sec4.Stieltjes.integral_Ioi_inv_sq
#print axioms EVIPaper.Sec4.Stieltjes.isFiniteMeasure_stieltjesLogMeasure
#print axioms EVIPaper.Sec4.Stieltjes.stieltjesLogMeasure_real_univ
#print axioms EVIPaper.Sec4.Stieltjes.ae_pos_stieltjesLogMeasure
#print axioms EVIPaper.Sec4.Stieltjes.stieltjes_log_integral
#print axioms EVIPaper.Sec4.Stieltjes.stieltjes_log_measure
#print axioms EVIPaper.Sec4.Stieltjes.bernstein_stieltjesLogMeasure
#print axioms EVIPaper.Sec4.Stieltjes.bernstein_stieltjesPowerMeasure
#print axioms EVIPaper.Sec4.Stieltjes.lmsCondition_ex_bern_log
#print axioms EVIPaper.Sec4.Stieltjes.lmsCondition_ex_bern_power

-- codex, 4dl. The compact HK measure interface on actual finite measures.
#print axioms EVIPaper.Sec5.compactHKMeasureInterface

-- codex, 4dm. All-angle selector by antigravity, segment confinement and radial law by codex.
#print axioms EVIPaper.PhysicalCone.allAngleRayEval
#print axioms EVIPaper.PhysicalCone.allAngleCore
#print axioms EVIPaper.PhysicalCone.allAngleInterp
#print axioms EVIPaper.PhysicalCone.continuousOn_centeredChord_arg
#print axioms EVIPaper.PhysicalCone.allAngleRayEval_base_mem_segment
#print axioms EVIPaper.PhysicalCone.isGeodesicBetween_allAngleRayEval
#print axioms EVIPaper.PhysicalCone.isGeodesicBetween_allAngleInterp
#print axioms EVIPaper.PhysicalCone.measurable_allAngleInterp
#print axioms EVIPaper.PhysicalCone.radius_sq_on_segment
#print axioms EVIPaper.PhysicalCone.has_derivWithin_radius_sq
#print axioms EVIPaper.PhysicalCone.has_second_derivWithin_radius_sq
#print axioms EVIPaper.PhysicalCone.has_second_deriv_radius_sq

-- codex, 4dn. Printed Bernstein examples, sharp SHK rates and the linear drift.
#print axioms EVIPaper.Sec4.bernsteinAtoms
#print axioms EVIPaper.Sec4.bernsteinAtoms_real_univ
#print axioms EVIPaper.Sec4.ae_pos_bernsteinAtoms
#print axioms EVIPaper.Sec4.bernstein_atoms_eq
#print axioms EVIPaper.Sec4.lmsCondition_bernstein_atoms
#print axioms EVIPaper.Sec4.tendsto_bernstein_atoms_one
#print axioms EVIPaper.Sec4.BernsteinExampleRates
#print axioms EVIPaper.Sec4.bernsteinExampleRates_of_eqOn
#print axioms EVIPaper.Sec4.bernsteinExampleRates_add_drift
#print axioms EVIPaper.Sec4.ex_bern_log_rates
#print axioms EVIPaper.Sec4.ex_bern_power_rates
#print axioms EVIPaper.Sec4.ex_bern_atomic_rates

-- codex, 4do. Corollaries of the reduced kernel formulas and the first moment.
#print axioms EVIPaper.Sec4.kernel_A_div_R
#print axioms EVIPaper.Sec4.eventually_kernel_fails_Kd
#print axioms EVIPaper.Sec4.bernsteinProfile_mono_tendsto
#print axioms EVIPaper.Sec4.bernstein_isEquivalent_firstMoment

-- codex, 4dp. The nonsmooth two-dimensional criterion and the endpoint rates.
#print axioms EVIPaper.Sec4.NonsmoothSecants.ex_d2_nonsmooth_iff
#print axioms EVIPaper.Sec4.NonsmoothSecants.lms_iff_first_derivative
#print axioms EVIPaper.Sec4.NonsmoothSecants.secants
#print axioms EVIPaper.Sec4.NonsmoothSecants.lms_iff_secants
#print axioms EVIPaper.Sec4.NonsmoothSecants.greatest_lms
#print axioms EVIPaper.Sec4.NonsmoothSecants.recession
#print axioms EVIPaper.Sec4.NonsmoothSecants.zero_iff_sqrt
#print axioms EVIPaper.Sec4.NonsmoothSecants.measure_rates

-- codex, 4dq. The printed exponential example and its sharp sphere rate.
#print axioms EVIPaper.Sec4.ExpSqrtExample.density
#print axioms EVIPaper.Sec4.ExpSqrtExample.density_sq_div
#print axioms EVIPaper.Sec4.ExpSqrtExample.profile_endpoints
#print axioms EVIPaper.Sec4.ExpSqrtExample.isEnergyDensity_density
#print axioms EVIPaper.Sec4.ExpSqrtExample.lmsCondition_density
#print axioms EVIPaper.Sec4.ExpSqrtExample.slopeZero_density
#print axioms EVIPaper.Sec4.ExpSqrtExample.slopeInf_density
#print axioms EVIPaper.Sec4.ExpSqrtExample.measure_rates

-- codex, 4dr. The optimal-constant clause of A1 Theorem 4.8.
#print axioms EVIPaper.Sec4.convexityRateSup
#print axioms EVIPaper.Sec4.shkchar_optimal_constants

-- codex, 4ds. The shifted-power counterexample and threshold in Remark 4.18.
#print axioms EVIPaper.Sec4.ex_rem_counter_greatest
#print axioms EVIPaper.Sec4.ex_rem_counter_threshold
#print axioms EVIPaper.Sec4.ex_rem_counter_measure

-- Table 1 and the A2, E5 and E6 handoffs (codex).
#print axioms EVIPaper.Sec4.HighDimension.Fq_dim_mono
#print axioms EVIPaper.Sec4.HighDimension.shifted_global_sharp_bound
#print axioms EVIPaper.Sec4.HighDimension.shiftedEntropy_F19_pos
#print axioms EVIPaper.Sec4.HighDimension.shiftedEntropy_lms_le_19
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_window_nonempty_le_19
#print axioms EVIPaper.Sec4.HighDimension.shiftedEntropy_not_lms_ge_20
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_const_fails_ge_20
#print axioms EVIPaper.Sec4.HighDimension.Nfun_nonneg_of_convexOn_ge_three
#print axioms EVIPaper.Sec4.HighDimension.energy_ge_half_lam_ge_three
#print axioms EVIPaper.Sec4.HighDimension.negPower_not_lms_ge_three
#print axioms EVIPaper.Sec4.HighDimension.lmsCondition_iff_dualProfile
#print axioms EVIPaper.Sec4.HighDimension.hinge_not_lms_ge_three
#print axioms EVIPaper.Sec4.HighDimension.energyPsiD_lms_zero
#print axioms EVIPaper.Sec4.HighDimension.psiD_bddAbove
#print axioms EVIPaper.Sec4.HighDimension.psiD_nonneg
#print axioms EVIPaper.Sec4.HighDimension.psiD_le_quarter
#print axioms EVIPaper.Sec4.HighDimension.Nfun_energyPsiD_eq_sSup
#print axioms EVIPaper.Sec4.HighDimension.xd_pos
#print axioms EVIPaper.Sec4.HighDimension.Nfun_energyPsiD_ray
#print axioms EVIPaper.Sec4.HighDimension.energyPsiD_additive_extreme_ray_of_convexOn
#print axioms EVIPaper.Sec4.HighDimension.energyPsiD_additive_extreme_ray
#print axioms EVIPaper.Sec4.HighDimension.shifted_beta_mixture
#print axioms EVIPaper.Sec4.HighDimension.shifted_lms_mono_q
#print axioms EVIPaper.Sec4.HighDimension.shiftedEntropy_mixture
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_implies_shiftedEntropy
#print axioms EVIPaper.Sec4.HighDimension.isClosed_sharp_shifted
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_fails_near_qc
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_interval_of_nonempty
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_threshold_le_nineteen
#print axioms EVIPaper.Sec4.HighDimension.shifted_sharp_fails_ge_20_all_q
#print axioms EVIPaper.Sec4.HighDimension.dualProfile_dilation
#print axioms EVIPaper.Sec4.HighDimension.dualProfile_smul
#print axioms EVIPaper.Sec4.HighDimension.dualProfileEReal_dilation
#print axioms EVIPaper.Sec4.HighDimension.dualProfileEReal_smul
#print axioms EVIPaper.Sec4.HighDimension.ex_Cd_hyperbolic_identity
#print axioms EVIPaper.Sec4.HighDimension.linear_criterion_sharp_smooth
#print axioms EVIPaper.Sec4.HighDimension.linear_criterion_sharp_density
#print axioms EVIPaper.Sec4.HighDimension.shifted_blowup_asymptotic
#print axioms EVIPaper.Sec4.HighDimension.xd_mul_quad_le
#print axioms EVIPaper.Sec4.HighDimension.xd_mul_quad_wd
#print axioms EVIPaper.Sec4.HighDimension.psiD_eq_zero_of_le
#print axioms EVIPaper.Sec4.HighDimension.energyPsiD_eq_zero_of_le
#print axioms EVIPaper.Sec4.HighDimension.slopeZero_energyPsiD
#print axioms EVIPaper.Sec4.HighDimension.slopeInf_energyPsiD
#print axioms EVIPaper.Sec4.HighDimension.lmsCondition_energyPsiD_iff
#print axioms EVIPaper.Sec4.HighDimension.dualProfile_energyPsiD
#print axioms EVIPaper.Sec4.HighDimension.dualProfile_div_sq_antitone
#print axioms EVIPaper.Sec4.HighDimension.slopeZero_eq_dualProfile_lim
#print axioms EVIPaper.Sec4.HighDimension.slopeInf_eq_dualProfile_lim
#print axioms EVIPaper.Sec4.HighDimension.lmsCondition_iff_dualProfile_param
#print axioms EVIPaper.Sec4.HighDimension.lmsCondition_iff_sup_energyPsiD
#print axioms EVIPaper.Sec4.HighDimension.slopeInf_of_sup_energyPsiD
#print axioms EVIPaper.Sec4.HighDimension.P_strictMono_pos
#print axioms EVIPaper.Sec4.HighDimension.not_lms_of_P_pos_limit_ge_three
#print axioms EVIPaper.Sec4.HighDimension.dualProfile_eq_smooth
#print axioms EVIPaper.Sec4.HighDimension.hasDerivAt_dualProfile_smooth
#print axioms EVIPaper.Sec4.HighDimension.hasDerivAt_dualProfile_deriv_smooth
#print axioms EVIPaper.Sec4.HighDimension.Fq_ofG_eq_LambdaG
#print axioms EVIPaper.Sec4.HighDimension.lmsCondition_iff_LambdaG
#print axioms EVIPaper.Sec4.WeightedCriterion.BformReal_nat
#print axioms EVIPaper.Sec4.WeightedCriterion.detBReal_nat
#print axioms EVIPaper.Sec4.WeightedCriterion.det_BformInf
#print axioms EVIPaper.Sec4.WeightedCriterion.weightedQRaw_eq_decomp
#print axioms EVIPaper.Sec4.WeightedCriterion.weightedQDecomp_eq_Mform
#print axioms EVIPaper.Sec4.WeightedCriterion.detM_eq
#print axioms EVIPaper.Sec4.WeightedCriterion.Dlam_eq_BformReal
#print axioms EVIPaper.Sec4.WeightedCriterion.Dlam_eq_BformInf
#print axioms EVIPaper.Sec4.WeightedCriterion.NfunInf_shear_dilation
#print axioms EVIPaper.Sec4.WeightedCriterion.lmsInf_iff_smooth
#print axioms EVIPaper.Sec4.WeightedCriterion.lmsInf_implies_lms_of_smooth
#print axioms EVIPaper.Sec4.WeightedCriterion.weightedQRaw_nonneg_of_BformInf
#print axioms EVIPaper.Sec4.WeightedCriterion.gamma_density_ddot_nonneg
#print axioms EVIPaper.Sec4.WeightedCriterion.no_bakry_emery_shift
#print axioms EVIPaper.Sec4.WeightedCriterion.no_bakry_emery_shift_lms
#print axioms EVIPaper.Sec4.WeightedCriterion.BformInf_of_unbounded_grad_ratio
#print axioms EVIPaper.Sec4.WeightedCriterion.lmsInf_of_unbounded_grad_ratio
#print axioms EVIPaper.Sec4.WeightedCriterion.lmsInf_growth_barrier
#print axioms EVIPaper.Sec4.WeightedCriterion.lmsInf_rules_out_bounded_slope
#print axioms EVIPaper.Sec4.WeightedCriterion.power_lmsInf
#print axioms EVIPaper.Sec4.WeightedCriterion.u_log1p_sq_lmsInf
#print axioms EVIPaper.Sec4.WeightedCriterion.hele_shaw_set_convex
#print axioms EVIPaper.Sec4.WeightedCriterion.shifted_boltzmann_not_lmsInf
#print axioms EVIPaper.Sec4.WeightedCriterion.cd_N_quadratic_ineq
#print axioms EVIPaper.Sec4.WeightedCriterion.weightedQRaw_nonneg_of_CD_N
#print axioms EVIPaper.Sec4.WeightedCriterion.bessel_detM_eq
#print axioms EVIPaper.Sec4.WeightedCriterion.neg_sqrt_1d_iff
#print axioms EVIPaper.Sec4.WeightedCriterion.neg_sqrt_2d_fails
#print axioms EVIPaper.Sec4.WeightedCriterion.neg_power_1d_fails
#print axioms EVIPaper.Sec4.WeightedCriterion.lipschitz_V_gradient_penalty
#print axioms EVIPaper.Sec4.WeightedCriterion.kernel_weighted_convex
#print axioms EVIPaper.Sec4.WeightedCriterion.kernel_sharp_upper_bound
#print axioms EVIPaper.Sec4.WeightedCriterion.shifted_B11_pos
#print axioms EVIPaper.Sec4.WeightedCriterion.shifted_weighted_convex
#print axioms EVIPaper.Sec4.WeightedCriterion.hasDerivAt_codexE
#print axioms EVIPaper.Sec4.WeightedCriterion.hasDerivAt_codexE1
#print axioms EVIPaper.Sec4.WeightedCriterion.codexE1_bounds
#print axioms EVIPaper.Sec4.WeightedCriterion.codexE_Rq_Qq_ratio
#print axioms EVIPaper.Sec4.WeightedCriterion.codex_counterexample_lms
#print axioms EVIPaper.Sec4.WeightedCriterion.codex_counterexample_minor_tendsto
#print axioms EVIPaper.Sec4.WeightedCriterion.codex_counterexample_fails_weighted
#print axioms EVIPaper.Sec6.InfiniteVolume.no_evi_of_unbounded_below_on_balls
#print axioms EVIPaper.Sec6.InfiniteVolume.observer_energy_bounded_below_on_closedBall
#print axioms EVIPaper.Sec6.InfiniteVolume.exists_bounded_borel_subset_of_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.uniformSubsetMeasure_finite_moment
#print axioms EVIPaper.Sec6.InfiniteVolume.uniformSubsetMeasure_finite_exp_moment
#print axioms EVIPaper.Sec6.InfiniteVolume.relaxedEnergy_uniformSubset
#print axioms EVIPaper.Sec6.InfiniteVolume.subdomainRelaxedEnergy_uniformSubset
#print axioms EVIPaper.Sec6.InfiniteVolume.exists_quotient_lt_of_slopeZero_eq_bot
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_no_evi_extended_infinite_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_no_evi_extended_infinite_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_subdomain_no_evi_extended
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_subdomain_no_evi_extended
#print axioms EVIPaper.Sec6.InfiniteVolume.truncatedNegSqrt_unbounded_quotient
#print axioms EVIPaper.Sec6.InfiniteVolume.exists_finite_quotient_lt_of_liminf
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_no_evi_of_extended_density
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_no_evi_of_extended_density
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_no_evi_canonical_infinite_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_no_evi_canonical_infinite_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_subdomain_no_evi_canonical
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_subdomain_no_evi_canonical
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergyHK_neverBot
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergySHK_neverBot
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergyHK_lsc
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergySHK_lsc
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergyHK_holder_bound
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergySHK_split_holder_bound
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergyHK_const_scale
#print axioms EVIPaper.Sec6.InfiniteVolume.weightedNegPowerEnergySHK_normalizedRef
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_m_eps_mass_blowup_canonical
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_m_eps_mass_blowup_half_canonical
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_m_eps_mass_escape_canonical
#print axioms EVIPaper.Sec6.InfiniteVolume.expWeightMeasure_le_volume
#print axioms EVIPaper.Sec6.InfiniteVolume.expWeightMeasure_univ_bounds
#print axioms EVIPaper.Sec6.InfiniteVolume.expWeightMeasure_isFinite
#print axioms EVIPaper.Sec6.InfiniteVolume.expWeightMeasure_toReal_bounds
#print axioms EVIPaper.Sec6.InfiniteVolume.expWeightMeasure_mass_tendsto_atTop
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_expWeight_mass_tendsto_atTop
#print axioms EVIPaper.Sec6.InfiniteVolume.hk_expWeight_mass_tendsto_atTop_half
#print axioms EVIPaper.Sec6.InfiniteVolume.shk_expWeight_ball_mass_tendsto_zero
#print axioms EVIPaper.Sec8.WeightedPower.uniform_ball_finite_moment
#print axioms EVIPaper.Sec8.WeightedPower.hk_no_evi_of_e0_neg_inf
#print axioms EVIPaper.Sec8.WeightedPower.shk_no_evi_of_e0_neg_inf
#print axioms EVIPaper.Sec8.WeightedPower.exp_weight_pointwise_bounds
#print axioms EVIPaper.Sec8.WeightedPower.hk_m_eps_mass_blowup
#print axioms EVIPaper.Sec8.WeightedPower.hk_m_eps_mass_blowup_half
#print axioms EVIPaper.Sec8.WeightedPower.shk_m_eps_mass_escape
#print axioms EVIPaper.Sec8.WeightedPower.weighted_negPower_1d_iff
#print axioms EVIPaper.Sec8.WeightedPower.linear_h_ineq_iff_V_ineq
#print axioms EVIPaper.Sec8.WeightedPower.exp_weight_1d_admissible
#print axioms EVIPaper.Sec8.WeightedPower.exp_weight_locally_doubling
#print axioms EVIPaper.Sec8.WeightedPower.hk_tail_tightness_ineq
#print axioms EVIPaper.Sec8.WeightedPower.shk_tail_tightness_ineq
#print axioms EVIPaper.Sec8.WeightedPower.young_negPower_lower_bound
#print axioms EVIPaper.Sec8.WeightedPower.young_negPower_eq_at_equilib
#print axioms EVIPaper.Sec8.WeightedPower.cone_potential_second_deriv
#print axioms EVIPaper.Sec8.WeightedPower.smooth_power_potential_cone_convex
#print axioms EVIPaper.Sec8.WeightedPower.power_potential_cone_convex
#print axioms EVIPaper.Sec8.WeightedPower.pde_z_cancellation
#print axioms EVIPaper.Sec8.WeightedPower.pde_instant_creation_lower_bound
#print axioms EVIPaper.Sec8.WeightedPower.gronwall_mass_bound
#print axioms EVIPaper.Sec8.WeightedPower.gronwall_mass_bound_uniform
#print axioms EVIPaper.Sec8.WeightedPower.tail_energy_young_bound
#print axioms EVIPaper.Sec8.WeightedPower.shk_confining_potential_impossible
#print axioms EVIPaper.Sec8.WeightedPower.sublevel_radial_deriv_bound
#print axioms EVIPaper.Sec8.WeightedPower.shk_linear_sublevel_constant
#print axioms EVIPaper.Sec8.WeightedPower.shk_nonlocal_phi_bar_bounds
#print axioms EVIPaper.Sec8.WeightedPower.shk_instant_creation_lower_bound
#print axioms EVIPaper.Sec8.WeightedPower.shk_truncation_energy_bound
#print axioms EVIPaper.Sec8.WeightedPower.shk_c1_slope_algebraic_bound
#print axioms EVIPaper.Sec8.WeightedPower.shk_tangent_chain_rule
#print axioms EVIPaper.Sec4.lmsCondition_finset_weighted
#print axioms EVIPaper.Sec4.isEnergyDensity_finset_weighted
#print axioms EVIPaper.Sec4.slopeZero_finset_weighted_ne_bot
#print axioms EVIPaper.Sec4.slopeInf_finset_weighted_le
#print axioms EVIPaper.Sec4.ex_table_finset_relaxedEnergy

-- codex, 4du. The sufficient criterion and shifted powers (Remarks 4.7 and 4.16(a)).
#print axioms EVIPaper.Sec4.kappaD_lt_three_halves
#print axioms EVIPaper.Sec4.ex_rem_Kd_linear
#print axioms EVIPaper.Sec4.ex_rem_Kd_profile
#print axioms EVIPaper.Sec4.ex_rem_Kd_profile_iff
#print axioms EVIPaper.Sec4.ex_rem_Kd_of_profile
#print axioms EVIPaper.Sec4.ex_rem_Kd_two_iff_Q_nonneg
#print axioms EVIPaper.Sec4.kappaD_pos
#print axioms EVIPaper.Sec4.kappaD_values
#print axioms EVIPaper.Sec4.kappaD_sub_qd
#print axioms EVIPaper.Sec4.qd_le_kappaD
#print axioms EVIPaper.Sec4.qd_lt_kappaD
#print axioms EVIPaper.Sec4.kappaD_lt_one_iff
#print axioms EVIPaper.Sec4.one_le_kappaD_iff
#print axioms EVIPaper.Sec4.tendsto_shR_atTop
#print axioms EVIPaper.Sec4.tendsto_shA_div_shR
#print axioms EVIPaper.Sec4.tendsto_Aq_div_Rq_shifted
#print axioms EVIPaper.Sec4.shifted_linear_ratio_iff
#print axioms EVIPaper.Sec4.eventually_shifted_linear_ratio_lt
#print axioms EVIPaper.Sec4.shifted_Qq_nonneg_iff
#print axioms EVIPaper.Sec4.shifted_Kd_iff
#print axioms EVIPaper.Sec4.shifted_satisfies_eq_Kd_iff
#print axioms EVIPaper.Sec4.eventually_shifted_fails_Kd
#print axioms EVIPaper.Sec4.shifted_Kd_set_eq
#print axioms EVIPaper.Sec4.shifted_qd_set_eq
#print axioms EVIPaper.Sec4.shifted_Kd_range_subset_qd_range
#print axioms EVIPaper.Sec4.shifted_Kd_range_eq_two
#print axioms EVIPaper.Sec4.shifted_Kd_range_ssubset_of_ne_two_lt_eight
#print axioms EVIPaper.Sec4.shifted_Kd_range_ssubset_one
#print axioms EVIPaper.Sec4.shifted_Kd_range_ssubset_three_to_seven
#print axioms EVIPaper.Sec4.shifted_Kd_range_empty_ge_six
#print axioms EVIPaper.Sec4.shifted_Kd_and_qd_ranges_empty_ge_eight
#print axioms EVIPaper.Sec4.shifted_Kd_range_ssubset_iff
#print axioms EVIPaper.Sec4.shifted_Kd_and_qd_ranges_empty_iff
#print axioms EVIPaper.Sec4.shifted_Kd_range_eq_qd_range_iff
#print axioms EVIPaper.Sec4.ex_rem_shifted_a_range_comparison
#print axioms EVIPaper.Sec4.shifted_lms_via_ex_Kd
#print axioms EVIPaper.Sec4.shifted_Kd_implies_shifted_b

-- codex. Remark 4.4 and Examples 4.5(a,c), including antigravity’s shifted-power proofs.
#print axioms EVIPaper.Sec4.ex_rem_d2_convexity_identity
#print axioms EVIPaper.Sec4.ex_rem_d2_convex_iff
#print axioms EVIPaper.Sec4.ex_rem_d2_zero_iff
#print axioms EVIPaper.Sec4.ex_rem_d2_slopeZero_of_profile_limit
#print axioms EVIPaper.Sec4.ex_rem_d2_slopeZero
#print axioms EVIPaper.Sec4.ex_d2_sqrt_power_profiles
#print axioms EVIPaper.Sec4.ex_d2_neg_sqrt_lms
#print axioms EVIPaper.Sec4.ex_d2_neg_sqrt_density
#print axioms EVIPaper.Sec4.ex_d2_power_density
#print axioms EVIPaper.Sec4.Gof2_shifted_eq
#print axioms EVIPaper.Sec4.Eof_Gof2_shifted
#print axioms EVIPaper.Sec4.G2of2_eq_two_mul_Qq_div
#print axioms EVIPaper.Sec4.G2of2_shifted_pos
#print axioms EVIPaper.Sec4.convexOn_Gof2_shifted_iff
#print axioms EVIPaper.Sec4.tendsto_Gof2_shifted_zero
#print axioms EVIPaper.Sec4.tendsto_G1of2_shifted_zero
#print axioms EVIPaper.Sec4.tendsto_G1of2_shifted_atTop
#print axioms EVIPaper.Sec4.ex_d2_shifted_profile_endpoints
#print axioms EVIPaper.Sec4.G1of2_shifted_bounds
#print axioms EVIPaper.Sec4.sInf_sSup_G1of2_shifted
#print axioms EVIPaper.Sec4.ex_d2_shifted_lms_iff
#print axioms EVIPaper.Sec4.ex_d2_shifted_greatest_lms
#print axioms EVIPaper.Sec4.ex_d2_shifted_exists_lms_iff
#print axioms EVIPaper.Sec4.ex_d2_shifted_admissible_set_eq
#print axioms EVIPaper.Sec4.ex_rem_d2_sharp_relaxedEnergy
#print axioms EVIPaper.Sec4.ex_d2_neg_sqrt_hk
#print axioms EVIPaper.Sec4.ex_d2_power_hk
#print axioms EVIPaper.Sec4.ex_d2_shifted_measure_iff

-- codex. Remark 5.6 on the actual affine HK step (4dw).
#print axioms EVIPaper.Sec5.AffineHKStep.linearDensity
#print axioms EVIPaper.Sec5.AffineHKStep.endpointSlopes
#print axioms EVIPaper.Sec5.AffineHKStep.energy_eq
#print axioms EVIPaper.Sec5.AffineHKStep.coe_factor
#print axioms EVIPaper.Sec5.AffineHKStep.cp_rem_sharp_objective
#print axioms EVIPaper.Sec5.AffineHKStep.step_iff
#print axioms EVIPaper.Sec5.AffineHKStep.cp_rem_sharp_step_iff_measure
#print axioms EVIPaper.Sec5.AffineHKStep.cp_rem_sharp_density

-- codex. Compact-body optimal transport–growth maps, Lemma 2.7(iii) (4dx).
#print axioms EVIPaper.isOpenPosMeasure_comap_convex
#print axioms EVIPaper.LogEntropyTransport.logBackward_exists_regularSet
#print axioms EVIPaper.LogEntropyTransport.exists_borelOptimalMongePair_of_compactTarget
#print axioms EVIPaper.LogEntropyTransport.IsOptimalMongePair.exists_subtype
#print axioms EVIPaper.Sec2.prelim_tg_optimal

-- codex. D2–D3 spatial pressure regularity and discrete action (4dy).
#print axioms EVIPaper.Sec5.cp_density_shk_of_nonneg_cap
#print axioms EVIPaper.Sec8.density_smul_l2
#print axioms EVIPaper.Sec8.powerGrowth_pressure_H1_of_density_bound
#print axioms EVIPaper.Sec8.powerGrowth_pressure_H1_step
#print axioms EVIPaper.Sec8.powerGrowth_pressure_scheme_action
#print axioms EVIPaper.Sec8.IsBaseSolution.energy_sub_le_metricSpeed
#print axioms EVIPaper.Sec8.IsBaseSolution.metricSlope_le_metricSpeed
#print axioms EVIPaper.Sec8.powerGrowth_density_cap_flow
#print axioms EVIPaper.Sec8.powerGrowth_pressure_H1_flow

-- codex. Positive-power spherical steps, from antigravity (4dz).
#print axioms EVIPaper.Sec8.shkSinc_pos
#print axioms EVIPaper.Sec8.continuousAt_shkSinc
#print axioms EVIPaper.Sec8.one_sub_sq_div_two_le_cos
#print axioms EVIPaper.Sec8.one_sub_sq_div_six_le_shkSinc
#print axioms EVIPaper.Sec8.half_sq_sub_le_inv_shkSinc_mul_cos_sub
#print axioms EVIPaper.Sec8.isEnergySubgradient_powerE
#print axioms EVIPaper.Sec8.powerRelaxedEnergy_smul_le_of_ac
#print axioms EVIPaper.Sec8.shk_power_upper_step_of_subgradient
#print axioms EVIPaper.Sec8.shk_power_upper_step_of_energy_le
#print axioms EVIPaper.Sec8.shk_power_upper_step
#print axioms EVIPaper.Sec8.shk_power_scheme_product_bound
#print axioms EVIPaper.Sec8.shkPowerInstantBound
#print axioms EVIPaper.Sec8.exists_shkPower_barrier
#print axioms EVIPaper.Sec8.shkPowerInstantBound_pos
#print axioms EVIPaper.Sec8.shkPowerInstantBound_continuousAt_energy
#print axioms EVIPaper.Sec8.powerGrowth_instant_density_bound
#print axioms EVIPaper.Sec8.sub_powers_compact_extension_density_bound
#print axioms EVIPaper.Sec8.powerGrowth_pressure_H1_after_positive_time

-- codex. The full coefficient of the maximal power in (3.7), including repeated exponents.
#print axioms EVIPaper.Sec8.powerTopCoefficient
#print axioms EVIPaper.Sec8.le_powerTopCoefficient_of_eq
#print axioms EVIPaper.Sec8.powerTopCoefficient_mul_le_powerE'
#print axioms EVIPaper.Sec8.shkPowerInstantBound_antitone_coefficient
#print axioms EVIPaper.Sec8.powerGrowth_instant_density_bound_topCoefficient
#print axioms EVIPaper.Sec8.sub_powers_compact_extension_density_bound_topCoefficient
#print axioms EVIPaper.Sec8.powerGrowth_pressure_H1_after_positive_time_topCoefficient

-- codex. Density bounds on unbounded domains. Proofs by antigravity.
#print axioms EVIPaper.Sec8.shk_isClosed_dominated_of_closedBall
#print axioms EVIPaper.Sec8.shk_ac_and_density_le_of_le_smul
#print axioms EVIPaper.Sec8.shk_le_smul_of_ac_and_density_le
#print axioms EVIPaper.Sec8.powerEuclidean_instant_density_bound_of_compact
#print axioms EVIPaper.Sec8.sub_powers_unbdd_extension_density_bound_of_compact
#print axioms EVIPaper.Sec8.powerEuclidean_instant_density_bound_topCoefficient
#print axioms EVIPaper.Sec8.sub_powers_unbdd_extension_density_bound_topCoefficient
#print axioms EVIPaper.Sec8.powerEuclidean_instant_density_bound
#print axioms EVIPaper.Sec8.sub_powers_unbdd_extension_density_bound

-- Compact SHK pressure as a time-measurable L² curve (antigravity, codex).
#print axioms EVIPaper.Sec8.lowerSemicontinuous_measure_open_of_continuous
#print axioms EVIPaper.Sec8.measurable_toMeasure_of_continuous
#print axioms EVIPaper.Sec8.shkCurveKernel
#print axioms EVIPaper.Sec8.shkCurveKernel_isMarkovKernel
#print axioms EVIPaper.Sec8.shkCurveJointDensity
#print axioms EVIPaper.Sec8.shkCurveJointDensity_measurable
#print axioms EVIPaper.Sec8.shkCurveJointDensity_nonneg
#print axioms EVIPaper.Sec8.shkCurveJointDensity_ae_eq
#print axioms EVIPaper.Sec8.shkCurveOnIci_exists_jointDensity
#print axioms EVIPaper.Sec8.separableSpace_Lp_compact
#print axioms EVIPaper.Sec8.measurable_of_measurable_edist
#print axioms EVIPaper.Sec8.stronglyMeasurable_toLp_of_joint_measurable
#print axioms EVIPaper.Sec8.aestronglyMeasurable_Lp_of_joint_measurable
#print axioms EVIPaper.Sec8.measurable_powerPressure
#print axioms EVIPaper.Sec8.powerPressure_nonneg
#print axioms EVIPaper.Sec8.powerPressure_mono
#print axioms EVIPaper.Sec8.powerGrowth_exists_jointDensity_and_pressure_L2
#print axioms EVIPaper.Sec8.powerGrowth_pressure_toLp_aestronglyMeasurable

-- Compact weak gradients of the SHK pressure (antigravity, codex).
#print axioms EVIPaper.Sec8.separableSpace_Lp_compact_vec
#print axioms EVIPaper.Sec8.edist_eq_iSup_inner_dense_unitBall
#print axioms EVIPaper.Sec8.measurable_of_measurable_edist_dense
#print axioms EVIPaper.Sec8.aestronglyMeasurable_of_aemeasurable_inner_dense
#print axioms EVIPaper.Sec8.interiorPressureTestSubmodule
#print axioms EVIPaper.Sec8.interiorPressureTests_orthogonal_eq_bot
#print axioms EVIPaper.Sec8.interiorPressureTests_dense_L2
#print axioms EVIPaper.Sec8.weakGradient_unique_L2
#print axioms EVIPaper.Sec8.weakGradient_bochner_of_pressure_L2
#print axioms EVIPaper.Sec8.powerGrowth_weakGradient_bochner_of_pressure_L2
#print axioms EVIPaper.Sec8.powerGrowth_pressure_bochner_H1

-- The distributional H¹ graph and its time integrability (codex).
#print axioms EVIPaper.Sec8.exists_pressureTestFunctional
#print axioms EVIPaper.Sec8.interiorPressureH1
#print axioms EVIPaper.Sec8.mem_interiorPressureH1_iff
#print axioms EVIPaper.Sec8.isClosed_interiorPressureH1
#print axioms EVIPaper.Sec8.interiorPressureH1_completeSpace
#print axioms EVIPaper.Sec8.exists_memLp_interiorPressureH1
#print axioms EVIPaper.Sec8.powerGrowth_pressure_memLp_H1

-- codex, 4ef. Interior pressure of SHK power flows on closed convex Euclidean domains.
#print axioms EVIPaper.Sec8.shkPowerInstantBound_antitone_time
#print axioms EVIPaper.Sec8.IsCompactInteriorPressureTest
#print axioms EVIPaper.Sec8.isCompactInteriorPressureTest_iff_of_compact
#print axioms EVIPaper.Sec8.HasPressureFirstVariationFor
#print axioms EVIPaper.Sec8.HasCompactPressureFirstVariation
#print axioms EVIPaper.Sec8.compactPressure_pairing_le_shk_slope
#print axioms EVIPaper.Sec8.IsCompactInteriorPressureTest.hasCompactSupport_divergence
#print axioms EVIPaper.Sec8.IsCompactInteriorPressureTest.continuous_divergence
#print axioms EVIPaper.Sec8.compactPressure_weak_gradient_le_shk_slope
#print axioms EVIPaper.Sec8.powerSHKEnergy_finite_density_data
#print axioms EVIPaper.Sec8.powerEuclidean_finite_density_data
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_first_variation
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_weak_gradient
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_H1_of_density_bound
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_H1_after_positive_time_topCoefficient
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_H1_after_positive_time

-- codex, 4eg. Sigma-finite densities and Bochner pressure regularity on closed convex domains.
#print axioms EVIPaper.Sec8.sigmaFiniteSpanningIdx
#print axioms EVIPaper.Sec8.shkCurveJointDensitySigmaFinite
#print axioms EVIPaper.Sec8.shkCurveJointDensitySigmaFinite_measurable
#print axioms EVIPaper.Sec8.shkCurveJointDensitySigmaFinite_nonneg
#print axioms EVIPaper.Sec8.shkCurveJointDensitySigmaFinite_ae_eq
#print axioms EVIPaper.Sec8.shkCurveOnIci_exists_jointDensity_sigmaFinite
#print axioms EVIPaper.Sec8.separableSpace_Lp_closed_subset_vec
#print axioms EVIPaper.Sec8.stronglyMeasurable_toLp_of_joint_measurable_of_separable
#print axioms EVIPaper.Sec8.aestronglyMeasurable_Lp_of_joint_measurable_of_separable
#print axioms EVIPaper.Sec8.powerEuclidean_exists_jointDensity_and_pressure_L2
#print axioms EVIPaper.Sec8.compactInteriorPressureTestSubmodule
#print axioms EVIPaper.Sec8.compactInteriorPressureTests_orthogonal_eq_bot
#print axioms EVIPaper.Sec8.compactInteriorPressureTests_dense_L2
#print axioms EVIPaper.Sec8.unboundedWeakGradient_unique_L2
#print axioms EVIPaper.Sec8.unboundedWeakGradient_bochner_of_pressure_L2
#print axioms EVIPaper.Sec8.exists_compactPressureTestFunctional
#print axioms EVIPaper.Sec8.unboundedInteriorPressureH1
#print axioms EVIPaper.Sec8.mem_unboundedInteriorPressureH1_iff
#print axioms EVIPaper.Sec8.isClosed_unboundedInteriorPressureH1
#print axioms EVIPaper.Sec8.unboundedInteriorPressureH1_completeSpace
#print axioms EVIPaper.Sec8.exists_memLp_unboundedInteriorPressureH1
#print axioms EVIPaper.Sec8.powerEuclidean_weakGradient_bochner_of_pressure_L2
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_bochner_H1
#print axioms EVIPaper.Sec8.powerEuclidean_pressure_memLp_H1

-- codex, 4eh. Domain Sobolev inequalities and universal SHK smoothing for arbitrary data.
#print axioms EVIPaper.Sec8.HasClosedDomainSobolev
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact
#print axioms EVIPaper.Sec8.domainSobolevExponent_one
#print axioms EVIPaper.Sec8.domainSobolevExponent_eq_div
#print axioms EVIPaper.Sec8.domainSobolevExponent_toReal_inv
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_smul
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_of_linearIsometryEquiv
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_of_translation
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_of_volume
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_dim_one_compact
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_dim_one_unbounded
#print axioms EVIPaper.Sec8.loomis_whitney_gns_ennreal
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_univ
#print axioms EVIPaper.Sec8.hasClosedDomainSobolev_halfSpace
#print axioms EVIPaper.Sec8.exists_hasDomainSobolev_compact_convex
#print axioms EVIPaper.Sec8.shkPowerInstantBound_mono_energy
#print axioms EVIPaper.Sec8.shkPowerInstantBound_half_le_twoRegime
#print axioms EVIPaper.Sec8.powerLowCoefficient
#print axioms EVIPaper.Sec8.powerLowCoefficient_nonneg
#print axioms EVIPaper.Sec8.powerLowCoefficient_eq_zero_of_eq
#print axioms EVIPaper.Sec8.powerEuclidean_dissipation_of_sobolev
#print axioms EVIPaper.Sec8.sub_powers_unbdd_universal_bounds_of_sobolev
#print axioms EVIPaper.Sec8.sub_powers_unbdd_barenblatt_of_sobolev_zero
#print axioms EVIPaper.Sec8.sub_powers_compact_universal_bounds
#print axioms EVIPaper.Sec8.sub_powers_univ_universal_bounds
#print axioms EVIPaper.Sec8.sub_powers_halfSpace_universal_bounds
#print axioms EVIPaper.Sec8.sub_powers_dim_one_unbdd_universal_bounds
#print axioms EVIPaper.Sec8.DomainSobolev.zeroExt
#print axioms EVIPaper.Sec8.DomainSobolev.integrable_zeroExt
#print axioms EVIPaper.Sec8.DomainSobolev.mollified_weak_gradient_eq
#print axioms EVIPaper.Sec8.DomainSobolev.abs_sub_le_setLIntegral_Ioo
#print axioms EVIPaper.Sec8.DomainSobolev.piecewise_two_split_line_bound
#print axioms EVIPaper.Sec8.DomainSobolev.eLpNorm_sobolev_le_of_lintegral
#print axioms EVIPaper.Sec8.DomainSobolev.loomis_whitney_euclidean
#print axioms EVIPaper.Sec8.DomainSobolev.hasDerivAt_update_euclidean
#print axioms EVIPaper.Sec8.DomainSobolev.norm_euclidean_single_one
#print axioms EVIPaper.Sec8.PowerExtension.div_one_sub_exp_neg_le

-- codex, 4ei. Continuous-time energy, Lipschitz and density prefactors.
#print axioms EVIPaper.Sec8.sublevel_extension_of_energy_bound
#print axioms EVIPaper.Sec8.IsBaseSolution.smoothing_of_power_dissipation_sharp
#print axioms EVIPaper.Sec8.sublevel_smoothing_of_power_dissipation_sharp
#print axioms EVIPaper.Sec8.sublevel_extension_of_power_dissipation_sharp
#print axioms EVIPaper.Sec8.powerDissipationK
#print axioms EVIPaper.Sec8.one_div_powerDissipationK
#print axioms EVIPaper.Sec8.powerDissipationEta
#print axioms EVIPaper.Sec8.powerDissipationEta_of_low_zero
#print axioms EVIPaper.Sec8.powerDissipationEta_of_low_ne_zero
#print axioms EVIPaper.Sec8.powerDissipationEta_pos
#print axioms EVIPaper.Sec8.powerDissipationThreshold
#print axioms EVIPaper.Sec8.powerDissipationThreshold_nonneg
#print axioms EVIPaper.Sec8.powerDissipationThreshold_kappa_zero
#print axioms EVIPaper.Sec8.powerDissipationThreshold_eq_zero
#print axioms EVIPaper.Sec8.powerDissipationThreshold_single
#print axioms EVIPaper.Sec8.powerDissipationConst
#print axioms EVIPaper.Sec8.powerDissipationConst_of_kappa_ne_zero
#print axioms EVIPaper.Sec8.powerDissipationConst_of_kappa_zero
#print axioms EVIPaper.Sec8.powerDissipationConst_single_kappa_zero
#print axioms EVIPaper.Sec8.powerDissipationConst_pos
#print axioms EVIPaper.Sec8.powerEnergyPrefactor
#print axioms EVIPaper.Sec8.powerEnergyPrefactor_pos
#print axioms EVIPaper.Sec8.powerEnergyEnvelope
#print axioms EVIPaper.Sec8.powerEnergyEnvelope_pos
#print axioms EVIPaper.Sec8.powerEnergyEnvelope_of_low_zero_kappa_zero
#print axioms EVIPaper.Sec8.powerEuclidean_dissipation_of_sobolev_sharp
#print axioms EVIPaper.Sec8.sub_powers_unbdd_universal_bounds_of_sobolev_sharp
#print axioms EVIPaper.Sec8.sub_powers_unbdd_barenblatt_of_sobolev_zero_sharp
#print axioms EVIPaper.Sec8.sub_powers_compact_universal_bounds_sharp
#print axioms EVIPaper.Sec8.sub_powers_univ_universal_bounds_sharp
#print axioms EVIPaper.Sec8.sub_powers_halfSpace_universal_bounds_sharp
#print axioms EVIPaper.Sec8.sub_powers_dim_one_unbdd_universal_bounds_sharp

-- E6 Lemma 3.1. Confined negative powers, codex.
#print axioms EVIPaper.E6.young_negPower_lower_bound
#print axioms EVIPaper.E6.young_negPower_eq_at_equilib
#print axioms EVIPaper.E6.young_negPower_strict_of_ne
#print axioms EVIPaper.E6.young_negPower_coercivity_split
#print axioms EVIPaper.E6.tail_energy_young_bound
#print axioms EVIPaper.E6.qRange_admissible_params
#print axioms EVIPaper.E6.negPow_lms_dim1_third
#print axioms EVIPaper.E6.negPow_lms_dim2_half
#print axioms EVIPaper.E6.exists_pos_lower_bound_of_tendsto_atTop
#print axioms EVIPaper.E6.integrable_equilibDensity_of_weight_integrable
#print axioms EVIPaper.E6.integrable_power_weight_of_growth
#print axioms EVIPaper.E6.coneHessianForm
#print axioms EVIPaper.E6.ConeHessianLowerBound
#print axioms EVIPaper.E6.ConeHessianLowerBound.two_mul_ge
#print axioms EVIPaper.E6.ConeHessianLowerBound.add_const
#print axioms EVIPaper.E6.cone_potential_second_deriv
#print axioms EVIPaper.E6.smooth_power_potential_cone_convex_scalar
#print axioms EVIPaper.E6.power_potential_cone_convex_scalar
#print axioms EVIPaper.E6.smoothPowerPotential_coneHessian
#print axioms EVIPaper.E6.smoothPowerPotential_quadratic_coneHessian
#print axioms EVIPaper.E6.purePowerPotential_coneHessian
#print axioms EVIPaper.E6.physicalCone_potential_geodesic_convex
#print axioms EVIPaper.E6.potentialEnergy
#print axioms EVIPaper.E6.potentialEnergy_ne_bot
#print axioms EVIPaper.E6.mem_dom_potentialEnergy_iff
#print axioms EVIPaper.E6.potentialEnergy_endpointInequality_of_coneHessian
#print axioms EVIPaper.E6.potentialEnergy_stronglyGeodesicallyConvex
#print axioms EVIPaper.E6.confinedNegPowerEnergy
#print axioms EVIPaper.E6.confinedNegPowerEnergy_ne_bot
#print axioms EVIPaper.E6.confinedNegPowerEnergy_young_coercivity
#print axioms EVIPaper.E6.confinedNegPowerEnergy_unique_global_minimiser
#print axioms EVIPaper.E6.confinedNegPowerEnergy_stronglyGeodesicallyConvex
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_stronglyConvex

-- E6 Corollary 1.2, codex.
#print axioms EVIPaper.isotropic_center_data
#print axioms EVIPaper.E6.exists_coneHessian_neg_lower_bound_on_compact
#print axioms EVIPaper.E6.AgreesOnLocalInteriorDensitiesWithPotential
#print axioms EVIPaper.E6.agreesOnLocalInteriorDensitiesWithPotential_add
#print axioms EVIPaper.E6.agreesOnLocalInteriorDensitiesWithPotential_relaxedEnergy_add
#print axioms EVIPaper.E6.agreesOnLocalInteriorDensitiesWithPotential_confinedNegPower
#print axioms EVIPaper.E6.hkchar_nec_with_potential
#print axioms EVIPaper.E6.dim_ge_three_potential_implies_linear_lower_bound
#print axioms EVIPaper.E6.dim_ge_three_potential_cannot_rescue_unbounded_slope
#print axioms EVIPaper.E6.dim_ge_three_potential_cannot_rescue_slopeZero_bot
#print axioms EVIPaper.E6.dim_ge_three_negPower_potential_not_weaklyConvex
#print axioms EVIPaper.E6.dim_ge_three_confinedNegPower_not_weaklyConvex

-- E6 Theorem 4.1, codex.
#print axioms EVIPaper.E6.shk_three_ball_midpoint_limit
#print axioms EVIPaper.E6.threeBlockEndpoint
#print axioms EVIPaper.E6.threeBlockMidHK
#print axioms EVIPaper.E6.threeBlockMidSHK
#print axioms EVIPaper.E6.threeBlock_hkDistance_sq
#print axioms EVIPaper.E6.threeBlock_shkDistance
#print axioms EVIPaper.E6.threeBlock_hk_midpoint_unique
#print axioms EVIPaper.E6.threeBlock_shk_midpoint_unique
#print axioms EVIPaper.E6.AgreesOnBoundedCompactProbabilitiesWithPotential
#print axioms EVIPaper.E6.agreesOnBoundedCompactProbabilitiesWithPotential_confinedNegPower
#print axioms EVIPaper.E6.agreesOnBoundedCompactProbabilitiesWithPotential_relaxedEnergy_add
#print axioms EVIPaper.E6.shk_weakConvex_three_ball_bound
#print axioms EVIPaper.E6.shk_weakConvex_implies_slopeInf_lt_top_and_ae_bddAbove
#print axioms EVIPaper.E6.shk_unbounded_above_potential_not_weaklyConvex
#print axioms EVIPaper.E6.shk_bounded_above_potential_no_evi
#print axioms EVIPaper.E6.shk_confining_potential_dichotomy
#print axioms EVIPaper.E6.shk_confinedNegPower_dichotomy
#print axioms EVIPaper.E6.shk_confining_potential_dichotomy_on_dom
#print axioms EVIPaper.E6.negPow_quotient_unbounded_below
#print axioms EVIPaper.Sec6.InfiniteVolume.closedCube_subset_closedBall
#print axioms EVIPaper.Sec6.InfiniteVolume.uniformSubsetMeasure_eq_withDensity
#print axioms EVIPaper.E6.disjoint_of_pi_div_two_lt_dist

-- Confined HK topology and discrete attainment, codex.
#print axioms EVIPaper.E6.slopeInf_id_sub_rpow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_zero
#print axioms EVIPaper.E6.lowerSemicontinuous_confinedNegPowerEnergy_narrow
#print axioms EVIPaper.E6.lowerSemicontinuous_confinedNegPowerEnergy_hk
#print axioms EVIPaper.E6.isCompact_confinedNegPowerEnergy_capped_sublevel_narrow
#print axioms EVIPaper.E6.isCompact_confinedNegPowerEnergy_capped_sublevel_hk
#print axioms EVIPaper.E6.isCompact_closure_confinedNegPowerEnergy_sublevel_of_mass_bdd
#print axioms EVIPaper.E6.confinedNegPowerEnergy_exists_mmStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_lsc_and_compact_sublevels
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_exists_mmStep
#print axioms EVIPaper.E6.integrable_measureDensity_split
#print axioms EVIPaper.E6.smoothPower_shift_integrable
#print axioms EVIPaper.E6.mem_dom_confinedNegPowerEnergy_iff
#print axioms EVIPaper.Sec5.hk_mass_bound_of_step_inequality

-- Confined HK energies on closed subdomains, codex.
#print axioms EVIPaper.E6.potentialEnergy_extend
#print axioms EVIPaper.E6.integrable_measureDensity_rpow_extend_iff
#print axioms EVIPaper.E6.confinedNegPowerEnergy_extend
#print axioms EVIPaper.E6.confinedNegPowerEnergy_stronglyGeodesicallyConvex_of_extend
#print axioms EVIPaper.E6.confinedNegPowerEnergy_extend_evi_iff
#print axioms EVIPaper.E6.potentialEnergy_stronglyGeodesicallyConvex_closed_convex
#print axioms EVIPaper.E6.confinedNegPowerEnergy_stronglyGeodesicallyConvex_closed_convex
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_stronglyConvex
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_closedBall_stronglyConvex
#print axioms EVIPaper.E6.confinedNegPowerEnergy_of_dom
#print axioms EVIPaper.E6.integrable_of_mem_dom_confinedNegPowerEnergy
#print axioms EVIPaper.E6.relaxedEnergy_negPow_of_integrable

-- Confined SHK sublevels, exact minimisers and extension, codex (4en).
#print axioms EVIPaper.E6.smoothPower_tendsto_cocompact
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_ge_lower
#print axioms EVIPaper.E6.lowerSemicontinuous_confinedNegPowerEnergy_shk
#print axioms EVIPaper.E6.isCompact_confinedNegPowerEnergy_sublevel_shk
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_exists_mmStep
#print axioms EVIPaper.E6.dense_dom_confinedNegPowerEnergy_hk
#print axioms EVIPaper.E6.dense_dom_confinedNegPowerEnergy_shk
#print axioms EVIPaper.E6.confinedNegPowerEnergy_scale
#print axioms EVIPaper.E6.confinedNegPowerEnergy_rightDerivAtOne_le
#print axioms EVIPaper.E6.shk_isClosed_measure_lowerBound
#print axioms EVIPaper.E6.shk_isClosed_density_lowerBound
#print axioms EVIPaper.E6.confinedSHKLam
#print axioms EVIPaper.E6.confinedSHKG
#print axioms EVIPaper.E6.confinedSHKLinearIntercept
#print axioms EVIPaper.E6.confinedSHKLam_rate_bounds
#print axioms EVIPaper.E6.confinedSHK_rates_continuous
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_SL
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_linear_extension
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_mm_rate
#print axioms EVIPaper.E6.confinedNegPowerEnergy_shk_extension_density_bound
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_shk_SL_and_mm
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_SL_and_mm

-- codex. First variation and contact in the confined HK profile comparison.
#print axioms EVIPaper.LogEntropyTransport.targetEntropy_hasDerivAt
#print axioms EVIPaper.LogEntropyTransport.energySubgradient_of_smooth_cost_min
#print axioms EVIPaper.LogEntropyTransport.occupiedTarget_energySubgradient
#print axioms EVIPaper.LogEntropyTransport.vacuum_diagonal_entropy_min
#print axioms EVIPaper.LogEntropyTransport.vacuum_target_factor_le
#print axioms EVIPaper.LogEntropyTransport.profile_factor_bounds_of_subgradients
#print axioms EVIPaper.LogEntropyTransport.profile_contact_order
#print axioms EVIPaper.LogEntropyTransport.profile_contact_lower_set
#print axioms EVIPaper.LogEntropyTransport.profile_contact_upper_set

-- codex. Compact HK flows for negative powers, including the constant-potential case.
#print axioms EVIPaper.E6.confinedWeight_subdomain_bound
#print axioms EVIPaper.E6.oneStep_exp_of_rational_lower
#print axioms EVIPaper.E6.oneStep_exp_of_rational_upper
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shift_integrable
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_eq_relaxed_add_potential
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_dom_eq_univ
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_lower_bound
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_exists_mmStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_exists_uniform_mmStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_mmStep_bounds
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_exists_scheme
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_scheme_bounds
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_cellPreparation_recovery
#print axioms EVIPaper.E6.metricSlope_confinedNegPowerEnergy_le_of_lipschitz
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_density_horizon_of_oneStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_A3_of_density_horizon
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_abstractHyp
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_hk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_hk_flow_of_oneStep_density
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_closedBall_hk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_evi_gronwall_bounds
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_flow_uniform_bounds
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_const_eq_relaxed
#print axioms EVIPaper.E6.confinedNegPowerEnergy_const_oneStep_density
#print axioms EVIPaper.E6.confinedNegPowerEnergy_const_closedBall_hk_flow

-- codex. Confined HK exhaustion, including construction from local density horizons.
#print axioms EVIPaper.E6.tendsto_cocompact_of_power_growth
#print axioms EVIPaper.E6.exists_exterior_growth_radius
#print axioms EVIPaper.E6.setIntegral_exterior_power_weight_le
#print axioms EVIPaper.E6.measureDensity_restrict_ae
#print axioms EVIPaper.E6.confinedNegPowerEnergy_restrict_le
#print axioms EVIPaper.E6.confinedNegPowerEnergy_restrictedFlow_gronwall_bounds
#print axioms EVIPaper.E6.isEVISolution_const_of_minimiser
#print axioms EVIPaper.E6.dense_dom_confinedNegPowerEnergy_hk_exhaustion
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_hk_exhaustion
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_global_hk_exhaustion
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_flow_of_density_horizons

-- codex, checkpoint 4er: shifted sublevels and confined SHK exhaustion.
#print axioms EVIPaper.E6.hk_geodesicSpace_normed
#print axioms EVIPaper.E6.eviInequality_add_coe_iff
#print axioms EVIPaper.E6.isBaseSolution_add_coe_iff
#print axioms EVIPaper.E6.isSublevelSolution_add_coe_iff
#print axioms EVIPaper.E6.sl_add_coe
#print axioms EVIPaper.E6.confinedNegPowerEnergy_normalizedRestrict_le
#print axioms EVIPaper.E6.confinedNegPowerEnergy_normalizedRestrict_le_of_nonneg_shift
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_shk_exhaustion
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_global_shk_exhaustion

-- codex, checkpoint 4es: compact SHK flows and the discrete-to-continuous density bound.
#print axioms EVIPaper.E6.instantCreationMap
#print axioms EVIPaper.E6.existsUnique_instantCreationNext
#print axioms EVIPaper.E6.instantCreationNext
#print axioms EVIPaper.E6.instantCreationSeq
#print axioms EVIPaper.E6.instantCreationSeq_spec
#print axioms EVIPaper.E6.instantCreation_time_limit
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_dom_eq_univ
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_exists_mmStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_exists_scheme
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_mmStep_bounds
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_scheme_bounds
#print axioms EVIPaper.E6.metricSlope_shk_le_hk
#print axioms EVIPaper.E6.SHKDensityHorizon
#print axioms EVIPaper.E6.metricSlope_confinedNegPowerEnergy_shk_le_of_lipschitz
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_cellPreparation_recovery
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_densityHorizon_of_oneStep
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_A3_of_densityHorizon
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_A2_of_densityHorizon
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_abstractHyp
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_flow_of_oneStep_density
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_closedBall_shk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_const_closedBall_shk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_shk_flow_of_ball_horizons
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_shk_exhaustion_of_ball_horizons

-- codex, checkpoint 4et: inactive source regions and confined HK minimizers.
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_split_unused_source
#print axioms EVIPaper.LogEntropyTransport.hkDistance_sq_add_unused_source
#print axioms EVIPaper.LogEntropyTransport.null_unused_source_of_linear_insertion
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_add_le
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_source_factor_pos
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_step_density_floor
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_step_density_floor_of_shift

-- codex, checkpoint 4eu. Both marginal comparisons and the nonpositive threshold.
#print axioms EVIPaper.LogEntropyTransport.profile_lower_of_marginal_labels
#print axioms EVIPaper.LogEntropyTransport.profile_upper_of_marginal_labels
#print axioms EVIPaper.LogEntropyTransport.profile_lower_of_nonpos_threshold
#print axioms EVIPaper.LogEntropyTransport.profile_comparison_of_ordinary_minimizer

-- codex, checkpoint 4ev. One-dimensional weight criteria, global flows and limits.
#print axioms EVIPaper.E6.weighted1DSharpRate
#print axioms EVIPaper.E6.weighted1DSharpRate_pos_and_sq
#print axioms EVIPaper.E6.weighted1DSharpRate_half
#print axioms EVIPaper.E6.AdmissibleWeight1D
#print axioms EVIPaper.E6.admissibleWeight1D_of_potential
#print axioms EVIPaper.E6.integrable_exp_neg_mul_abs
#print axioms EVIPaper.E6.admissibleWeight1D_smoothSqrt
#print axioms EVIPaper.E6.hopfLaxChar1D_ode
#print axioms EVIPaper.E6.convexOn_hopfLaxCharacteristic_weightedNegPow
#print axioms EVIPaper.E6.weightMeasure
#print axioms EVIPaper.E6.weightedNegPower_stronglyGeodesicallyConvex_hk
#print axioms EVIPaper.E6.expAbsMeasure
#print axioms EVIPaper.E6.expAbsMeasure_isFinite_and_openPos
#print axioms EVIPaper.E6.weightedNegPower_expAbs_stronglyGeodesicallyConvex_hk
#print axioms EVIPaper.E6.weightedNegPower_shk_convex_and_sublevel
#print axioms EVIPaper.E6.weightedNegPower_interval_properties
#print axioms EVIPaper.E6.weightedNegPower_hk_exists_mmStep
#print axioms EVIPaper.E6.weightedNegPower_shk_exists_mmStep
#print axioms EVIPaper.E6.weightedNegPower_global_hk_flow
#print axioms EVIPaper.E6.weightedNegPower_global_shk_flow
#print axioms EVIPaper.E6.weightedNegPower_admissible_global_flows
#print axioms EVIPaper.E6.weightedNegPower_expAbs_global_flows
#print axioms EVIPaper.E6.weightedNegPower_expWeight_global_flows
#print axioms EVIPaper.E6.expWeight_unconditional_hk_mass_tendsto_atTop
#print axioms EVIPaper.E6.expWeight_unconditional_shk_ball_mass_tendsto_zero
#print axioms EVIPaper.E6.weightMeasure_isFinite
#print axioms EVIPaper.E6.weightMeasure_isOpenPos
#print axioms EVIPaper.Sec6.InfiniteVolume.young_rpow_le

-- codex, 4ew. Sharp local HK density floor and the minimizing step from zero.
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_step_density_floor_of_majorant
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_step_local_density_floor
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_zero_mmFunctional
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_hk_zero_step_profile

-- codex, 4ex. E6 Theorem 2.1 for distributional weights and all-time SHK bounds.
#print axioms EVIPaper.E6.DistributionalAdmissibleWeight1D
#print axioms EVIPaper.E6.distributionalAdmissibleWeight1D_of_potential
#print axioms EVIPaper.E6.weightMeasure_expNeg_localDoubling
#print axioms EVIPaper.E6.distributionalWeight_mollified_admissible
#print axioms EVIPaper.E6.weightedNegPower_distributional_stronglyGeodesicallyConvex_hk
#print axioms EVIPaper.E6.weightedNegPower_distributional_global_flows
#print axioms EVIPaper.E6.distributionalAdmissibleWeight1D_shiftedAbs
#print axioms EVIPaper.E6.weightedNegPower_shiftedExpAbs_global_flows
#print axioms EVIPaper.E6.shk_negPower_oneStep_lower_creation
#print axioms EVIPaper.E6.shk_negPower_oneStep_lower_positive
#print axioms EVIPaper.E6.shk_negPower_universal_density_floor
#print axioms EVIPaper.E6.shk_negPower_allTime_convergence_to_bar
#print axioms EVIPaper.E6.shk_negPower_allTime_pairwise_contraction
#print axioms EVIPaper.E6.weightedNegPower_distributional_section2_part4
#print axioms EVIPaper.E6.distributionalAdmissibleWeight1D_iff_smoothTests

-- codex, 4ey. E6 Theorem 1.3, the zero-initial-data HK trajectory and vague limit.
#print axioms EVIPaper.E6.hkDistance_sq_ref_le_hellinger
#print axioms EVIPaper.E6.hk_negPower_zeroDatum_isEVISolution
#print axioms EVIPaper.E6.hk_negPower_zeroDatum_eq
#print axioms EVIPaper.E6.hk_negPower_half_zeroDatum_eq
#print axioms EVIPaper.E6.expWeight_hk_zeroDatum_eq
#print axioms EVIPaper.E6.expWeight_unconditional_hk_zeroDatum_vague_limit
#print axioms EVIPaper.E6.expWeight_unconditional_hk_half_zeroDatum_vague_limit

-- codex: target variation and the exact HK marginal label (4ez)
#print axioms EVIPaper.LogEntropyTransport.scaleTargetOn
#print axioms EVIPaper.LogEntropyTransport.objective_scaleTargetOn
#print axioms EVIPaper.E6.confinedNegPowerEnergy_scaleTargetOn
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_targetMarginal
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_reference_ac_target
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_targetLabel
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_targetLabel_parts

-- codex: stationary HK profiles, density horizons and flows (4fa)
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_profile_step
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_stationary_floor
#print axioms EVIPaper.E6.confinedNegPowerEnergy_hk_scheme_floor
#print axioms EVIPaper.E6.HKStepUpperCap
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_density_horizon_of_upperCap
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_hk_flow_of_upperCap
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_flow_of_eventual_density_horizons
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_flow_of_upperCaps

-- codex: spherical target identity and instant creation (4fb)
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_step_density_pos
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_step_eulerLagrange
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_step_lowerFloor
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_discrete_instantCreation
#print axioms EVIPaper.E6.confinedNegPowerEnergy_compact_shk_instantCreation
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_shk_instantCreation_of_ball_horizons

-- codex, 4fc. The shifted upper bound and confined HK and SHK flows.
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shifted_upperCap
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_hkStepUpperCap
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_hk_flow_unconditional
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_hk_flow_unconditional
#print axioms EVIPaper.E6.smoothPowerPotential_outward_normal
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_global_hk_flow
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_densityHorizon
#print axioms EVIPaper.E6.confinedNegPowerEnergy_closedBall_shk_flow_unconditional
#print axioms EVIPaper.E6.confinedNegPowerEnergy_global_shk_flow_unconditional
#print axioms EVIPaper.E6.confinedNegPowerEnergy_smoothPower_global_shk_flow

-- codex, 4fd. Singular target variation for a general convex energy with potential.
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential
#print axioms EVIPaper.Sec5.absolutelyContinuous_of_infinite_slope
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_ac_of_infinite_slope
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_scale_null
#print axioms EVIPaper.Sec5.hkStep_singular_target_marginal
#print axioms EVIPaper.Sec5.profile_recession_ge
#print axioms EVIPaper.Sec5.hkStep_singular_profile_bound

-- codex, 4fe. Diffuse target variations and the occupied profile inequalities.
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_scale_diffuse
#print axioms EVIPaper.Sec5.hkStep_occupied_target_subgradient
#print axioms EVIPaper.Sec5.hkStep_occupied_profile_bounds

-- codex, 4ff. Vacant sites, both full-measure comparisons and the nonpositive threshold.
#print axioms EVIPaper.LogEntropyTransport.objective_scaleSourceOn
#print axioms EVIPaper.hkDistance_sq_stationary_part
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_integrable_density
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_eq_integrals_add_singular
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_add_towards_profile
#print axioms EVIPaper.Sec5.hkDistance_sq_add_diagonal_fraction
#print axioms EVIPaper.Sec5.hkStep_firstMarginal_of_diagonal_price
#print axioms EVIPaper.Sec5.hkStep_deficit_source_bound
#print axioms EVIPaper.Sec5.hkStep_vacant_profile_source_bound
#print axioms EVIPaper.Sec5.hkStep_profile_comparison
#print axioms EVIPaper.Sec5.hkStep_profile_floor_of_nonpos
#print axioms EVIPaper.Sec5.hkStep_profile_comparison_compactConvex

-- codex, 4fg. Lower chemical-potential levels, including vacuum and corners.
#print axioms EVIPaper.Sec2.rightEnergySlope
#print axioms EVIPaper.Sec2.le_rightEnergySlope_iff
#print axioms EVIPaper.Sec2.IsEnergySubgradient.le_rightEnergySlope_of_le
#print axioms EVIPaper.Sec2.firstDensityAtRightSlope
#print axioms EVIPaper.Sec2.monotone_firstDensityAtRightSlope
#print axioms EVIPaper.Sec2.firstDensityAtRightSlope_spec
#print axioms EVIPaper.Sec5.hkStep_profile_comparison_nonneg
#print axioms EVIPaper.Sec5.hkStep_profile_floor_of_nonpos_ac
#print axioms EVIPaper.Sec5.hkStep_lowerChemicalPotential_of_scale
#print axioms EVIPaper.Sec5.hkStep_lowerChemicalPotential_scaled
#print axioms EVIPaper.Sec5.hkStep_lowerChemicalPotential

-- codex, 4fh. Upper chemical-potential levels on diffuse and singular mass.
#print axioms EVIPaper.Sec2.leftEnergySlope
#print axioms EVIPaper.Sec2.leftEnergySlope_le_iff
#print axioms EVIPaper.Sec2.IsEnergySubgradient.leftEnergySlope_le
#print axioms EVIPaper.Sec2.slopeZero_le_of_leftEnergySlope
#print axioms EVIPaper.Sec2.monotoneOn_leftEnergySlope
#print axioms EVIPaper.Sec2.increment_le_of_leftEnergySlope
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_add_below_left_level
#print axioms EVIPaper.Sec5.hkStep_deficit_source_bound_of_left_level
#print axioms EVIPaper.Sec5.relaxedEnergyWithPotential_add_singular
#print axioms EVIPaper.LogEntropyTransport.secondFactor_le_of_small_firstFactors
#print axioms EVIPaper.Sec5.measure_densityCarrier_restrictions
#print axioms EVIPaper.Sec5.hkStep_firstFactor_ge_on_singular_source
#print axioms EVIPaper.Sec5.hkStep_source_restrict_small_firstFactors
#print axioms EVIPaper.Sec5.hkStep_upperChemicalPotential_scaled
#print axioms EVIPaper.Sec5.hkStep_upperChemicalPotential_scaled_with_vacuum
#print axioms EVIPaper.Sec5.hkStep_upperChemicalPotential

-- codex. The single measure-level statements of Theorem 3.2 and Corollary 8.13.
#print axioms EVIPaper.Sec3.tr_T1_measures
#print axioms EVIPaper.Sec8.sub_powers_measure_data

-- codex. Mielke–Zhu comparison and equilibrium estimates.
#print axioms EVIPaper.Sec3.PowerDivergence.threshold_high_dim
#print axioms EVIPaper.Sec3.PowerDivergence.threshold_low_dim
#print axioms EVIPaper.Sec3.PowerDivergence.table_constant_sign
#print axioms EVIPaper.Sec3.PowerDivergence.phi
#print axioms EVIPaper.Sec3.PowerDivergence.integral_phi_probability
#print axioms EVIPaper.Sec3.PowerDivergence.integral_phi_uniform
#print axioms EVIPaper.Sec3.PowerDivergence.density_uniform
#print axioms EVIPaper.Sec3.PowerDivergence.densityDivergence
#print axioms EVIPaper.Sec3.PowerDivergence.divergence_uniform
#print axioms EVIPaper.Sec3.PowerConcentration.unitBump
#print axioms EVIPaper.Sec3.PowerConcentration.profile
#print axioms EVIPaper.Sec3.PowerConcentration.density
#print axioms EVIPaper.Sec3.PowerConcentration.normalizedHaar
#print axioms EVIPaper.Sec3.PowerConcentration.reaction
#print axioms EVIPaper.Sec3.PowerConcentration.density_probability
#print axioms EVIPaper.Sec3.PowerConcentration.density_moment_tendsto_zero
#print axioms EVIPaper.Sec3.PowerConcentration.transport_tendsto_zero
#print axioms EVIPaper.Sec3.PowerConcentration.concentrates_at_zero
#print axioms EVIPaper.Sec3.PowerConcentration.counterexample
#print axioms EVIPaper.Sec4.PowerDivergence.subunit
#print axioms EVIPaper.Sec4.PowerDivergence.not_weaklyGeodesicallyConvex_subunit
#print axioms EVIPaper.Sec4.PowerDivergence.not_convex_uniform
#print axioms EVIPaper.Sec8.hellinger_le_power_entropy
#print axioms EVIPaper.Sec8.integral_hellinger_le_power_gap
#print axioms EVIPaper.Sec8.power_variance
#print axioms EVIPaper.Sec8.exp_decay_of_implicit_step
#print axioms EVIPaper.Sec8.IsBaseSolution.exp_decay_of_slope_gap
#print axioms EVIPaper.Sec8.shk_sq_le_power_gap
#print axioms EVIPaper.Sec8.powerEquilibrium
#print axioms EVIPaper.Sec8.power_equilibrium_distance

-- codex. Signed weak gradients and Lemma 8.14.
#print axioms EVIPaper.Sec8.DomainSobolev.integral_zeroExt
#print axioms EVIPaper.Sec8.DomainSobolev.fderiv_mollified_of_weak_gradient
#print axioms EVIPaper.Sec8.InteriorMollification.inset
#print axioms EVIPaper.Sec8.InteriorMollification.inset_subset
#print axioms EVIPaper.Sec8.InteriorMollification.isCompact_inset
#print axioms EVIPaper.Sec8.InteriorMollification.convex_inset
#print axioms EVIPaper.Sec8.InteriorMollification.closedBall_subset_interior
#print axioms EVIPaper.Sec8.InteriorMollification.eventually_mem_inset
#print axioms EVIPaper.Sec8.InteriorMollification.kernel
#print axioms EVIPaper.Sec8.InteriorMollification.radius_tendsto
#print axioms EVIPaper.Sec8.InteriorMollification.ae_mollify_tendsto
#print axioms EVIPaper.Sec8.InteriorMollification.norm_mollify_sq_le
#print axioms EVIPaper.Sec8.InteriorMollification.integral_norm_mollify_sq_le
#print axioms EVIPaper.Sec8.ConvexPoincare.variance_identity
#print axioms EVIPaper.Sec8.ConvexPoincare.smooth_pairwise
#print axioms EVIPaper.Sec8.ConvexPoincare.smooth
#print axioms EVIPaper.Sec8.ConvexPoincare.integral_pair_exhaustion
#print axioms EVIPaper.Sec8.ConvexPoincare.weak

-- codex. Nonlinear pressure control and the equilibrium theorem for probability measures.
#print axioms EVIPaper.Sec8.ConvexPoincare.integrable_pair_exhaustion
#print axioms EVIPaper.Sec8.density_kinetic_integral
#print axioms EVIPaper.Sec8.shk_sq_le_pi_sq_hk
#print axioms EVIPaper.Sec8.powerEquilibrium_density
#print axioms EVIPaper.Sec8.power_equilibrium_sum_distance
#print axioms EVIPaper.Sec8.powerBody_reference_volume
#print axioms EVIPaper.Sec8.powerBodyEquilibrium
#print axioms EVIPaper.Sec8.powerBody_equilibrium_energy
#print axioms EVIPaper.Sec8.powerEuclidean_slope_equilibrium_gap
#print axioms EVIPaper.Sec8.sub_powers_decay
#print axioms EVIPaper.Sec8.PowerPressureInverse.extension
#print axioms EVIPaper.Sec8.PowerPressureInverse.strict_extension
#print axioms EVIPaper.Sec8.PowerPressureInverse.onto_extension
#print axioms EVIPaper.Sec8.PowerPressureInverse.pressureIso
#print axioms EVIPaper.Sec8.PowerPressureInverse.pressureIso_apply
#print axioms EVIPaper.Sec8.PowerPressureInverse.pressureIso_zero
#print axioms EVIPaper.Sec8.PowerPressureInverse.inverse_pos
#print axioms EVIPaper.Sec8.PowerPressureInverse.derivative_pos
#print axioms EVIPaper.Sec8.PowerPressureInverse.inverse_hasDerivAt
#print axioms EVIPaper.Sec8.PowerPressureInverse.inverse_contDiffAt
#print axioms EVIPaper.Sec8.PowerPressureInverse.weight
#print axioms EVIPaper.Sec8.PowerPressureInverse.coefficient
#print axioms EVIPaper.Sec8.PowerPressureInverse.inversePower
#print axioms EVIPaper.Sec8.PowerPressureInverse.weight_pos
#print axioms EVIPaper.Sec8.PowerPressureInverse.coefficient_pos
#print axioms EVIPaper.Sec8.PowerPressureInverse.inversePower_contDiffAt
#print axioms EVIPaper.Sec8.PowerPressureInverse.inversePower_hasDerivAt
#print axioms EVIPaper.Sec8.PowerPressureInverse.inversePower_at_pressure
#print axioms EVIPaper.Sec8.PowerPressureInverse.sum_weighted_derivatives
#print axioms EVIPaper.Sec8.PowerPressureMollification.mollify_nonneg
#print axioms EVIPaper.Sec8.PowerPressureMollification.jensen
#print axioms EVIPaper.Sec8.PowerPressureMollification.kinetic
#print axioms EVIPaper.Sec8.PowerPressureVariance.smooth_chain
#print axioms EVIPaper.Sec8.PowerPressureVariance.weighted_pairwise
#print axioms EVIPaper.Sec8.PowerPressureVariance.memLp_two_of_pairwise
#print axioms EVIPaper.Sec8.PowerPressureVariance.mollified_pairwise
#print axioms EVIPaper.Sec8.PowerPressureVariance.spatial
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.variance_volume
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.rate
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.rate_pos
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.rate_term_le
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.poincareConstant
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.poincareConstant_pos
#print axioms EVIPaper.Sec8.PowerEquilibriumRate.spatial_gap
#print axioms EVIPaper.Sec8.weakGradient_of_test_bound
#print axioms EVIPaper.Sec8.InteriorSobolevLimit.of_interior_dirichlet_bounds
#print axioms EVIPaper.Sec8.PowerPressureVariance.mollified_dirichlet
#print axioms EVIPaper.Sec8.PowerPressureVariance.spatial_with_weak_gradient
#print axioms EVIPaper.Sec8.sub_powers_density_h1
#print axioms EVIPaper.Sec8.density_l1_sq_le_four_hellinger
#print axioms EVIPaper.Sec8.power_equilibrium_sum_hellinger
#print axioms EVIPaper.Sec8.sub_powers_density_l1
