module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Bernstein

/-!
# Stieltjes representations for the logarithmic and power Bernstein examples

Lemma 4.12 gives the two integral representations and total masses used in
Example 4.13(b,c). The identities hold also at zero in dimension one.
Standalone proofs by antigravity, canonical port by codex.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ENNReal

namespace EVIPaper.Sec4.Stieltjes

/-! ### Definitions of the Stieltjes densities and measures -/

/-- Density `(sin (π q) / π) * ((b - 1)^q / b^2)` of the Stieltjes measure `m_q` on `(1, ∞)`. -/
noncomputable def stieltjesPowerDensity (q b : ℝ) : ℝ :=
  (Real.sin (Real.pi * q) / Real.pi) * ((b - 1) ^ q / b ^ 2)

/-- The Stieltjes measure `m_q(db) = (sin (π q) / π) * ((b - 1)^q / b^2) db` on `(1, ∞)`. -/
noncomputable def stieltjesPowerMeasure (q : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity (fun b => ENNReal.ofReal (stieltjesPowerDensity q b))

/-- The logarithmic Stieltjes measure `b⁻² db` on `(1, ∞)`. -/
noncomputable def stieltjesLogMeasure : Measure ℝ :=
  (volume.restrict (Ioi (1 : ℝ))).withDensity (fun b => ENNReal.ofReal (1 / b ^ 2))

lemma stieltjesPowerDensity_nonneg {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 1 < b) :
    0 ≤ stieltjesPowerDensity q b := by
  have hsin : 0 < Real.sin (Real.pi * q) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])
  unfold stieltjesPowerDensity
  exact mul_nonneg (div_nonneg hsin.le Real.pi_pos.le)
    (div_nonneg (Real.rpow_nonneg (by linarith) q) (sq_nonneg b))

lemma measurable_stieltjesPowerDensity (q : ℝ) : Measurable (stieltjesPowerDensity q) := by
  unfold stieltjesPowerDensity
  exact measurable_const.mul
    (((measurable_id.sub_const 1).pow_const q).div (measurable_id.pow_const 2))

/-! ### Step 1: Real Beta integral `∫ x in Ioo 0 1, x^q * (1 - x)^(-q) = π q / sin (π q)` -/

lemma complex_beta_integrand_eq {q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1) =
      ((x ^ q * (1 - x) ^ (-q) : ℝ) : ℂ) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h1 : (((q + 1 : ℝ) : ℂ) - 1) = (q : ℂ) := by push_cast; ring
  have h2 : (((1 - q : ℝ) : ℂ) - 1) = ((-q : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow hx0 q, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hx1 (-q), ← Complex.ofReal_mul]

theorem integrableOn_beta_power {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun x : ℝ => x ^ q * (1 - x) ^ (-q)) (Ioo 0 1) := by
  have hconv : IntervalIntegrable (fun x : ℝ =>
      (x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1))
      volume 0 1 := by
    refine Complex.betaIntegral_convergent ?_ ?_
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.ofReal_re]; linarith
  have hint_ioc : IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1))
      (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).1 hconv
  have hint_ioo : IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1))
      (Ioo 0 1) :=
    hint_ioc.mono_set Ioo_subset_Ioc_self
  have hre : IntegrableOn (fun x : ℝ =>
      ((x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1)).re)
      (Ioo 0 1) :=
    Complex.reCLM.integrable_comp hint_ioo
  refine hre.congr_fun (fun x hx => ?_) measurableSet_Ioo
  dsimp only
  rw [complex_beta_integrand_eq hx, Complex.ofReal_re]

theorem integral_Ioo_beta_power {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ q * (1 - x) ^ (-q) = Real.pi * q / Real.sin (Real.pi * q) := by
  have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := ((q + 1 : ℝ) : ℂ))
    (t := ((1 - q : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith)
    (by rw [Complex.ofReal_re]; linarith)
  have hsum : ((q + 1 : ℝ) : ℂ) + ((1 - q : ℝ) : ℂ) = 2 := by push_cast; ring
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    have := Complex.Gamma_nat_eq_factorial 1
    rw [Nat.cast_one, show (1 : ℂ) + 1 = 2 by norm_num, Nat.factorial_one, Nat.cast_one] at this
    exact this
  have hGq1 : Complex.Gamma (((q + 1 : ℝ) : ℂ)) = (q : ℂ) * Complex.Gamma (q : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.Gamma_add_one (q : ℂ)
      (Complex.ofReal_ne_zero.mpr hq0.ne')]
  have hrefl : Complex.Gamma (q : ℂ) * Complex.Gamma (1 - (q : ℂ)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (q : ℂ)) :=
    Complex.Gamma_mul_Gamma_one_sub (q : ℂ)
  have hbeta_eq : Complex.betaIntegral ((q + 1 : ℝ) : ℂ) ((1 - q : ℝ) : ℂ) =
      (((Real.pi * q / Real.sin (Real.pi * q)) : ℝ) : ℂ) := by
    rw [hsum, hG2, one_mul, hGq1, Complex.ofReal_sub, Complex.ofReal_one,
      mul_assoc, hrefl] at hrel
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hrel, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_mul]
    ring
  have hbeta_int : Complex.betaIntegral ((q + 1 : ℝ) : ℂ) ((1 - q : ℝ) : ℂ) =
      (((∫ x in Ioo (0 : ℝ) 1, x ^ q * (1 - x) ^ (-q)) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) * (1 - (x : ℂ)) ^ (((1 - q : ℝ) : ℂ) - 1) =
        ∫ x in Ioo (0 : ℝ) 1, ((x ^ q * (1 - x) ^ (-q) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => complex_beta_integrand_eq hx
    rw [hcongr]
    simpa [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm (integrableOn_beta_power hq0 hq1)
  exact Complex.ofReal_inj.1 (hbeta_int.symm.trans hbeta_eq)

/-! ### Step 2: Möbius substitution `φ_s(x) = (1 + s x) / (1 - x)` from `(0, 1)` onto `(1, ∞)` -/

private noncomputable def mobius (s x : ℝ) : ℝ := (1 + s * x) / (1 - x)

private lemma mobius_image {s : ℝ} (hs : 0 ≤ s) :
    mobius s '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
  ext b
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    show 1 < (1 + s * x) / (1 - x)
    rw [one_lt_div (by linarith : 0 < 1 - x)]
    nlinarith
  · intro hb
    have hb1 : (1 : ℝ) < b := hb
    have hden : 0 < b + s := by linarith
    refine ⟨(b - 1) / (b + s), ⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩, ?_⟩
    unfold mobius
    have h1s : (1 : ℝ) + s ≠ 0 := by linarith
    have hbs : b + s ≠ 0 := hden.ne'
    have hsub : 1 - (b - 1) / (b + s) = (1 + s) / (b + s) := by field_simp; ring
    have hadd : 1 + s * ((b - 1) / (b + s)) = b * (1 + s) / (b + s) := by field_simp; ring
    rw [hsub, hadd]
    field_simp

private lemma mobius_injOn {s : ℝ} (hs : 0 ≤ s) : InjOn (mobius s) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have hy1 : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
  unfold mobius at hxy
  rw [div_eq_div_iff hx1 hy1] at hxy
  nlinarith

private lemma mobius_hasDerivAt (s : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mobius s) ((1 + s) / (1 - x) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + s * t) s x := by
    simpa using (hasDerivAt_id x).const_mul s |>.const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hne : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  exact (h1.fun_div h2 hne).congr_deriv (by ring)

private lemma mobius_integrand_eq {q s x : ℝ} (hs : 0 ≤ s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |(1 + s) / (1 - x) ^ 2| * ((mobius s x - 1) ^ q / (mobius s x + s) ^ 2) =
      (1 + s) ^ (q - 1) * (x ^ q * (1 - x) ^ (-q)) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1s : 0 < 1 + s := by linarith
  have hsub : mobius s x - 1 = (1 + s) * x / (1 - x) := by
    unfold mobius; field_simp [h1x.ne']; ring
  have hadd : mobius s x + s = (1 + s) / (1 - x) := by
    unfold mobius; field_simp [h1x.ne']; ring
  rw [abs_of_pos (div_pos h1s (sq_pos_of_pos h1x)), hsub, hadd,
    Real.div_rpow (mul_nonneg h1s.le hx0.le) h1x.le,
    Real.mul_rpow h1s.le hx0.le,
    Real.rpow_sub h1s, Real.rpow_one, Real.rpow_neg h1x.le]
  field_simp [h1x.ne', h1s.ne']

/-- Integrability of `(b - 1)^q / (b + s)^2` on `(1, ∞)` for `0 < q < 1` and `s ≥ 0`. -/
theorem integrableOn_power_shifted {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) :
    IntegrableOn (fun b : ℝ => (b - 1) ^ q / (b + s) ^ 2) (Ioi 1) := by
  rw [← mobius_image hs,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (mobius_hasDerivAt s hx).hasDerivWithinAt) (mobius_injOn hs)]
  have hbase : IntegrableOn (fun x : ℝ => (1 + s) ^ (q - 1) * (x ^ q * (1 - x) ^ (-q)))
      (Ioo 0 1) :=
    (integrableOn_beta_power hq0 hq1).const_mul ((1 + s) ^ (q - 1))
  refine hbase.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  exact (mobius_integrand_eq hs hx).symm

/-- Exact evaluation `∫ b in Ioi 1, (b - 1)^q / (b + s)^2 = (1 + s)^(q - 1) * (π q / sin (π q))`
for `0 < q < 1` and `s ≥ 0`. -/
theorem integral_Ioi_power_shifted {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) :
    ∫ b in Ioi (1 : ℝ), (b - 1) ^ q / (b + s) ^ 2 =
      (1 + s) ^ (q - 1) * (Real.pi * q / Real.sin (Real.pi * q)) := by
  rw [← mobius_image hs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (mobius_hasDerivAt s hx).hasDerivWithinAt) (mobius_injOn hs)]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      |(1 + s) / (1 - x) ^ 2| • ((mobius s x - 1) ^ q / (mobius s x + s) ^ 2) =
      ∫ x in Ioo (0 : ℝ) 1, (1 + s) ^ (q - 1) * (x ^ q * (1 - x) ^ (-q)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [smul_eq_mul]
    exact mobius_integrand_eq hs hx
  rw [hcongr, integral_const_mul, integral_Ioo_beta_power hq0 hq1]

/-- Integrability of the power Stieltjes density on `(1, ∞)`. -/
theorem integrableOn_stieltjesPowerDensity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn (stieltjesPowerDensity q) (Ioi 1) := by
  have h0 : IntegrableOn (fun b : ℝ => (Real.sin (Real.pi * q) / Real.pi) * ((b - 1) ^ q / (b + 0) ^ 2))
      (Ioi 1) :=
    (integrableOn_power_shifted hq0 hq1 le_rfl).const_mul (Real.sin (Real.pi * q) / Real.pi)
  refine h0.congr_fun (fun b _ => ?_) measurableSet_Ioi
  simp [stieltjesPowerDensity]

/-- Total mass of `m_q`: `∫ b in Ioi 1, stieltjesPowerDensity q b = q`. -/
theorem integral_Ioi_stieltjesPowerDensity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ b in Ioi (1 : ℝ), stieltjesPowerDensity q b = q := by
  have hsin : Real.sin (Real.pi * q) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])).ne'
  have h0 := integral_Ioi_power_shifted hq0 hq1 le_rfl
  simp only [add_zero, Real.one_rpow, one_mul] at h0
  show ∫ b in Ioi (1 : ℝ), (Real.sin (Real.pi * q) / Real.pi) * ((b - 1) ^ q / b ^ 2) = q
  rw [integral_const_mul, h0]
  field_simp [hsin, Real.pi_pos.ne']

theorem isFiniteMeasure_stieltjesPowerMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsFiniteMeasure (stieltjesPowerMeasure q) := by
  refine ⟨?_⟩
  rw [stieltjesPowerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_stieltjesPowerDensity hq0 hq1
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun b hb =>
      stieltjesPowerDensity_nonneg hq0 hq1 hb)).symm.trans_lt ENNReal.ofReal_lt_top

/-- Total mass `(stieltjesPowerMeasure q).real univ = q` (`Lemma 4.12`). -/
theorem stieltjesPowerMeasure_real_univ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (stieltjesPowerMeasure q).real univ = q := by
  rw [Measure.real, stieltjesPowerMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint := integrableOn_stieltjesPowerDensity hq0 hq1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun b hb =>
      stieltjesPowerDensity_nonneg hq0 hq1 hb),
    integral_Ioi_stieltjesPowerDensity hq0 hq1, ENNReal.toReal_ofReal hq0.le]

theorem ae_pos_stieltjesPowerMeasure (q : ℝ) :
    ∀ᵐ b ∂(stieltjesPowerMeasure q), 0 < b := by
  have hzero : stieltjesPowerMeasure q (Ioi (1 : ℝ))ᶜ = 0 := by
    rw [stieltjesPowerMeasure, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  rw [ae_iff]
  refine measure_mono_null (fun b hb => ?_) hzero
  simp only [mem_compl_iff, mem_Ioi, not_lt]
  linarith [show ¬0 < b from hb]

/-! ### Step 3: Stieltjes representation of `(1 + s)^q - 1` (`Lemma 4.12`, `ex:eq-stieltjes`) -/

private lemma stieltjes_power_hasDerivAt {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t : ℝ => ∫ b in Ioi (1 : ℝ), (b * t / (b + t)) * stieltjesPowerDensity q b)
      (q * (1 + s) ^ (q - 1)) s := by
  let μ := volume.restrict (Ioi (1 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t b => (b * t / (b + t)) * stieltjesPowerDensity q b
  let F' : ℝ → ℝ → ℝ := fun t b => (b ^ 2 / (b + t) ^ 2) * stieltjesPowerDensity q b
  let bound : ℝ → ℝ := fun b => 4 * stieltjesPowerDensity q b
  have hsin_pos : 0 < Real.sin (Real.pi * q) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])
  have hmem : Ioi (-1 / 2 : ℝ) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) μ := by
    refine Eventually.of_forall fun t => ?_
    have hm : Measurable (F t) :=
      ((measurable_id.mul_const t).div (measurable_id.add_const t)).mul
        (measurable_stieltjesPowerDensity q)
    exact hm.aestronglyMeasurable
  have hF_int : Integrable (F s) μ := by
    refine ((integrableOn_stieltjesPowerDensity hq0 hq1).const_mul s).mono'
      (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb1 : (1 : ℝ) < b := hb
    have hden : 0 < b + s := by linarith
    have hpd := stieltjesPowerDensity_nonneg hq0 hq1 hb1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith) hs) hden.le) hpd)]
    have hfrac : b * s / (b + s) ≤ s := by
      rw [div_le_iff₀ hden]; nlinarith
    exact mul_le_mul_of_nonneg_right hfrac hpd
  have hF'_meas : AEStronglyMeasurable (F' s) μ :=
    (((measurable_id.pow_const 2).div ((measurable_id.add_const s).pow_const 2)).mul
      (measurable_stieltjesPowerDensity q)).aestronglyMeasurable
  have h_bound : ∀ᵐ b ∂μ, ∀ t ∈ Ioi (-1 / 2 : ℝ), ‖F' t b‖ ≤ bound b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb t ht
    have hb1 : (1 : ℝ) < b := hb
    have ht' : -1 / 2 < t := ht
    have hbt : b / 2 < b + t := by linarith
    have hbt0 : 0 < b + t := by linarith
    have hpd := stieltjesPowerDensity_nonneg hq0 hq1 hb1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg b) (sq_nonneg _)) hpd)]
    have hsq : b ^ 2 / (b + t) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hbt0)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq hpd
  have hbound_int : Integrable bound μ :=
    (integrableOn_stieltjesPowerDensity hq0 hq1).const_mul 4
  have h_diff : ∀ᵐ b ∂μ, ∀ t ∈ Ioi (-1 / 2 : ℝ), HasDerivAt (F · b) (F' t b) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb t ht
    have hbt : b + t ≠ 0 := by linarith [mem_Ioi.1 hb, mem_Ioi.1 ht]
    have hnum : HasDerivAt (fun x : ℝ => b * x) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have hden : HasDerivAt (fun x : ℝ => b + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add b
    have hq' := (hnum.fun_div hden hbt).mul_const (stieltjesPowerDensity q b)
    convert hq' using 1
    dsimp only [F']
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have heval : ∫ b in Ioi (1 : ℝ), F' s b = q * (1 + s) ^ (q - 1) := by
    have hcongr : ∫ b in Ioi (1 : ℝ), F' s b =
        ∫ b in Ioi (1 : ℝ), (Real.sin (Real.pi * q) / Real.pi) * ((b - 1) ^ q / (b + s) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
      have hb0 : b ≠ 0 := by linarith [mem_Ioi.1 hb]
      dsimp only [F', stieltjesPowerDensity]
      field_simp [hb0]
    rw [hcongr, integral_const_mul, integral_Ioi_power_shifted hq0 hq1 hs]
    field_simp [hsin_pos.ne', Real.pi_pos.ne']
  dsimp only [μ, F] at hres
  rw [heval] at hres
  exact hres

/-- **Lemma 4.12 (`ex:eq-stieltjes`), Lebesgue integral form:**
for `0 < q < 1` and `s ≥ 0`,
`∫ b in Ioi 1, (b * s / (b + s)) * stieltjesPowerDensity q b = (1 + s)^q - 1`. -/
theorem stieltjes_power_integral {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) :
    ∫ b in Ioi (1 : ℝ), (b * s / (b + s)) * stieltjesPowerDensity q b = (1 + s) ^ q - 1 := by
  let G : ℝ → ℝ := fun t =>
    (∫ b in Ioi (1 : ℝ), (b * t / (b + t)) * stieltjesPowerDensity q b) - ((1 + t) ^ q - 1)
  have hGderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G 0 t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 := stieltjes_power_hasDerivAt hq0 hq1 ht0
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ q - 1) (q * (1 + t) ^ (q - 1)) t := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hrp := hadd.rpow_const (p := q) (Or.inl (by linarith : (1 : ℝ) + t ≠ 0))
      simpa [mul_one, mul_comm] using hrp.sub_const 1
    simpa [G, sub_self] using h1.fun_sub h2
  have hconst : G s = G 0 := by
    have hint0 : ∫ _ in (0 : ℝ)..s, (0 : ℝ) = G s - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hGderiv t (by rw [uIcc_of_le hs] at ht; exact ht.1))
        intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint0
    linarith
  have hG0 : G 0 = 0 := by
    simp [G]
  linarith [hconst, hG0]

/-- **Lemma 4.12 (`ex:eq-stieltjes`), measure form:**
for `0 < q < 1` and `s ≥ 0`,
`∫ b, (b * s / (b + s)) ∂(stieltjesPowerMeasure q) = (1 + s)^q - 1`. -/
theorem stieltjes_power_measure {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) :
    ∫ b, (b * s / (b + s)) ∂(stieltjesPowerMeasure q) = (1 + s) ^ q - 1 := by
  rw [stieltjesPowerMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_stieltjesPowerDensity q).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ b in Ioi (1 : ℝ),
      (ENNReal.ofReal (stieltjesPowerDensity q b)).toReal • (b * s / (b + s)) =
      ∫ b in Ioi (1 : ℝ), (b * s / (b + s)) * stieltjesPowerDensity q b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
    rw [ENNReal.toReal_ofReal (stieltjesPowerDensity_nonneg hq0 hq1 hb), smul_eq_mul, mul_comm]
  rw [hcongr, stieltjes_power_integral hq0 hq1 hs]

/-! ### Step 4: Logarithmic endpoint (`Lemma 4.12`) -/

theorem integrableOn_inv_sq_Ioi : IntegrableOn (fun b : ℝ => (1 : ℝ) / b ^ 2) (Ioi 1) := by
  have hderiv : ∀ b ∈ Ioi (1 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / b ^ 2) b := by
    intro b hb
    have hb0 : b ≠ 0 := by linarith [mem_Ioi.1 hb]
    have h1 := (hasDerivAt_inv hb0).neg
    convert h1 using 1
    · ext x; simp [one_div]
    · ring
  have hcont : ContinuousWithinAt (fun x : ℝ => -(1 / x)) (Ici 1) 1 :=
    ((continuousAt_const.div continuousAt_id one_ne_zero).neg).continuousWithinAt
  have htend : Tendsto (fun x : ℝ => -(1 / x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [one_div] using h0.neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun b _ => by positivity) htend

/-- Total mass of `b⁻² db` on `(1, ∞)`: `∫ b in Ioi 1, 1 / b^2 = 1`. -/
theorem integral_Ioi_inv_sq : ∫ b in Ioi (1 : ℝ), (1 : ℝ) / b ^ 2 = 1 := by
  have hderiv : ∀ b ∈ Ici (1 : ℝ), HasDerivAt (fun x : ℝ => -(1 / x)) (1 / b ^ 2) b := by
    intro b hb
    have hb0 : b ≠ 0 := by linarith [mem_Ici.1 hb]
    have h1 := (hasDerivAt_inv hb0).neg
    convert h1 using 1
    · ext x; simp [one_div]
    · ring
  have htend : Tendsto (fun x : ℝ => -(1 / x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [one_div] using h0.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_inv_sq_Ioi htend]
  norm_num

theorem isFiniteMeasure_stieltjesLogMeasure : IsFiniteMeasure stieltjesLogMeasure := by
  refine ⟨?_⟩
  rw [stieltjesLogMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal integrableOn_inv_sq_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by positivity)).symm.trans_lt
    ENNReal.ofReal_lt_top

/-- Total mass `stieltjesLogMeasure.real univ = 1` (`Lemma 4.12`). -/
theorem stieltjesLogMeasure_real_univ : stieltjesLogMeasure.real univ = 1 := by
  rw [Measure.real, stieltjesLogMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_inv_sq_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by positivity),
    integral_Ioi_inv_sq, ENNReal.toReal_ofReal zero_le_one]

theorem ae_pos_stieltjesLogMeasure : ∀ᵐ b ∂stieltjesLogMeasure, 0 < b := by
  have hzero : stieltjesLogMeasure (Ioi (1 : ℝ))ᶜ = 0 := by
    rw [stieltjesLogMeasure, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  rw [ae_iff]
  refine measure_mono_null (fun b hb => ?_) hzero
  simp only [mem_compl_iff, mem_Ioi, not_lt]
  linarith [show ¬0 < b from hb]

/-- **Lemma 4.12, logarithmic endpoint (Lebesgue integral form):**
for `s ≥ 0`, `∫ b in Ioi 1, (b * s / (b + s)) * (1 / b^2) = log (1 + s)`. -/
theorem stieltjes_log_integral {s : ℝ} (hs : 0 ≤ s) :
    ∫ b in Ioi (1 : ℝ), (b * s / (b + s)) * (1 / b ^ 2) = Real.log (1 + s) := by
  have hderiv : ∀ b ∈ Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.log (1 + s / x)) ((b * s / (b + s)) * (1 / b ^ 2)) b := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ b := hb
    have hb0 : b ≠ 0 := by linarith
    have hbs : 0 < b + s := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + s / x) (-(s / b ^ 2)) b := by
      have hdiv := ((hasDerivAt_const b s).fun_div (hasDerivAt_id' b) hb0).const_add 1
      exact hdiv.congr_deriv (by ring)
    have harg : 1 + s / b ≠ 0 := by
      have : 0 ≤ s / b := div_nonneg hs (by linarith)
      linarith
    have hlog := (h1.log harg).neg
    convert hlog using 1
    field_simp [hb0, hbs.ne']
  have hint : IntegrableOn (fun b : ℝ => (b * s / (b + s)) * (1 / b ^ 2)) (Ioi 1) := by
    refine (integrableOn_inv_sq_Ioi.const_mul s).mono'
      ((((measurable_id.mul_const s).div (measurable_id.add_const s)).mul
        (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have hb1 : (1 : ℝ) < b := hb
    have hbs : 0 < b + s := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfrac : b * s / (b + s) ≤ s := by rw [div_le_iff₀ hbs]; nlinarith
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  have htend : Tendsto (fun x : ℝ => -Real.log (1 + s / x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv : Tendsto (fun x : ℝ => s / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h0.const_mul s
    have hadd : Tendsto (fun x : ℝ => 1 + s / x) atTop (𝓝 (1 + 0)) := hdiv.const_add 1
    rw [add_zero] at hadd
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    simpa [Real.log_one] using hlog.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

/-- **Lemma 4.12, logarithmic endpoint (measure form):**
for `s ≥ 0`, `∫ b, (b * s / (b + s)) ∂stieltjesLogMeasure = log (1 + s)`. -/
theorem stieltjes_log_measure {s : ℝ} (hs : 0 ≤ s) :
    ∫ b, (b * s / (b + s)) ∂stieltjesLogMeasure = Real.log (1 + s) := by
  have hmeas : Measurable (fun b : ℝ => ENNReal.ofReal (1 / b ^ 2)) :=
    (measurable_const.div (measurable_id.pow_const 2)).ennreal_ofReal
  rw [stieltjesLogMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ b in Ioi (1 : ℝ),
      (ENNReal.ofReal (1 / b ^ 2)).toReal • (b * s / (b + s)) =
      ∫ b in Ioi (1 : ℝ), (b * s / (b + s)) * (1 / b ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  rw [hcongr, stieltjes_log_integral hs]

/-! ### Step 5: Direct bridge to `EVIPaper.Sec4.bernstein` (Example 4.13 (b) and (c)) -/

private lemma bernstein_zero_eq_of_stieltjes {n : ℕ} (hn : n ≠ 0) {m : Measure ℝ}
    [IsFiniteMeasure m] (hm : ∀ᵐ b ∂m, 0 < b) {f : ℝ → ℝ}
    (hf : ∀ s ≥ 0, ∫ b, (b * s / (b + s)) ∂m = f s) (hf0 : f 0 = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    EVIPaper.Sec4.bernstein n 0 m c = -(c ^ (((n : ℝ) - 1) / n) * f (EVIPaper.Sec4.root n c)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [EVIPaper.Sec4.bernstein_eq hn hm 0 le_rfl, mul_zero, EVIPaper.Sec4.root_zero hn0,
      hf0, mul_zero, neg_zero]
  · have hs : 0 < EVIPaper.Sec4.root n c := EVIPaper.Sec4.root_pos hcpos
    have hpow : c ^ (((n : ℝ) - 1) / n) * EVIPaper.Sec4.root n c = c := by
      unfold EVIPaper.Sec4.root
      rw [← Real.rpow_add hcpos]
      have hexp : (((n : ℝ) - 1) / n) + 1 / n = 1 := by field_simp [hn0.ne']; ring
      rw [hexp, Real.rpow_one]
    rw [EVIPaper.Sec4.bernstein_eq hn hm 0 hcpos.le, zero_add]
    unfold EVIPaper.Sec4.bernI
    have hint : ∫ b, (b * EVIPaper.Sec4.root n c / (b + EVIPaper.Sec4.root n c)) ∂m =
        EVIPaper.Sec4.root n c * ∫ b, (b / (b + EVIPaper.Sec4.root n c)) ∂m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      ring
    have hI := hf (EVIPaper.Sec4.root n c) hs.le
    rw [hint] at hI
    calc
      -(∫ b, b / (b + EVIPaper.Sec4.root n c) ∂m) * c
        = -(∫ b, b / (b + EVIPaper.Sec4.root n c) ∂m) *
            (c ^ (((n : ℝ) - 1) / n) * EVIPaper.Sec4.root n c) := by rw [hpow]
      _ = -(c ^ (((n : ℝ) - 1) / n) *
            (EVIPaper.Sec4.root n c * ∫ b, b / (b + EVIPaper.Sec4.root n c) ∂m)) := by ring
      _ = -(c ^ (((n : ℝ) - 1) / n) * f (EVIPaper.Sec4.root n c)) := by rw [hI]

/-- **Example 4.13(b):** `bernstein n 0 stieltjesLogMeasure c = -c^((n-1)/n) * log (1 + c^(1/n))`. -/
theorem bernstein_stieltjesLogMeasure {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    EVIPaper.Sec4.bernstein n 0 stieltjesLogMeasure c =
      -(c ^ (((n : ℝ) - 1) / n) * Real.log (1 + EVIPaper.Sec4.root n c)) := by
  have := isFiniteMeasure_stieltjesLogMeasure
  exact bernstein_zero_eq_of_stieltjes hn ae_pos_stieltjesLogMeasure
    (fun s hs => stieltjes_log_measure hs) (by simp) hc

/-- **Example 4.13(c):** `bernstein n 0 (stieltjesPowerMeasure q) c = c^((n-1)/n) * (1 - (1 + c^(1/n))^q)`. -/
theorem bernstein_stieltjesPowerMeasure {n : ℕ} (hn : n ≠ 0) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 ≤ c) :
    EVIPaper.Sec4.bernstein n 0 (stieltjesPowerMeasure q) c =
      c ^ (((n : ℝ) - 1) / n) * (1 - (1 + EVIPaper.Sec4.root n c) ^ q) := by
  have := isFiniteMeasure_stieltjesPowerMeasure hq0 hq1
  rw [bernstein_zero_eq_of_stieltjes hn (ae_pos_stieltjesPowerMeasure q)
    (fun s hs => stieltjes_power_measure hq0 hq1 hs) (by simp) hc]
  ring

/-- `LMSCondition n (-2)` for Example 4.13(b) in every dimension `n ≥ 1`. -/
theorem lmsCondition_ex_bern_log {n : ℕ} (hn : n ≠ 0) :
    EVIPaper.Sec2.LMSCondition n (-2)
      (EVIPaper.Sec4.bernstein n 0 stieltjesLogMeasure) := by
  have := isFiniteMeasure_stieltjesLogMeasure
  have h := EVIPaper.Sec4.lmsCondition_bernstein hn ae_pos_stieltjesLogMeasure (0 : ℝ)
  simpa [stieltjesLogMeasure_real_univ] using h

/-- `LMSCondition n (-2 * q)` for Example 4.13(c) in every dimension `n ≥ 1`. -/
theorem lmsCondition_ex_bern_power {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    EVIPaper.Sec2.LMSCondition n (-2 * q)
      (EVIPaper.Sec4.bernstein n 0 (stieltjesPowerMeasure q)) := by
  have := isFiniteMeasure_stieltjesPowerMeasure hq0 hq1
  have h := EVIPaper.Sec4.lmsCondition_bernstein hn (ae_pos_stieltjesPowerMeasure q) (0 : ℝ)
  simpa [stieltjesPowerMeasure_real_univ hq0 hq1] using h

end EVIPaper.Sec4.Stieltjes
