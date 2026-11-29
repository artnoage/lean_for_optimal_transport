/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec6.ProperMinimiser
import EVIPaper.Inst.Sec7.SharpFarCut
import EVIPaper.Inst.Sec8.PowerEnergy

/-! codex. The strict HK step threshold, zero spherical slope oscillation on an
infinite-volume base, and equality in the power step restriction. -/

namespace UnboundedMinimiserChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec6 EVIPaper.Sec7 EVIPaper.Sec8 MeasureTheory Set
open scoped ENNReal NNReal

private theorem neg_density : IsEnergyDensity (fun r : ℝ ↦ -r) :=
  ⟨⟨convex_Ici _, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul, mul_neg]⟩,
    neg_zero, continuous_neg.continuousWithinAt⟩

private theorem neg_zero_slope : ((-1 : ℝ) : EReal) ≤ slopeZero (fun r : ℝ ↦ -r) := by
  apply le_iInf
  intro r
  have hr : 0 < (r : ℝ) := r.property
  simp [neg_div, div_self hr.ne']

private theorem neg_recession : slopeInf (fun r : ℝ ↦ -r) ≤ ((-1 : ℝ) : EReal) := by
  apply iSup_le
  intro r
  have hr : 0 < (r : ℝ) := r.property
  simp [neg_div, div_self hr.ne']

private noncomputable abbrev negativeEnergy (μ : HKMeasure ℝ) : EReal :=
  relaxedEnergy _ neg_density volume μ
    (energyNegative_ne_top_of_le_slopeZero _ neg_density.map_zero volume μ neg_zero_slope)

private theorem negativeEnergy_eq (μ : HKMeasure ℝ) :
    negativeEnergy μ = ((-((μ.toFiniteMeasure : Measure ℝ) univ).toReal : ℝ) : EReal) := by
  apply le_antisymm
  · simpa only [neg_one_mul] using relaxedEnergy_mass_upper neg_density volume μ neg_recession _
  · simpa only [neg_one_mul] using relaxedEnergy_mass_lower neg_density volume μ _ neg_zero_slope

/-- Below the threshold Lemma 6.6 applies with Lebesgue reference on the entire line. -/
example (μ : HKMeasure ℝ) : ∃ ν, IsMMStep negativeEnergy (1 / 4) μ ν := by
  exact hk_minimiser_measure volume (fun x r ↦ (isCompact_closedBall x r).measure_lt_top.ne)
    neg_density neg_zero_slope (by norm_num) (by norm_num) μ

/-- At equality, the objective for density integrand E(r)=-r tends to minus infinity
along the ray of a unit source. Thus the strict threshold cannot in general be closed. -/
theorem critical_HK_step_fails (μ : HKMeasure ℝ)
    (hm : ((μ.toFiniteMeasure : Measure ℝ) univ).toReal = 1) :
    ¬ ∃ ν, IsMMStep negativeEnergy (1 / 2) μ ν := by
  rintro ⟨ν, hν⟩
  let J (w : HKMeasure ℝ) := -((w.toFiniteMeasure : Measure ℝ) univ).toReal + dist μ w ^ 2
  have heq (w : HKMeasure ℝ) : mmFunctional negativeEnergy (1 / 2) μ w = (J w : EReal) := by
    rw [mmFunctional, negativeEnergy_eq, ← EReal.coe_add]
    norm_num [J]
  have hray (r : ℝ≥0) : J (μ.scaleRadius r) = 1 - 2 * (r : ℝ) := by
    have hd := hkDistance_sq_scaleRadius μ μ 1 r
    simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, hkDistance_self, hm] at hd
    dsimp only [J]
    rw [HKMeasure.dist_eq_hkDistance, hd, HKMeasure.scaleRadius_mass, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_pow, hm]
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt (1 - J ν)
  have h := hν (μ.scaleRadius (n : ℝ≥0))
  rw [heq, heq, EReal.coe_le_coe_iff, hray, NNReal.coe_natCast] at h
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- On the sphere the same integrand has zero slope oscillation, for every positive step. -/
example (μ : SHKMeasure ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ν, IsMMStep (fun w : SHKMeasure ℝ ↦ negativeEnergy w.toHKMeasure) τ μ ν := by
  exact shk_minimiser_measure volume (fun x r ↦ (isCompact_closedBall x r).measure_lt_top.ne)
    neg_density neg_zero_slope neg_recession hτ (by norm_num) μ

private noncomputable def source : SHKMeasure ℝ := ⟨⟨Measure.dirac (0 : ℝ), inferInstance⟩⟩

example : ¬ ∃ ν, IsMMStep negativeEnergy (1 / 2) source.toHKMeasure ν :=
  critical_HK_step_fails _ (by change ((Measure.dirac (0 : ℝ)) univ).toReal = 1; simp)

private theorem weights (_ : Unit) : (0 : ℝ) ≤ 1 := zero_le_one
private theorem powers (_ : Unit) : (1 : ℝ) ≤ 2 := by norm_num
private theorem superlinear (_ : Unit) : (1 : ℝ) < 2 := by norm_num

/-- A unit atom has infinite quadratic energy for Lebesgue reference. Its HK step on
the whole real line still attains a finite minimum. -/
example :
    let φ := powerRelaxedEnergy (volume : Measure ℝ) weights powers
    φ source.toHKMeasure = ⊤ ∧
      ∃ μ ∈ dom φ, IsMMStep φ 1 source.toHKMeasure μ := by
  intro φ
  have hinfinite : φ source.toHKMeasure = ⊤ := by
    by_contra hn
    have hdom : source.toHKMeasure ∈ dom φ := lt_top_iff_ne_top.mpr hn
    have hac := ((powerRelaxedEnergy_mem_dom_iff_memLp (volume : Measure ℝ) weights powers
      (P := 2) (by norm_num) (fun _ ↦ le_rfl) ⟨(), by norm_num, rfl⟩ _).mp hdom).1
    have hnull := hac (s := ({0} : Set ℝ)) (by simp)
    change (Measure.dirac (0 : ℝ)) {0} = 0 at hnull
    simp at hnull
  have he : ((0 : ℝ) : EReal) ≤ slopeZero (powerE (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))) :=
    (slopeZero_powerE weights superlinear).ge
  have hE := isEnergyDensity_powerE weights powers
  obtain ⟨μ, hμ⟩ := hk_minimiser_measure volume
    (fun x r ↦ (isCompact_closedBall x r).measure_lt_top.ne) hE he (τ := 1)
    (by norm_num) (by norm_num) source.toHKMeasure
  exact ⟨hinfinite, μ, hk_minimiser_measure_mem_dom volume hE he hμ, hμ⟩

private noncomputable abbrev quadratic : SHKMeasure ℝ → EReal :=
  powerRelaxedEnergy (Measure.dirac (0 : ℝ)) weights powers ∘ SHKMeasure.toHKMeasure

private theorem quadratic_energy_source : quadratic source = 1 := by
  let m := Measure.dirac (0 : ℝ)
  have hd : ∀ᵐ x ∂m, measureDensity source.toHKMeasure m x = 1 := by
    filter_upwards [Measure.rnDeriv_self m] with x hx
    change (m.rnDeriv m x).toReal = 1
    simp [hx]
  have he := powerGrowth_energy_eq_integral m weights superlinear (μ := source) (M := 1)
    Measure.AbsolutelyContinuous.rfl (hd.mono fun _ hx ↦ hx.le)
  change powerGrowthEnergy m weights superlinear source = 1
  rw [he]
  have hi : (∫ x, powerE (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ))
      (measureDensity source.toHKMeasure m x) ∂m) = 1 := calc
    _ = ∫ _x, (1 : ℝ) ∂m := integral_congr_ae (hd.mono fun _ hx ↦ by simp [hx, powerE])
    _ = 1 := by simp [m]
  simp [hi]

/-- With quadratic energy one, τ=1/256 attains equality and permits an infinite exact scheme. -/
example : ∃ U : ℕ → SHKMeasure ℝ, U 0 = source ∧ IsMMScheme quadratic (1 / 256) U := by
  have hm : source ∈ dom quadratic := by
    change quadratic source < ⊤
    rw [quadratic_energy_source]
    exact EReal.coe_lt_top (1 : ℝ)
  have hs : (2 : ℝ) ^ ((2 : ℝ) + 6) * (1 / 256) * (quadratic source).toReal = 1 := by
    rw [quadratic_energy_source]
    norm_num
  exact (sub_resolvent_measure (Measure.dirac (0 : ℝ)) weights powers
    ⟨(), by norm_num, by norm_num⟩ (fun _ ↦ le_rfl) (fun _ _ ↦ measure_ne_top _ _) source hm
    (by norm_num) hs.le).2.2.2

#print axioms critical_HK_step_fails

end UnboundedMinimiserChecks
