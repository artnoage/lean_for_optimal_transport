module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.DensityBoundBands
public import EVIPaper.Found.E.DensityBoundSplice

/-! Author: codex. Strict HK improvements on separated low and high density bands.
Mixing the two targets permits exactly balanced transfers of arbitrarily small size. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Filter Set PhysicalCone
open scoped ENNReal NNReal Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Convex mixing in the target retains the strict HK improvement of any component
with positive weight when the other component costs at most the original distance. -/
theorem hkDistance_mix_lt {μ ν A B : FiniteMeasure X} {p q : ℝ≥0} (hp : 0 < p)
    (hpq : p + q = 1) (hA : hkDistance ⟨μ⟩ ⟨A⟩ < hkDistance ⟨μ⟩ ⟨ν⟩)
    (hB : hkDistance ⟨μ⟩ ⟨B⟩ ≤ hkDistance ⟨μ⟩ ⟨ν⟩) :
    hkDistance ⟨μ⟩ ⟨p • A + q • B⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  have h := hkDistance_sq_add_le ⟨p • μ⟩ ⟨p • A⟩ ⟨q • μ⟩ ⟨q • B⟩
  dsimp only at h
  rw [← add_smul, hpq, one_smul, hkDistance_sq_smul_both, hkDistance_sq_smul_both] at h
  apply (sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp
  apply h.trans_lt
  have ha := mul_lt_mul_of_pos_left ((sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mpr hA)
    (show (0 : ℝ) < p from hp)
  have hb := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mpr hB)
    q.coe_nonneg
  apply (add_lt_add_of_lt_of_le ha hb).trans_eq
  rw [← add_mul, ← NNReal.coe_add, hpq, NNReal.coe_one, one_mul]

private theorem sqrt_mul_lt_left {u v : ℝ≥0} (h : v < u) :
    Real.sqrt ((u : ℝ) * v) < u := by
  have hu : 0 < (u : ℝ) := v.coe_nonneg.trans_lt h
  have hmul := mul_lt_mul_of_pos_left (show (v : ℝ) < u from h) hu
  exact (Real.sqrt_lt' hu).mpr (by nlinarith only [hmul])

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Multiplying a measure by a nonnegative weight at most one produces a submeasure. -/
theorem measure_smul_le_self_of_le_one (θ : Measure X) {s : ℝ≥0} (hs : s ≤ 1) : s • θ ≤ θ := by
  intro D
  change (s : ℝ≥0∞) * θ D ≤ θ D
  calc
    _ ≤ (1 : ℝ≥0∞) * θ D := by gcongr; exact_mod_cast hs
    _ = _ := one_mul _

variable {μ ν : FiniteMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
  {f : X → ℝ}

/-- On a low band with a net mass deficit, adding a positive fraction of its source
strictly improves HK. The added measure is dominated by the source restricted to the band. -/
theorem AdmissiblePlan.exists_closer_add_on_low_band (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩) (o : X) (hf : Measurable f)
    (hdown : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      f (baseWithDefault o z.2) ≤ f (baseWithDefault o z.1))
    (c : ℝ) (hdef : ν.toMeasure.real {x | f x ≤ c} < μ.toMeasure.real {x | f x ≤ c}) :
    ∃ α : FiniteMeasure X, 0 < α.mass ∧ α.toMeasure ≤ μ.toMeasure.restrict {x | f x ≤ c} ∧
      hkDistance ⟨μ⟩ ⟨ν + α⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  let D := {x | f x ≤ c}
  have hD : MeasurableSet D := measurableSet_le hf measurable_const
  let S := {z : PhysicalCone X × PhysicalCone X | 0 < radius z.1 ∧ baseWithDefault o z.1 ∈ D}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_radius.comp measurable_fst)).inter
      (((LogEntropyTransport.measurable_baseWithDefault o).comp measurable_fst) hD)
  have ha := (homogeneousMarginalAt_restrict_on_band (P := P) o 0 hS hD).2
    (ae_of_all _ fun _ hr ↦ ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hr, hz⟩⟩)
  have hb := (homogeneousMarginalAt_restrict_on_band (P := P) o 1 hS hD).1 (by
    filter_upwards [hdown] with z hz hr hs
    exact (hz hs.1 hr).trans hs.2)
  obtain ⟨a, b, ar, br, hμ, hν, hcut, _, _, _, _, _, hs⟩ := hP.split_halfOptimal hopt hS
  rw [hcut.1, hP.1] at ha
  rw [hcut.2, hP.2] at hb
  have hba : b.mass < a.mass := by
    change b.toMeasure.real univ < a.toMeasure.real univ
    rw [ha, measureReal_restrict_apply_univ]
    have hle : b.toMeasure.real univ ≤ (ν.toMeasure.restrict D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hb univ)
    rw [measureReal_restrict_apply_univ] at hle
    exact hle.trans_lt hdef
  have hgain := eventually_price_lt_gain_add_source_of_split hμ hν hs 1 (p := 0)
    (by norm_num only [NNReal.coe_one, add_zero, mul_one, one_pow, one_mul,
      show (2 : ℝ) - 1 = 1 by norm_num]; exact sqrt_mul_lt_left hba)
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨t, hcost, ht⟩ := (hgain.and (self_mem_nhdsWithin (s := Iio (1 : ℝ≥0)))).exists
  have ht₂ : t ^ 2 < 1 := pow_lt_one₀ zero_le ht (by decide)
  let s : ℝ≥0 := 1 - t ^ 2
  have hs₀ : 0 < s := tsub_pos_of_lt ht₂
  have hs₁ : s ≤ 1 := tsub_le_self
  have hmass : 0 < (s • a).mass := by
    simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul]
    exact mul_pos hs₀ (zero_le.trans_lt hba)
  refine ⟨s • a, hmass, ?_, ?_⟩
  · change s • a.toMeasure ≤ μ.toMeasure.restrict D
    rw [← ha]
    exact measure_smul_le_self_of_le_one _ hs₁
  · apply (sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp
    simpa only [one_pow, mul_one, zero_mul, sub_pos] using hcost

/-- On a high band with a net mass surplus, removing a positive part of the target
strictly improves HK. The removed measure is dominated by the target on the band. -/
theorem AdmissiblePlan.exists_closer_remove_on_high_band (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩) (o : X) (hf : Measurable f)
    (hdown : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      f (baseWithDefault o z.2) ≤ f (baseWithDefault o z.1))
    (c : ℝ) (hexc : μ.toMeasure.real {x | c ≤ f x} < ν.toMeasure.real {x | c ≤ f x}) :
    ∃ β H : FiniteMeasure X, 0 < β.mass ∧ β.toMeasure ≤ ν.toMeasure.restrict {x | c ≤ f x} ∧
      H + β = ν ∧ hkDistance ⟨μ⟩ ⟨H⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  let D := {x | c ≤ f x}
  have hD : MeasurableSet D := measurableSet_le measurable_const hf
  let S := {z : PhysicalCone X × PhysicalCone X | 0 < radius z.2 ∧ baseWithDefault o z.2 ∈ D}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_radius.comp measurable_snd)).inter
      (((LogEntropyTransport.measurable_baseWithDefault o).comp measurable_snd) hD)
  have hb := (homogeneousMarginalAt_restrict_on_band (P := P) o 1 hS hD).2
    (ae_of_all _ fun _ hr ↦ ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hr, hz⟩⟩)
  have ha := (homogeneousMarginalAt_restrict_on_band (P := P) o 0 hS hD).1 (by
    filter_upwards [hdown] with z hz hr hs
    exact hs.2.trans (hz hr hs.1))
  obtain ⟨a, b, ar, br, hμ, hν, hcut, _, _, _, _, _, hs⟩ := hP.split_halfOptimal hopt hS
  rw [hcut.1, hP.1] at ha
  rw [hcut.2, hP.2] at hb
  have hab : a.mass < b.mass := by
    change a.toMeasure.real univ < b.toMeasure.real univ
    rw [hb, measureReal_restrict_apply_univ]
    have hle : a.toMeasure.real univ ≤ (μ.toMeasure.restrict D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (ha univ)
    rw [measureReal_restrict_apply_univ] at hle
    exact hle.trans_lt hexc
  have hgain := eventually_price_lt_gain_shrink_target_of_split hμ hs (p := 0)
    (by simpa [mul_comm] using sqrt_mul_lt_left hab)
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨t, hcost, ht⟩ := (hgain.and (self_mem_nhdsWithin (s := Iio (1 : ℝ≥0)))).exists
  have ht₂ : t ^ 2 < 1 := pow_lt_one₀ zero_le ht (by decide)
  let s : ℝ≥0 := 1 - t ^ 2
  have hs₀ : 0 < s := tsub_pos_of_lt ht₂
  have hs₁ : s ≤ 1 := tsub_le_self
  have hmass : 0 < (s • b).mass := by
    simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul]
    exact mul_pos hs₀ (zero_le.trans_lt hab)
  refine ⟨s • b, br + t ^ 2 • b, hmass, ?_, ?_, ?_⟩
  · change s • b.toMeasure ≤ ν.toMeasure.restrict D
    rw [← hb]
    exact measure_smul_le_self_of_le_one _ hs₁
  · rw [add_assoc, ← add_smul, add_comm (t ^ 2), tsub_add_cancel_of_le ht₂.le, one_smul, hν]
  · apply (sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp
    simpa only [neg_zero, zero_mul, sub_pos] using hcost

/-- Two opposite strict improvements can be mixed to give an equal-mass direction.
The mixing weights are bounded by one, retaining the two domination estimates. -/
theorem exists_balanced_closer_mix {α β H : FiniteMeasure X}
    (hα : 0 < α.mass) (hβ : 0 < β.mass) (hH : H + β = ν)
    (hlow : hkDistance ⟨μ⟩ ⟨ν + α⟩ < hkDistance ⟨μ⟩ ⟨ν⟩)
    (hhigh : hkDistance ⟨μ⟩ ⟨H⟩ < hkDistance ⟨μ⟩ ⟨ν⟩) :
    ∃ (p q : ℝ≥0) (ζ : FiniteMeasure X), p ≤ 1 ∧ q ≤ 1 ∧
      (p • α).mass = (q • β).mass ∧ ζ + q • β = ν + p • α ∧
      hkDistance ⟨μ⟩ ⟨ζ⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  let d := α.mass + β.mass
  have hd : 0 < d := add_pos hα hβ
  let p := β.mass / d
  let q := α.mass / d
  have hpq : p + q = 1 := by
    rw [← add_div, add_comm]; exact div_self hd.ne'
  have hpeq : p ≤ 1 := hpq ▸ le_self_add
  have hqeq : q ≤ 1 := hpq ▸ le_add_self
  refine ⟨p, q, p • (ν + α) + q • H, hpeq, hqeq, ?_, ?_,
    hkDistance_mix_lt (div_pos hβ hd) hpq hlow hhigh.le⟩
  · simp only [FiniteMeasure.mass, FiniteMeasure.smul_apply, smul_eq_mul]
    change β.mass / d * α.mass = α.mass / d * β.mass
    ring
  · rw [add_assoc, ← smul_add, hH, smul_add, add_right_comm, ← add_smul, hpq, one_smul]

end EVIPaper
