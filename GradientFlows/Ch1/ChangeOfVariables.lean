module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Change of variables along a monotone absolutely continuous map

Provides `lintegral_comp_monotone_ac`, the 1-dimensional change of variables formula (AGS (1.2.8),
p. 28) for a non-decreasing absolutely continuous map `σ` on `[a, b]` and any Borel measurable
`h : ℝ → [0, +∞]`:
`∫⁻ r in Ioc (σ a) (σ b), h r = ∫⁻ τ in Ioc a b, h (σ τ) * ENNReal.ofReal (deriv σ τ)`.

Unlike Mathlib's `integral_comp_mul_deriv*`, this does not require differentiability at every
point of `[a, b]`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- On `(a, b)`, the derivative of a monotone function on `[a, b]` is nonnegative everywhere. -/
private theorem deriv_nonneg_of_monotoneOn_Icc {σ : ℝ → ℝ} {a b : ℝ}
    (hσ : MonotoneOn σ (Icc a b)) {τ : ℝ} (hτ : τ ∈ Ioo a b) : 0 ≤ deriv σ τ := by
  by_cases hd : DifferentiableAt ℝ σ τ
  · refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hτ)] with s hs hsI
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hσ (Ioo_subset_Icc_self hsI)
        (Ioo_subset_Icc_self hτ) hlt.le)) (sub_nonpos.2 hlt.le)
    · exact div_nonneg (sub_nonneg.2 (hσ (Ioo_subset_Icc_self hτ)
        (Ioo_subset_Icc_self hsI) hgt.le)) (sub_nonneg.2 hgt.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- **Change of variables along a monotone absolutely continuous map (AGS (1.2.8), p. 28).**
For `a ≤ b`, `σ` monotone and absolutely continuous on `[a, b]`, and Borel measurable
`h : ℝ → [0, +∞]`:
`∫⁻ r in Ioc (σ a) (σ b), h r = ∫⁻ τ in Ioc a b, h (σ τ) * ENNReal.ofReal (deriv σ τ)`. -/
theorem lintegral_comp_monotone_ac {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hσ : MonotoneOn σ (Icc a b)) (hac : AbsolutelyContinuousOnInterval σ a b)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ r in Ioc (σ a) (σ b), h r =
      ∫⁻ τ in Ioc a b, h (σ τ) * ENNReal.ofReal (deriv σ τ) := by
  -- Clamp `σ` outside `[a, b]` so the map is globally continuous (hence measurable).
  let clamp : ℝ → ℝ := fun t => max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a b := fun t =>
    ⟨le_max_left a _, max_le hab (min_le_left b t)⟩
  have hclamp_eq : ∀ {t : ℝ}, t ∈ Icc a b → clamp t = t := fun ht => by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let σ' : ℝ → ℝ := fun t => σ (clamp t)
  have hσ_cont : ContinuousOn σ (Icc a b) := by
    have := hac.continuousOn
    rwa [uIcc_of_le hab] at this
  have hσ'_cont : Continuous σ' :=
    hσ_cont.comp_continuous hclamp_cont hclamp_mem
  have hσ'_meas : Measurable σ' := hσ'_cont.measurable
  -- Define the weighted measure `ν` on `Ioc a b` with density `(deriv σ)⁺`.
  let d : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (deriv σ τ)
  have hd_meas : Measurable d := ENNReal.measurable_ofReal.comp (measurable_deriv σ)
  let ν : Measure ℝ := (volume.restrict (Ioc a b)).withDensity d
  -- For any `t ∈ [a, b]`, `∫⁻ τ in Ioc a t, d τ = ofReal (σ t - σ a)`.
  have h_lintegral_Ioc : ∀ {t : ℝ}, a ≤ t → t ≤ b →
      ∫⁻ τ in Ioc a t, d τ = ENNReal.ofReal (σ t - σ a) := by
    intro t hat htb
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le hat, uIcc_of_le hab]
      exact Icc_subset_Icc_right htb
    have hac_sub : AbsolutelyContinuousOnInterval σ a t := hac.mono hsub
    have hint : IntegrableOn (deriv σ) (Ioc a t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hac_sub.intervalIntegrable_deriv
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a t)] deriv σ := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ τ : ℝ, τ ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with τ hτt hτ
      have hτ_oo : τ ∈ Ioo a b :=
        ⟨hτ.1, lt_of_lt_of_le (lt_of_le_of_ne hτ.2 hτt) htb⟩
      exact deriv_nonneg_of_monotoneOn_Icc hσ hτ_oo
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hat,
      hac_sub.integral_deriv_eq_sub]
  -- Compare CDFs `(ν.map σ') (Iic r) = (volume.restrict (Ioc (σ a) (σ b))) (Iic r)` for every `r`.
  have hcdf : ∀ r : ℝ, (volume.restrict (Ioc (σ a) (σ b))) (Iic r) = (ν.map σ') (Iic r) := by
    intro r
    rw [Measure.map_apply hσ'_meas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      withDensity_apply d (hσ'_meas measurableSet_Iic),
      Measure.restrict_restrict (hσ'_meas measurableSet_Iic)]
    have hσab : σ a ≤ σ b := hσ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    rcases lt_or_ge r (σ a) with hr_lt | hr_ge
    · -- `r < σ a`: both intersections are empty.
      have hL : Iic r ∩ Ioc (σ a) (σ b) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, _⟩; linarith
      have hR : σ' ⁻¹' Iic r ∩ Ioc a b = ∅ := by
        ext τ; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
          iff_false]
        intro ⟨h1, hτ⟩
        have hτI : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
        have hσ'τ : σ' τ = σ τ := by simp [σ', hclamp_eq hτI]
        rw [hσ'τ] at h1
        have := hσ (left_mem_Icc.2 hab) hτI hτI.1
        linarith
      rw [hL, hR, measure_empty, setLIntegral_empty]
    · rcases le_or_gt (σ b) r with hr_top | hr_mid
      · -- `σ b ≤ r`: both intersections are the full intervals.
        have hL : Iic r ∩ Ioc (σ a) (σ b) = Ioc (σ a) (σ b) :=
          inter_eq_right.2 fun x hx => hx.2.trans hr_top
        have hR : σ' ⁻¹' Iic r ∩ Ioc a b = Ioc a b := by
          refine inter_eq_right.2 fun τ hτ => ?_
          have hτI : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
          have hσ'τ : σ' τ = σ τ := by simp [σ', hclamp_eq hτI]
          show σ' τ ≤ r
          rw [hσ'τ]
          exact (hσ hτI (right_mem_Icc.2 hab) hτI.2).trans hr_top
        rw [hL, hR, Real.volume_Ioc, h_lintegral_Ioc hab le_rfl]
      · -- `σ a ≤ r < σ b`: let `t = sup {τ ∈ [a, b] | σ τ ≤ r}`.
        let S : Set ℝ := {τ ∈ Icc a b | σ τ ≤ r}
        have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.2 hab, hr_ge⟩
        have hS_bdd : BddAbove S := ⟨b, fun _ hx => hx.1.2⟩
        have hS_closed : IsClosed S := by
          have heq : S = Icc a b ∩ σ' ⁻¹' Iic r := by
            ext τ
            simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
            constructor
            · rintro ⟨hτ, hle⟩
              exact ⟨hτ, by simpa [σ', hclamp_eq hτ] using hle⟩
            · rintro ⟨hτ, hle⟩
              exact ⟨hτ, by simpa [σ', hclamp_eq hτ] using hle⟩
          rw [heq]
          exact isClosed_Icc.inter (isClosed_Iic.preimage hσ'_cont)
        set t : ℝ := sSup S
        have ht_mem : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        have hat : a ≤ t := ht_mem.1.1
        have htb : t ≤ b := ht_mem.1.2
        have hσt_eq : σ t = r := by
          refine le_antisymm ht_mem.2 ?_
          by_contra hlt
          push Not at hlt
          have htb_lt : t < b := lt_of_le_of_ne htb (fun heq => by rw [heq] at hlt; linarith)
          have hcont_t : ContinuousWithinAt σ (Icc a b) t := hσ_cont t ht_mem.1
          have hev : ∀ᶠ x in 𝓝[Icc a b] t, σ x < r :=
            hcont_t.eventually (Iio_mem_nhds hlt)
          rw [eventually_nhdsWithin_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
          set x : ℝ := min b (t + δ / 2)
          have htx : t < x := lt_min htb_lt (by linarith)
          have hxI : x ∈ Icc a b := ⟨hat.trans htx.le, min_le_left _ _⟩
          have hxdist : dist x t < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 htx)]
            have : x ≤ t + δ / 2 := min_le_right _ _
            linarith
          have hxS : x ∈ S := ⟨hxI, (hball hxdist hxI).le⟩
          exact not_le.2 htx (le_csSup hS_bdd hxS)
        have hL : Iic r ∩ Ioc (σ a) (σ b) = Ioc (σ a) r := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hr_mid.le⟩⟩
        have hR : σ' ⁻¹' Iic r ∩ Ioc a b = Ioc a t := by
          ext τ
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
          constructor
          · rintro ⟨h1, hτ⟩
            have hτI : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
            have hσ'τ : σ' τ = σ τ := by simp [σ', hclamp_eq hτI]
            rw [hσ'τ] at h1
            exact ⟨hτ.1, le_csSup hS_bdd ⟨hτI, h1⟩⟩
          · intro ⟨haτ, hτt⟩
            have hτI : τ ∈ Icc a b := ⟨haτ.le, hτt.trans htb⟩
            have hσ'τ : σ' τ = σ τ := by simp [σ', hclamp_eq hτI]
            refine ⟨?_, haτ, hτt.trans htb⟩
            rw [hσ'τ, ← hσt_eq]
            exact hσ hτI ht_mem.1 hτt
        rw [hL, hR, Real.volume_Ioc, h_lintegral_Ioc hat htb, hσt_eq]
  -- Both measures are finite, so agreement on `Iic` implies agreement on `Ioc`, hence equality.
  have hfin_L : ∀ r : ℝ, (volume.restrict (Ioc (σ a) (σ b))) (Iic r) ≠ ⊤ := fun r => by
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ (Iic r)))
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmap_eq : volume.restrict (Ioc (σ a) (σ b)) = ν.map σ' := by
    refine Measure.ext_of_Ioc _ _ fun c d' hcd => ?_
    have hdiff : Ioc c d' = Iic d' \ Iic c := by
      ext x; simp [mem_Ioc]
    rw [hdiff, measure_sdiff (Iic_subset_Iic.2 hcd.le) measurableSet_Iic.nullMeasurableSet (hfin_L c),
      measure_sdiff (Iic_subset_Iic.2 hcd.le) measurableSet_Iic.nullMeasurableSet
        (hcdf c ▸ hfin_L c),
      hcdf d', hcdf c]
  rw [hmap_eq, lintegral_map hh hσ'_meas]
  change ∫⁻ τ, (h ∘ σ') τ ∂((volume.restrict (Ioc a b)).withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas (hh.comp hσ'_meas)]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
  have hσ'τ : σ' τ = σ τ := by simp [σ', hclamp_eq (Ioc_subset_Icc_self hτ)]
  simp only [Pi.mul_apply, Function.comp_apply, hσ'τ, mul_comm, d]

end GradientFlows
