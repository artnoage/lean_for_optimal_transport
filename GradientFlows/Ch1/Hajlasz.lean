module

/- Written by codex. -/

public import GradientFlows.Ch1.MetricDerivative

/-!
# An integral criterion for absolute continuity

For Lemma 1.2.6 of Ambrosio–Gigli–Savaré, second edition (2008), p. 29, we integrate
translated increments on an interval and differentiate the primitives at its two endpoints.
The resulting bound on a conull set gives a representative by Lipschitz extension.
-/

@[expose] public section

namespace GradientFlows

open Set Filter MeasureTheory Function
open scoped Topology ENNReal Interval

/-- Integrating one translation of the two-point bound controls the difference of the
forward averages at the endpoints. -/
private theorem forward_averages_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    (hbound : ∀ᵐ x, x ∈ Ioc a b → |f (x + h) - f x| ≤ (g (x + h) + g x) * h) :
    |(∫ r in b..b + h, f r) / h - (∫ r in a..a + h, f r) / h| ≤
      (∫ r in a + h..b + h, g r) + ∫ r in a..b, g r := by
  have he := intervalIntegral.norm_integral_le_of_norm_le (f := fun x ↦ f (x + h) - f x)
    (g := fun x ↦ (g (x + h) + g x) * h)
    hab (by simpa only [Real.norm_eq_abs] using hbound)
    (((hg.comp_add_right h).add hg).mul_const h).intervalIntegrable
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hf.comp_add_right h).intervalIntegrable
    hf.intervalIntegrable, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' hf.intervalIntegrable
      hf.intervalIntegrable hf.intervalIntegrable, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hg.comp_add_right h).intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_comp_add_right] at he
  rwa [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]

/-- At two Lebesgue differentiation points the integrated control holds with constant two. -/
private theorem increment_le_of_primitive_deriv {f g : ℝ → ℝ} {I S : Set ℝ}
    (ho : IsOpen I) (hI : I.OrdConnected) (hf : Integrable f) (hg : Integrable g)
    (hS : ∀ᵐ x, x ∈ I → x ∈ S)
    (hfg : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ (g x + g y) * |x - y|)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hfa : HasDerivAt (fun t ↦ ∫ r in a..t, f r) (f a) a)
    (hfb : HasDerivAt (fun t ↦ ∫ r in b..t, f r) (f b) b) :
    |f b - f a| ≤ 2 * ∫ r in a..b, g r := by
  have havg (x : ℝ) (hx : HasDerivAt (fun t ↦ ∫ r in x..t, f r) (f x) x) :
      Tendsto (fun h ↦ (∫ r in x..x + h, f r) / h) (𝓝[>] 0) (𝓝 (f x)) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hx).mono_left (nhdsGT_le_nhdsNE 0)
  let G (t : ℝ) := ∫ r in 0..t, g r
  have hGc : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ ↦ hg.intervalIntegrable) 0
  have hshift (x : ℝ) : Tendsto (fun h ↦ G (x + h)) (𝓝[>] 0) (𝓝 (G x)) := by
    have hc : Continuous (fun h : ℝ ↦ G (x + h)) := hGc.comp (continuous_const.add continuous_id)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hshift b).sub (hshift a)).add
    (tendsto_const_nhds (x := ∫ r in a..b, g r))
  simp only [G, intervalIntegral.integral_interval_sub_left hg.intervalIntegrable
    hg.intervalIntegrable, ← two_mul] at hlim
  apply le_of_tendsto_of_tendsto ((havg b hfb).sub (havg a hfa)).abs hlim
  have hb' : ∀ᶠ h in 𝓝[>] (0 : ℝ), b + h ∈ I := by
    apply nhdsWithin_le_nhds
    have hc : Continuous (fun h : ℝ ↦ b + h) := continuous_const.add continuous_id
    exact (hc.tendsto 0).eventually (ho.mem_nhds (by simpa using hb))
  filter_upwards [self_mem_nhdsWithin, hb'] with h hh hbh
  refine forward_averages_le hf hg hab hh ?_
  have htrans := (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hS, htrans.eventually hS] with x hx hxh hxint
  have hxI : x ∈ I := hI.out ha hb ⟨hxint.1.le, hxint.2⟩
  have hxhI : x + h ∈ I := hI.out ha hbh
    ⟨hxint.1.le.trans (le_add_of_nonneg_right (show 0 < h from hh).le), by linarith [hxint.2]⟩
  simpa [abs_of_pos (show 0 < h from hh)] using hfg _ (hxh hxhI) _ (hx hxI)

/-- A bound on distances through a real coordinate lets the data factor through a Lipschitz
function on the whole real line, even when that coordinate has constant intervals. -/
private theorem exists_lipschitz_factor {S : Set ℝ} {f G : ℝ → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ 2 * dist (G x) (G y)) :
    ∃ k : ℝ → ℝ, LipschitzWith 2 k ∧ ∀ x ∈ S, k (G x) = f x := by
  let q : S → ℝ := fun x ↦ G x
  let v : S → ℝ := fun x ↦ f x
  have hv : v.FactorsThrough q := by
    intro x y heq
    have hh := h x x.2 y y.2
    change G x = G y at heq
    simpa [heq] using hh
  let k := Function.extend q v 0
  have hk (x : S) : k (q x) = v x := hv.extend_apply _ _
  have hlip : LipschitzOnWith 2 k (range q) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simpa [hk, q, v] using h x x.2 y y.2
  obtain ⟨k', hk', hsame⟩ := hlip.extend_real
  exact ⟨k', hk', fun x hx ↦ (hsame (mem_range_self (⟨x, hx⟩ : S))).symm.trans (hk ⟨x, hx⟩)⟩

/-- **AGS Lemma 1.2.6** (second edition, p. 29). A two-point estimate off one null set gives
an absolutely continuous representative and the sharp factor two in the derivative estimate.
The increment estimate holds at every pair of ordered points in the interval. -/
theorem exists_ac_rep_of_hajlasz {I S : Set ℝ} (ho : IsOpen I) (hI : I.OrdConnected)
    {f g : ℝ → ℝ} (hf : IntegrableOn f I) (hg : IntegrableOn g I)
    (hg₀ : ∀ᵐ x ∂volume.restrict I, 0 ≤ g x) (hSI : S ⊆ I)
    (hS : ∀ᵐ x ∂volume.restrict I, x ∈ S)
    (hfg : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ (g x + g y) * |x - y|) :
    ∃ u : ℝ → ℝ, u =ᵐ[volume.restrict I] f ∧
      (∀ a ∈ I, ∀ b ∈ I, a ≤ b → |u b - u a| ≤ 2 * ∫ r in a..b, g r) ∧
      (∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval u a b) ∧
      ∀ᵐ x ∂volume.restrict I, |deriv u x| ≤ 2 * g x := by
  let F := I.indicator f
  let w := I.indicator g
  let G (t : ℝ) := ∫ r in 0..t, w r
  have hF : Integrable F := hf.integrable_indicator ho.measurableSet
  have hw : Integrable w := hg.integrable_indicator ho.measurableSet
  have hw₀ : 0 ≤ᵐ[volume] w := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).1 hg₀] with x hx
    by_cases h : x ∈ I <;> simp [w, h, hx]
  have hpair : ∀ x ∈ S, ∀ y ∈ S, |F x - F y| ≤ (w x + w y) * |x - y| := by
    intro x hx y hy
    simpa [F, w, hSI hx, hSI hy] using hfg x hx y hy
  let D := {x ∈ I | HasDerivAt (fun t ↦ ∫ r in x..t, F r) (F x) x}
  have hD : ∀ᵐ x ∂volume.restrict I, x ∈ D := by
    apply (ae_restrict_iff' ho.measurableSet).2
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hF.locallyIntegrable] with x hx hxI
    exact ⟨hxI, hx x⟩
  have hdist {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
      dist (F b) (F a) ≤ 2 * dist (G b) (G a) := by
    simp only [Real.dist_eq, G,
      intervalIntegral.integral_interval_sub_left hw.intervalIntegrable hw.intervalIntegrable,
      abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae hab hw₀)]
    exact increment_le_of_primitive_deriv ho hI hF hw ((ae_restrict_iff' ho.measurableSet).1 hS)
      hpair ha.1 hb.1 hab ha.2 hb.2
  obtain ⟨k, hk, hkD⟩ := exists_lipschitz_factor (S := D) (G := G) (f := F) (by
    intro x hx y hy
    rcases le_total y x with h | h
    · exact hdist hy hx h
    · simpa only [dist_comm] using hdist hx hy h)
  let u := k ∘ G
  have hu (x y : ℝ) : dist (u x) (u y) ≤ 2 * dist (G x) (G y) := by
    simpa only [u, comp_apply, NNReal.coe_ofNat] using hk.dist_le_mul (G x) (G y)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hD] with x hx
    exact (hkD x hx).trans (indicator_of_mem hx.1 f)
  · intro a ha b hb hab
    have h := hu b a
    simp only [Real.dist_eq, G,
      intervalIntegral.integral_interval_sub_left hw.intervalIntegrable hw.intervalIntegrable,
      abs_of_nonneg (intervalIntegral.integral_nonneg_of_ae hab hw₀)] at h
    exact h.trans_eq (congrArg (2 * ·) (intervalIntegral.integral_congr
      (fun r hr ↦ indicator_of_mem (hI.uIcc_subset ha hb hr) g)))
  · intro a _ b _
    apply hk.comp_absolutelyContinuousOnInterval
    apply (hw.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc : a ∈ uIcc a b)).of_dist_le
    intro x _ y _
    simp only [G, Real.dist_eq, intervalIntegral.integral_interval_sub_left
      hw.intervalIntegrable hw.intervalIntegrable, le_refl]
  · apply (ae_restrict_iff' ho.measurableSet).2
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw.locallyIntegrable, hw₀]
      with x hx hnon hxI
    change 0 ≤ w x at hnon
    have hxg : w x = g x := indicator_of_mem hxI g
    rw [← hxg]
    by_cases hd : DifferentiableAt ℝ u x
    · have hlim := tendsto_const_nhds (x := (2 : ℝ)) |>.mul (hx 0).tendsto_slope.abs
      rw [abs_of_nonneg hnon] at hlim
      apply le_of_tendsto_of_tendsto hd.hasDerivAt.tendsto_slope.abs hlim
      apply Eventually.of_forall
      intro y
      simp only [slope_def_field, abs_div]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hu y x) (abs_nonneg _)
    · simp [deriv_zero_of_not_differentiableAt hd, hnon]

end GradientFlows
