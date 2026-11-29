module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.RealTools

/-!
# Integral estimates for the time-increment bound

The shift identity for a decreasing energy and Fubini's theorem reduce the EVI estimate to
a scalar inequality for the averaged squared distance. An integrating factor for its
primitive gives the factor `1/3` in the difference-quotient bound.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set MeasureTheory
open EVIPaper.Sec2

private theorem integral_energy_increment_le {E : ℝ → ℝ} (hE : Antitone E)
    {a b z δ : ℝ} (hab : a ≤ b) (hz : 0 ≤ z) (hzδ : z ≤ δ) :
    (∫ s in a..b, (E s - E (s + z))) ≤ z * (E a - E (b + δ)) := by
  have hzE : Antitone (fun s ↦ E (s + z)) := fun _ _ h ↦ hE (add_le_add_left h z)
  rw [intervalIntegral.integral_sub hE.intervalIntegrable hzE.intervalIntegrable]
  have hshift := integral_shift_sub (K := E) hab hz hE.intervalIntegrable
  have hleft := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a + z by linarith)
    hE.intervalIntegrable (g := fun _ ↦ E a) intervalIntegrable_const (fun _ hs ↦ hE hs.1)
  have hright := intervalIntegral.integral_mono_on (μ := volume) (show b ≤ b + z by linarith)
    (f := fun _ ↦ E (b + δ)) intervalIntegrable_const hE.intervalIntegrable
    (fun _ hs ↦ hE (hs.2.trans (add_le_add_right hzδ b)))
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hleft hright
  linarith

/-- Fubini on an ordered rectangle also gives integrability of both outer integrals. -/
private theorem compare_integrals_on_rectangle {F : ℝ → ℝ → ℝ} {p q : ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : IntegrableOn F.uncurry (Ioc a b ×ˢ Ioc c d))
    (hp : IntervalIntegrable p volume a b) (hq : IntervalIntegrable q volume c d)
    (hpF : ∀ s ∈ Icc a b, p s ≤ ∫ z in c..d, F s z)
    (hFq : ∀ z ∈ Icc c d, (∫ s in a..b, F s z) ≤ q z) :
    (∫ s in a..b, p s) ≤ ∫ z in c..d, q z := by
  have hi : Integrable F.uncurry
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
  have h₁ : IntervalIntegrable (fun s ↦ ∫ z in c..d, F s z) volume a b := by
    simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
      intervalIntegral.integral_of_le hcd, Function.uncurry_apply_pair, IntegrableOn] using
      hi.integral_prod_left
  have h₂ : IntervalIntegrable (fun z ↦ ∫ s in a..b, F s z) volume c d := by
    simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd,
      intervalIntegral.integral_of_le hab, Function.uncurry_apply_pair, IntegrableOn] using
      hi.integral_prod_right
  calc
    _ ≤ ∫ s in a..b, ∫ z in c..d, F s z :=
      intervalIntegral.integral_mono_on hab hp h₁ hpF
    _ = ∫ z in c..d, ∫ s in a..b, F s z := by
      apply intervalIntegral_intervalIntegral_swap
      simpa only [uIoc_of_le hab, uIoc_of_le hcd] using hF
    _ ≤ _ := intervalIntegral.integral_mono_on hcd h₂ hq hFq

private theorem quadratic_gronwall {x : ℝ → ℝ} (hx : Continuous x) {k B δ : ℝ}
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hδ : 0 < δ)
    (H : ∀ t ∈ Icc 0 δ, x t ≤ t ^ 2 * B + k * ∫ z in (0 : ℝ)..t, x z) :
    x δ / δ ^ 2 ≤ (1 + k * δ * Real.exp (k * δ) / 3) * B := by
  let I (t : ℝ) := ∫ z in (0 : ℝ)..t, x z
  let F (t : ℝ) := Real.exp (-k * t) * I t - t ^ 3 * B / 3
  have hI (t : ℝ) : HasDerivAt I (x t) t := (hx.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd (t : ℝ) : HasDerivAt F
      (Real.exp (-k * t) * (x t - k * I t) - t ^ 2 * B) t := by
    have he := ((hasDerivAt_id' t).const_mul (-k)).exp
    have hp := (((hasDerivAt_id' t).pow 3).mul_const B).div_const 3
    convert (he.mul (hI t)).sub hp using 1
    ring
  have hanti : AntitoneOn F (Icc 0 δ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 δ)
      ((continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt).continuousOn)
      (fun t _ ↦ (hd t).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Icc 0 δ := interior_subset ht
    have hle : x t - k * I t ≤ t ^ 2 * B := by linarith [H t ht']
    have he : Real.exp (-k * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht'.1])
    exact sub_nonpos.2 ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) hB) he))
  have hF := hanti (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le) hδ.le
  have hIδ : Real.exp (-(k * δ)) * I δ ≤ δ ^ 3 * B / 3 := by
    simpa [F, I, neg_mul] using hF
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hIδ
  apply (div_le_iff₀ (sq_pos_of_pos hδ)).2
  calc
    x δ ≤ δ ^ 2 * B + k * I δ := H δ (right_mem_Icc.2 hδ.le)
    _ ≤ δ ^ 2 * B + k * (Real.exp (k * δ) * (δ ^ 3 * B / 3)) := by gcongr
    _ = _ := by ring

/-- The integral comparison for a continuous squared-distance kernel `D` and decreasing
energy `E`. Its hypothesis is the integrated EVI anchored at the initial point of an
increment, with its curvature term bounded by `k ≥ 0`. -/
theorem integral_increment_comparison {E : ℝ → ℝ} (hE : Antitone E) {D : ℝ → ℝ → ℝ}
    (hD : Continuous D.uncurry) {a b δ k : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hk : 0 ≤ k)
    (H : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 δ,
      D s t ≤ ∫ z in (0 : ℝ)..t, (2 * (E s - E (s + z)) + k * D s z)) :
    (∫ s in a..b, D s δ) / δ ^ 2 ≤ (1 + k * δ * Real.exp (k * δ) / 3) * (E a - E (b + δ)) := by
  let x (t : ℝ) := ∫ s in a..b, D s t
  have hx : Continuous x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ D s t) (hD.comp continuous_swap) a b
  let B := E a - E (b + δ)
  have hB : 0 ≤ B := sub_nonneg.2 (hE (by linarith))
  apply quadratic_gronwall hx hk hB hδ
  intro t ht
  let K := Icc a b ×ˢ Icc 0 t
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ E p.1 - E (p.1 + p.2)) :=
    (hE.measurable.comp measurable_fst).sub (hE.measurable.comp (by fun_prop))
  have hiE : IntegrableOn (fun p : ℝ × ℝ ↦ E p.1 - E (p.1 + p.2)) K := by
    apply IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    have hs : p.1 ∈ Icc a b := hp.1
    have hz : p.2 ∈ Icc 0 t := hp.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hE (by linarith [hz.1])))]
    exact sub_le_sub (hE hs.1) (hE (add_le_add hs.2 (hz.2.trans ht.2)))
  let F (s z : ℝ) := 2 * (E s - E (s + z)) + k * D s z
  have hiK : IntegrableOn F.uncurry K :=
    (hiE.const_mul 2).add ((hD.continuousOn.integrableOn_compact hK).const_mul k)
  have hiF : IntegrableOn F.uncurry (Ioc a b ×ˢ Ioc 0 t) :=
    hiK.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hq : Continuous (fun z : ℝ ↦ 2 * z * B + k * x z) :=
    (by fun_prop : Continuous (fun z : ℝ ↦ 2 * z * B)).add (continuous_const.mul hx)
  have hc := compare_integrals_on_rectangle (F := F) hab ht.1 hiF
    ((hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
    (hq.intervalIntegrable 0 t) (fun s hs ↦ H s hs t ht) (fun z hz ↦ ?_)
  · have hval : (∫ z in (0 : ℝ)..t, (2 * z * B + k * x z)) =
        t ^ 2 * B + k * ∫ z in (0 : ℝ)..t, x z := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) ((hx.intervalIntegrable _ _).const_mul k),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id]
      ring
    exact hc.trans_eq hval
  · have hEz : Antitone (fun s ↦ E (s + z)) := fun _ _ h ↦ hE (add_le_add_left h z)
    have hDE : IntervalIntegrable (fun s ↦ E s - E (s + z)) volume a b :=
      hE.intervalIntegrable.sub hEz.intervalIntegrable
    have hDz : IntervalIntegrable (fun s ↦ D s z) volume a b :=
      (hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    dsimp only [F]
    rw [intervalIntegral.integral_add (hDE.const_mul 2) (hDz.const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hloss := integral_energy_increment_le hE hab hz.1 (hz.2.trans ht.2)
    dsimp only [x, B]
    linarith

end EVIPaper.Sec8
