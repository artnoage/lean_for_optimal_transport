module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.G.IntegratedGramAngles
import Mathlib.Tactic

/-! codex. Comparison products for two HK paths represented by a common finite
measure on cone paths. Only each path's own two endpoint evaluations need
optimal cost. Cross pairs are competitors for the HK distance. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Set Filter MeasureTheory HKMeasure
open scoped Topology

variable {X L : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace L]

/-- On a lifted constant-speed family, the exact endpoint cost implies the
corresponding exact cost from time zero to any time in the closed interval. -/
theorem integral_sq_dist_zero_eq_of_lift (β : FiniteMeasure L) {γ : ℝ → HKMeasure X}
    {z : L → ℝ → PhysicalCone X} (hg : IsGeodesic γ) (hz : ∀ᵐ l ∂β.toMeasure, IsGeodesic (z l))
    (he : (∫ l, dist (z l 0) (z l 1) ^ 2 ∂β.toMeasure) = dist (γ 0) (γ 1) ^ 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ l, dist (z l 0) (z l s) ^ 2 ∂β.toMeasure) = dist (γ 0) (γ s) ^ 2 := by
  calc
    _ = ∫ l, s ^ 2 * dist (z l 0) (z l 1) ^ 2 ∂β.toMeasure :=
      integral_congr_ae (hz.mono fun l h ↦ by dsimp only; rw [h.dist_zero_left hs, mul_pow])
    _ = _ := by rw [integral_const_mul, he, hg.dist_zero_left hs, mul_pow]

/-- The common-label integral of the physical comparison product bounds the HK
comparison product from below for arbitrary independent positive times through 1. -/
theorem integral_Theta_le_hk_Theta (β : FiniteMeasure L) {γ η : ℝ → HKMeasure X}
    {z w : L → ℝ → PhysicalCone X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (hz : ∀ᵐ l ∂β.toMeasure, IsGeodesic (z l)) (hw : ∀ᵐ l ∂β.toMeasure, IsGeodesic (w l))
    (hmz : ∀ t, Measurable (fun l ↦ z l t)) (hmw : ∀ t, Measurable (fun l ↦ w l t))
    (hzγ : ∀ t ∈ Icc (0 : ℝ) 1, homogeneousMarginal (β.toMeasure.map (fun l ↦ z l t)) =
      (γ t).toFiniteMeasure.toMeasure)
    (hwη : ∀ t ∈ Icc (0 : ℝ) 1, homogeneousMarginal (β.toMeasure.map (fun l ↦ w l t)) =
      (η t).toFiniteMeasure.toMeasure)
    (hez : (∫ l, dist (z l 0) (z l 1) ^ 2 ∂β.toMeasure) = dist (γ 0) (γ 1) ^ 2)
    (hew : (∫ l, dist (w l 0) (w l 1) ^ 2 ∂β.toMeasure) = dist (η 0) (η 1) ^ 2)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ l, Theta (z l) (w l) s t ∂β.toMeasure) ≤ Theta γ η s t := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hz0 := admissiblePlan_map_pair_of_homogeneousMarginals β (hmz 0) (hmz s)
    (hzγ 0 (left_mem_Icc.mpr zero_le_one)) (hzγ s hs')
  have hw0 := admissiblePlan_map_pair_of_homogeneousMarginals β (hmw 0) (hmw t)
    (hwη 0 (left_mem_Icc.mpr zero_le_one)) (hwη t ht')
  have hcross := admissiblePlan_map_pair_of_homogeneousMarginals β (hmz s) (hmw t)
    (hzγ s hs') (hwη t ht')
  have iz := integrable_sq_dist_of_admissible_pair β (hmz 0) (hmz s) hz0
  have iw := integrable_sq_dist_of_admissible_pair β (hmw 0) (hmw t) hw0
  have ic := integrable_sq_dist_of_admissible_pair β (hmz s) (hmw t) hcross
  have hc := hkDistance_sq_le_integral_sq_dist β (hmz s) (hmw t) hcross
  rw [← dist_eq_hkDistance] at hc
  have izw : Integrable (fun l ↦ dist (z l 0) (z l s) ^ 2 + dist (w l 0) (w l t) ^ 2) β.toMeasure :=
    iz.add iw
  unfold Theta
  rw [integral_div, integral_sub izw ic, integral_add iz iw,
    integral_sq_dist_zero_eq_of_lift β hγ hz hez hs', integral_sq_dist_zero_eq_of_lift β hη hw hew ht']
  exact div_le_div_of_nonneg_right (sub_le_sub_left hc _) (mul_nonneg (mul_nonneg zero_le_two hs.1.le) ht.1.le)

omit [CompleteSpace X] in
/-- A measurable pair of cone evaluations gives a measurable physical comparison product. -/
theorem measurable_Theta_lift {z w : L → ℝ → PhysicalCone X}
    (hz : ∀ t, Measurable (fun l ↦ z l t)) (hw : ∀ t, Measurable (fun l ↦ w l t)) (s t : ℝ) :
    Measurable (fun l ↦ Theta (z l) (w l) s t) := by
  have hdist {A B : L → PhysicalCone X} (hA : Measurable A) (hB : Measurable B) :
      Measurable fun l ↦ dist (A l) (B l) ^ 2 := by
    simpa only [PhysicalCone.dist_sq, Function.comp_def] using
      PhysicalCone.measurable_costSq.comp (hA.prodMk hB)
  exact (((hdist (hz 0) (hz s)).add (hdist (hw 0) (hw t))).sub (hdist (hz s) (hw t))).div_const _

end EVIPaper.Sec5
