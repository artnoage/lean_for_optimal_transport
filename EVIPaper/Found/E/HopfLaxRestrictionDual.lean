module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicLater
public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import EVIPaper.Found.E.HopfLaxDualTimeSteps
public import EVIPaper.Found.E.HopfLaxMeasureDuality
public import EVIPaper.Found.E.HopfLaxMeasureProfiles
public import EVIPaper.Found.E.HopfLaxRestrictionMeasure
import Mathlib.Tactic

/-!
# The dual lower bound for restrictions of HK characteristics

codex. On a characteristic starting in the contact set, the potential multiplied
by the squared radius is affine in time. Its slope gives the contribution to
the squared speed in LMS23 Theorem 5.4.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal NNReal

/-- Pulling back an integrable real function by a transport–growth pair multiplies
it by the squared radius. Both coordinates may be completion-measurable. -/
theorem integral_transportGrowthMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {T : X → Y} {q : X → ℝ≥0} (hT : AEMeasurable T μ)
    (hq : AEMeasurable q μ) {f : Y → ℝ} (hf : Integrable f (transportGrowthMeasure μ T q)) :
    Integrable (fun x ↦ (q x : ℝ) ^ 2 * f (T x)) μ ∧
      (∫ y, f y ∂transportGrowthMeasure μ T q) = ∫ x, (q x : ℝ) ^ 2 * f (T x) ∂μ := by
  have hw : AEMeasurable (fun x ↦ (q x : ℝ≥0∞) ^ 2) μ := hq.coe_nnreal_ennreal.pow_const 2
  have hfin : ∀ᵐ x ∂μ, (q x : ℝ≥0∞) ^ 2 < ⊤ := .of_forall fun _ ↦ by finiteness
  have hTw := hT.mono_ac (withDensity_absolutelyContinuous μ (fun x ↦ (q x : ℝ≥0∞) ^ 2))
  have hi := (integrable_map_measure hf.aestronglyMeasurable hTw).mp hf
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul₀' hw hfin).mp hi
    simpa only [Function.comp_apply, ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul] using h
  · rw [transportGrowthMeasure, integral_map hTw hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hw hfin]
    simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul]

private theorem weighted_value_of_radius {τ U V e q : ℝ} (hτ : τ ≠ 0)
    (hq : q ^ 2 = (1 + 2 * τ * U) ^ 2 + τ ^ 2 * e)
    (hval : q ^ 2 * (1 - 2 * τ * V) = 1 + 2 * τ * U) :
    q ^ 2 * V = U + τ / 2 * (4 * U ^ 2 + e) := by
  apply mul_left_cancel₀ hτ
  linear_combination (hq - hval) / 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At every interior time, the potential pulled back to a characteristic with
unit initial radius is affine after weighting by the squared radius. -/
theorem hopfLaxCharacteristic_growth_sq_mul_value {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicGrowth s t u x ^ 2 *
        (forwardHopfLax t u (hopfLaxCharacteristicMap s t u x)).toReal =
      (forwardHopfLax s u x).toReal + (t - s) / 2 *
        (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) := by
  by_cases heq : t = s
  · subst t
    simp
  have hA := hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x
  have hratio : hopfLaxCharacteristicGrowth s t u x ^ 2 *
        hopfLaxCharFactor (s - t) (forwardHopfLax t u (hopfLaxCharacteristicMap s t u x)).toReal =
      hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal := by
    rcases lt_or_gt_of_ne heq with hts | hst
    · have H := hopfLaxCharacteristic_earlier ht.le hts hs' hu
        (fun hz ↦ (ht.ne' hz).elim) huv hx hA
      exact (eq_div_iff H.sourceFactor_pos.ne').mp H.growth_sq
    · have H := hopfLaxCharacteristic_later hs hst ht'.le hu
        (fun hz ↦ (ht'.ne hz).elim) huv hx hA
      exact (eq_div_iff H.sourceFactor_pos.ne').mp H.growth_sq
  apply weighted_value_of_radius (sub_ne_zero.mpr heq) (hopfLaxCharGrowth_sq _ _ _)
  have hswap (w : ℝ) : 1 - 2 * (t - s) * w = hopfLaxCharFactor (s - t) w := by
    unfold hopfLaxCharFactor
    ring
  rwa [hswap]

variable [MeasurableSpace E] [BorelSpace E]

/-- The forward potential integral along a restricted characteristic has a constant
slope on the whole open time interval, irrespective of the starting time's position. -/
theorem hopfLaxRestriction_integral_increment {s a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (ν : HKMeasure E) (hν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v) :
    (∫ x, (forwardHopfLax b u x).toReal
        ∂(hopfLaxRestrictionMeasure hs hs' hu ν b).toFiniteMeasure.toMeasure) -
      (∫ x, (forwardHopfLax a u x).toReal
        ∂(hopfLaxRestrictionMeasure hs hs' hu ν a).toFiniteMeasure.toMeasure) =
      (b - a) / 2 * ∫ x, (4 * (forwardHopfLax s u x).toReal ^ 2 +
        ‖hopfLaxContactGradient s u x‖ ^ 2) ∂ν.toFiniteMeasure.toMeasure := by
  let ξ (r : ℝ) (z : E) := (forwardHopfLax r u z).toReal
  let F (r : ℝ) (z : E) := hopfLaxCharacteristicGrowth s r u z ^ 2 *
    ξ r (hopfLaxCharacteristicMap s r u z)
  let μ (r : ℝ) := (hopfLaxRestrictionMeasure hs hs' hu ν r).toFiniteMeasure.toMeasure
  have hp (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      Integrable (F t) ν.toFiniteMeasure.toMeasure ∧
        (∫ x, ξ t x ∂μ t) = ∫ x, F t x ∂ν.toFiniteMeasure.toMeasure := by
    have h := integral_transportGrowthMeasure
      (μ := ν.toFiniteMeasure.toMeasure)
      (measurable_hopfLaxCharacteristicMap hs hs' hu t).aemeasurable
      (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).aemeasurable
      (LogEntropyTransport.forwardHopfLax_profile_data ht ht' hu (μ t)).integrable
    simpa only [F, μ, ξ, toMeasure_hopfLaxRestrictionMeasure, hopfLaxCharacteristicGrowth,
      Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg _ _ _)] using h
  obtain ⟨ia, hva⟩ := hp a ha ha'
  obtain ⟨ib, hvb⟩ := hp b hb hb'
  change (∫ x, ξ b x ∂μ b) - (∫ x, ξ a x ∂μ a) = _
  rw [hvb, hva, ← integral_sub ib ia, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hν] with x hx
  change F b x - F a x = _
  dsimp only [F, ξ]
  rw [hopfLaxCharacteristic_growth_sq_mul_value hs hs' hb hb' hu huv hx,
    hopfLaxCharacteristic_growth_sq_mul_value hs hs' ha ha' hu huv hx]
  ring

/-- The dual lower bound in LMS23 Theorem 5.4 for every pair of increasing interior
times and every finite source measure concentrated on the contact set. -/
theorem hopfLaxRestriction_dual_lower {s a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : 0 < a) (hab : a < b) (hb' : b < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (ν : HKMeasure E) (hν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v) :
    (b - a) ^ 2 * (∫ x, (4 * (forwardHopfLax s u x).toReal ^ 2 +
        ‖hopfLaxContactGradient s u x‖ ^ 2) ∂ν.toFiniteMeasure.toMeasure) ≤
      hkDistance (hopfLaxRestrictionMeasure hs hs' hu ν a)
        (hopfLaxRestrictionMeasure hs hs' hu ν b) ^ 2 := by
  let μ := hopfLaxRestrictionMeasure hs hs' hu ν
  have ha' := hab.trans hb'
  have hb := ha.trans hab
  have h₀ := LogEntropyTransport.forwardHopfLax_profile_data ha ha' hu (μ a).toFiniteMeasure.toMeasure
  have h₁ := LogEntropyTransport.forwardHopfLax_profile_data hb hb' hu (μ b).toFiniteMeasure.toMeasure
  have h := hk_weak_duality_of_le_forwardHopfLax (μ a) (μ b) (sub_pos.mpr hab)
    h₀.measurable h₁.measurable (h₀.finite_ae.mono fun _ hz ↦ hz.1)
    (h₁.finite_ae.mono fun _ hz ↦ hz.2) h₀.integrable h₁.integrable
    (forwardHopfLax_timeStep_floor ha.le hab hb'.le hu)
    (forwardHopfLax_timeStep_order ha.le hab hb'.le hu)
  rw [hopfLaxRestriction_integral_increment hs hs' ha ha' hb hb' hu huv ν hν] at h
  have hscaled := (le_div_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) (sub_pos.mpr hab))).mp h
  convert hscaled using 1
  ring

end EVIPaper
