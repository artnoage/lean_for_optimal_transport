module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.E.HopfLaxCharacteristicFlow
public import EVIPaper.Found.E.HopfLaxMongeBorel
public import EVIPaper.Found.M.TransportGrowth
import Mathlib.Tactic

/-! codex. The finite weighted images of LMS23, Theorem 5.4. At an interior source time
the forward potential and its total gradient are bounded on the whole space. This gives
finite squared growth for any finite initial measure, uniformly over the physical time
interval. Concentration on the contact set is preserved at every interior target time. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℝ} {u : E → EReal}

/-- Global bounds on the real forward potential and the norm of its total gradient. -/
theorem exists_bound_hopfLaxCharacteristicData (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    ∃ A B : ℝ, ∀ x, |(forwardHopfLax s u x).toReal| ≤ A ∧
      ‖hopfLaxContactGradient s u x‖ ≤ B := by
  have hL := lipschitzWith_forwardHopfLax (a := -1 / 2) hs (by linarith) hu
  refine ⟨max (1 / (2 * (1 - s))) (1 / (2 * s)), (hopfLaxLambda s (-1 / 2) / 2).toNNReal, ?_⟩
  intro x
  obtain ⟨hlo, hhi⟩ := forwardHopfLax_toReal_bounds hs hs' hu x
  refine ⟨abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa only [neg_div] using hlo),
    hhi.trans (le_max_right _ _)⟩, ?_⟩
  simpa only [hopfLaxContactGradient, gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map] using
    norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hL

private theorem exists_bound_growth_sq_of_time_bound (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (M : ℝ) :
    ∃ C : ℝ, ∀ t, |t - s| ≤ M → ∀ x, hopfLaxCharacteristicGrowth s t u x ^ 2 ≤ C := by
  obtain ⟨A, B, hAB⟩ := exists_bound_hopfLaxCharacteristicData hs hs' hu
  refine ⟨(1 + 2 * M * A) ^ 2 + (M * B) ^ 2, ?_⟩
  intro t hτ x
  obtain ⟨ha, hb⟩ := hAB x
  have hM := (abs_nonneg _).trans hτ
  rw [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, ← mul_pow]
  apply add_le_add <;> apply sq_le_sq.mpr
  · calc
      |hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal|
          ≤ |1| + |2 * (t - s) * (forwardHopfLax s u x).toReal| := abs_add_le _ _
      _ = 1 + 2 * |t - s| * |(forwardHopfLax s u x).toReal| := by simp [abs_mul]
      _ ≤ 1 + 2 * M * A := by
        exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hτ zero_le_two) ha
          (abs_nonneg _) (mul_nonneg zero_le_two hM))
      _ ≤ _ := le_abs_self _
  · rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul hτ hb (norm_nonneg _) hM).trans (le_abs_self _)

/-- One real bound controls squared growth at all points and all closed-interval target times. -/
theorem exists_uniform_bound_hopfLaxCharacteristicGrowth_sq (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, hopfLaxCharacteristicGrowth s t u x ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_growth_sq_of_time_bound hs hs' hu 1
  exact ⟨C, fun t ht ↦ hC t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The energy density in the restriction's distance formula is integrable for every finite
initial measure, including measures singular to Lebesgue measure. -/
theorem integrable_hopfLaxCharacteristicEnergy (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) :
    Integrable (fun x ↦ 4 * (forwardHopfLax s u x).toReal ^ 2 +
      ‖hopfLaxContactGradient s u x‖ ^ 2) ν.toFiniteMeasure.toMeasure := by
  have ha := (lipschitzWith_forwardHopfLax (a := -1 / 2) hs (by linarith) hu).continuous.measurable
  have hg := measurable_hopfLaxContactGradient s u
  obtain ⟨A, B, h⟩ := exists_bound_hopfLaxCharacteristicData hs hs' hu
  apply (integrable_const (4 * A ^ 2 + B ^ 2)).mono'
    ((measurable_const.mul (ha.pow_const 2)).add (hg.norm.pow_const 2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity :
    0 ≤ 4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2)]
  obtain ⟨hA, hB⟩ := h x
  exact add_le_add (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hA.trans (le_abs_self A))) (by norm_num))
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hB)).mpr hB)

/-- Squared growth is integrable for every real target time. -/
theorem integrable_sq_hopfLaxCharacteristicGrowth (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) (t : ℝ) :
    Integrable (fun x ↦ hopfLaxCharacteristicGrowth s t u x ^ 2) ν.toFiniteMeasure.toMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_growth_sq_of_time_bound hs hs' hu |t - s|
  apply (integrable_const C).mono'
    ((measurable_hopfLaxCharacteristicGrowth hs hs' hu t).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hC t le_rfl x

/-- Squared integrability in the coordinate type used by finite transport–growth pairs. -/
theorem integrable_sq_hopfLaxCharacteristicGrowth_toNNReal (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) (t : ℝ) :
    Integrable (fun x ↦ ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ) ^ 2)
      ν.toFiniteMeasure.toMeasure := by
  simpa only [hopfLaxCharacteristicGrowth, Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg _ _ _)]
    using integrable_sq_hopfLaxCharacteristicGrowth hs hs' hu ν t

/-- The finite measure obtained by weighting by the squared characteristic radius and
pushing forward by its spatial map, starting from an arbitrary finite measure. -/
noncomputable def hopfLaxRestrictionMeasure (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) (t : ℝ) : HKMeasure E :=
  ⟨transportGrowth ν.toFiniteMeasure (hopfLaxCharacteristicMap s t u)
    (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal)
    (integrable_sq_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu ν t)⟩

@[simp] theorem toMeasure_hopfLaxRestrictionMeasure (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) (t : ℝ) :
    (hopfLaxRestrictionMeasure hs hs' hu ν t).toFiniteMeasure.toMeasure =
      transportGrowthMeasure ν.toFiniteMeasure.toMeasure (hopfLaxCharacteristicMap s t u)
        (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) := rfl

@[simp] theorem hopfLaxRestrictionMeasure_self (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (ν : HKMeasure E) :
    hopfLaxRestrictionMeasure hs hs' hu ν s = ν := by
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change (hopfLaxRestrictionMeasure hs hs' hu ν s).toFiniteMeasure.toMeasure = ν.toFiniteMeasure.toMeasure
  rw [toMeasure_hopfLaxRestrictionMeasure]
  have hT : hopfLaxCharacteristicMap s s u = id := funext (hopfLaxCharacteristicMap_self s u)
  simp [transportGrowthMeasure, hT]

section Contact

variable [FiniteDimensional ℝ E] {v : E → EReal}

/-- An initial measure concentrated on an interior contact set has a weighted image
concentrated on the corresponding contact set at every interior target time. -/
theorem ae_mem_contactSet_hopfLaxRestrictionMeasure (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) {ν : HKMeasure E}
    (hν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᵐ y ∂(hopfLaxRestrictionMeasure hs hs' hu ν t).toFiniteMeasure.toMeasure,
      y ∈ hopfLaxContactSet t u v := by
  have hv (y : E) : v y ≤ ((1 / 2 : ℝ) : EReal) := (huv y).trans (by
    simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u y)
  rw [toMeasure_hopfLaxRestrictionMeasure, transportGrowthMeasure]
  apply (ae_map_iff (measurable_hopfLaxCharacteristicMap hs hs' hu t).aemeasurable
    (isClosed_hopfLaxContactSet ht ht' hu hv).measurableSet).mpr
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (hν.mono fun _ hx ↦ hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hx)

end Contact

end EVIPaper
