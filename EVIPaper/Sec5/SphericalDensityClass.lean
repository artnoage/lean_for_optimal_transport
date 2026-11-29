module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.CompactBallDensityClass
public import EVIPaper.Found.E.HKRayEnergy

/-! codex. Density bands for probabilities and the endpoint scaling used to compare
the spherical and cone geodesic covers at parameters δ and δ/2. -/

@[expose] public section

namespace EVIPaper.Sec5

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]

/-- Probability measures with density between δ and 1/δ relative to m. -/
def sphericalDensityClass (δ : ℝ) : Set (SHKMeasure X) :=
  {ν | ν.toHKMeasure ∈ symmetricDensityClass m δ}

/-- Multiplying a measure by a factor between one and two places it in the band
for half the original density parameter. -/
theorem scaleRadius_mem_half_symmetricDensityClass {δ r : ℝ} (hδ : 0 < δ)
    {μ : HKMeasure X} (hμ : μ ∈ symmetricDensityClass m δ) (hr : 1 ≤ r) (hr₂ : r ^ 2 ≤ 2) :
    μ.scaleRadius r.toNNReal ∈ symmetricDensityClass m (δ / 2) := by
  obtain ⟨hac, hd⟩ := hμ
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  refine ⟨?_, ?_⟩
  · intro B hB
    simp [HKMeasure.scaleRadius, Measure.smul_apply, hac hB]
  · filter_upwards [measureDensity_scaleRadius m μ r.toNNReal, hd] with x hx hxB
    rw [hx, Real.coe_toNNReal r hr₀]
    have h₀ := hδ.le.trans hxB.1
    constructor
    · calc
        δ / 2 ≤ δ := by linarith only [hδ]
        _ ≤ measureDensity μ m x := hxB.1
        _ ≤ r ^ 2 * measureDensity μ m x :=
          le_mul_of_one_le_left h₀ (one_le_pow₀ hr)
    · calc
        r ^ 2 * measureDensity μ m x ≤ 2 * δ⁻¹ :=
          mul_le_mul hr₂ hxB.2 h₀ (by norm_num)
        _ = (δ / 2)⁻¹ := by field_simp

theorem symmetricDensityClass_subset_half {δ : ℝ} (hδ : 0 < δ) :
    symmetricDensityClass m δ ⊆ symmetricDensityClass m (δ / 2) := by
  intro μ hμ
  simpa using scaleRadius_mem_half_symmetricDensityClass m hδ hμ (r := 1) le_rfl (by norm_num)


/-- Halving the density parameter of recovery class j gives exactly class 2j+2. -/
theorem mem_half_symmetricDensityClass_iff_recovery (j : ℕ) (μ : HKMeasure X) :
    μ ∈ symmetricDensityClass m ((1 / ((j : ℝ) + 2)) / 2) ↔
      recoveryDensityClass m (2 * j + 2) μ := by
  have h : 1 / (((2 * j + 2 : ℕ) : ℝ) + 2) = (1 / ((j : ℝ) + 2)) / 2 := by
    push_cast
    rw [div_div, show 2 * (j : ℝ) + 2 + 2 = ((j : ℝ) + 2) * 2 by ring]
  rw [← h]
  exact mem_symmetricDensityClass_iff_recovery m (2 * j + 2) μ

end EVIPaper.Sec5
