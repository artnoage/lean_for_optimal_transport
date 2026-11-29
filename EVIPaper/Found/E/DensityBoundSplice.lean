module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.NoUphillPlan

/-! Author: codex. Squared HK gains for the two variations in Proposition 5.5.
The estimates use the masses of the selected pieces and allow either mass to vanish. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped NNReal Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- The cross term in the square-distance formula is at most twice the geometric mean
of the endpoint masses. -/
theorem mass_add_sub_hkDistance_sq_le (a b : FiniteMeasure X) :
    (a.mass : ℝ) + b.mass - hkDistance ⟨a⟩ ⟨b⟩ ^ 2 ≤ 2 * Real.sqrt ((a.mass : ℝ) * b.mass) := by
  have h := sqrt_mass_sub_sq_le_hkDistance_sq ⟨a⟩ ⟨b⟩
  change (Real.sqrt (a.mass : ℝ) - Real.sqrt (b.mass : ℝ)) ^ 2 ≤ hkDistance ⟨a⟩ ⟨b⟩ ^ 2 at h
  rw [Real.sqrt_mul a.mass.coe_nonneg]
  nlinarith only [h, Real.sq_sqrt a.mass.coe_nonneg, Real.sq_sqrt b.mass.coe_nonneg]

variable [BorelSpace X] [SecondCountableTopology X]

/-- Gain in squared HK when only the target radius is reduced. -/
theorem hkDistance_sq_gain_scale_target (a b : FiniteMeasure X) {t : ℝ≥0} (ht : t ≤ 1) :
    (1 - (t : ℝ) ^ 2) * b.mass - 2 * (1 - (t : ℝ)) * Real.sqrt ((a.mass : ℝ) * b.mass) ≤
      hkDistance ⟨a⟩ ⟨b⟩ ^ 2 - hkDistance ⟨a⟩ ⟨t ^ 2 • b⟩ ^ 2 := by
  have hscale := hkDistance_sq_scaleRadius ⟨a⟩ ⟨b⟩ 1 t
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, one_mul, one_pow] at hscale
  change hkDistance ⟨a⟩ ⟨t ^ 2 • b⟩ ^ 2 = (t : ℝ) * hkDistance ⟨a⟩ ⟨b⟩ ^ 2 +
    (1 - (t : ℝ)) * a.mass + ((t : ℝ) ^ 2 - t) * b.mass at hscale
  have hcross := mul_le_mul_of_nonneg_left (mass_add_sub_hkDistance_sq_le a b)
    (sub_nonneg.mpr (show (t : ℝ) ≤ 1 from ht))
  rw [hscale]
  linarith only [hcross]

/-- Gain in squared HK when only the source radius is reduced. -/
theorem hkDistance_sq_gain_scale_source (a b : FiniteMeasure X) {t : ℝ≥0} (ht : t ≤ 1) :
    (1 - (t : ℝ) ^ 2) * a.mass - 2 * (1 - (t : ℝ)) * Real.sqrt ((a.mass : ℝ) * b.mass) ≤
      hkDistance ⟨a⟩ ⟨b⟩ ^ 2 - hkDistance ⟨t ^ 2 • a⟩ ⟨b⟩ ^ 2 := by
  have h := hkDistance_sq_gain_scale_target b a ht
  rwa [mul_comm (b.mass : ℝ), hkDistance_comm ⟨b⟩ ⟨a⟩, hkDistance_comm ⟨b⟩ ⟨t ^ 2 • a⟩] at h

/-- Squared cost of keeping a fraction of a measure at its source with radius multiplier `h`. -/
theorem hkDistance_sq_stationary_part (a : FiniteMeasure X) (s h : ℝ≥0) :
    hkDistance ⟨s • a⟩ ⟨(s * h ^ 2) • a⟩ ^ 2 = (s : ℝ) * (1 - (h : ℝ)) ^ 2 * a.mass := by
  have hray := hkDistance_scaleRadius_same ⟨a⟩ 1 h
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one] at hray
  change hkDistance ⟨a⟩ ⟨h ^ 2 • a⟩ = |1 - (h : ℝ)| * Real.sqrt (a.mass : ℝ) at hray
  rw [mul_smul, hkDistance_sq_smul_both, hray, mul_pow, sq_abs, Real.sq_sqrt a.mass.coe_nonneg,
    mul_assoc]

variable {μ ν a b aR bR : FiniteMeasure X}

/-- Lower-density variation. The selected target is reached from a fraction `t²` of
its source, and the other fraction remains at its source with radius `h`. -/
theorem hkDistance_sq_gain_add_source_of_split (hμ : aR + a = μ) (hν : bR + b = ν)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    (h : ℝ≥0) {t : ℝ≥0} (ht : t ≤ 1) :
    (1 - (t : ℝ) ^ 2) * (2 * (h : ℝ) - (h : ℝ) ^ 2) * a.mass -
        2 * (1 - (t : ℝ)) * Real.sqrt ((a.mass : ℝ) * b.mass) ≤
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - hkDistance ⟨μ⟩ ⟨ν + ((1 - t ^ 2) * h ^ 2) • a⟩ ^ 2 := by
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht
  have hμ' : aR + t ^ 2 • a + (1 - t ^ 2) • a = μ := by
    rw [add_assoc, ← add_smul, add_comm (t ^ 2), tsub_add_cancel_of_le ht₂, one_smul, hμ]
  have hfirst := hkDistance_sq_add_le ⟨aR⟩ ⟨bR⟩ ⟨t ^ 2 • a⟩ ⟨b⟩
  have hsecond := hkDistance_sq_add_le ⟨aR + t ^ 2 • a⟩ ⟨bR + b⟩
    ⟨(1 - t ^ 2) • a⟩ ⟨((1 - t ^ 2) * h ^ 2) • a⟩
  dsimp only at hfirst hsecond
  rw [hν] at hfirst hsecond
  rw [hμ', hkDistance_sq_stationary_part, NNReal.coe_sub ht₂, NNReal.coe_one,
    NNReal.coe_pow] at hsecond
  have hcost := hsecond.trans (add_le_add_left hfirst _)
  rw [hsplit]
  linarith only [hcost, hkDistance_sq_gain_scale_source a b ht]

/-- Upper-density variation. Shrinking the radius of the selected target by `t`
leaves its complementary target in place. -/
theorem hkDistance_sq_gain_shrink_target_of_split (hμ : aR + a = μ)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    {t : ℝ≥0} (ht : t ≤ 1) :
    (1 - (t : ℝ) ^ 2) * b.mass - 2 * (1 - (t : ℝ)) * Real.sqrt ((a.mass : ℝ) * b.mass) ≤
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - hkDistance ⟨μ⟩ ⟨bR + t ^ 2 • b⟩ ^ 2 := by
  have hcost := hkDistance_sq_add_le ⟨aR⟩ ⟨bR⟩ ⟨a⟩ ⟨t ^ 2 • b⟩
  dsimp only at hcost
  rw [hμ] at hcost
  rw [hsplit]
  linarith only [hcost, hkDistance_sq_gain_scale_target a b ht]

private theorem eventually_pos_radius_gain {k c : ℝ} (hc : c < k) :
    ∀ᶠ t : ℝ≥0 in 𝓝[<] 1, 0 < (1 - (t : ℝ)) * ((1 + (t : ℝ)) * k - 2 * c) := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) * k - 2 * c) := by fun_prop
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) * k - 2 * c) (𝓝[<] 1)
      (𝓝 (((1 : ℝ) + 1) * k - 2 * c)) :=
    (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hpos := hlim.eventually_const_lt (show 0 < (1 + 1) * k - 2 * c by linarith)
  filter_upwards [hpos, self_mem_nhdsWithin (s := Iio (1 : ℝ≥0))] with t ht ht₁
  exact mul_pos (sub_pos.mpr (show (t : ℝ) < 1 from ht₁)) ht

/-- For the lower variation, a strict aggregate gap makes the squared HK gain greater
than the price `p` times the added mass for every radius sufficiently close to one
from below. In the minimising movement comparison `p = 2τe`. -/
theorem eventually_price_lt_gain_add_source_of_split (hμ : aR + a = μ) (hν : bR + b = ν)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    (h : ℝ≥0) {p : ℝ} (hgap : Real.sqrt ((a.mass : ℝ) * b.mass) <
      (2 * (h : ℝ) - (1 + p) * (h : ℝ) ^ 2) * a.mass) :
    ∀ᶠ t : ℝ≥0 in 𝓝[<] 1, p * (1 - (t : ℝ) ^ 2) * (h : ℝ) ^ 2 * a.mass <
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - hkDistance ⟨μ⟩ ⟨ν + ((1 - t ^ 2) * h ^ 2) • a⟩ ^ 2 := by
  filter_upwards [eventually_pos_radius_gain hgap, self_mem_nhdsWithin (s := Iio (1 : ℝ≥0))]
    with t hpos ht
  apply lt_of_lt_of_le _ (hkDistance_sq_gain_add_source_of_split hμ hν hsplit h ht.le)
  linarith only [hpos]

/-- For the upper variation the removed mass has the opposite sign. A strict aggregate
gap makes the squared HK gain dominate this signed price near radius one. -/
theorem eventually_price_lt_gain_shrink_target_of_split (hμ : aR + a = μ)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    {p : ℝ} (hgap : Real.sqrt ((a.mass : ℝ) * b.mass) < (1 + p) * b.mass) :
    ∀ᶠ t : ℝ≥0 in 𝓝[<] 1, -p * (1 - (t : ℝ) ^ 2) * b.mass <
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - hkDistance ⟨μ⟩ ⟨bR + t ^ 2 • b⟩ ^ 2 := by
  filter_upwards [eventually_pos_radius_gain hgap, self_mem_nhdsWithin (s := Iio (1 : ℝ≥0))]
    with t hpos ht
  apply lt_of_lt_of_le _ (hkDistance_sq_gain_shrink_target_of_split hμ hsplit ht.le)
  linarith only [hpos]

end EVIPaper
