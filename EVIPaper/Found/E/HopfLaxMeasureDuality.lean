module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETDualUniqueness
public import EVIPaper.Found.G.HopfLaxOptimality

/-! codex. Weak duality for the Hopf–Lax constraint used on subsegments in LMS23
Theorem 5.1. Only the finite source and target values on the respective endpoint
measures enter the integral bound. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} [PseudoMetricSpace X]

/-- At finite endpoint values, the Hopf–Lax constraint implies the dual product
inequality, including at the critical source value. There a finite target forces
the clipped cosine to vanish. -/
theorem hopfLaxCos_sq_le_factor_product_of_le_forwardHopfLax {τ : ℝ} (hτ : 0 < τ)
    {u : X → EReal} {x y : X} {a b : ℝ} (ha : u x = (a : EReal))
    (hA : 0 ≤ 1 + 2 * τ * a) (hb : (b : EReal) ≤ forwardHopfLax τ u y) :
    hopfLaxCos (dist x y) ^ 2 ≤ (1 + 2 * τ * a) * (1 - 2 * τ * b) := by
  have h := hb.trans (forwardHopfLax_le_kernel hτ u y x)
  rw [ha, dist_comm y x] at h
  rcases eq_or_lt_of_le hA with hzero | hpos
  · by_cases hk : hopfLaxCos (dist x y) = 0
    · simp [hk, ← hzero]
    · have hkp := lt_of_le_of_ne (hopfLaxCos_nonneg (dist_nonneg (x := x) (y := y))) (fun he ↦ hk he.symm)
      rw [hopfLaxKernel_critical_pos hzero.symm hkp] at h
      exact ((EReal.bot_lt_coe b).not_ge h).elim
  · simpa only [mul_comm (1 - 2 * τ * b)] using (le_hopfLaxKernel_coe_iff hτ hpos _ _).mp h

private theorem source_factor_nonneg_of_floor {τ : ℝ} (hτ : 0 < τ) {a : EReal}
    (hfloor : ((-1 / (2 * τ) : ℝ) : EReal) ≤ a) (ha : a ≠ ⊤) :
    0 ≤ 1 + 2 * τ * a.toReal := by
  have hw : -1 / (2 * τ) ≤ a.toReal := EReal.toReal_le_toReal hfloor (EReal.coe_ne_bot _) ha
  linarith only [(div_le_iff₀ (by positivity : 0 < 2 * τ)).mp hw]

/-- The Hopf–Lax admissibility constraint gives the product inequality in real
representatives throughout the rectangle where the source avoids the upper pole and
the target avoids the lower pole. -/
theorem hopfLaxCos_sq_le_product_of_admissible {τ : ℝ} (hτ : 0 < τ) {u v : X → EReal}
    (hu : ∀ x, ((-1 / (2 * τ) : ℝ) : EReal) ≤ u x) (hv : v ≤ forwardHopfLax τ u)
    (x y : X) (hx : u x ≠ ⊤) (hy : v y ≠ ⊥) :
    hopfLaxCos (dist x y) ^ 2 ≤ (1 + 2 * τ * (u x).toReal) * (1 - 2 * τ * (v y).toReal) :=
  hopfLaxCos_sq_le_factor_product_of_le_forwardHopfLax hτ
    (EReal.coe_toReal hx ((EReal.bot_lt_coe _).trans_le (hu x)).ne').symm
    (source_factor_nonneg_of_floor hτ (hu x) hx) ((EReal.coe_toReal_le hy).trans (hv y))

variable [MeasurableSpace X]

/-- The objective of measurable Hopf–Lax admissible potentials is bounded by the
squared HK distance divided by twice the time. The source floor and target cap
exclude the other two infinite values everywhere. -/
theorem hk_weak_duality_of_le_forwardHopfLax (μ ν : HKMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {u v : X → EReal} (mu : Measurable u) (mv : Measurable v)
    (hufinite : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, u x ≠ ⊤)
    (hvfinite : ∀ᵐ y ∂ν.toFiniteMeasure.toMeasure, v y ≠ ⊥)
    (iu : Integrable (fun x ↦ (u x).toReal) μ.toFiniteMeasure.toMeasure)
    (iv : Integrable (fun y ↦ (v y).toReal) ν.toFiniteMeasure.toMeasure)
    (hu : ∀ x, ((-1 / (2 * τ) : ℝ) : EReal) ≤ u x) (hv : v ≤ forwardHopfLax τ u) :
    (∫ y, (v y).toReal ∂ν.toFiniteMeasure.toMeasure) -
      (∫ x, (u x).toReal ∂μ.toFiniteMeasure.toMeasure) ≤ hkDistance μ ν ^ 2 / (2 * τ) := by
  have hτ₂ : 0 < 2 * τ := by positivity
  have hcap (y : X) := (hv y).trans (forwardHopfLax_le_cap hτ u y)
  have hB (y : X) (hy : ⊥ < v y) : 0 ≤ 1 - 2 * τ * (v y).toReal := by
    have hh : (v y).toReal ≤ 1 / (2 * τ) :=
      EReal.toReal_le_toReal (hcap y) hy.ne' (EReal.coe_ne_top _)
    linarith only [(le_div_iff₀ hτ₂).mp hh]
  have hpair : LogEntropyTransport.DualFactorsOn μ ν {x | u x < ⊤} {y | ⊥ < v y}
      (fun x ↦ 1 + 2 * τ * (u x).toReal) (fun y ↦ 1 - 2 * τ * (v y).toReal) :=
    ⟨measurable_const.add (mu.ereal_toReal.const_mul _),
      measurable_const.sub (mv.ereal_toReal.const_mul _),
      (integrable_const (1 : ℝ)).add (iu.const_mul _),
      (integrable_const (1 : ℝ)).sub (iv.const_mul _),
      measurableSet_lt mu measurable_const, measurableSet_lt measurable_const mv,
      hufinite.mono (fun _ hx ↦ lt_top_iff_ne_top.mpr hx),
      hvfinite.mono (fun _ hy ↦ bot_lt_iff_ne_bot.mpr hy),
      fun x hx ↦ source_factor_nonneg_of_floor hτ (hu x) (LT.lt.ne hx), hB,
      fun x hx y hy ↦ hopfLaxCos_sq_le_product_of_admissible hτ hu hv x y
        (LT.lt.ne hx) (LT.lt.ne' hy)⟩
  have hm := hpair.mass_sub_sq_le_integrals
  rw [integral_add (integrable_const _) (iu.const_mul _),
    integral_sub (integrable_const _) (iv.const_mul _), integral_const_mul, integral_const_mul] at hm
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  apply (le_div_iff₀ hτ₂).mpr
  linarith only [hm]

end EVIPaper
