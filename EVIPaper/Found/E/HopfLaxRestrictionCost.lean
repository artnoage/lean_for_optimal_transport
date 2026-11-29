module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicTime
public import EVIPaper.Found.E.HopfLaxRestrictionMeasure
public import EVIPaper.Found.E.TransportGrowth
import Mathlib.Tactic

/-!
# Two-time transport cost of a characteristic

codex. In the plane the signed characteristic has Cartesian coordinates
`(1 + 2 * τ * c, τ * ‖p‖)`. The angular cutoff can only decrease its cone cost.
This gives an upper bound for any pair of times in LMS23, Theorem 5.4.
-/

@[expose] public section

namespace EVIPaper

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

private theorem charGrowth_polar {τ c : ℝ} (p : E) (hf : 0 < hopfLaxCharFactor τ c) :
    let θ := Real.arctan (τ / hopfLaxCharFactor τ c * ‖p‖)
    hopfLaxCharGrowth τ c p * Real.cos θ = hopfLaxCharFactor τ c ∧
      hopfLaxCharGrowth τ c p * Real.sin θ = τ * ‖p‖ := by
  intro θ
  let v := τ / hopfLaxCharFactor τ c * ‖p‖
  have hc := Real.cos_arctan_pos v
  have hcos : hopfLaxCharGrowth τ c p * Real.cos θ = hopfLaxCharFactor τ c := by
    apply (sq_eq_sq₀ (mul_nonneg (hopfLaxCharGrowth_nonneg _ _ _) hc.le) hf.le).mp
    rw [mul_pow, hopfLaxCharGrowth_sq, Real.cos_sq_arctan, mul_one_div]
    apply (div_eq_iff (by positivity : 1 + v ^ 2 ≠ 0)).mpr
    dsimp only [v]
    field_simp [hf.ne']
  have hsin : Real.sin θ = v * Real.cos θ := by
    apply (div_eq_iff hc.ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan v)
  refine ⟨hcos, ?_⟩
  rw [hsin, mul_left_comm, hcos]
  dsimp only [v]
  field_simp [hf.ne']

/-- The positive-factor characteristic has Cartesian coordinates given by its radius and
signed angle. This holds also for the zero gradient and for negative elapsed times. -/
theorem hopfLaxCharGrowth_polar {τ c : ℝ} (p : E) (hf : 0 < hopfLaxCharFactor τ c) :
    let θ := Real.arctan (τ / hopfLaxCharFactor τ c * ‖p‖)
    hopfLaxCharGrowth τ c p * Real.cos θ = hopfLaxCharFactor τ c ∧
      hopfLaxCharGrowth τ c p * Real.sin θ = τ * ‖p‖ :=
  charGrowth_polar p hf

variable [NormedSpace ℝ E]

private theorem char_polar_cross {τ σ c : ℝ} (p x : E) (hp : p ≠ 0)
    (hτ : 0 < hopfLaxCharFactor τ c) (hσ : 0 < hopfLaxCharFactor σ c) :
    hopfLaxCharFactor τ c * hopfLaxCharFactor σ c + (τ * ‖p‖) * (σ * ‖p‖) ≤
      hopfLaxCharGrowth τ c p * hopfLaxCharGrowth σ c p *
        hopfLaxCos (dist (hopfLaxCharTarget τ c p x) (hopfLaxCharTarget σ c p x)) := by
  let θ (r : ℝ) := Real.arctan (r / hopfLaxCharFactor r c * ‖p‖)
  have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have hd : dist (hopfLaxCharTarget τ c p x) (hopfLaxCharTarget σ c p x) = |θ τ - θ σ| := by
    simp only [hopfLaxCharTarget, radialArctan_real_smul]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hunit, mul_one]
  have hπ : |θ τ - θ σ| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> dsimp only [θ] <;>
      linarith [Real.arctan_lt_pi_div_two (τ / hopfLaxCharFactor τ c * ‖p‖),
        Real.neg_pi_div_two_lt_arctan (τ / hopfLaxCharFactor τ c * ‖p‖),
        Real.arctan_lt_pi_div_two (σ / hopfLaxCharFactor σ c * ‖p‖),
        Real.neg_pi_div_two_lt_arctan (σ / hopfLaxCharFactor σ c * ‖p‖)]
  have hclip : Real.cos (θ τ - θ σ) ≤
      hopfLaxCos (dist (hopfLaxCharTarget τ c p x) (hopfLaxCharTarget σ c p x)) := by
    rw [hd, hopfLaxCos, ← Real.cos_abs (θ τ - θ σ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (le_min (abs_nonneg _) Real.pi_div_two_pos.le)
      hπ (min_le_left _ _)
  obtain ⟨hcτ, hsτ⟩ := charGrowth_polar p hτ
  obtain ⟨hcσ, hsσ⟩ := charGrowth_polar p hσ
  calc
    _ = (hopfLaxCharGrowth τ c p * Real.cos (θ τ)) * (hopfLaxCharGrowth σ c p * Real.cos (θ σ)) +
        (hopfLaxCharGrowth τ c p * Real.sin (θ τ)) * (hopfLaxCharGrowth σ c p * Real.sin (θ σ)) := by
      rw [← hcτ, ← hcσ, ← hsτ, ← hsσ]
    _ = hopfLaxCharGrowth τ c p * hopfLaxCharGrowth σ c p * Real.cos (θ τ - θ σ) := by
      rw [Real.cos_sub]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hclip
      (mul_nonneg (hopfLaxCharGrowth_nonneg _ _ _) (hopfLaxCharGrowth_nonneg _ _ _))

/-- The clipped cost of two points on a signed characteristic is bounded by the square of
their elapsed-time difference times the squared planar speed, including a collapsed radius. -/
theorem hopfLaxChar_cost_le {τ σ c : ℝ} (p x : E) (hτ : 0 ≤ hopfLaxCharFactor τ c)
    (hσ : 0 ≤ hopfLaxCharFactor σ c) (hzτ : hopfLaxCharFactor τ c = 0 → p = 0)
    (hzσ : hopfLaxCharFactor σ c = 0 → p = 0) :
    hopfLaxCharGrowth τ c p ^ 2 + hopfLaxCharGrowth σ c p ^ 2 -
      2 * hopfLaxCharGrowth τ c p * hopfLaxCharGrowth σ c p *
        hopfLaxCos (dist (hopfLaxCharTarget τ c p x) (hopfLaxCharTarget σ c p x)) ≤
      (σ - τ) ^ 2 * (4 * c ^ 2 + ‖p‖ ^ 2) := by
  by_cases hp : p = 0
  · subst p
    simp only [hopfLaxCharTarget_zero_gradient, dist_self, hopfLaxCos_zero,
      hopfLaxCharGrowth_zero_gradient, abs_of_nonneg hτ, abs_of_nonneg hσ, norm_zero,
      zero_pow two_ne_zero, add_zero, mul_one]
    unfold hopfLaxCharFactor
    exact le_of_eq (by ring)
  · have h := char_polar_cross p x hp (lt_of_le_of_ne hτ (fun e ↦ hp (hzτ e.symm)))
      (lt_of_le_of_ne hσ (fun e ↦ hp (hzσ e.symm)))
    calc
      _ ≤ hopfLaxCharGrowth τ c p ^ 2 + hopfLaxCharGrowth σ c p ^ 2 -
          2 * (hopfLaxCharFactor τ c * hopfLaxCharFactor σ c + (τ * ‖p‖) * (σ * ‖p‖)) := by
        linarith only [h]
      _ = _ := by rw [hopfLaxCharGrowth_sq, hopfLaxCharGrowth_sq]; unfold hopfLaxCharFactor; ring

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {s a b : ℝ} {u v : H → EReal}

/-- The base trajectories and radii of a contact point satisfy the two-time cost bound
for the whole closed physical interval. -/
theorem hopfLaxCharacteristic_cost_le (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : H} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicGrowth s a u x ^ 2 + hopfLaxCharacteristicGrowth s b u x ^ 2 -
      2 * hopfLaxCharacteristicGrowth s a u x * hopfLaxCharacteristicGrowth s b u x *
        hopfLaxCos (dist (hopfLaxCharacteristicMap s a u x) (hopfLaxCharacteristicMap s b u x)) ≤
      (b - a) ^ 2 * (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) := by
  simpa only [hopfLaxCharacteristicGrowth, hopfLaxCharacteristicMap, sub_sub_sub_cancel_right]
    using hopfLaxChar_cost_le (hopfLaxContactGradient s u x) x
    (hopfLaxCharFactor_forward_nonneg hs hs' ha hu x) (hopfLaxCharFactor_forward_nonneg hs hs' hb hu x)
    (hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ha hu hls hus huv hx)
    (hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' hb hu hls hus huv hx)

variable [MeasurableSpace H] [BorelSpace H]

/-- Two finite weighted images of any source concentrated on the contact set obey the
quadratic upper estimate, even when either time is a physical endpoint. -/
theorem hkDistance_sq_hopfLaxRestriction_le (hs : 0 < s) (hs' : s < 1) (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {ν : HKMeasure H} (hν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v) :
    hkDistance (hopfLaxRestrictionMeasure hs hs' hu ν a) (hopfLaxRestrictionMeasure hs hs' hu ν b) ^ 2 ≤
      (b - a) ^ 2 * ∫ x, (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2)
        ∂ν.toFiniteMeasure.toMeasure := by
  let T (r : ℝ) := hopfLaxCharacteristicMap s r u
  let q (r : ℝ) (x : H) := (hopfLaxCharacteristicGrowth s r u x).toNNReal
  let cost (x : H) := (q a x : ℝ) ^ 2 + (q b x : ℝ) ^ 2 -
    2 * (q a x : ℝ) * (q b x : ℝ) * hopfLaxCos (dist (T a x) (T b x))
  let energy (x : H) := 4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2
  have hT (r : ℝ) := (measurable_hopfLaxCharacteristicMap hs hs' hu r).aemeasurable
    (μ := ν.toFiniteMeasure.toMeasure)
  have hq (r : ℝ) := (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu r).aemeasurable
    (μ := ν.toFiniteMeasure.toMeasure)
  obtain ⟨hc, hHK⟩ := hkDistance_sq_le_transportGrowth_of_aemeasurable ν.toFiniteMeasure
    (hT a) (hT b) (hq a) (hq b) (integrable_sq_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu ν a)
    (integrable_sq_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu ν b)
  calc
    _ ≤ ∫ x, cost x ∂ν.toFiniteMeasure.toMeasure := hHK
    _ ≤ ∫ x, (b - a) ^ 2 * energy x ∂ν.toFiniteMeasure.toMeasure := by
      apply integral_mono_ae hc ((integrable_hopfLaxCharacteristicEnergy hs hs' hu ν).const_mul _)
      filter_upwards [hν] with x hx
      simpa only [cost, q, T, energy, hopfLaxCharacteristicGrowth, hopfLaxCos,
        Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg _ _ _)] using
          hopfLaxCharacteristic_cost_le hs hs' ha hb hu hls hus huv hx
    _ = _ := integral_const_mul _ _

end Hilbert

end EVIPaper
