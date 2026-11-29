module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.BorelWeakDuality
public import EVIPaper.Found.E.LETOptimizerContact

/-! codex. The logarithmic Borel potentials of LMS23 Theorem 2.14(2), constructed
from the marginal densities of an ordinary optimizer on a conull rectangle. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

private theorem exp_scaled_log {c : ℝ} (hc : c ≠ 0) (z : ℝ≥0∞) :
    EReal.exp ((c : EReal) * (((c⁻¹ : ℝ) : EReal) * ENNReal.log z)) = z := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul, ENNReal.exp_log]

private theorem scaled_log_exp {c : ℝ} (hc : c ≠ 0) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ENNReal.log (EReal.exp ((c : EReal) * z)) = z := by
  rw [EReal.log_exp, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, one_mul]

/-- The source exponential factor recovers the original extended potential by scaling its log. -/
theorem dualSourceFactor_log_inverse {τ : ℝ} (hτ : 0 < τ) (a : EReal) :
    (((2 * τ)⁻¹ : ℝ) : EReal) * ENNReal.log (dualSourceFactor τ a) = a :=
  scaled_log_exp (by positivity) a

/-- The target factor has the inverse logarithm with negative scale. -/
theorem dualTargetFactor_log_inverse {τ : ℝ} (hτ : 0 < τ) (b : EReal) :
    (((-(2 * τ))⁻¹ : ℝ) : EReal) * ENNReal.log (dualTargetFactor τ b) = b :=
  scaled_log_exp (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hτ.ne')) b

theorem dualSourceFactor_injective {τ : ℝ} (hτ : 0 < τ) :
    Function.Injective (dualSourceFactor τ) := by
  apply Function.LeftInverse.injective (g := fun d ↦ (((2 * τ)⁻¹ : ℝ) : EReal) * ENNReal.log d)
  exact dualSourceFactor_log_inverse hτ

theorem dualTargetFactor_injective {τ : ℝ} (hτ : 0 < τ) :
    Function.Injective (dualTargetFactor τ) := by
  apply Function.LeftInverse.injective (g := fun d ↦ (((-(2 * τ))⁻¹ : ℝ) : EReal) * ENNReal.log d)
  exact dualTargetFactor_log_inverse hτ

namespace LogEntropyTransport

variable {X : Type*}

/-- The source takes the positive-scale logarithm on its prescribed set
and the value positive infinity off that set. -/
noncomputable def logDensitySourcePotential (τ : ℝ) (S : Set X) (d : X → ℝ≥0∞) (x : X) : EReal :=
  open Classical in
  if x ∈ S then (((2 * τ)⁻¹ : ℝ) : EReal) * ENNReal.log (d x) else ⊤

/-- The target takes the negative-scale logarithm on its prescribed set
and the value negative infinity off that set. -/
noncomputable def logDensityTargetPotential (τ : ℝ) (T : Set X) (d : X → ℝ≥0∞) (y : X) : EReal :=
  open Classical in
  if y ∈ T then (((-(2 * τ))⁻¹ : ℝ) : EReal) * ENNReal.log (d y) else ⊥

theorem dualSourceFactor_logDensitySourcePotential {τ : ℝ} (hτ : 0 < τ) {S : Set X}
    (d : X → ℝ≥0∞) {x : X} (hx : x ∈ S) :
    dualSourceFactor τ (logDensitySourcePotential τ S d x) = d x := by
  rw [logDensitySourcePotential, ite_eq_left hx]
  exact exp_scaled_log (by positivity) (d x)

theorem dualTargetFactor_logDensityTargetPotential {τ : ℝ} (hτ : 0 < τ) {T : Set X}
    (d : X → ℝ≥0∞) {y : X} (hy : y ∈ T) :
    dualTargetFactor τ (logDensityTargetPotential τ T d y) = d y := by
  rw [logDensityTargetPotential, ite_eq_left hy]
  exact exp_scaled_log (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hτ.ne')) (d y)

variable [MeasurableSpace X]

theorem measurable_logDensitySourcePotential (τ : ℝ) {S : Set X} {d : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hd : Measurable d) : Measurable (logDensitySourcePotential τ S d) :=
  Measurable.ite hS (measurable_const.mul hd.ennreal_log) measurable_const

theorem measurable_logDensityTargetPotential (τ : ℝ) {T : Set X} {d : X → ℝ≥0∞}
    (hT : MeasurableSet T) (hd : Measurable d) : Measurable (logDensityTargetPotential τ T d) :=
  Measurable.ite hT (measurable_const.mul hd.ennreal_log) measurable_const

variable [PseudoMetricSpace X]

/-- Measurability, finite exponential integrals, global logarithmic admissibility and
attainment of the signed Borel dual objective in LMS23 (2.36)–(2.37). -/
structure IsBorelOptimalDualPair (μ ν : FiniteMeasure X) (τ : ℝ) (φ₀ φ₁ : X → EReal) : Prop where
  measurable_source : Measurable φ₀
  measurable_target : Measurable φ₁
  sourceFactor_lt_top : (∫⁻ x, dualSourceFactor τ (φ₀ x) ∂μ.toMeasure) < ⊤
  targetFactor_lt_top : (∫⁻ y, dualTargetFactor τ (φ₁ y) ∂ν.toMeasure) < ⊤
  admissible : ∀ x y, dist x y < Real.pi / 2 →
    φ₁ y ≤ φ₀ x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)
  sourcePotential_integrable : Integrable (fun x ↦ (dualSourcePotential τ (φ₀ x)).toReal) μ.toMeasure
  targetPotential_integrable : Integrable (fun y ↦ (dualTargetPotential τ (φ₁ y)).toReal) ν.toMeasure
  value_eq : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 / (2 * τ) =
    (∫ y, (dualTargetPotential τ (φ₁ y)).toReal ∂ν.toMeasure) -
      ∫ x, (dualSourcePotential τ (φ₀ x)).toReal ∂μ.toMeasure

private theorem scaled_log_le_of_cos_sq_le {τ d : ℝ} {a b : ℝ≥0∞} (hτ : 0 < τ)
    (hd : 0 ≤ d) (hs : d < Real.pi / 2) (hp : Real.cos d ^ 2 ≤ a.toReal * b.toReal) :
    (((-(2 * τ))⁻¹ : ℝ) : EReal) * ENNReal.log b ≤
      (((2 * τ)⁻¹ : ℝ) : EReal) * ENNReal.log a + ((-Real.log (Real.cos d) / τ : ℝ) : EReal) := by
  have hc : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs⟩
  have hab := (sq_pos_of_pos hc).trans_le hp
  have ha : 0 < a.toReal := pos_of_mul_pos_left hab ENNReal.toReal_nonneg
  have hb : 0 < b.toReal := pos_of_mul_pos_right hab ENNReal.toReal_nonneg
  have hl := Real.log_le_log (sq_pos_of_pos hc) hp
  rw [Real.log_pow, Real.log_mul ha.ne' hb.ne'] at hl
  rw [ENNReal.log_pos_real' ha, ENNReal.log_pos_real' hb, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  field_simp
  norm_num at hl
  linarith only [hl]

omit [MeasurableSpace X] in
/-- A product lower bound on the prescribed rectangle suffices for the short-distance
logarithmic constraint at every pair of base points, including both complements. -/
theorem logDensityPotentials_admissible {τ : ℝ} (hτ : 0 < τ) {S T : Set X} {a b : X → ℝ≥0∞}
    (hp : ∀ x ∈ S, ∀ y ∈ T, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      (a x).toReal * (b y).toReal) (x y : X) (hd : dist x y < Real.pi / 2) :
    logDensityTargetPotential τ T b y ≤ logDensitySourcePotential τ S a x +
      ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · rw [logDensitySourcePotential, ite_eq_left hx, logDensityTargetPotential, ite_eq_left hy]
      exact scaled_log_le_of_cos_sq_le hτ dist_nonneg hd ((min_eq_left hd.le) ▸ hp x hx y hy)
    · simp [logDensityTargetPotential, hy]
  · simp [logDensitySourcePotential, hx]

variable [BorelSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- The two explicit Borel potentials attain the true dual value if their optimizer's density
product dominates the squared truncated cosine throughout the supplied conull rectangle. -/
theorem isBorelOptimalDualPair_logDensity_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {τ : ℝ} (hτ : 0 < τ) {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμ : μ.toMeasure Sᶜ = 0) (hν : ν.toMeasure Tᶜ = 0)
    (hprod : ∀ x ∈ S, ∀ y ∈ T, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      ((γ.1 : Measure (X × X)).fst.rnDeriv μ x).toReal *
        ((γ.1 : Measure (X × X)).snd.rnDeriv ν y).toReal) :
    IsBorelOptimalDualPair μ ν τ
      (logDensitySourcePotential τ S ((γ.1 : Measure (X × X)).fst.rnDeriv μ))
      (logDensityTargetPotential τ T ((γ.1 : Measure (X × X)).snd.rnDeriv ν)) := by
  let a := (γ.1 : Measure (X × X)).fst.rnDeriv μ
  let b := (γ.1 : Measure (X × X)).snd.rnDeriv ν
  let φ := logDensitySourcePotential τ S a
  let ψ := logDensityTargetPotential τ T b
  have mφ : Measurable φ := measurable_logDensitySourcePotential τ hS (Measure.measurable_rnDeriv _ _)
  have mψ : Measurable ψ := measurable_logDensityTargetPotential τ hT (Measure.measurable_rnDeriv _ _)
  have eφ : (fun x ↦ dualSourceFactor τ (φ x)) =ᵐ[μ.toMeasure] a :=
    (ae_iff.mpr hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ S).mono
      fun _ hx ↦ dualSourceFactor_logDensitySourcePotential hτ a hx
  have eψ : (fun y ↦ dualTargetFactor τ (ψ y)) =ᵐ[ν.toMeasure] b :=
    (ae_iff.mpr hν : ∀ᵐ y ∂ν.toMeasure, y ∈ T).mono
      fun _ hy ↦ dualTargetFactor_logDensityTargetPotential hτ b hy
  have fφ : (∫⁻ x, dualSourceFactor τ (φ x) ∂μ.toMeasure) < ⊤ := by
    rw [lintegral_congr_ae eφ, show (∫⁻ x, a x ∂μ.toMeasure) = _ from Measure.lintegral_rnDeriv γ.2.1]
    exact measure_lt_top _ _
  have fψ : (∫⁻ y, dualTargetFactor τ (ψ y) ∂ν.toMeasure) < ⊤ := by
    rw [lintegral_congr_ae eψ, show (∫⁻ y, b y ∂ν.toMeasure) = _ from Measure.lintegral_rnDeriv γ.2.2]
    exact measure_lt_top _ _
  have hadm := logDensityPotentials_admissible hτ hprod
  have hw := hk_weak_duality_extended ⟨μ⟩ ⟨ν⟩ hτ mφ mψ fφ fψ hadm
  refine ⟨mφ, mψ, fφ, fψ, hadm, hw.1, hw.2.1, ?_⟩
  have vφ : (fun x ↦ (dualSourcePotential τ (φ x)).toReal) =ᵐ[μ.toMeasure]
      fun x ↦ ((a x).toReal - 1) / (2 * τ) := by
    filter_upwards [dualSourcePotential_ae_eq_real μ.toMeasure τ mφ fφ, eφ] with x hu hx
    rw [hu, EReal.toReal_coe, hx]
  have vψ : (fun y ↦ (dualTargetPotential τ (ψ y)).toReal) =ᵐ[ν.toMeasure]
      fun y ↦ (1 - (b y).toReal) / (2 * τ) := by
    filter_upwards [dualTargetPotential_ae_eq_real ν.toMeasure τ mψ fψ, eψ] with y hv hy
    rw [hv, EReal.toReal_coe, hy]
  exact (hkDistance_sq_div_eq_integral_rnDeriv_of_minimizes γ hmin hτ).trans
    (congrArg₂ (· - ·) (integral_congr_ae vψ).symm (integral_congr_ae vφ).symm)

end LogEntropyTransport
end EVIPaper
