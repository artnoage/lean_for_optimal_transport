/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.Basic
import EVIPaper.Found.M.HomogeneousCalculus

/-! Author: codex. Primal proof of the lower bound in R6 §3(g), Step C. -/

namespace Codex.EVI.R6

open EVIPaper EVIPaper.PhysicalCone MeasureTheory Set
open scoped ENNReal

/-- The angle in the physical cost is capped at π. The potential condition uses π/2. -/
theorem cone_cross_bound {d r s A B : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : Real.cos (min d (Real.pi / 2)) ^ 2 ≤ A * B) :
    2 * r * s * Real.cos (min d Real.pi) ≤ r ^ 2 * A + s ^ 2 * B := by
  have hc : Real.cos (min d Real.pi) ≤ Real.cos (min d (Real.pi / 2)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_min hd (by positivity)) (min_le_right _ _)
      (min_le_min_left _ (by linarith [Real.pi_pos]))
  have hroot := hc.trans (Real.le_sqrt_of_sq_le hab)
  rw [Real.sqrt_mul hA] at hroot
  calc
    _ ≤ 2 * r * s * (Real.sqrt A * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ _ := by
      have h := sq_nonneg (r * Real.sqrt A - s * Real.sqrt B)
      ring_nf at h ⊢
      nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB,
        congrArg (fun v : ℝ ↦ r ^ 2 * v) (Real.sq_sqrt hA),
        congrArg (fun v : ℝ ↦ s ^ 2 * v) (Real.sq_sqrt hB)]

variable {X : Type*}

private theorem radial_bound [PseudoMetricSpace X] {A B : X → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ y, 0 ≤ B y)
    (hab : ∀ x y, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤ A x * B y)
    (p q : PhysicalCone X) :
    ENNReal.ofReal (radius p ^ 2) + ENNReal.ofReal (radius q ^ 2) ≤
      (liftTest (fun x ↦ ENNReal.ofReal (A x)) p +
       liftTest (fun y ↦ ENNReal.ofReal (B y)) q) + cost p q := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · simp [radius, liftTest, cost, costSq]
  · simp [radius, liftTest, cost, costSq]
  · simp [radius, liftTest, cost, costSq]
  · change ENNReal.ofReal (p.2.1 ^ 2) + ENNReal.ofReal (q.2.1 ^ 2) ≤
      (ENNReal.ofReal (p.2.1 ^ 2) * ENNReal.ofReal (A p.1) +
       ENNReal.ofReal (q.2.1 ^ 2) * ENNReal.ofReal (B q.1)) +
      ENNReal.ofReal (p.2.1 ^ 2 + q.2.1 ^ 2 -
        2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi))
    have hcost := costSq_nonneg (positive p) (positive q)
    change 0 ≤ p.2.1 ^ 2 + q.2.1 ^ 2 - 2 * p.2.1 * q.2.1 *
      Real.cos (min (dist p.1 q.1) Real.pi) at hcost
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hA _)) (mul_nonneg (sq_nonneg _) (hB _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (sq_nonneg _) (hA _))
        (mul_nonneg (sq_nonneg _) (hB _))) hcost]
    have hcross := cone_cross_bound dist_nonneg p.2.2.le q.2.2.le
      (hA p.1) (hB q.1) (hab p.1 q.1)
    exact ENNReal.ofReal_le_ofReal (by linarith only [hcross])

private theorem coord_lift [MeasurableSpace X] (i : Fin 2) (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂homogeneousMarginalAt i α) =
      ∫⁻ p, liftTest f (ConePair.coord i p) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
  change (∫⁻ x, f x ∂homogeneousMarginal
    ((α : Measure (PhysicalCone X × PhysicalCone X)).map (ConePair.coord i))) = _
  rw [lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) (ConePair.measurable_coord i)]

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- Weak duality for two nonnegative measurable factors, directly for the HK infimum.
There is no optimal-plan, boundedness, continuity or strong duality assumption. -/
theorem hkCostInf_factor_bound (μ ν : HKMeasure X) {A B : X → ℝ}
    (mA : Measurable A) (mB : Measurable B) (hA : ∀ x, 0 ≤ A x) (hB : ∀ y, 0 ≤ B y)
    (hab : ∀ x y, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤ A x * B y) :
    (μ.toFiniteMeasure : Measure X) univ + (ν.toFiniteMeasure : Measure X) univ ≤
      ((∫⁻ x, ENNReal.ofReal (A x) ∂(μ.toFiniteMeasure : Measure X)) +
       (∫⁻ y, ENNReal.ofReal (B y) ∂(ν.toFiniteMeasure : Measure X))) + hkCostInf μ ν := by
  unfold hkCostInf
  rw [ENNReal.add_iInf]
  apply le_iInf
  rintro ⟨α, h⟩
  let f := fun x ↦ ENNReal.ofReal (A x)
  let g := fun y ↦ ENNReal.ofReal (B y)
  have hfst : (∫⁻ x, f x ∂(μ.toFiniteMeasure : Measure X)) =
      ∫⁻ p, liftTest f p.1 ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
    simpa only [ConePair.coord, ite_true, h.1] using coord_lift 0 α (f := f) mA.ennreal_ofReal
  have hsnd : (∫⁻ y, g y ∂(ν.toFiniteMeasure : Measure X)) =
      ∫⁻ p, liftTest g p.2 ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
    simpa only [ConePair.coord, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, h.2] using
      coord_lift 1 α (f := g) mB.ennreal_ofReal
  have m₀ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  have mf : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest f p.1) :=
    (measurable_liftTest mA.ennreal_ofReal).comp measurable_fst
  have mg : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest g p.2) :=
    (measurable_liftTest mB.ennreal_ofReal).comp measurable_snd
  have mfg : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest f p.1 + liftTest g p.2) :=
    mf.add mg
  rw [← h.first_radial_moment, ← h.second_radial_moment, hfst, hsnd, conePlanCost,
    ← lintegral_add_left m₀, ← lintegral_add_left mf, ← lintegral_add_left mfg]
  exact lintegral_mono (fun p ↦ radial_bound hA hB hab p.1 p.2)

/-- R6 Step C for integrable measurable potentials and the concrete HK distance. -/
theorem hk_weak_duality (μ ν : HKMeasure X) (τ : ℝ) {f g : X → ℝ}
    (mf : Measurable f) (mg : Measurable g) (hf : Integrable f (μ.toFiniteMeasure : Measure X))
    (hg : Integrable g (ν.toFiniteMeasure : Measure X))
    (hA : ∀ x, 0 ≤ 1 + 2 * τ * f x) (hB : ∀ y, 0 ≤ 1 - 2 * τ * g y)
    (hab : ∀ x y, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      (1 + 2 * τ * f x) * (1 - 2 * τ * g y)) :
    2 * τ * ((∫ y, g y ∂(ν.toFiniteMeasure : Measure X)) -
      ∫ x, f x ∂(μ.toFiniteMeasure : Measure X)) ≤ hkDistance μ ν ^ 2 := by
  have h := hkCostInf_factor_bound μ ν (measurable_const.add (mf.const_mul _))
    (measurable_const.sub (mg.const_mul _)) hA hB hab
  have iA := (integrable_const (μ := (μ.toFiniteMeasure : Measure X)) (1 : ℝ)).add
    (hf.const_mul (2 * τ))
  have iB := (integrable_const (μ := (ν.toFiniteMeasure : Measure X)) (1 : ℝ)).sub
    (hg.const_mul (2 * τ))
  rw [← ofReal_integral_eq_lintegral_ofReal iA (Filter.Eventually.of_forall hA),
    ← ofReal_integral_eq_lintegral_ofReal iB (Filter.Eventually.of_forall hB)] at h
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hkCostInf_ne_top μ ν⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (hkCostInf_ne_top μ ν), ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at hr
  simp only [Pi.add_apply, Pi.sub_apply] at hr
  rw [ENNReal.toReal_ofReal (integral_nonneg (μ := (μ.toFiniteMeasure : Measure X)) hA),
    ENNReal.toReal_ofReal (integral_nonneg (μ := (ν.toFiniteMeasure : Measure X)) hB),
    integral_add (integrable_const _) (hf.const_mul _), integral_sub (integrable_const _) (hg.const_mul _),
    integral_const_mul, integral_const_mul] at hr
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at hr
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith

/-- The bounds in LMS23 (4.16) ensure the signs required by AM-GM. -/
theorem interior_factors {a b f g : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hf : -(1 / (2 * (1-a))) ≤ f) (hg : g ≤ 1 / (2 * b)) :
    0 < 1 + 2 * (b-a) * f ∧ 0 < 1 - 2 * (b-a) * g := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  have ha1 : 0 < 1-a := by linarith
  have hb0 := ha.trans hab
  have hleft := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (b-a) by positivity)
  have hright := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * (b-a) by positivity)
  constructor
  · have h : 0 < 1 + 2 * (b-a) * -(1 / (2 * (1-a))) := by
      field_simp
      nlinarith
    linarith
  · have h : 0 < 1 - 2 * (b-a) * (1 / (2 * b)) := by
      field_simp
      linarith
    linarith

private theorem integrable_of_range {Y : Type*} [MeasurableSpace Y]
    (m : Measure Y) [IsFiniteMeasure m] {f : Y → ℝ} (mf : Measurable f)
    {L U : ℝ} (h : ∀ x, f x ∈ Icc L U) : Integrable f m := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound mf.aestronglyMeasurable (max (-L) U)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [(h x).1, le_max_left (-L) U], (h x).2.trans (le_max_right _ _)⟩

/-- R6 §3(g), Step C, using exactly the interior time range (4.16), the
product inequality (4.20), and measurability of the two potentials. -/
theorem interior_HK_lower_bound (μ ν : HKMeasure X) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) {f g : X → ℝ}
    (mf : Measurable f) (mg : Measurable g)
    (hfa : ∀ x, f x ∈ Icc (-(1 / (2 * (1-a)))) (1 / (2 * a)))
    (hgb : ∀ y, g y ∈ Icc (-(1 / (2 * (1-b)))) (1 / (2 * b)))
    (hprod : ∀ x y, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      (1 + 2 * (b-a) * f x) * (1 - 2 * (b-a) * g y)) :
    2 * (b-a) * ((∫ y, g y ∂(ν.toFiniteMeasure : Measure X)) -
      ∫ x, f x ∂(μ.toFiniteMeasure : Measure X)) ≤ hkDistance μ ν ^ 2 := by
  have hsign x := interior_factors ha hab hb (hfa x).1 (hgb x).2
  exact hk_weak_duality μ ν (b-a) mf mg (integrable_of_range _ mf hfa)
    (integrable_of_range _ mg hgb) (fun x ↦ (hsign x).1.le) (fun y ↦ (hsign y).2.le) hprod

#print axioms cone_cross_bound
#print axioms hkCostInf_factor_bound
#print axioms hk_weak_duality
#print axioms interior_factors
#print axioms interior_HK_lower_bound

end Codex.EVI.R6
