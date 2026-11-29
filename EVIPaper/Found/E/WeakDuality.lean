module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.M.TargetCut

/-!
# Weak duality for the cone definition of HK

codex, 2026-11-21. A positive radius in an admissible plan obeys every full-measure
condition imposed on the corresponding homogeneous marginal. This yields the
weak dual bound for finite measurable potentials and the finite-pair product
criterion of LMS23 (2.40) for extended nonnegative factors.
-/

@[expose] public section

namespace EVIPaper

open PhysicalCone MeasureTheory Set
open scoped ENNReal

private theorem weakFactor_cross {d r s A B : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s)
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
      nlinarith [congrArg (fun v : ℝ ↦ r ^ 2 * v) (Real.sq_sqrt hA),
        congrArg (fun v : ℝ ↦ s ^ 2 * v) (Real.sq_sqrt hB)]

variable {X : Type*}

private theorem positive_radial_factor_bound [PseudoMetricSpace X]
    (p q : X × Ioi (0 : ℝ)) (a b : ℝ≥0∞)
    (hab : a ≠ ⊤ → b ≠ ⊤ →
      ENNReal.ofReal (Real.cos (min (dist p.1 q.1) (Real.pi / 2)) ^ 2) ≤ a * b) :
    ENNReal.ofReal (p.2.1 ^ 2) + ENNReal.ofReal (q.2.1 ^ 2) ≤
      (ENNReal.ofReal (p.2.1 ^ 2) * a + ENNReal.ofReal (q.2.1 ^ 2) * b) + cost (positive p) (positive q) := by
  by_cases ha : a = ⊤
  · simp [ha, (ENNReal.ofReal_pos.mpr (sq_pos_of_pos p.2.2)).ne']
  by_cases hb : b = ⊤
  · simp [hb, (ENNReal.ofReal_pos.mpr (sq_pos_of_pos q.2.2)).ne']
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ha hb) (hab ha hb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have hcross := weakFactor_cross dist_nonneg p.2.2.le q.2.2.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg h
  have hc := costSq_nonneg (positive p) (positive q)
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg), cost,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)) hc]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ _ + (p.2.1 ^ 2 + q.2.1 ^ 2 - 2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi))
  linarith only [hcross]

variable [MeasurableSpace X]

/-- A full-measure endpoint set contains the bases of almost every positive-radius endpoint
of a finite cone-pair plan. The apex needs no base point. -/
theorem ae_positive_mem_of_homogeneousMarginalAt {s : Set X} (hs : MeasurableSet s) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (h : homogeneousMarginalAt i α sᶜ = 0) :
    ∀ᵐ z ∂(α : Measure _), ∀ p : X × Ioi (0 : ℝ), ConePair.coord i z = positive p → p.1 ∈ s := by
  have hz := (lintegral_eq_zero_iff (((measurable_radiusOver hs.compl).comp
    (ConePair.measurable_coord i)).pow_const 2).ennreal_ofReal).mp
    ((lintegral_coord_radiusOver_sq hs.compl i α).trans h)
  filter_upwards [hz] with z hz p hp
  by_contra hnot
  change ENNReal.ofReal (radiusOver sᶜ (ConePair.coord i z) ^ 2) = 0 at hz
  rw [hp] at hz
  simp [radiusOver, linearTest, positive, hnot, (sq_pos_of_pos p.2.2).not_ge] at hz

private theorem lintegral_liftTest_coord (i : Fin 2) (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂homogeneousMarginalAt i α) =
      ∫⁻ p, liftTest f (ConePair.coord i p) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
  change (∫⁻ x, f x ∂homogeneousMarginal ((α : Measure _).map (ConePair.coord i))) = _
  rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf) (ConePair.measurable_coord i)]

variable [PseudoMetricSpace X]

/-- Nonnegative extended factors give a primal HK bound. Only finite pairs of factor values
in the specified full-measure rectangle require a pointwise product inequality. -/
theorem hkCostInf_ennreal_factor_bound_on (μ ν : HKMeasure X) {A B : X → ℝ≥0∞} {s t : Set X}
    (mA : Measurable A) (mB : Measurable B) (ms : MeasurableSet s) (mt : MeasurableSet t)
    (hμ : (μ.toFiniteMeasure : Measure X) sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) tᶜ = 0)
    (hab : ∀ x ∈ s, ∀ y ∈ t, A x ≠ ⊤ → B y ≠ ⊤ →
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ A x * B y) :
    (μ.toFiniteMeasure : Measure X) univ + (ν.toFiniteMeasure : Measure X) univ ≤
      ((∫⁻ x, A x ∂(μ.toFiniteMeasure : Measure X)) + (∫⁻ y, B y ∂(ν.toFiniteMeasure : Measure X))) +
        hkCostInf μ ν := by
  unfold hkCostInf
  rw [ENNReal.add_iInf]
  apply le_iInf
  rintro ⟨α, h⟩
  have hfst : (∫⁻ x, A x ∂(μ.toFiniteMeasure : Measure X)) =
      ∫⁻ p, liftTest A p.1 ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
    simpa only [ConePair.coord, ite_true, h.1] using lintegral_liftTest_coord 0 α mA
  have hsnd : (∫⁻ y, B y ∂(ν.toFiniteMeasure : Measure X)) =
      ∫⁻ p, liftTest B p.2 ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
    simpa only [ConePair.coord, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, h.2] using
      lintegral_liftTest_coord 1 α mB
  have m₀ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  have mf : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest A p.1) :=
    (measurable_liftTest mA).comp measurable_fst
  have mg : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest B p.2) :=
    (measurable_liftTest mB).comp measurable_snd
  have mfg : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ liftTest A p.1 + liftTest B p.2) :=
    mf.add mg
  rw [← h.first_radial_moment, ← h.second_radial_moment, hfst, hsnd, conePlanCost,
    ← lintegral_add_left m₀, ← lintegral_add_left mf, ← lintegral_add_left mfg]
  apply lintegral_mono_ae
  rw [← h.1] at hμ
  rw [← h.2] at hν
  filter_upwards [ae_positive_mem_of_homogeneousMarginalAt ms 0 α hμ,
    ae_positive_mem_of_homogeneousMarginalAt mt 1 α hν] with z hz₀ hz₁
  rcases z with ⟨⟨u | p⟩, ⟨v | q⟩⟩
  · simp [radius, liftTest, cost, costSq]
  · simp [radius, liftTest, cost, costSq]
  · simp [radius, liftTest, cost, costSq]
  · exact positive_radial_factor_bound p q (A p.1) (B q.1) (hab p.1 (hz₀ p rfl) q.1 (hz₁ q rfl))

/-- Real-valued factors need only be nonnegative on their respective good sets. -/
theorem hkCostInf_factor_bound_on (μ ν : HKMeasure X) {A B : X → ℝ} {s t : Set X}
    (mA : Measurable A) (mB : Measurable B) (ms : MeasurableSet s) (mt : MeasurableSet t)
    (hμ : (μ.toFiniteMeasure : Measure X) sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) tᶜ = 0)
    (hA : ∀ x ∈ s, 0 ≤ A x) (hB : ∀ y ∈ t, 0 ≤ B y)
    (hab : ∀ x ∈ s, ∀ y ∈ t, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤ A x * B y) :
    (μ.toFiniteMeasure : Measure X) univ + (ν.toFiniteMeasure : Measure X) univ ≤
      ((∫⁻ x, ENNReal.ofReal (A x) ∂(μ.toFiniteMeasure : Measure X)) +
       (∫⁻ y, ENNReal.ofReal (B y) ∂(ν.toFiniteMeasure : Measure X))) + hkCostInf μ ν := by
  apply hkCostInf_ennreal_factor_bound_on μ ν mA.ennreal_ofReal mB.ennreal_ofReal ms mt hμ hν
  intro x hx y hy _ _
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (hA x hx),
    ENNReal.toReal_ofReal (hB y hy)] using hab x hx y hy

/-- The finite-potential weak dual bound. Each sign hypothesis is needed only almost
everywhere for its own endpoint. The cosine uses the angular cutoff π/2. -/
theorem hk_weak_duality (μ ν : HKMeasure X) (τ : ℝ) {f g : X → ℝ}
    (mf : Measurable f) (mg : Measurable g) (hf : Integrable f (μ.toFiniteMeasure : Measure X))
    (hg : Integrable g (ν.toFiniteMeasure : Measure X))
    (hA : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, 0 ≤ 1 + 2 * τ * f x)
    (hB : ∀ᵐ y ∂ν.toFiniteMeasure.toMeasure, 0 ≤ 1 - 2 * τ * g y)
    (hab : ∀ x y, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      (1 + 2 * τ * f x) * (1 - 2 * τ * g y)) :
    2 * τ * ((∫ y, g y ∂(ν.toFiniteMeasure : Measure X)) -
      ∫ x, f x ∂(μ.toFiniteMeasure : Measure X)) ≤ hkDistance μ ν ^ 2 := by
  have mA : Measurable (fun x ↦ 1 + 2 * τ * f x) := measurable_const.add (mf.const_mul _)
  have mB : Measurable (fun y ↦ 1 - 2 * τ * g y) := measurable_const.sub (mg.const_mul _)
  have h := hkCostInf_factor_bound_on μ ν mA mB
    (measurableSet_le measurable_const mA) (measurableSet_le measurable_const mB)
    (ae_iff.mp hA) (ae_iff.mp hB) (fun _ hx ↦ hx) (fun _ hy ↦ hy) (fun x _ y _ ↦ hab x y)
  have iA : Integrable (fun x ↦ 1 + 2 * τ * f x) (μ.toFiniteMeasure : Measure X) :=
    (integrable_const (μ := (μ.toFiniteMeasure : Measure X)) (1 : ℝ)).add
    (hf.const_mul (2 * τ))
  have iB : Integrable (fun y ↦ 1 - 2 * τ * g y) (ν.toFiniteMeasure : Measure X) :=
    (integrable_const (μ := (ν.toFiniteMeasure : Measure X)) (1 : ℝ)).sub
    (hg.const_mul (2 * τ))
  rw [← ofReal_integral_eq_lintegral_ofReal iA hA,
    ← ofReal_integral_eq_lintegral_ofReal iB hB] at h
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hkCostInf_ne_top μ ν⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (hkCostInf_ne_top μ ν), ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at hr
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hA),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hB),
    integral_add (integrable_const _) (hf.const_mul _), integral_sub (integrable_const _) (hg.const_mul _),
    integral_const_mul, integral_const_mul] at hr
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at hr
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith

end EVIPaper
