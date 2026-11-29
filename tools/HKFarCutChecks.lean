/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Boundary and sharpness checks for far-target removal in the cone-plan distance. -/

open EVIPaper MeasureTheory Set PhysicalCone
open scoped ENNReal

-- Target restriction needs just a measurable base. It applies even to a non-optimal plan.
example {X : Type*} [MeasurableSpace X] {F : Set X} (hF : MeasurableSet F)
    {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ ν α) :
    AdmissiblePlan μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩
      (α.map (fun p ↦ (p.1, keepOver Fᶜ p.2))) := hα.keepTarget hF.compl

-- On the empty base both cone coordinates may still carry arbitrary ordinary mass at the apex.
example (α : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty)) :
    (∫⁻ p, ENNReal.ofReal (radiusOver (univ : Set Empty) p.2 ^ 2)
      ∂(α : Measure (PhysicalCone Empty × PhysicalCone Empty))) = 0 := by
  change (∫⁻ p, ENNReal.ofReal (radiusOver (univ : Set Empty) (ConePair.coord 1 p) ^ 2)
      ∂(α : Measure (PhysicalCone Empty × PhysicalCone Empty))) = 0
  rw [lintegral_coord_radiusOver_sq MeasurableSet.univ,
    show (univ : Set Empty) = ∅ by ext x; exact x.elim, measure_empty]

-- The ball estimate applies on ℚ, which is incomplete, and allows every real radius.
example (o : ℚ) (r : ℝ) (μ ν : HKMeasure ℚ) :
    hkDistance μ ⟨ν.toFiniteMeasure.restrict (Metric.ball o (r + Real.pi / 2))⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 - ((ν.toFiniteMeasure : Measure ℚ) (Metric.ball o (r + Real.pi / 2))ᶜ).toReal +
        2 * Real.sqrt (((ν.toFiniteMeasure : Measure ℚ) (Metric.ball o (r + Real.pi / 2))ᶜ).toReal *
          ((μ.toFiniteMeasure : Measure ℚ) (Metric.ball o r)ᶜ).toReal) :=
  hkDistance_farCut_ball o r μ ν

-- The Euclidean center 0 lies outside the half-line Ω = [1,∞). Both balls are pulled back to Ω.
example (r : ℝ) (μ ν : HKMeasure (Ici (1 : ℝ))) :
    let B := fun t : ℝ ↦ (Subtype.val : Ici (1 : ℝ) → ℝ) ⁻¹' Metric.ball 0 t
    hkDistance μ ⟨ν.toFiniteMeasure.restrict (B (r + Real.pi / 2))⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 - ((ν.toFiniteMeasure : Measure _) (B (r + Real.pi / 2))ᶜ).toReal +
        2 * Real.sqrt (((ν.toFiniteMeasure : Measure _) (B (r + Real.pi / 2))ᶜ).toReal *
          ((μ.toFiniteMeasure : Measure _) (B r)ᶜ).toReal) :=
  hkDistance_farCut_preimage_ball isometry_subtype_coe.lipschitzWith 0 r μ ν

-- An empty discarded set gives the exact identity regardless of the source and target.
example (μ ν : HKMeasure ℝ) :
    hkDistance μ ν ^ 2 = hkDistance μ ⟨ν.toFiniteMeasure.restrict (∅ : Set ℝ)ᶜ⟩ ^ 2 +
      ((ν.toFiniteMeasure : Measure ℝ) ∅).toReal := by
  apply hkDistance_farTarget_sq (S := univ) MeasurableSet.univ MeasurableSet.empty
  · simp
  · simp

-- For an atom at zero, remove any target mass in the closed half-line starting exactly at π/2.
example (ν : HKMeasure ℝ) :
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass 0⟩
    hkDistance μ ν ^ 2 = hkDistance μ ⟨ν.toFiniteMeasure.restrict (Ici (Real.pi / 2))ᶜ⟩ ^ 2 +
      ((ν.toFiniteMeasure : Measure ℝ) (Ici (Real.pi / 2))).toReal := by
  apply hkDistance_farTarget_sq (S := ({0} : Set ℝ)) (measurableSet_singleton _) measurableSet_Ici
  · rintro x hx y hy
    rw [mem_singleton_iff.mp hx, Real.dist_eq, zero_sub, abs_neg]
    exact hy.trans (le_abs_self _)
  · change Measure.dirac (0 : ℝ) ({0} : Set ℝ)ᶜ = 0
    simp

-- The manuscript's distance-to-set hypothesis supplies the separated source set.
example {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {F : Set X} (hF : MeasurableSet F) (μ ν : HKMeasure X)
    (hμ : ∀ᵐ x ∂(μ.toFiniteMeasure : Measure X), Real.pi / 2 ≤ Metric.infDist x F) :
    hkDistance μ ν ^ 2 =
      hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2 + ((ν.toFiniteMeasure : Measure X) F).toReal := by
  let S := {x | Real.pi / 2 ≤ Metric.infDist x F}
  have hS : MeasurableSet S := (isClosed_le continuous_const (Metric.continuous_infDist_pt F)).measurableSet
  exact hkDistance_farTarget_sq hS hF (fun _ hx _ hy ↦ le_trans hx (Metric.infDist_le_dist_of_mem hy))
    μ ν (ae_iff.mp hμ)

-- Two unit atoms exactly π/2 apart attain the upper bound 2 for squared HK distance.
example :
    hkDistance (⟨FiniteMeasureOps.pointMass (0 : ℝ)⟩ : HKMeasure ℝ)
      ⟨FiniteMeasureOps.pointMass (Real.pi / 2)⟩ ^ 2 = 2 := by
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({Real.pi / 2} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro x hx y hy
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, Real.dist_eq, zero_sub, abs_neg]
    exact le_abs_self _
  have hz (x : ℝ) : (FiniteMeasureOps.pointMass x : Measure ℝ) ({x} : Set ℝ)ᶜ = 0 := by
    change Measure.dirac x _ = 0
    simp
  rw [hkDistance_sq_of_separated (measurableSet_singleton _) (measurableSet_singleton _)
    hsep (⟨FiniteMeasureOps.pointMass (0 : ℝ)⟩ : HKMeasure ℝ)
      ⟨FiniteMeasureOps.pointMass (Real.pi / 2)⟩ (hz _) (hz _)]
  change (Measure.dirac (0 : ℝ) univ).toReal + (Measure.dirac (Real.pi / 2) univ).toReal = 2
  norm_num

-- Two separated probabilities attain the largest SHK angle.
example {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : SHKMeasure X)
    (hμ : (μ.toProbabilityMeasure : Measure X) Sᶜ = 0) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0) :
    dist μ ν = Real.pi / 2 := by
  rw [SHKMeasure.dist_eq_arccos,
    hkDistance_sq_of_separated hS hF hsep μ.toHKMeasure ν.toHKMeasure hμ hν]
  change Real.arccos (1 - (((μ.toProbabilityMeasure : Measure X) univ).toReal +
    ((ν.toProbabilityMeasure : Measure X) univ).toReal) / 2) = _
  norm_num [Real.arccos_zero]

-- With the same unit atom at the boundary of the discarded region on both sides, any
-- coefficient in place of 2 must be at least 2, even for a ball of positive source radius.
example (C : ℝ) :
    let x := 1 + Real.pi / 2
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass x⟩
    let F := (Metric.ball (0 : ℝ) x)ᶜ
    let a := ((μ.toFiniteMeasure : Measure ℝ) F).toReal
    let ε := ((μ.toFiniteMeasure : Measure ℝ) (Metric.ball (0 : ℝ) 1)ᶜ).toReal
    hkDistance μ ⟨μ.toFiniteMeasure.restrict Fᶜ⟩ ^ 2 ≤
      hkDistance μ μ ^ 2 - a + C * Real.sqrt (a * ε) → 2 ≤ C := by
  intro x μ F a ε h
  have hx : 0 < x := by dsimp [x]; linarith [Real.pi_pos]
  have hd : dist x 0 = x := by rw [Real.dist_eq, sub_zero, abs_of_pos hx]
  have ho : x ∉ Metric.ball 0 x := by simp [Metric.mem_ball, hd]
  have hi : x ∉ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, hd]
    dsimp [x]
    linarith [Real.pi_pos]
  have ha : a = 1 := by change (Measure.dirac x (Metric.ball 0 x)ᶜ).toReal = 1; simp [ho]
  have he : ε = 1 := by change (Measure.dirac x (Metric.ball (0 : ℝ) 1)ᶜ).toReal = 1; simp [hi]
  have hz : μ.toFiniteMeasure.restrict Fᶜ = 0 := by
    apply (FiniteMeasure.restrict_eq_zero_iff _ _).mpr
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    change Measure.dirac x ((Metric.ball 0 x)ᶜ)ᶜ = 0
    simp [ho]
  rw [hz, hkDistance_zero_right_sq, hkDistance_self, ha, he] at h
  have hm : ((μ.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
    change (Measure.dirac x univ).toReal = 1
    simp
  rw [hm] at h
  norm_num at h
  linarith
