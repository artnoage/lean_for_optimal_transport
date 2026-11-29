module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ReactionUniqueness
public import EVIPaper.Found.G.Transfer
public import EVIPaper.Inst.Sec2.HKMeasure

/-! Author: codex. The angular pure reaction path of Section 3 on actual probability measures. -/

@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The probability with weights cos²(πt/2) and sin²(πt/2). The norm supplies a
nonnegative radius for every real t and preserves its square. -/
noncomputable def reactionCurve (μ ν : SHKMeasure X) (t : ℝ) : SHKMeasure X :=
  equivMassOne.symm ⟨HKMeasure.radialMixture μ.toHKMeasure ν.toHKMeasure
    ‖Real.cos (t * (Real.pi / 2))‖₊ ‖Real.sin (t * (Real.pi / 2))‖₊, by
    change (((‖Real.cos _‖₊ ^ 2 • μ.toProbabilityMeasure.toFiniteMeasure +
      ‖Real.sin _‖₊ ^ 2 • ν.toProbabilityMeasure.toFiniteMeasure) univ : ℝ≥0) : ℝ) = 1
    simpa only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply,
      ProbabilityMeasure.toFiniteMeasure_apply, ProbabilityMeasure.coeFn_univ, smul_eq_mul, mul_one,
      NNReal.coe_add, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs] using
      Real.cos_sq_add_sin_sq (t * (Real.pi / 2))⟩

theorem reactionCurve_toHKMeasure (μ ν : SHKMeasure X) (t : ℝ) :
    (reactionCurve μ ν t).toHKMeasure = HKMeasure.radialMixture μ.toHKMeasure ν.toHKMeasure
      ‖Real.cos (t * (Real.pi / 2))‖₊ ‖Real.sin (t * (Real.pi / 2))‖₊ := rfl

@[simp] theorem reactionCurve_zero (μ ν : SHKMeasure X) : reactionCurve μ ν 0 = μ := by
  apply equivMassOne.injective
  apply Subtype.ext
  change (reactionCurve μ ν 0).toHKMeasure = μ.toHKMeasure
  simp [reactionCurve_toHKMeasure]

@[simp] theorem reactionCurve_one (μ ν : SHKMeasure X) : reactionCurve μ ν 1 = ν := by
  apply equivMassOne.injective
  apply Subtype.ext
  change (reactionCurve μ ν 1).toHKMeasure = ν.toHKMeasure
  simp [reactionCurve_toHKMeasure]

private theorem hk_mass_one (μ : SHKMeasure X) :
    ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := (equivMassOne μ).2

private theorem reaction_angles {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.cos (u * (Real.pi / 2)) ∧ 0 ≤ Real.sin (u * (Real.pi / 2)) := by
  have h₀ := mul_nonneg hu.1 (show 0 ≤ Real.pi / 2 by positivity)
  have h₁ : u * (Real.pi / 2) ≤ Real.pi / 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ Real.pi / 2 by positivity)
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h₁⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos])⟩

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- The SHK distance between two points of the angular mixture is at most the angle swept out. -/
theorem dist_reactionCurve_le (μ ν : SHKMeasure X) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (reactionCurve μ ν s) (reactionCurve μ ν t) ≤ |t - s| * (Real.pi / 2) := by
  let α := s * (Real.pi / 2)
  let β := t * (Real.pi / 2)
  have hc := HKMeasure.hkDistance_sq_radialMixture_le μ.toHKMeasure ν.toHKMeasure
    ‖Real.cos α‖₊ ‖Real.sin α‖₊ ‖Real.cos β‖₊ ‖Real.sin β‖₊
  simp only [hk_mass_one, mul_one, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (reaction_angles hs).1, abs_of_nonneg (reaction_angles hs).2,
    abs_of_nonneg (reaction_angles ht).1, abs_of_nonneg (reaction_angles ht).2, α, β] at hc
  have hcos : Real.cos (|t - s| * (Real.pi / 2)) = Real.cos (β - α) := by
    rw [show β - α = (t - s) * (Real.pi / 2) by dsimp [α, β]; ring,
      ← Real.cos_abs ((t - s) * (Real.pi / 2)), abs_mul, abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]
  have hangle : |t - s| * (Real.pi / 2) ≤ Real.pi := by
    have hd : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ Real.pi / 2 by positivity), Real.pi_pos]
  rw [dist_eq_arccos, reactionCurve_toHKMeasure, reactionCurve_toHKMeasure]
  calc
    _ ≤ Real.arccos (Real.cos (|t - s| * (Real.pi / 2))) := by
      apply Real.arccos_le_arccos
      rw [hcos, Real.cos_sub]
      change _ ≤ 1 - hkDistance (HKMeasure.radialMixture _ _ ‖Real.cos α‖₊ ‖Real.sin α‖₊)
        (HKMeasure.radialMixture _ _ ‖Real.cos β‖₊ ‖Real.sin β‖₊) ^ 2 / 2
      dsimp only [α, β] at *
      nlinarith only [hc, Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]
    _ = _ := Real.arccos_cos (mul_nonneg (abs_nonneg _) (by positivity)) hangle

/-- At angular distance π/2 the mixture traces a constant-speed SHK geodesic. -/
theorem isGeodesicBetween_reactionCurve_of_dist (μ ν : SHKMeasure X)
    (hd : dist μ ν = Real.pi / 2) : Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν := by
  refine ⟨Sec2.IsGeodesic.of_dist_le ?_, reactionCurve_zero μ ν, reactionCurve_one μ ν⟩
  intro s hs t ht
  simpa only [reactionCurve_zero, reactionCurve_one, hd] using dist_reactionCurve_le μ ν hs ht

/-- The angular distance between probabilities on π/2-separated measurable carriers is π/2. -/
theorem dist_eq_pi_div_two_of_separated {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : SHKMeasure X)
    (hμ : (μ.toProbabilityMeasure : Measure X) Sᶜ = 0) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0) :
    dist μ ν = Real.pi / 2 := by
  rw [dist_eq_arccos, hkDistance_sq_of_separated hS hF hsep μ.toHKMeasure ν.toHKMeasure hμ hν,
    hk_mass_one, hk_mass_one]
  norm_num

/-- The explicit SHK reaction geodesic exists even when the separation equals π/2. -/
theorem isGeodesicBetween_reactionCurve_of_separated {S F : Set X}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : SHKMeasure X)
    (hμ : (μ.toProbabilityMeasure : Measure X) Sᶜ = 0) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0) :
    Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν :=
  isGeodesicBetween_reactionCurve_of_dist μ ν (dist_eq_pi_div_two_of_separated hS hF hsep μ ν hμ hν)

/-! At the cutoff the base segment gives a second geodesic. -/

open PhysicalCone

/-- An ordinary Dirac probability, on the carrier with the angular metric. -/
noncomputable def dirac (x : X) : SHKMeasure X := ⟨diracProba x⟩

/-- Coupling unit lifts makes the Dirac map to angular SHK 1-Lipschitz. -/
theorem dist_dirac_le (x y : X) : dist (dirac x) (dirac y) ≤ dist x y := by
  let α := FiniteMeasureOps.pointMass (unitLift x, unitLift y)
  have marginal (z : X) : homogeneousMarginal (Measure.dirac (unitLift z)) = Measure.dirac z := by
    rw [← Measure.map_dirac' measurable_unitLift z, homogeneousMarginal_unitLift]
  have ha : AdmissiblePlan (dirac x).toHKMeasure (dirac y).toHKMeasure α := by
    constructor
    · change homogeneousMarginal ((Measure.dirac (unitLift x, unitLift y)).map
        (fun p ↦ if (0 : Fin 2) = 0 then p.1 else p.2)) = Measure.dirac x
      simpa only [ite_true, Measure.map_dirac' measurable_fst] using marginal x
    · change homogeneousMarginal ((Measure.dirac (unitLift x, unitLift y)).map
        (fun p ↦ if (1 : Fin 2) = 0 then p.1 else p.2)) = Measure.dirac y
      simpa only [one_ne_zero, ite_false, Measure.map_dirac' measurable_snd] using marginal y
  have hc : conePlanCost α = cost (unitLift x) (unitLift y) :=
    lintegral_dirac' _ measurable_cost
  have hu := ENNReal.toReal_mono (b := cost (unitLift x) (unitLift y)) ENNReal.ofReal_ne_top
    ((hkCostInf_le_cost ha).trans_eq hc)
  rw [cost_toReal] at hu
  rw [dist_eq_arccos]
  calc
    _ ≤ Real.arccos (Real.cos (min (dist x y) Real.pi)) := by
      apply Real.arccos_le_arccos
      rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
      change _ ≤ 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist x y) Real.pi) at hu
      linarith
    _ = min (dist x y) Real.pi := Real.arccos_cos (le_min dist_nonneg Real.pi_pos.le) (min_le_right _ _)
    _ ≤ dist x y := min_le_left _ _

/-- Dirac probabilities at, or past, the cutoff attain the angular diameter. -/
theorem dist_dirac_eq_pi_div_two {x y : X} (h : Real.pi / 2 ≤ dist x y) :
    dist (dirac x) (dirac y) = Real.pi / 2 := by
  apply dist_eq_pi_div_two_of_separated (measurableSet_singleton x) (measurableSet_singleton y)
  · simpa only [mem_singleton_iff, forall_eq] using h
  · change Measure.dirac x {x}ᶜ = 0
    simp
  · change Measure.dirac y {y}ᶜ = 0
    simp

/-- A moving Dirac along a base geodesic of length π/2 is an SHK geodesic. -/
theorem isGeodesicBetween_movingDirac_at_cutoff {γ : ℝ → X} (hγ : Sec2.IsGeodesic γ)
    (hd : dist (γ 0) (γ 1) = Real.pi / 2) :
    Sec2.IsGeodesicBetween (fun t ↦ dirac (γ t)) (dirac (γ 0)) (dirac (γ 1)) := by
  refine ⟨Sec2.IsGeodesic.of_dist_le ?_, rfl, rfl⟩
  intro s hs t ht
  calc
    _ ≤ dist (γ s) (γ t) := dist_dirac_le _ _
    _ = |t - s| * dist (dirac (γ 0)) (dirac (γ 1)) := by
      rw [hγ.dist_eq s hs t ht, dist_dirac_eq_pi_div_two hd.ge, hd]

/-- The two critical SHK geodesics differ at t = 1/2. The moving Dirac gives its
midpoint mass one, and the reaction path gives that singleton mass zero. -/
theorem reaction_midpoint_ne_movingDirac {γ : ℝ → X} (hγ : Sec2.IsGeodesic γ)
    (hd : dist (γ 0) (γ 1) = Real.pi / 2) :
    reactionCurve (dirac (γ 0)) (dirac (γ 1)) (1 / 2) ≠ dirac (γ (1 / 2)) := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ : γ 0 ≠ γ (1 / 2) := by
    apply dist_pos.mp
    rw [hγ.dist_eq 0 Sec2.zero_mem_unit _ half, hd]
    norm_num
    positivity
  have h₁ : γ 1 ≠ γ (1 / 2) := by
    apply dist_pos.mp
    rw [hγ.dist_eq _ Sec2.one_mem_unit _ half, hd]
    norm_num
    positivity
  intro he
  have hv := congrArg (fun ρ : SHKMeasure X ↦ (ρ.toHKMeasure.toFiniteMeasure : Measure X) {γ (1 / 2)}) he
  change ((reactionCurve (dirac (γ 0)) (dirac (γ 1)) (1 / 2)).toHKMeasure.toFiniteMeasure : Measure X)
    {γ (1 / 2)} = Measure.dirac (γ (1 / 2)) {γ (1 / 2)} at hv
  rw [reactionCurve_toHKMeasure] at hv
  have hz (z : X) (hz : z ≠ γ (1 / 2)) :
      ((dirac z).toHKMeasure.toFiniteMeasure : Measure X) {γ (1 / 2)} = 0 := by
    change Measure.dirac z {γ (1 / 2)} = 0
    rw [Measure.dirac_apply]
    exact indicator_of_notMem (show z ∉ {γ (1 / 2)} from hz) _
  simp only [HKMeasure.radialMixture, HKMeasure.scaleRadius, FiniteMeasure.toMeasure_add,
    Measure.add_apply, FiniteMeasure.toMeasure_smul, Measure.coe_nnreal_smul_apply,
    hz _ h₀, hz _ h₁, mul_zero, add_zero, Measure.dirac_apply_of_mem (mem_singleton _)] at hv
  exact zero_ne_one hv

/-- At separation π/2 there is also an HK geodesic different on [0,1] from the pure
reaction geodesic. Uniqueness of the cone geodesic would force uniqueness on the sphere. -/
theorem exists_other_hkGeodesic_at_cutoff {γ : ℝ → X} (hγ : Sec2.IsGeodesic γ)
    (hd : dist (γ 0) (γ 1) = Real.pi / 2) :
    ∃ Γ : ℝ → HKMeasure X,
      Sec2.IsGeodesicBetween Γ (dirac (γ 0)).toHKMeasure (dirac (γ 1)).toHKMeasure ∧
      ¬ EqOn Γ (HKMeasure.reactionCurve (dirac (γ 0)).toHKMeasure (dirac (γ 1)).toHKMeasure)
        (Icc (0 : ℝ) 1) := by
  let : Nonempty X := ⟨γ 0⟩
  let μ := dirac (γ 0)
  let ν := dirac (γ 1)
  have hlen : dist μ ν = Real.pi / 2 := dist_dirac_eq_pi_div_two hd.ge
  have hpos : 0 < dist μ ν := by rw [hlen]; positivity
  have hlt : dist μ ν < Real.pi := by rw [hlen]; linarith [Real.pi_pos]
  by_contra! hall
  have hscale (ρ : SHKMeasure X) : metricCone.scale 1 ρ = ρ.toHKMeasure := by
    simp [metricCone_scale]
  have unique (Γ Γ' : ℝ → HKMeasure X)
      (h : Sec2.IsGeodesicBetween Γ (metricCone.scale 1 μ) (metricCone.scale 1 ν))
      (h' : Sec2.IsGeodesicBetween Γ' (metricCone.scale 1 μ) (metricCone.scale 1 ν)) :
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = Γ' t := by
    simp only [hscale] at h h'
    intro t ht
    exact ((hall Γ h) ht).trans ((hall Γ' h') ht).symm
  have agree := Sec3.tr_lift_unique metricCone (r0 := 1) (r1 := 1) zero_lt_one zero_lt_one
    hpos hlt unique (isGeodesicBetween_reactionCurve_of_dist μ ν hlen)
    (isGeodesicBetween_movingDirac_at_cutoff hγ hd) (1 / 2) ⟨by norm_num, by norm_num⟩
  exact reaction_midpoint_ne_movingDirac hγ hd (dist_eq_zero.mp agree)

/-! codex. Strict-separation uniqueness and the literal support statement. -/

/-- Angular endpoint distance and existence on arbitrary carriers at or beyond the cutoff.
The arbitrary-carrier observation is due to antigravity. -/
theorem reaction_of_separated_carriers {S F : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : SHKMeasure X)
    (hμ : (μ.toProbabilityMeasure : Measure X) Sᶜ = 0) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0) :
    dist μ ν = Real.pi / 2 ∧ Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν := by
  obtain ⟨T, hTS, hT, hμT⟩ := exists_measurable_carrier_subset _ hμ
  obtain ⟨U, hUF, hU, hνU⟩ := exists_measurable_carrier_subset _ hν
  have hd := dist_eq_pi_div_two_of_separated hT hU (fun x hx y hy ↦ hsep x (hTS hx) y (hUF hy)) μ ν hμT hνU
  exact ⟨hd, isGeodesicBetween_reactionCurve_of_dist μ ν hd⟩

/-- Every SHK geodesic between pointwise strictly separated carriers agrees with
the angular reaction path on [0,1]. -/
theorem eqOn_reactionCurve_of_strictly_separated {S F : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 < dist x y) {μ ν : SHKMeasure X}
    (hμ : (μ.toProbabilityMeasure : Measure X) Sᶜ = 0) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0)
    {σ : ℝ → SHKMeasure X} (hσ : Sec2.IsGeodesicBetween σ μ ν) :
    EqOn σ (reactionCurve μ ν) (Icc (0 : ℝ) 1) := by
  let : Nonempty X := nonempty_iff.mp ⟨μ⟩
  obtain ⟨hd, hg⟩ := reaction_of_separated_carriers (fun x hx y hy ↦ (hsep x hx y hy).le) μ ν hμ hν
  have hpos : 0 < dist μ ν := by rw [hd]; positivity
  have hlt : dist μ ν < Real.pi := by rw [hd]; linarith [Real.pi_pos]
  have hscale (ρ : SHKMeasure X) : metricCone.scale 1 ρ = ρ.toHKMeasure := by simp [metricCone_scale]
  have unique (Γ Γ' : ℝ → HKMeasure X)
      (h : Sec2.IsGeodesicBetween Γ (metricCone.scale 1 μ) (metricCone.scale 1 ν))
      (h' : Sec2.IsGeodesicBetween Γ' (metricCone.scale 1 μ) (metricCone.scale 1 ν)) :
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = Γ' t := by
    simp only [hscale] at h h'
    intro t ht
    exact (HKMeasure.eqOn_reactionCurve_of_strictly_separated (μ := μ.toHKMeasure) (ν := ν.toHKMeasure) hsep hμ hν h ht).trans
      (HKMeasure.eqOn_reactionCurve_of_strictly_separated (μ := μ.toHKMeasure) (ν := ν.toHKMeasure) hsep hμ hν h' ht).symm
  intro t ht
  exact dist_eq_zero.mp (Sec3.tr_lift_unique metricCone (r0 := 1) (r1 := 1)
    zero_lt_one zero_lt_one hpos hlt unique hσ hg t ht)

/-- Corollary 3.11 with distance, existence and uniqueness for the actual supports. -/
theorem reaction_of_strictly_separated_supports (μ ν : SHKMeasure X)
    (hsep : ∀ x ∈ (μ.toProbabilityMeasure : Measure X).support, ∀ y ∈ (ν.toProbabilityMeasure : Measure X).support,
      Real.pi / 2 < dist x y) :
    dist μ ν = Real.pi / 2 ∧ Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν ∧
    ∀ σ : ℝ → SHKMeasure X, Sec2.IsGeodesicBetween σ μ ν → EqOn σ (reactionCurve μ ν) (Icc (0 : ℝ) 1) := by
  have hμ := (μ.toProbabilityMeasure : Measure X).measure_compl_support
  have hν := (ν.toProbabilityMeasure : Measure X).measure_compl_support
  obtain ⟨hd, hg⟩ := reaction_of_separated_carriers (fun x hx y hy ↦ (hsep x hx y hy).le) μ ν hμ hν
  exact ⟨hd, hg, fun _ hσ ↦ eqOn_reactionCurve_of_strictly_separated hsep hμ hν hσ⟩

end EVIPaper.SHKMeasure
