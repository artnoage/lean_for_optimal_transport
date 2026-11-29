module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.TargetRadiusCompetitor
public import EVIPaper.Found.M.ConeTestIntegrals
public import EVIPaper.Found.M.HomogeneousRestriction
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec6.Growth

/-!
Author: codex. The exact one-step Lipschitz cutoff estimate on actual cone plans.
The proof uses homogeneous marginals and Cauchy--Schwarz, including pairs with a zero source or target radius.
-/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory PhysicalCone Set
open scoped ENNReal NNReal

private theorem radial_angle_bound {a b l k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hl' : l ≤ Real.pi / 2) (hk : 0 ≤ k) (hba : b ≤ k * a) :
    b ^ 2 * l ≤ Real.pi / (2 * Real.sqrt 2) * Real.sqrt (k ^ 3) * a *
      Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos l) := by
  let C := Real.pi / (2 * Real.sqrt 2)
  let c := a ^ 2 + b ^ 2 - 2 * a * b * Real.cos l
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC2 : C ^ 2 = Real.pi ^ 2 / 8 := by
    dsimp [C]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcost : 8 / Real.pi ^ 2 * (a * b * l ^ 2) ≤ c := by
    have h := mul_le_mul_of_nonneg_left (one_sub_cos_ge hl hl')
      (show 0 ≤ 2 * a * b by positivity)
    dsimp [c]
    calc
      _ = 2 * a * b * (4 / Real.pi ^ 2 * l ^ 2) := by ring
      _ ≤ 2 * a * b * (1 - Real.cos l) := h
      _ ≤ _ := by nlinarith [sq_nonneg (a - b)]
  have hc : 0 ≤ c := (by positivity : 0 ≤ 8 / Real.pi ^ 2 * (a * b * l ^ 2)).trans hcost
  have hcost' : a * b * l ^ 2 ≤ C ^ 2 * c := by
    have h := mul_le_mul_of_nonneg_left hcost
      (show 0 ≤ Real.pi ^ 2 / 8 by positivity)
    have he : Real.pi ^ 2 / 8 * (8 / Real.pi ^ 2 * (a * b * l ^ 2)) =
        a * b * l ^ 2 := by field_simp
    rw [he, ← hC2] at h
    exact h
  have hpow : b ^ 3 ≤ k ^ 3 * a ^ 3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hb hba 3
  apply (sq_le_sq₀ (mul_nonneg (sq_nonneg _) hl) (by positivity)).mp
  change (b ^ 2 * l) ^ 2 ≤ (C * Real.sqrt (k ^ 3) * a * Real.sqrt c) ^ 2
  calc
    _ = b ^ 3 * (b * l ^ 2) := by ring
    _ ≤ (k ^ 3 * a ^ 3) * (b * l ^ 2) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = k ^ 3 * a ^ 2 * (a * b * l ^ 2) := by ring
    _ ≤ k ^ 3 * a ^ 2 * (C ^ 2 * c) :=
      mul_le_mul_of_nonneg_left hcost' (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hc]
      ring

private noncomputable def cutoffLift {X : Type*} (f : X → ℝ) (p : PhysicalCone X) : ℝ :=
  radius p * linearTest f p

private theorem cutoffLift_bounds {X : Type*} {f : X → ℝ}
    (hf : ∀ x, f x ∈ Icc 0 1) (p : PhysicalCone X) :
    0 ≤ cutoffLift f p ∧ cutoffLift f p ≤ radius p ^ 2 := by
  have hm := linearTest_mem hf p
  exact ⟨mul_nonneg (radius_nonneg _) hm.1,
    (mul_le_mul_of_nonneg_left hm.2 (radius_nonneg _)).trans_eq (pow_two _).symm⟩

private theorem cutoffLift_ofReal {X : Type*} (f : X → ℝ) (p : PhysicalCone X) :
    ENNReal.ofReal (cutoffLift f p) = liftTest (fun x ↦ ENNReal.ofReal (f x)) p := by
  rcases p with ⟨u | q⟩
  · simp [cutoffLift, radius, linearTest, liftTest]
  · change ENNReal.ofReal ((q.2 : ℝ) * ((q.2 : ℝ) * f q.1)) =
      ENNReal.ofReal ((q.2 : ℝ) ^ 2) * ENNReal.ofReal (f q.1)
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring

private theorem integral_cutoffLift {X : Type*} [MeasurableSpace X]
    (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (i : Fin 2)
    (μ : FiniteMeasure X) (hμ : homogeneousMarginalAt i P = μ.toMeasure)
    {f : X → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) :
    Integrable (fun z ↦ cutoffLift f (ConePair.coord i z)) P.toMeasure ∧
      (∫ z, cutoffLift f (ConePair.coord i z) ∂P.toMeasure) = ∫ x, f x ∂μ.toMeasure := by
  have hmeas := (measurable_radius.mul (measurable_linearTest hm)).comp
    (ConePair.measurable_coord (X := X) i)
  change Measurable (fun z ↦ cutoffLift f (ConePair.coord i z)) at hmeas
  have hi := (integrable_radiusSq_moment P i μ hμ).1.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoffLift_bounds hf _).1]
      exact (cutoffLift_bounds hf _).2)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z ↦ (cutoffLift_bounds hf _).1) hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hf x).1)
      hm.aestronglyMeasurable]
  congr 1
  simp_rw [cutoffLift_ofReal]
  rw [← lintegral_homogeneousMarginalAt i P hm.ennreal_ofReal, hμ]

private theorem cutoffLift_step {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hf : ∀ x, f x ∈ Icc 0 1)
    {k : ℝ} (hk : 0 ≤ k) (z : PhysicalCone X × PhysicalCone X)
    (hr : radius z.2 ≤ k * radius z.1)
    (hn : 0 < radius z.2 → z ∈ ConePair.shortPairs X) :
    cutoffLift f z.2 ≤ k ^ 2 * cutoffLift f z.1 +
      Real.pi / (2 * Real.sqrt 2) * L * Real.sqrt (k ^ 3) * radius z.1 *
        Real.sqrt (halfCostSq z.1 z.2) := by
  rcases z with ⟨p, ⟨v | q⟩⟩
  · change cutoffLift f ⟨Sum.inl v⟩ ≤ k ^ 2 * cutoffLift f p +
      Real.pi / (2 * Real.sqrt 2) * L * Real.sqrt (k ^ 3) * radius p *
        Real.sqrt (halfCostSq p ⟨Sum.inl v⟩)
    rw [show cutoffLift f ⟨Sum.inl v⟩ = 0 by simp [cutoffLift, radius, linearTest]]
    have hp := radius_nonneg p
    exact add_nonneg (mul_nonneg (sq_nonneg _) (cutoffLift_bounds hf p).1)
      (by positivity)
  rcases p with ⟨u | p⟩
  · change (q.2 : ℝ) ≤ k * 0 at hr
    have hp : 0 < (q.2 : ℝ) := q.2.2
    linarith
  change (q.2 : ℝ) ≤ k * (p.2 : ℝ) at hr
  have hnear := (ConePair.positive_mem_shortPairs_iff p q).mp (hn q.2.2)
  have hangle := radial_angle_bound p.2.2.le q.2.2.le dist_nonneg hnear.le hk hr
  have hbase : f q.1 ≤ f p.1 + (L : ℝ) * dist p.1 q.1 := by
    have h := hL.dist_le_mul q.1 p.1
    rw [Real.dist_eq, dist_comm q.1 p.1] at h
    linarith [le_abs_self (f q.1 - f p.1)]
  have hsq : (q.2 : ℝ) ^ 2 ≤ k ^ 2 * (p.2 : ℝ) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ q.2.2.le hr 2
  have hweighted := mul_le_mul_of_nonneg_right hsq (hf p.1).1
  have hweighted' := mul_le_mul_of_nonneg_left hbase (sq_nonneg (q.2 : ℝ))
  have ha := mul_le_mul_of_nonneg_left hangle L.coe_nonneg
  change cutoffLift f (positive q) ≤ k ^ 2 * cutoffLift f (positive p) +
    Real.pi / (2 * Real.sqrt 2) * L * Real.sqrt (k ^ 3) * (p.2 : ℝ) *
      Real.sqrt (halfCostSq (positive p) (positive q))
  rw [halfCostSq_positive, min_eq_left hnear.le]
  change (q.2 : ℝ) * ((q.2 : ℝ) * f q.1) ≤
    k ^ 2 * ((p.2 : ℝ) * ((p.2 : ℝ) * f p.1)) + _
  nlinarith only [hweighted, hweighted', ha]

private theorem integral_mul_sqrt_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x ↦ f x ^ 2) μ) (hj : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) *
        Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hgj := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hj
  refine ⟨hfi.integrable_mul hgj, ?_⟩
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by simpa only [ENNReal.ofReal_ofNat] using hfi)
    (by simpa only [ENNReal.ofReal_ofNat] using hgj)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The exact one-step cutoff inequality for any supplied optimal half-angle plan.
Only the radial bound and strict shortness of positive target radii are needed.
The base may be empty, either marginal may vanish, and `k=0` is permitted. -/
theorem hk_eq_onestep_plan {μ ν : HKMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan μ ν P) (hopt : halfConePlanCost P = hkCostInf μ ν)
    {k : ℝ} (hk : 0 ≤ k)
    (hgrowth : ∀ᵐ z ∂P.toMeasure, radius z.2 ≤ k * radius z.1 ∧
      (0 < radius z.2 → z ∈ ConePair.shortPairs X))
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂ν.toFiniteMeasure.toMeasure) ≤
      k ^ 2 * (∫ x, f x ∂μ.toFiniteMeasure.toMeasure) +
        Real.pi / (2 * Real.sqrt 2) * L *
          Real.sqrt (k ^ 3 * (μ.toFiniteMeasure.mass : ℝ)) * hkDistance μ ν := by
  let C := Real.pi / (2 * Real.sqrt 2) * (L : ℝ) * Real.sqrt (k ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm := hL.continuous.measurable
  have h₀ := integral_cutoffLift P 0 μ.toFiniteMeasure hP.1 hm hf
  have h₁ := integral_cutoffLift P 1 ν.toFiniteMeasure hP.2 hm hf
  change Integrable (fun z ↦ cutoffLift f z.1) P.toMeasure ∧
    (∫ z, cutoffLift f z.1 ∂P.toMeasure) = ∫ x, f x ∂μ.toFiniteMeasure.toMeasure at h₀
  change Integrable (fun z ↦ cutoffLift f z.2) P.toMeasure ∧
    (∫ z, cutoffLift f z.2 ∂P.toMeasure) = ∫ x, f x ∂ν.toFiniteMeasure.toMeasure at h₁
  have hr := integrable_radiusSq_moment P 0 μ.toFiniteMeasure hP.1
  change Integrable (fun z ↦ radius z.1 ^ 2) P.toMeasure ∧
    (∫ z, radius z.1 ^ 2 ∂P.toMeasure) = (μ.toFiniteMeasure.mass : ℝ) at hr
  have hc := hP.halfCost_integrals
  have hcn (z : PhysicalCone X × PhysicalCone X) : 0 ≤ halfCostSq z.1 z.2 :=
    le_min (costSq_nonneg _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcm : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ halfCostSq z.1 z.2) :=
    measurable_costSq.min (((measurable_radius.comp measurable_fst).pow_const 2).add
      ((measurable_radius.comp measurable_snd).pow_const 2))
  have hsq : Integrable (fun z ↦ Real.sqrt (halfCostSq z.1 z.2) ^ 2) P.toMeasure := by
    simpa only [Real.sq_sqrt (hcn _)] using hc.1
  have hCS := integral_mul_sqrt_bound (measurable_radius.comp measurable_fst) hcm.sqrt
    (fun z ↦ radius_nonneg z.1) (fun _ ↦ Real.sqrt_nonneg _) hr.1 hsq
  simp only [Function.comp_def] at hCS
  have hCS' : (∫ z, radius z.1 * Real.sqrt (halfCostSq z.1 z.2) ∂P.toMeasure) ≤
      Real.sqrt (μ.toFiniteMeasure.mass : ℝ) * hkDistance μ ν := by
    simpa only [Real.sq_sqrt (hcn _), hr.2, hc.2.2.1, hopt, hkDistance] using hCS.2
  have hpoint : ∀ᵐ z ∂P.toMeasure, cutoffLift f z.2 ≤ k ^ 2 * cutoffLift f z.1 +
      C * (radius z.1 * Real.sqrt (halfCostSq z.1 z.2)) := by
    filter_upwards [hgrowth] with z hz
    simpa only [C, mul_assoc] using cutoffLift_step hL hf hk z hz.1 hz.2
  have hi := integral_mono_ae h₁.1 ((h₀.1.const_mul (k ^ 2)).add (hCS.1.const_mul C)) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (h₀.1.const_mul (k ^ 2)) (hCS.1.const_mul C),
    integral_const_mul, integral_const_mul, h₀.2, h₁.2] at hi
  calc
    _ ≤ k ^ 2 * (∫ x, f x ∂μ.toFiniteMeasure.toMeasure) +
        C * (Real.sqrt (μ.toFiniteMeasure.mass : ℝ) * hkDistance μ ν) :=
      hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCS' hC))
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ k ^ 3)]
      dsimp [C]
      ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem radius_short_of_clipped_bound {k : ℝ} (hk : 0 ≤ k)
    (z : PhysicalCone X × PhysicalCone X)
    (h : ∀ o : X, radius z.2 ≤ k * (radius z.1 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))) :
    radius z.2 ≤ k * radius z.1 ∧ (0 < radius z.2 → z ∈ ConePair.shortPairs X) := by
  rcases z with ⟨p, ⟨v | q⟩⟩
  · refine ⟨mul_nonneg hk (radius_nonneg _), ?_⟩
    intro hh
    exact False.elim (lt_irrefl (0 : ℝ) hh)
  have hc := h q.1
  rcases p with ⟨u | p⟩
  · change (q.2 : ℝ) ≤ k * (0 * _) at hc
    simp only [zero_mul, mul_zero] at hc
    exact False.elim (not_le_of_gt q.2.2 hc)
  change (q.2 : ℝ) ≤ k * ((p.2 : ℝ) * hopfLaxCos (dist p.1 q.1)) at hc
  refine ⟨hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right p.2.2.le (hopfLaxCos_le_one _)) hk), ?_⟩
  intro _
  apply (ConePair.positive_mem_shortPairs_iff p q).mpr
  by_contra! hfar
  rw [hopfLaxCos_of_far hfar, mul_zero, mul_zero] at hc
  exact not_le_of_gt q.2.2 hc

/-- The same estimate directly from the clipped-cosine growth premise. The universal
default-base quantifier does not require a nonempty base; positive target radii provide
a base point exactly in the cases where the proof needs one. -/
theorem hk_eq_onestep_plan_of_clipped_growth {μ ν : HKMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan μ ν P) (hopt : halfConePlanCost P = hkCostInf μ ν)
    {k : ℝ} (hk : 0 ≤ k)
    (hgrowth : ∀ᵐ z ∂P.toMeasure, ∀ o : X, radius z.2 ≤ k * (radius z.1 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))))
    {f : X → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂ν.toFiniteMeasure.toMeasure) ≤
      k ^ 2 * (∫ x, f x ∂μ.toFiniteMeasure.toMeasure) +
        Real.pi / (2 * Real.sqrt 2) * L *
          Real.sqrt (k ^ 3 * (μ.toFiniteMeasure.mass : ℝ)) * hkDistance μ ν :=
  hk_eq_onestep_plan hP hopt hk
    (hgrowth.mono fun z hz ↦ radius_short_of_clipped_bound hk z hz) hL hf

section Probability

variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [CompleteSpace Y]

/-- For probability endpoints, the source mass is one and the actual HK distance is
bounded by the actual SHK distance. No nonemptiness assumption is added to the base. -/
theorem shk_eq_onestep_plan {μ ν : SHKMeasure Y}
    {P : FiniteMeasure (PhysicalCone Y × PhysicalCone Y)}
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    {k : ℝ} (hk : 0 ≤ k)
    (hgrowth : ∀ᵐ z ∂P.toMeasure, radius z.2 ≤ k * radius z.1 ∧
      (0 < radius z.2 → z ∈ ConePair.shortPairs Y))
    {f : Y → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂(ν.toProbabilityMeasure : Measure Y)) ≤
      k ^ 2 * (∫ x, f x ∂(μ.toProbabilityMeasure : Measure Y)) +
        Real.pi / (2 * Real.sqrt 2) * L * Real.sqrt (k ^ 3) * dist μ ν := by
  have hc := hk_eq_onestep_plan hP hopt hk hgrowth hL hf
  have hm : (μ.toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
    change (μ.toProbabilityMeasure.toFiniteMeasure.mass : ℝ) = 1
    rw [ProbabilityMeasure.mass_toFiniteMeasure]
    rfl
  simp only [hm, mul_one] at hc
  have hd : hkDistance μ.toHKMeasure ν.toHKMeasure ≤ dist μ ν :=
    SHKMeasure.sphere.dist_toM_le μ ν
  exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))

/-- Probability form with only the single clipped-cosine growth hypothesis. -/
theorem shk_eq_onestep_plan_of_clipped_growth {μ ν : SHKMeasure Y}
    {P : FiniteMeasure (PhysicalCone Y × PhysicalCone Y)}
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    {k : ℝ} (hk : 0 ≤ k)
    (hgrowth : ∀ᵐ z ∂P.toMeasure, ∀ o : Y, radius z.2 ≤ k * (radius z.1 *
      hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))))
    {f : Y → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) (hf : ∀ x, f x ∈ Icc 0 1) :
    (∫ x, f x ∂(ν.toProbabilityMeasure : Measure Y)) ≤
      k ^ 2 * (∫ x, f x ∂(μ.toProbabilityMeasure : Measure Y)) +
        Real.pi / (2 * Real.sqrt 2) * L * Real.sqrt (k ^ 3) * dist μ ν :=
  shk_eq_onestep_plan hP hopt hk
    (hgrowth.mono fun z hz ↦ radius_short_of_clipped_bound hk z hz) hL hf

end Probability

end EVIPaper.Sec6
