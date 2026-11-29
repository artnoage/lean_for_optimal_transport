module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ConeTightness
public import EVIPaper.Found.M.FiniteProkhorov
public import EVIPaper.Found.E.ProbabilityNormalization
public import EVIPaper.Found.E.LETValue
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! codex. Attainment of the finite cone infimum and existence of ordinary LET minimizers.
Compactness is proved in the narrow topology on probability measures. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone ConePair Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

namespace ConeAttainment

private noncomputable def cappedTest (B : ℝ≥0) (f : X →ᵇ ℝ≥0) (p : PhysicalCone X) : ℝ≥0 :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ min ((q.2.1 ^ 2).toNNReal) B * f q.1)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem bounded_cappedTest (B : ℝ≥0) (f : X →ᵇ ℝ≥0) :
    ∃ C : ℝ≥0, ∀ p : PhysicalCone X,
      cappedTest B f p ≤ min ((radius p ^ 2).toNNReal) B * C := by
  obtain ⟨C, hC⟩ := f.isBounded_range.bddAbove
  refine ⟨C, ?_⟩
  rintro ⟨u | q⟩
  · exact bot_le
  · exact mul_le_mul_of_nonneg_left (hC (mem_range_self q.1)) bot_le

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem continuous_cappedTest (B : ℝ≥0) (f : X →ᵇ ℝ≥0) : Continuous (cappedTest B f) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a | q⟩
  · cases a
    change Tendsto (cappedTest B f) (𝓝 apex) (𝓝 0)
    obtain ⟨C, hC⟩ := bounded_cappedTest B f
    have hcont : Continuous (fun p : PhysicalCone X ↦ min ((radius p ^ 2).toNNReal) B * C) :=
      ((continuous_real_toNNReal.comp (continuous_radius.pow 2)).min continuous_const).mul
        continuous_const
    have hlim := hcont.tendsto (apex : PhysicalCone X)
    simp only [radius_apex, zero_pow (by decide : 2 ≠ 0), Real.toNNReal_zero,
      min_eq_left (show (0 : ℝ≥0) ≤ B from bot_le), zero_mul] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hC
  · apply isOpenEmbedding_positive.continuousAt_iff.mp
    change ContinuousAt (fun z : X × Ioi (0 : ℝ) ↦
      min ((z.2.1 ^ 2).toNNReal) B * f z.1) q
    fun_prop

private noncomputable def marginalTest (B : ℝ≥0) (f : X →ᵇ ℝ≥0) : PhysicalCone X →ᵇ ℝ≥0 where
  toFun := cappedTest B f
  continuous_toFun := continuous_cappedTest B f
  map_bounded' := by
    obtain ⟨C, hC⟩ := bounded_cappedTest B f
    apply Metric.isBounded_range_iff.mp
    apply (isCompact_Icc (α := ℝ≥0) (a := 0) (b := B * C)).isBounded.subset
    rintro _ ⟨p, rfl⟩
    exact ⟨bot_le, (hC p).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) bot_le)⟩

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem marginalTest_eq_liftTest {B : ℝ≥0} (f : X →ᵇ ℝ≥0) (p : PhysicalCone X)
    (hp : radius p ^ 2 ≤ (B : ℝ)) :
    (marginalTest B f p : ℝ≥0∞) = liftTest (fun x ↦ (f x : ℝ≥0∞)) p := by
  rcases p with ⟨a | q⟩
  · rfl
  · have h : (q.2.1 ^ 2).toNNReal ≤ B := Real.toNNReal_le_iff_le_coe.mpr hp
    change ((min ((q.2.1 ^ 2).toNNReal) B * f q.1 : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (q.2.1 ^ 2) * (f q.1 : ℝ≥0∞)
    rw [min_eq_left h, ENNReal.coe_mul, ENNReal.ofReal]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem continuous_coord (i : Fin 2) :
    Continuous (coord i : PhysicalCone X × PhysicalCone X → PhysicalCone X) := by
  change Continuous (fun z : PhysicalCone X × PhysicalCone X ↦ if i = 0 then z.1 else z.2)
  by_cases hi : i = 0
  · simpa [hi] using (continuous_fst : Continuous (@Prod.fst (PhysicalCone X) _))
  · simpa [hi] using (continuous_snd : Continuous (@Prod.snd _ (PhysicalCone X)))

omit [SecondCountableTopology X] in
private theorem integral_marginalTest {B : ℝ≥0} (f : X →ᵇ ℝ≥0) (i : Fin 2)
    (β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X))
    (hr : ∀ᵐ z ∂β.toMeasure, radius (coord i z) ^ 2 ≤ (B : ℝ)) :
    (∫⁻ z, ((marginalTest B f (coord i z)) : ℝ≥0∞) ∂β.toMeasure) =
      ∫⁻ x, (f x : ℝ≥0∞) ∂homogeneousMarginalAt i β.toFiniteMeasure := by
  have hf : Measurable (fun x ↦ (f x : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp
    f.continuous.measurable
  rw [homogeneousMarginalAt, lintegral_homogeneousMarginal _ hf]
  change _ = ∫⁻ p, liftTest (fun x ↦ (f x : ℝ≥0∞)) p ∂(β.toMeasure.map (coord i))
  rw [lintegral_map (measurable_liftTest hf) (measurable_coord i)]
  exact lintegral_congr_ae (hr.mono fun z hz ↦ marginalTest_eq_liftTest f (coord i z) hz)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem continuous_radiusSqSum :
    Continuous (radiusSqSum (X := X)) :=
  ((continuous_radius.comp continuous_fst).pow 2).add ((continuous_radius.comp continuous_snd).pow 2)

omit [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem radiusSq_le_of_sphere {B : ℝ≥0} (i : Fin 2) (z : PhysicalCone X × PhysicalCone X)
    (hz : radiusSqSum z = (B : ℝ)) : radius (coord i z) ^ 2 ≤ (B : ℝ) := by
  rw [← hz]
  by_cases hi : i = 0
  · simpa only [coord, hi, ite_true, radiusSqSum] using le_add_of_nonneg_right (sq_nonneg (radius z.2))
  · simpa only [coord, hi, ite_false, radiusSqSum] using le_add_of_nonneg_left (sq_nonneg (radius z.1))

end ConeAttainment

open ConeAttainment

/-- The cone cost is sequentially lower semicontinuous for narrow convergence, even
without a radius bound or marginal constraints. -/
theorem conePlanCost_le_liminf_of_tendsto
    {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    {seq : ℕ → ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    (hlim : Tendsto seq atTop (𝓝 β)) :
    conePlanCost β.toFiniteMeasure ≤ atTop.liminf (fun n ↦ conePlanCost (seq n).toFiniteMeasure) := by
  have hc : Continuous (fun z : PhysicalCone X × PhysicalCone X ↦ dist z.1 z.2 ^ 2) :=
    (continuous_fst.dist continuous_snd).pow 2
  simpa only [conePlanCost, cost_eq_ofReal_dist_sq,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hc (fun _ ↦ sq_nonneg _) (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)

/-- Narrow limits of probabilities on the joint-radius sphere keep both homogeneous marginals. -/
theorem isSphericalPlan_of_tendsto {μ ν : HKMeasure X}
    {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    {seq : ℕ → ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    (hs : ∀ n, IsSphericalPlan μ ν (seq n)) (hlim : Tendsto seq atTop (𝓝 β)) :
    IsSphericalPlan μ ν β := by
  let B := μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass
  have hclosed : IsClosed {z : PhysicalCone X × PhysicalCone X | radiusSqSum z = (B : ℝ)} :=
    isClosed_eq continuous_radiusSqSum continuous_const
  have hsphere : ∀ᵐ z ∂β.toMeasure, radiusSqSum z = (B : ℝ) := by
    have hz (n : ℕ) : (seq n).toMeasure {z | radiusSqSum z ≠ (B : ℝ)} = 0 := ae_iff.mp (hs n).2
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hclosed.isOpen_compl
    change β.toMeasure {z | radiusSqSum z ≠ (B : ℝ)} ≤
      atTop.liminf (fun n ↦ (seq n).toMeasure {z | radiusSqSum z ≠ (B : ℝ)}) at hl
    simpa only [ae_iff, hz, liminf_const, nonpos_iff_eq_zero] using hl
  have endpoint (i : Fin 2) (η : FiniteMeasure X)
      (hη : ∀ n, homogeneousMarginalAt i (seq n).toFiniteMeasure = (η : Measure X)) :
      homogeneousMarginalAt i β.toFiniteMeasure = (η : Measure X) := by
    symm
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    let F := (marginalTest B f).compContinuous ⟨coord i, continuous_coord i⟩
    have hF := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
    have eval (γ : ProbabilityMeasure (PhysicalCone X × PhysicalCone X))
        (hγ : ∀ᵐ z ∂γ.toMeasure, radiusSqSum z = (B : ℝ)) :
        (∫⁻ z, (F z : ℝ≥0∞) ∂γ.toMeasure) =
          ∫⁻ x, (f x : ℝ≥0∞) ∂homogeneousMarginalAt i γ.toFiniteMeasure :=
      integral_marginalTest f i γ (hγ.mono fun z hz ↦ radiusSq_le_of_sphere i z hz)
    have hseq (n : ℕ) : (∫⁻ z, (F z : ℝ≥0∞) ∂(seq n).toMeasure) =
        ∫⁻ x, (f x : ℝ≥0∞) ∂(η : Measure X) := by rw [eval (seq n) (hs n).2, hη]
    simp only [hseq, eval β hsphere] at hF
    exact tendsto_nhds_unique tendsto_const_nhds hF
  exact ⟨⟨endpoint 0 _ (fun n ↦ (hs n).1.1), endpoint 1 _ (fun n ↦ (hs n).1.2)⟩, hsphere⟩

variable [CompleteSpace X]

/-- All spherical probability plans with two fixed finite endpoints form a tight family. -/
theorem isTightMeasureSet_sphericalPlans (μ ν : HKMeasure X) :
    IsTightMeasureSet ((fun β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) ↦
      β.toMeasure) '' {β | IsSphericalPlan μ ν β}) := by
  let S := (fun β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) ↦ β.toMeasure) ''
    {β | IsSphericalPlan μ ν β}
  let R := √((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ)
  have one (i : Fin 2) (η : FiniteMeasure X)
      (hh : ∀ β, IsSphericalPlan μ ν β → homogeneousMarginalAt i β.toFiniteMeasure = (η : Measure X))
      (hr : ∀ β, IsSphericalPlan μ ν β → ∀ᵐ z ∂β.toMeasure, radius (coord i z) ≤ R) :
      IsTightMeasureSet (Measure.map (coord i) '' S) := by
    apply isTightMeasureSet_of_homogeneousMarginal_of_radius_le R
    · rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact (ae_map_iff (measurable_coord i).aemeasurable
        (measurableSet_le measurable_radius measurable_const)).mpr (hr β hβ)
    · apply (isTightMeasureSet_singleton (μ := (η : Measure X))).subset
      rintro _ ⟨_, ⟨_, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩
      exact hh β hβ
  apply IsTightMeasureSet.prodMk
  · change IsTightMeasureSet (Measure.map Prod.fst '' S)
    have hfst : coord (X := X) 0 = Prod.fst := by funext z; simp [coord]
    rw [← hfst]
    exact one 0 μ.toFiniteMeasure (fun _ h ↦ h.1.1)
      (fun _ h ↦ h.ae_radius_le.mono fun z hz ↦ by simpa [coord, R] using hz.1)
  · change IsTightMeasureSet (Measure.map Prod.snd '' S)
    have hsnd : coord (X := X) 1 = Prod.snd := by funext z; simp [coord]
    rw [← hsnd]
    exact one 1 ν.toFiniteMeasure (fun _ h ↦ h.1.2)
      (fun _ h ↦ h.ae_radius_le.mono fun z hz ↦ by simpa [coord, R] using hz.2)

/-- The spherical probability competitors form a narrowly compact set. -/
theorem isCompact_sphericalPlans (μ ν : HKMeasure X) :
    IsCompact {β | IsSphericalPlan μ ν β} := by
  have hc : IsClosed {β | IsSphericalPlan μ ν β} :=
    IsSeqClosed.isClosed (fun _ _ hs hlim ↦ isSphericalPlan_of_tendsto hs hlim)
  rw [← hc.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  exact isTightMeasureSet_sphericalPlans μ ν

/-- General HK attainment in the defining finite-plan carrier, with a probability
representative on the joint-radius sphere, including zero endpoints and the empty base. -/
theorem exists_sphericalPlan_attaining_hkCostInf (μ ν : HKMeasure X) :
    ∃ β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X),
      IsSphericalPlan μ ν β ∧ conePlanCost β.toFiniteMeasure = hkCostInf μ ν := by
  obtain ⟨seq, hs, -, hc⟩ := exists_spherical_minimizing_sequence μ ν
  obtain ⟨β, hβ, φ, hφ, ht⟩ := (isCompact_sphericalPlans μ ν).isSeqCompact hs
  refine ⟨β, hβ, le_antisymm ?_ (hkCostInf_le_cost hβ.1)⟩
  exact (conePlanCost_le_liminf_of_tendsto ht).trans_eq (hc.comp hφ.tendsto_atTop).liminf_eq

namespace LogEntropyTransport

/-- A finite ordinary LET plan attains the squared HK distance and minimizes the extended
objective against every finite base-space plan. -/
theorem exists_ordinaryPlan_minimizes (μ ν : FiniteMeasure X) :
    ∃ γ : OrdinaryPlan μ ν, objective μ ν γ.1 = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) ∧
      ∀ π : FiniteMeasure (X × X), objective μ ν γ.1 ≤ objective μ ν π := by
  obtain ⟨β, hβ, he⟩ := exists_sphericalPlan_attaining_hkCostInf ⟨μ⟩ ⟨ν⟩
  obtain ⟨γ, hγ⟩ := (ordinary_attains_iff_cone_attains μ ν).mpr ⟨_, hβ.1, he⟩
  exact ⟨γ, hγ, (minimizes_on_ordinaryPlans_iff γ).mp (fun π ↦ hγ.le.trans
    (hkDistance_sq_le_objective μ ν π))⟩

end LogEntropyTransport

end EVIPaper
