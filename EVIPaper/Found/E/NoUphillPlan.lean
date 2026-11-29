module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeProblem
public import EVIPaper.Found.E.PlanSplitting
public import EVIPaper.Found.E.SingularTargetCompetitor

/-! Author: codex. Measurable restrictions of half-angle optimal cone plans and the
mass-preserving competitor from Step 1 of Lemma 5.4. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Both homogeneous marginals of a measurable part are dominated by the original ones.
The complementary part supplies the exact remainder at both endpoints. -/
theorem AdmissiblePlan.split_restrict {μ ν : FiniteMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ a b aR bR : FiniteMeasure X, aR + a = μ ∧ bR + b = ν ∧
      AdmissiblePlan ⟨a⟩ ⟨b⟩ (P.restrict A) ∧ AdmissiblePlan ⟨aR⟩ ⟨bR⟩ (P.restrict Aᶜ) ∧
      a.toMeasure ≤ μ.toMeasure ∧ b.toMeasure ≤ ν.toMeasure := by
  have parts (i : Fin 2) (η : FiniteMeasure X)
      (hi : homogeneousMarginalAt i P = η.toMeasure) :
      ∃ u v : FiniteMeasure X, v + u = η ∧
        homogeneousMarginalAt i (P.restrict A) = u.toMeasure ∧
        homogeneousMarginalAt i (P.restrict Aᶜ) = v.toMeasure ∧ u.toMeasure ≤ η.toMeasure := by
    have hsum : homogeneousMarginalAt i (P.restrict Aᶜ) +
        homogeneousMarginalAt i (P.restrict A) = η.toMeasure := by
      rw [add_comm, ← homogeneousMarginalAt_add, FiniteMeasureOps.restrict_add_compl P hA, hi]
    have hcut : homogeneousMarginalAt i (P.restrict A) ≤ η.toMeasure :=
      hsum ▸ Measure.le_add_left le_rfl
    have hrest : homogeneousMarginalAt i (P.restrict Aᶜ) ≤ η.toMeasure :=
      hsum ▸ Measure.le_add_right le_rfl
    exact ⟨⟨_, isFiniteMeasure_of_le η hcut⟩, ⟨_, isFiniteMeasure_of_le η hrest⟩,
      FiniteMeasure.toMeasure_injective hsum, rfl, rfl, hcut⟩
  obtain ⟨a, aR, hμ, ha, haR, hle₀⟩ := parts 0 μ hP.1
  obtain ⟨b, bR, hν, hb, hbR, hle₁⟩ := parts 1 ν hP.2
  exact ⟨a, b, aR, bR, hμ, hν, ⟨ha, hb⟩, ⟨haR, hbR⟩, hle₀, hle₁⟩

/-- The half-angle cost is additive in the finite cone plan. -/
theorem halfConePlanCost_add [Dist X] (P Q : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    halfConePlanCost (P + Q) = halfConePlanCost P + halfConePlanCost Q :=
  lintegral_add_measure _ _ _

section HalfAngle

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A physical optimizer attains the HK value with the half-angle integrand as well. -/
theorem AdmissiblePlan.halfCost_eq_of_optimal {μ ν : HKMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : conePlanCost P = hkCostInf μ ν) : halfConePlanCost P = hkCostInf μ ν :=
  (hP.optimal_iff_halfOptimal_and_longPairs_null.mp hopt).1.trans
    (hkCostInf_eq_hkHalfCostInf μ ν).symm

/-- For an optimal sum at cutoff π/2, the individual plans attain their values and the
squared HK distances add exactly. Positive pairs at a right angle are allowed. -/
theorem halfConePlanCost_optimal_parts {a b c d : FiniteMeasure X}
    {P Q : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan ⟨a⟩ ⟨b⟩ P) (hQ : AdmissiblePlan ⟨c⟩ ⟨d⟩ Q)
    (hopt : halfConePlanCost (P + Q) = hkCostInf ⟨a + c⟩ ⟨b + d⟩) :
    halfConePlanCost P = hkCostInf ⟨a⟩ ⟨b⟩ ∧ halfConePlanCost Q = hkCostInf ⟨c⟩ ⟨d⟩ ∧
      hkDistance ⟨a + c⟩ ⟨b + d⟩ ^ 2 = hkDistance ⟨a⟩ ⟨b⟩ ^ 2 + hkDistance ⟨c⟩ ⟨d⟩ ^ 2 := by
  have h := conePlanCost_optimal_parts hP.cutoff hQ.cutoff (by
    rw [conePlanCost_add, conePlanCost_cutoffPlan, conePlanCost_cutoffPlan, ← halfConePlanCost_add]
    exact hopt)
  simpa only [conePlanCost_cutoffPlan] using h

/-- Splitting any half-angle optimizer along a measurable set exactly splits squared HK.
The selected marginals are dominated by the corresponding endpoints. -/
theorem AdmissiblePlan.split_halfOptimal {μ ν : FiniteMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ a b aR bR : FiniteMeasure X, aR + a = μ ∧ bR + b = ν ∧
      AdmissiblePlan ⟨a⟩ ⟨b⟩ (P.restrict A) ∧ AdmissiblePlan ⟨aR⟩ ⟨bR⟩ (P.restrict Aᶜ) ∧
      a.toMeasure ≤ μ.toMeasure ∧ b.toMeasure ≤ ν.toMeasure ∧
      halfConePlanCost (P.restrict A) = hkCostInf ⟨a⟩ ⟨b⟩ ∧
      halfConePlanCost (P.restrict Aᶜ) = hkCostInf ⟨aR⟩ ⟨bR⟩ ∧
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2 := by
  obtain ⟨a, b, aR, bR, hμ, hν, hcut, hrest, hle₀, hle₁⟩ := hP.split_restrict hA
  have hparts := halfConePlanCost_optimal_parts hrest hcut (by
    rw [add_comm (P.restrict Aᶜ), FiniteMeasureOps.restrict_add_compl P hA, hμ, hν]
    exact hopt)
  rw [hμ, hν] at hparts
  exact ⟨a, b, aR, bR, hμ, hν, hcut, hrest, hle₀, hle₁, hparts.2.1, hparts.1, hparts.2.2⟩

end HalfAngle

/-- Replace a fraction of the cut target by the source measure at the same mass. Here
`bR` is the target on the complement of the selected plan. -/
noncomputable def fractionalReplacement (a b bR : FiniteMeasure X) (t : ℝ≥0) : FiniteMeasure X :=
  bR + (1 - t) • b + (t * (b.mass / a.mass)) • a

/-- Adding back the removed mass identifies the perturbation as an equality of measures. -/
theorem fractionalReplacement_add_removed (a b bR : FiniteMeasure X) {t : ℝ≥0} (ht : t ≤ 1) :
    fractionalReplacement a b bR t + t • b = bR + b + (t * (b.mass / a.mass)) • a := by
  unfold fractionalReplacement
  rw [add_right_comm _ _ (t • b), add_assoc bR, ← add_smul, tsub_add_cancel_of_le ht, one_smul]

/-- A nonzero selected source makes the replacement exactly mass-preserving. -/
theorem fractionalReplacement_mass (a b bR : FiniteMeasure X) (ha : a ≠ 0)
    {t : ℝ≥0} (ht : t ≤ 1) : (fractionalReplacement a b bR t).mass = (bR + b).mass := by
  have hm : b.mass / a.mass * a.mass = b.mass :=
    div_mul_cancel₀ _ (a.mass_nonzero_iff.mpr ha)
  unfold fractionalReplacement FiniteMeasure.mass
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul]
  change bR.mass + (1 - t) * b.mass + (t * (b.mass / a.mass)) * a.mass = bR.mass + b.mass
  rw [mul_assoc t, hm, add_assoc, ← add_mul, tsub_add_cancel_of_le ht, one_mul]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Squared HK is homogeneous of degree one when both measures are multiplied by the
same nonnegative mass factor, including zero. -/
theorem hkDistance_sq_smul_both (a b : FiniteMeasure X) (s : ℝ≥0) :
    hkDistance ⟨s • a⟩ ⟨s • b⟩ ^ 2 = (s : ℝ) * hkDistance ⟨a⟩ ⟨b⟩ ^ 2 := by
  simpa only [HKMeasure.scaleRadius, ← sq, ← NNReal.coe_pow, NNReal.sq_sqrt, sub_self,
    zero_mul, add_zero] using hkDistance_sq_scaleRadius ⟨a⟩ ⟨b⟩ (NNReal.sqrt s) (NNReal.sqrt s)

/-- The change in squared HK is bounded by the fraction times the change on the selected
piece. The only optimality information needed here is the exact split of the original cost. -/
theorem hkDistance_sq_fractional_splice_le {μ ν a b aR bR : FiniteMeasure X}
    (hμ : aR + a = μ)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    (c : FiniteMeasure X) {t : ℝ≥0} (ht : t ≤ 1) :
    hkDistance ⟨μ⟩ ⟨bR + (1 - t) • b + t • c⟩ ^ 2 ≤
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 - (t : ℝ) * (hkDistance ⟨a⟩ ⟨b⟩ ^ 2 - hkDistance ⟨a⟩ ⟨c⟩ ^ 2) := by
  have hμ' : aR + (1 - t) • a + t • a = μ := by
    rw [add_assoc, ← add_smul, tsub_add_cancel_of_le ht, one_smul, hμ]
  have hfirst := hkDistance_sq_add_le ⟨aR⟩ ⟨bR⟩ ⟨(1 - t) • a⟩ ⟨(1 - t) • b⟩
  have hsecond := hkDistance_sq_add_le ⟨aR + (1 - t) • a⟩ ⟨bR + (1 - t) • b⟩ ⟨t • a⟩ ⟨t • c⟩
  dsimp only at hfirst hsecond
  rw [hkDistance_sq_smul_both] at hfirst
  rw [hμ', hkDistance_sq_smul_both] at hsecond
  apply (hsecond.trans (add_le_add_left hfirst _)).trans_eq
  rw [hsplit, NNReal.coe_sub ht, NNReal.coe_one]
  ring

/-- When the two selected endpoint measures are nonzero and mutually singular, replacing
any positive fraction up to one strictly shortens the distance. -/
theorem hkDistance_fractionalReplacement_lt {μ ν a b aR bR : FiniteMeasure X}
    (hμ : aR + a = μ)
    (hsplit : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨aR⟩ ⟨bR⟩ ^ 2 + hkDistance ⟨a⟩ ⟨b⟩ ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.toMeasure ⟂ₘ b.toMeasure)
    {t : ℝ≥0} (ht : 0 < t) (ht₁ : t ≤ 1) :
    hkDistance ⟨μ⟩ ⟨fractionalReplacement a b bR t⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  let r := NNReal.sqrt (b.mass / a.mass)
  let c := (b.mass / a.mass) • a
  have hr : (HKMeasure.mk a).scaleRadius r = ⟨c⟩ := by simp [r, c, HKMeasure.scaleRadius]
  have hm : c.mass = b.mass := by
    change ((b.mass / a.mass) • a) univ = b.mass
    rw [FiniteMeasure.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (a.mass_nonzero_iff.mpr ha)
  have hc : (HKMeasure.mk a).scaleRadius r ≠ ⟨b⟩ := by
    rw [hr]
    intro heq
    have hcb : c.toMeasure = b.toMeasure :=
      congrArg (fun x : HKMeasure X ↦ x.toFiniteMeasure.toMeasure) heq
    have hs : c.toMeasure ⟂ₘ b.toMeasure := hab.smul_nnreal _
    rw [hcb, Measure.MutuallySingular.self_iff] at hs
    exact hb (FiniteMeasure.toMeasure_injective hs)
  have hstrict := hkDistance_sq_scaleRadius_lt_of_mass_eq ⟨a⟩ ⟨b⟩ r (hr ▸ hm) hc
  rw [hr] at hstrict
  have hcost := hkDistance_sq_fractional_splice_le hμ hsplit c ht₁
  have hlt := hcost.trans_lt (sub_lt_self _ (mul_pos (show (0 : ℝ) < t from ht)
    (sub_pos.mpr hstrict)))
  rw [show t • c = (t * (b.mass / a.mass)) • a from (mul_smul _ _ _).symm] at hlt
  exact lt_of_not_ge fun h ↦ hlt.not_ge (pow_le_pow_left₀ (hkDistance_nonneg _ _) h 2)

/-- A measurable cut with two nonzero, mutually singular marginals supplies one
decomposition and a mass-preserving strict competitor for every positive fraction. -/
theorem AdmissiblePlan.exists_fractionalReplacement_of_cut {μ ν : FiniteMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A)
    (ha : homogeneousMarginalAt 0 (P.restrict A) ≠ 0)
    (hb : homogeneousMarginalAt 1 (P.restrict A) ≠ 0)
    (hab : homogeneousMarginalAt 0 (P.restrict A) ⟂ₘ homogeneousMarginalAt 1 (P.restrict A)) :
    ∃ a b bR : FiniteMeasure X, AdmissiblePlan ⟨a⟩ ⟨b⟩ (P.restrict A) ∧
      a.toMeasure ≤ μ.toMeasure ∧ b.toMeasure ≤ ν.toMeasure ∧ bR + b = ν ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
        (fractionalReplacement a b bR t).mass = ν.mass ∧
        hkDistance ⟨μ⟩ ⟨fractionalReplacement a b bR t⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  obtain ⟨a, b, aR, bR, hμ, hν, hcut, _, hle₀, hle₁, _, _, hsplit⟩ :=
    hP.split_halfOptimal hopt hA
  rw [hcut.1] at ha hab
  rw [hcut.2] at hb hab
  have ha' : a ≠ 0 := fun h ↦ ha (h ▸ rfl)
  have hb' : b ≠ 0 := fun h ↦ hb (h ▸ rfl)
  refine ⟨a, b, bR, hcut, hle₀, hle₁, hν, fun t ht ht₁ ↦ ⟨?_, ?_⟩⟩
  · rw [fractionalReplacement_mass _ _ _ ha' ht₁, hν]
  · exact hkDistance_fractionalReplacement_lt hμ hsplit ha' hb' hab ht ht₁

namespace LogEntropyTransport

open PhysicalCone ConeCoordinates

section Graph

variable {Y : Type*} [MeasurableSpace Y]

/-- The graph cone plan for a transport–growth pair. The first point has radius one,
and a zero growth factor sends the second point to the apex. -/
noncomputable def halfConeGraph (μ : FiniteMeasure Y) (T : Y → Y) (q : Y → ℝ≥0) :
    FiniteMeasure (PhysicalCone Y × PhysicalCone Y) :=
  μ.map (fun x ↦ (unitLift x, project (T x, q x)))

theorem halfConeGraph_congr_ae {μ : FiniteMeasure Y} {T S : Y → Y} {q p : Y → ℝ≥0}
    (hT : T =ᵐ[μ.toMeasure] S) (hq : q =ᵐ[μ.toMeasure] p) :
    halfConeGraph μ T q = halfConeGraph μ S p := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [hT, hq] with x hx hy
  rw [hx, hy]

private theorem halfConeGraph_eq_project (μ : FiniteMeasure Y) {T : Y → Y} {q : Y → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q) :
    halfConeGraph μ T q = (μ.map (fun x ↦ ((x, (1 : ℝ≥0)), (T x, q x)))).map projectPair := by
  have h₀ : Measurable (fun x : Y ↦ (x, (1 : ℝ≥0))) := measurable_id.prodMk measurable_const
  rw [FiniteMeasureOps.map_map μ (h₀.prodMk (hT.prodMk hq)) measurable_projectPair]
  unfold halfConeGraph
  congr 1
  funext x
  simp [projectPair, project]

/-- The graph has the source and weighted image as homogeneous endpoints. -/
theorem halfConeGraph_admissible (μ ν : FiniteMeasure Y) {T : Y → Y} {q : Y → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (halfConeGraph μ T q) := by
  rw [halfConeGraph_eq_project μ hT hq, admissible_project_iff]
  have h₀ : Measurable (fun x : Y ↦ (x, (1 : ℝ≥0))) := measurable_id.prodMk measurable_const
  have hfirst := Measure.fst_map_prodMk (μ := μ.toMeasure) h₀ (hT.prodMk hq)
  have hsecond := Measure.snd_map_prodMk (μ := μ.toMeasure) h₀ (hT.prodMk hq)
  simp only [FiniteMeasure.toMeasure_map, hfirst, hsecond]
  constructor
  · simpa [transportGrowthMeasure, ← Pi.one_def] using
      radialMarginal_transportGrowthMeasure μ.toMeasure (T := id) (q := fun _ ↦ (1 : ℝ≥0))
        measurable_id measurable_const
  · rwa [radialMarginal_transportGrowthMeasure _ hT hq]

end Graph

section GraphCost

variable {Y : Type*} [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

/-- The half-angle cost of the graph is precisely the transport–growth integral. -/
theorem halfConePlanCost_halfConeGraph (μ : FiniteMeasure Y) {T : Y → Y} {q : Y → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q)
    (hs : Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure) :
    halfConePlanCost (halfConeGraph μ T q) = ENNReal.ofReal (mongeCost μ T q) := by
  have hi := integrable_transportGrowthCost μ (T₀ := id) (q₀ := fun _ ↦ 1)
    measurable_id hT measurable_const hq (integrable_const _) hs
  simp only [NNReal.coe_one, one_pow, mul_one, id_eq] at hi
  have hi' : Integrable (fun x ↦ 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) *
      hopfLaxCos (dist x (T x))) μ.toMeasure := hi
  have hn : 0 ≤ᵐ[μ.toMeasure] fun x ↦
      1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x)) := by
    refine ae_of_all _ fun x ↦ ?_
    change 0 ≤ 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x))
    have hk := mul_le_mul_of_nonneg_left (hopfLaxCos_le_one (dist x (T x)))
      (show 0 ≤ 2 * (q x : ℝ) by positivity)
    nlinarith only [hk, sq_nonneg (1 - (q x : ℝ))]
  let C (z : (Y × ℝ≥0) × (Y × ℝ≥0)) : ℝ≥0∞ := ENNReal.ofReal
    ((z.1.2 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2 - 2 * z.1.2 * z.2.2 *
      Real.cos (min (dist z.1.1 z.2.1) (Real.pi / 2)))
  have hC : Measurable C := by unfold C; fun_prop
  have h₀ : Measurable (fun x : Y ↦ (x, (1 : ℝ≥0))) := measurable_id.prodMk measurable_const
  rw [halfConeGraph_eq_project μ hT hq, halfConePlanCost_project, mongeCost,
    ofReal_integral_eq_lintegral_ofReal hi' hn]
  change ∫⁻ z, C z ∂μ.toMeasure.map (fun x ↦ ((x, (1 : ℝ≥0)), (T x, q x))) = _
  rw [lintegral_map hC (h₀.prodMk (hT.prodMk hq))]
  simp [C, hopfLaxCos]

/-- Every source-measurable optimal Monge pair gives a half-angle optimal graph cone plan.
This also covers representatives modified on a source-null set. -/
theorem IsOptimalMongePair.halfConeGraph_optimal {μ ν : FiniteMeasure Y} {T : Y → Y} {q : Y → ℝ≥0}
    (h : IsOptimalMongePair μ ν T q) :
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (halfConeGraph μ T q) ∧
      halfConePlanCost (halfConeGraph μ T q) = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  obtain ⟨S, p, hS, hp, hT, hq, hsp⟩ := h.measurableRepresentatives
  rw [halfConeGraph_congr_ae hT hq]
  refine ⟨halfConeGraph_admissible μ ν hS hp hsp.weightedImage, ?_⟩
  rw [halfConePlanCost_halfConeGraph μ hS hp hsp.integrable_sq, hsp.cost_eq, hkDistance_sq]

end GraphCost
end LogEntropyTransport
end EVIPaper
