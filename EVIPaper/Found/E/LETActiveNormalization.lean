module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETLiftSplit

/-! codex. The active inverse-density lift of each supplied ordinary LET minimizer
has unit matched weight. Projecting the completed lift recovers the original measure. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : FiniteMeasure X}

private theorem ae_densityLift_eq_inverseLift {m η σ : Measure X} [IsFiniteMeasure m]
    [IsFiniteMeasure η] {a : X → ℝ≥0} (ha : Measurable a) (hm : m ≪ η) (hs : σ ⟂ₘ m)
    (hη : η = σ + m.withDensity (fun x ↦ (a x : ℝ≥0∞))) :
    (fun x ↦ scale (√(a x : ℝ)) (unitLift x)) =ᵐ[m] inverseLift m η := by
  have hA : ∀ᵐ x ∂m, (m.rnDeriv η x).toReal ≠ 0 := ae_iff.mpr (measure_compl_activeSet hm)
  filter_upwards [Measure.eq_rnDeriv ha.coe_nnreal_ennreal hs hη, Measure.inv_rnDeriv hm, hA]
    with x hx hi hpos
  have hsquared : (a x : ℝ) = inverseWeight m η x := by
    simpa only [Pi.inv_apply, ENNReal.coe_toReal, ENNReal.toReal_inv, inverseWeight, ite_eq_right hpos]
      using congrArg ENNReal.toReal (hx.trans hi.symm)
  rw [hsquared]
  simp [unitLift, scale_positive (Real.sqrt_pos.mpr (inverseWeight_pos m η x)), inverseLift]

/-- Every measurable choice of the two densities in the Lebesgue decompositions of the
endpoints over the ordinary marginals gives the same active cone measure. -/
theorem activeLift_eq_of_decompositions (γ : OrdinaryPlan μ ν) {a b : X → ℝ≥0}
    (ha : Measurable a) (hb : Measurable b) {σ τ : Measure X}
    (hσ : σ ⟂ₘ (γ.1 : Measure (X × X)).fst) (hτ : τ ⟂ₘ (γ.1 : Measure (X × X)).snd)
    (hμ : (μ : Measure X) = σ + (γ.1 : Measure (X × X)).fst.withDensity (fun x ↦ (a x : ℝ≥0∞)))
    (hν : (ν : Measure X) = τ + (γ.1 : Measure (X × X)).snd.withDensity (fun x ↦ (b x : ℝ≥0∞))) :
    γ.1.map (fun z ↦ (scale (√(a z.1 : ℝ)) (unitLift z.1), scale (√(b z.2 : ℝ)) (unitLift z.2))) =
      γ.1.map (inversePair μ ν γ.1) := by
  have h₀ := ae_densityLift_eq_inverseLift ha γ.2.1 hσ hμ
  have h₁ := ae_densityLift_eq_inverseLift hb γ.2.2 hτ hν
  apply FiniteMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₀,
    ae_of_ae_map measurable_snd.aemeasurable h₁] with z hx hy
  exact Prod.ext hx hy

/-- Objective (7.31a) adds both marginal deficits to the physical cost. Competitors
must have homogeneous marginals dominated by the given endpoints. -/
noncomputable def relaxedConeCost [Dist X] (μ ν : FiniteMeasure X)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : ℝ≥0∞ :=
  conePlanCost α + (((μ : Measure X) - homogeneousMarginalAt 0 α) univ +
    ((ν : Measure X) - homogeneousMarginalAt 1 α) univ)

/-- Every competitor with dominated homogeneous marginals bounds the physical HK
infimum once its missing endpoint masses are charged. -/
theorem hkCostInf_le_relaxedConeCost [Dist X] {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X)) :
    hkCostInf ⟨μ⟩ ⟨ν⟩ ≤ relaxedConeCost μ ν α := by
  let m : FiniteMeasure X := ⟨_, isFiniteMeasure_of_le _ h₀⟩
  let n : FiniteMeasure X := ⟨_, isFiniteMeasure_of_le _ h₁⟩
  let u : FiniteMeasure X := ⟨(μ : Measure X) - (m : Measure X), inferInstance⟩
  let v : FiniteMeasure X := ⟨(ν : Measure X) - (n : Measure X), inferInstance⟩
  have hm : u + m = μ := FiniteMeasure.toMeasure_injective
    (Measure.sub_add_cancel_of_le (ν := (m : Measure X)) h₀)
  have hn : v + n = ν := FiniteMeasure.toMeasure_injective
    (Measure.sub_add_cancel_of_le (ν := (n : Measure X)) h₁)
  have ha : AdmissiblePlan ⟨m⟩ ⟨n⟩ α := ⟨rfl, rfl⟩
  have hc := (apexSplitPlan_admissible ⟨u⟩ ⟨v⟩).add ha
  change AdmissiblePlan ⟨u + m⟩ ⟨v + n⟩ (apexSplitPlan ⟨u⟩ ⟨v⟩ + α) at hc
  rw [hm, hn] at hc
  refine (hkCostInf_le_cost hc).trans ?_
  rw [conePlanCost_add, add_comm, relaxedConeCost]
  exact add_le_add (le_refl _) (apexSplitPlan_cost_le ⟨u⟩ ⟨v⟩)

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The active lift of a minimizing ordinary plan is feasible for (7.31a) and attains
the full squared HK value when both missing marginal masses are charged. -/
theorem activeLift_relaxedConeCost_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    let β := γ.1.map (inversePair μ ν γ.1)
    homogeneousMarginalAt 0 β ≤ (μ : Measure X) ∧ homogeneousMarginalAt 1 β ≤ (ν : Measure X) ∧
      relaxedConeCost μ ν β = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  let A := activeSet (γ.1 : Measure (X × X)).fst μ
  let B := activeSet (γ.1 : Measure (X × X)).snd ν
  let β := γ.1.map (inversePair μ ν γ.1)
  have ha := inversePair_admissible μ ν γ.1 γ.2.1 γ.2.2
  have hm : homogeneousMarginalAt 0 β = (μ : Measure X).restrict A := ha.1
  have hn : homogeneousMarginalAt 1 β = (ν : Measure X).restrict B := ha.2
  refine ⟨hm.le.trans Measure.restrict_le_self, hn.le.trans Measure.restrict_le_self, ?_⟩
  have hsub (η : Measure X) [IsFiniteMeasure η] (S : Set X) (hS : MeasurableSet S) :
      η - η.restrict S = η.restrict Sᶜ := by
    calc
      _ = (η.restrict Sᶜ + η.restrict S) - η.restrict S :=
        congrArg (· - η.restrict S) (Measure.restrict_compl_add_restrict hS).symm
      _ = _ := Measure.add_sub_cancel
  have hlegs (u v : HKMeasure X) : conePlanCost (apexSplitPlan u v) =
      (u.toFiniteMeasure : Measure X) univ + (v.toFiniteMeasure : Measure X) univ := by
    simp only [conePlanCost, apexSplitPlan, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_add,
      lintegral_add_measure, lintegral_map PhysicalCone.measurable_cost
        (measurable_unitLift.prodMk measurable_const), lintegral_map PhysicalCone.measurable_cost
        (measurable_const.prodMk measurable_unitLift)]
    simp [PhysicalCone.cost]
  change relaxedConeCost μ ν β = _
  rw [relaxedConeCost, hm, hn, hsub _ A (measurableSet_activeSet _ _),
    hsub _ B (measurableSet_activeSet _ _), ← conePlanOfOrdinary_optimal_of_minimizes γ hmin,
    conePlanOfOrdinary, conePlanCost_add, hlegs]
  rfl

/-- On almost every ordinary pair of a minimizer, the product of the two inverse-density
radii and the truncated cosine is one. This statement includes the empty base. -/
theorem ae_inversePair_matchedWeight_eq_one (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂(γ.1 : Measure (X × X)), let p := inversePair μ ν γ.1 z
      matchedWeight (radius p.1) (radius p.2) z = 1 := by
  let π := (γ.1 : Measure (X × X))
  let pair := inversePair μ ν γ.1
  let f := fun z ↦ PhysicalCone.cost (pair z).1 (pair z).2
  let g := inversePairObjective μ ν γ.1
  let A := activeSet π.fst μ
  let B := activeSet π.snd ν
  let R := (μ : Measure X) Aᶜ + (ν : Measure X) Bᶜ
  let ρ := apexSplitPlan (⟨μ.restrict Aᶜ⟩ : HKMeasure X) ⟨ν.restrict Bᶜ⟩
  have hR : R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hρ : conePlanCost ρ ≤ R := by
    have h := apexSplitPlan_cost_le (⟨μ.restrict Aᶜ⟩ : HKMeasure X) ⟨ν.restrict Bᶜ⟩
    change _ ≤ (μ : Measure X).restrict Aᶜ univ + (ν : Measure X).restrict Bᶜ univ at h
    simpa only [Measure.restrict_apply_univ] using h
  have hvalue : objective μ ν γ.1 = hkCostInf ⟨μ⟩ ⟨ν⟩ :=
    (le_antisymm (le_iInf hmin) (iInf_le _ γ)).trans
      ((iInf_objective_ac_eq_hkDistance_sq μ ν).trans (hkDistance_sq _ _))
  have hobjective : objective μ ν γ.1 = (∫⁻ z, g z ∂π) + R :=
    objective_eq_inversePairObjective_add_residuals μ ν γ.1 γ.2.1 γ.2.2
  have hphysical : conePlanCost (conePlanOfOrdinary μ ν γ.1) = (∫⁻ z, f z ∂π) + conePlanCost ρ := by
    rw [conePlanOfOrdinary, conePlanCost_add]
    congr 1
    exact lintegral_map PhysicalCone.measurable_cost (measurable_inversePair μ ν γ.1)
  have hgf : (∫⁻ z, g z ∂π) ≤ ∫⁻ z, f z ∂π := by
    apply WithTop.le_of_add_le_add_right hR
    calc
      _ = objective μ ν γ.1 := hobjective.symm
      _ = conePlanCost (conePlanOfOrdinary μ ν γ.1) :=
        hvalue.trans (conePlanOfOrdinary_optimal_of_minimizes γ hmin).symm
      _ ≤ _ := hphysical.le.trans (add_le_add (le_refl _) hρ)
  have hfg (z : X × X) : f z ≤ g z := (inversePair_cost_comparison μ ν γ.1 z).1
  have hgfin : (∫⁻ z, g z ∂π) ≠ ⊤ :=
    ne_top_of_le_ne_top (hvalue.trans_ne (hkCostInf_ne_top _ _)) (le_self_add.trans_eq hobjective.symm)
  have heq := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hfg)
    (ne_top_of_le_ne_top hgfin (lintegral_mono hfg))
    (measurable_inversePairObjective μ ν γ.1).aemeasurable hgf
  exact heq.mono fun z h ↦ (inversePair_cost_comparison μ ν γ.1 z).2.mp h

/-- The active pushforward in LMS18 Theorem 7.20(iii) lies on short pairs of unit match.
For the completed plan the separate residual apex legs can carry positive mass. -/
theorem ae_activeLift_normalized (o : X) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ p ∂(γ.1.map (inversePair μ ν γ.1) : Measure (PhysicalCone X × PhysicalCone X)),
      coneMatch o p = 1 ∧ p ∈ ConePair.shortPairs X := by
  have hset := (measurableSet_eq_fun (measurable_coneMatch o) (measurable_const (a := (1 : ℝ)))).inter
    (ConePair.measurableSet_shortPairs (X := X))
  apply (ae_map_iff (measurable_inversePair μ ν γ.1).aemeasurable hset).mpr
  have hfin := objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).mp hmin)
  filter_upwards [ae_inversePair_matchedWeight_eq_one γ hmin, ae_dist_lt_of_objective_ne_top hfin]
    with z hw hd
  exact ⟨hw, (ConePair.positive_mem_shortPairs_iff _ _).mpr hd⟩

/-- The weighted projection of any completed ordinary lift reweights its ordinary pairs
by their matched mass. The two residual apex legs contribute zero. -/
theorem planOfCone_conePlanOfOrdinary_measure (o : X) (γ : OrdinaryPlan μ ν) :
    let pair := inversePair μ ν γ.1
    (planOfCone o (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2) : Measure (X × X)) =
      (γ.1 : Measure (X × X)).withDensity (fun z ↦ ENNReal.ofReal (coneMatch o (pair z))) := by
  let pair := inversePair μ ν γ.1
  have hp := measurable_inversePair μ ν γ.1
  have hd : Measurable (fun x : X ↦ (unitLift x, (apex : PhysicalCone X))) :=
    measurable_unitLift.prodMk measurable_const
  have hc : Measurable (fun x : X ↦ ((apex : PhysicalCone X), unitLift x)) :=
    measurable_const.prodMk measurable_unitLift
  apply Measure.ext_of_lintegral
  intro f hf
  let w := fun p ↦ ENNReal.ofReal (coneMatch o p) * f (basePair o p)
  have hb : Measurable (fun p ↦ f (basePair o p)) := hf.comp (measurable_basePair o)
  have hm : Measurable (fun z ↦ ENNReal.ofReal (coneMatch o (pair z))) :=
    ((measurable_coneMatch o).comp hp).ennreal_ofReal
  have hw : Measurable w := (measurable_coneMatch o).ennreal_ofReal.mul hb
  change (∫⁻ z, f z ∂(((conePlanOfOrdinary μ ν γ.1 : Measure _).withDensity
    (fun p ↦ ENNReal.ofReal (coneMatch o p))).map (basePair o))) = _
  rw [lintegral_map hf (measurable_basePair o),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_coneMatch o).ennreal_ofReal hb,
    lintegral_withDensity_eq_lintegral_mul _ hm hf]
  change (∫⁻ p, w p ∂(conePlanOfOrdinary μ ν γ.1 : Measure _)) = _
  simp only [conePlanOfOrdinary, apexSplitPlan, FiniteMeasure.toMeasure_add,
    FiniteMeasure.toMeasure_map, lintegral_add_measure, lintegral_map hw hp, lintegral_map hw hd,
    lintegral_map hw hc]
  have hdest (x : X) : w (unitLift x, apex) = 0 := by simp [w, coneMatch, matchedWeight, radius, apex]
  have hcre (x : X) : w (apex, unitLift x) = 0 := by simp [w, coneMatch, matchedWeight, radius, apex]
  simp only [hdest, hcre, lintegral_zero, add_zero]
  rfl

/-- Weighted projection of the completed lift of a minimizer recovers that particular
ordinary minimizer as a measure, even when one or both endpoints have unused mass. -/
theorem planOfCone_conePlanOfOrdinary_of_minimizes (o : X) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    planOfCone o (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2) = γ.1 := by
  apply FiniteMeasure.toMeasure_injective
  rw [planOfCone_conePlanOfOrdinary_measure]
  refine (withDensity_congr_ae ?_).trans (withDensity_one (μ := (γ.1 : Measure (X × X))))
  filter_upwards [ae_inversePair_matchedWeight_eq_one γ hmin] with z hz
  change ENNReal.ofReal (matchedWeight _ _ z) = 1
  rw [hz, ENNReal.ofReal_one]

end EVIPaper.LogEntropyTransport
