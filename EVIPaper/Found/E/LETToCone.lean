module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETInverseDensity
public import EVIPaper.Found.E.LETFromCone

/-! codex. Lift an ordinary entropy–transport plan to the physical cone.
The active lift uses inverse marginal densities. Two apex legs supply unrepresented
endpoint mass. The value comparison uses no existence or duality theorem. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory PhysicalCone Set
open scoped ENNReal

private theorem unit_entropy {a : ℝ} (ha : a ≠ 0) :
    a * klFun (1 / a) = a - 1 - Real.log a := by
  rw [klFun_apply, one_div, Real.log_inv]
  field_simp
  ring

private theorem positive_entropy_gap {X : Type*} [PseudoMetricSpace X]
    (p q : X × Ioi (0 : ℝ)) (hd : dist p.1 q.1 < Real.pi / 2) :
    let k := matchedWeight p.2.1 q.2.1 (p.1, q.1)
    weightedEntropy (p.2.1 ^ 2) 1 + weightedEntropy (q.2.1 ^ 2) 1 + cost (p.1, q.1) =
      PhysicalCone.cost (positive p) (positive q) + ENNReal.ofReal (2 * (k - 1 - Real.log k)) := by
  let r := p.2.1
  let s := q.2.1
  let c := Real.cos (dist p.1 q.1)
  have hr : 0 < r := p.2.2
  have hs : 0 < s := q.2.2
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [dist_nonneg (x := p.1) (y := q.1), Real.pi_pos], hd⟩
  have hprice : 0 ≤ -2 * Real.log c := by linarith [Real.log_nonpos hc.le (Real.cos_le_one _)]
  have hent (a : ℝ) : 0 ≤ a ^ 2 * klFun (1 / a ^ 2) :=
    mul_nonneg (sq_nonneg _) (klFun_nonneg (div_nonneg zero_le_one (sq_nonneg _)))
  have hk := Real.log_le_sub_one_of_pos (mul_pos (mul_pos hr hs) hc)
  have hgap : 0 ≤ 2 * (r * s * c - 1 - Real.log (r * s * c)) := by linarith
  have hcost := costSq_nonneg (positive p) (positive q)
  dsimp only
  rw [cost, ite_eq_left hd]
  simp only [matchedWeight, min_eq_left hd.le, weightedEntropy]
  rw [PhysicalCone.cost, ← ENNReal.ofReal_add hcost hgap,
    ← ENNReal.ofReal_add (hent r) (hent s),
    ← ENNReal.ofReal_add (add_nonneg (hent r) (hent s)) hprice]
  apply congrArg ENNReal.ofReal
  change r ^ 2 * klFun (1 / r ^ 2) + s ^ 2 * klFun (1 / s ^ 2) + -2 * Real.log c =
    r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (dist p.1 q.1) Real.pi) +
      2 * (r * s * c - 1 - Real.log (r * s * c))
  rw [min_eq_left (by linarith [Real.pi_pos] : dist p.1 q.1 ≤ Real.pi),
    unit_entropy (pow_ne_zero _ hr.ne'), unit_entropy (pow_ne_zero _ hs.ne'),
    Real.log_pow, Real.log_pow, Real.log_mul (mul_pos hr hs).ne' hc.ne', Real.log_mul hr.ne' hs.ne']
  dsimp only [c]
  ring

/-- The cone cost at two positive radii is bounded by the cost of transporting
one unit and its two scalar entropies. At or beyond π/2 the latter cost is infinite. -/
theorem positive_cost_le_entropy_add_cost {X : Type*} [PseudoMetricSpace X]
    (p q : X × Ioi (0 : ℝ)) :
    PhysicalCone.cost (positive p) (positive q) ≤
      weightedEntropy (p.2.1 ^ 2) 1 + weightedEntropy (q.2.1 ^ 2) 1 + cost (p.1, q.1) := by
  by_cases hd : dist p.1 q.1 < Real.pi / 2
  · rw [positive_entropy_gap p q hd]
    exact le_self_add
  · simp [cost, hd]

/-- Equality for a single ordinary unit characterizes the active radial normalization. -/
theorem positive_cost_eq_entropy_add_cost_iff {X : Type*} [PseudoMetricSpace X]
    (p q : X × Ioi (0 : ℝ)) :
    PhysicalCone.cost (positive p) (positive q) =
        weightedEntropy (p.2.1 ^ 2) 1 + weightedEntropy (q.2.1 ^ 2) 1 + cost (p.1, q.1) ↔
      matchedWeight p.2.1 q.2.1 (p.1, q.1) = 1 := by
  by_cases hd : dist p.1 q.1 < Real.pi / 2
  · let k := matchedWeight p.2.1 q.2.1 (p.1, q.1)
    have hk : 0 < k := by
      dsimp only [k, matchedWeight]
      rw [min_eq_left hd.le]
      exact mul_pos (mul_pos p.2.2 q.2.2) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [dist_nonneg (x := p.1) (y := q.1), Real.pi_pos], hd⟩)
    rw [positive_entropy_gap p q hd]
    change _ = _ + ENNReal.ofReal (2 * (k - 1 - Real.log k)) ↔ k = 1
    constructor
    · intro he
      by_contra hne
      have hlog := Real.log_lt_sub_one_of_pos hk hne
      have hpos : 0 < ENNReal.ofReal (2 * (k - 1 - Real.log k)) := ENNReal.ofReal_pos.mpr (by linarith)
      exact (ne_of_lt (ENNReal.lt_add_right (PhysicalCone.cost_ne_top _ _) hpos.ne')) he
    · intro he
      simp [he]
  · rw [matchedWeight_of_far _ _ (le_of_not_gt hd)]
    simp [cost, hd, PhysicalCone.cost_ne_top]

variable {X : Type*} [MeasurableSpace X]

/-- The lifted point above an ordinary marginal has squared radius equal to its inverse weight. -/
noncomputable def inverseLift (m μ : Measure X) (x : X) : PhysicalCone X :=
  positive (x, ⟨√(inverseWeight m μ x), Real.sqrt_pos.2 (inverseWeight_pos m μ x)⟩)

theorem measurable_inverseLift (m μ : Measure X) : Measurable (inverseLift m μ) :=
  measurable_positive.comp (measurable_id.prodMk
    (measurable_inverseWeight m μ).sqrt.subtype_mk)

/-- The homogeneous marginal of the inverse lift weights its input measure
by the squared radii of the original lift. -/
theorem homogeneousMarginal_map_inverseLift (m μ η : Measure X) :
    homogeneousMarginal (η.map (inverseLift m μ)) =
      η.withDensity (fun x ↦ ENNReal.ofReal (inverseWeight m μ x)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf)
    (measurable_inverseLift m μ), lintegral_withDensity_eq_lintegral_mul η
    (measurable_inverseWeight m μ).ennreal_ofReal hf]
  exact lintegral_congr fun x ↦ by
    simp only [inverseLift, liftTest_positive, Pi.mul_apply,
      Real.sq_sqrt (inverseWeight_pos m μ x).le]

theorem homogeneousMarginal_inverseLift {m μ : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : m ≪ μ) : homogeneousMarginal (m.map (inverseLift m μ)) = μ.restrict (activeSet m μ) :=
  (homogeneousMarginal_map_inverseLift m μ m).trans (withDensity_inverseWeight h)

variable (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X))

/-- Lift both coordinates of an ordinary pair above their respective marginals. -/
noncomputable def inversePair (z : X × X) : PhysicalCone X × PhysicalCone X :=
  (inverseLift (γ : Measure (X × X)).fst μ z.1, inverseLift (γ : Measure (X × X)).snd ν z.2)

theorem measurable_inversePair : Measurable (inversePair μ ν γ) :=
  ((measurable_inverseLift _ _).comp measurable_fst).prodMk
    ((measurable_inverseLift _ _).comp measurable_snd)

/-- A finite cone competitor. Each endpoint's inactive portion uses its own apex leg. -/
noncomputable def conePlanOfOrdinary : FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  γ.map (inversePair μ ν γ) + apexSplitPlan
    ⟨μ.restrict (activeSet (γ : Measure (X × X)).fst μ)ᶜ⟩
    ⟨ν.restrict (activeSet (γ : Measure (X × X)).snd ν)ᶜ⟩

/-- Before the two apex legs are added, the lifted ordinary pairs realize the active
restrictions of the two endpoints. -/
theorem inversePair_admissible
    (h₀ : (γ : Measure (X × X)).fst ≪ (μ : Measure X))
    (h₁ : (γ : Measure (X × X)).snd ≪ (ν : Measure X)) :
    AdmissiblePlan ⟨μ.restrict (activeSet (γ : Measure (X × X)).fst μ)⟩
      ⟨ν.restrict (activeSet (γ : Measure (X × X)).snd ν)⟩ (γ.map (inversePair μ ν γ)) := by
  constructor
  · simp only [homogeneousMarginalAt_first, FinitePlan.first, FiniteMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_inversePair μ ν γ)]
    have he := homogeneousMarginal_inverseLift h₀
    simpa only [inversePair, FiniteMeasure.restrict_measure_eq, Measure.fst,
      Measure.map_map (measurable_inverseLift _ _) measurable_fst, Function.comp_def]
      using he
  · simp only [homogeneousMarginalAt_second, FinitePlan.second, FiniteMeasure.toMeasure_map,
      Measure.map_map measurable_snd (measurable_inversePair μ ν γ)]
    have he := homogeneousMarginal_inverseLift h₁
    simpa only [inversePair, FiniteMeasure.restrict_measure_eq, Measure.snd,
      Measure.map_map (measurable_inverseLift _ _) measurable_snd, Function.comp_def]
      using he

theorem conePlanOfOrdinary_admissible
    (h₀ : (γ : Measure (X × X)).fst ≪ (μ : Measure X))
    (h₁ : (γ : Measure (X × X)).snd ≪ (ν : Measure X)) :
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (conePlanOfOrdinary μ ν γ) := by
  let m := (γ : Measure (X × X)).fst
  let n := (γ : Measure (X × X)).snd
  let A := activeSet m μ
  let B := activeSet n ν
  have ha := inversePair_admissible μ ν γ h₀ h₁
  have hμ : μ.restrict A + μ.restrict Aᶜ = μ :=
    FiniteMeasure.toMeasure_injective
      (Measure.restrict_add_restrict_compl (measurableSet_activeSet m μ))
  have hν : ν.restrict B + ν.restrict Bᶜ = ν :=
    FiniteMeasure.toMeasure_injective
      (Measure.restrict_add_restrict_compl (measurableSet_activeSet n ν))
  simpa only [hμ, hν, conePlanOfOrdinary, A, B, m, n] using
    ha.add (apexSplitPlan_admissible ⟨μ.restrict Aᶜ⟩ ⟨ν.restrict Bᶜ⟩)

/-- The two active entropy contributions and transport cost per ordinary pair. -/
noncomputable def inversePairObjective [Dist X] (z : X × X) : ℝ≥0∞ :=
  weightedEntropy (inverseWeight (γ : Measure (X × X)).fst μ z.1) 1 +
    weightedEntropy (inverseWeight (γ : Measure (X × X)).snd ν z.2) 1 + cost z

theorem objective_eq_inversePairObjective_add_residuals [Dist X]
    (h₀ : (γ : Measure (X × X)).fst ≪ (μ : Measure X))
    (h₁ : (γ : Measure (X × X)).snd ≪ (ν : Measure X)) :
    objective μ ν γ = (∫⁻ z, inversePairObjective μ ν γ z ∂(γ : Measure (X × X))) +
      ((μ : Measure X) (activeSet (γ : Measure (X × X)).fst μ)ᶜ +
        (ν : Measure X) (activeSet (γ : Measure (X × X)).snd ν)ᶜ) := by
  let m := (γ : Measure (X × X)).fst
  let n := (γ : Measure (X × X)).snd
  let f := fun x ↦ weightedEntropy (inverseWeight m μ x) 1
  let g := fun y ↦ weightedEntropy (inverseWeight n ν y) 1
  have hf : Measurable f := measurable_weightedEntropy (measurable_inverseWeight m μ) measurable_const
  have hg : Measurable g := measurable_weightedEntropy (measurable_inverseWeight n ν) measurable_const
  have hf' : Measurable (fun z : X × X ↦ f z.1) := hf.comp measurable_fst
  have hg' : Measurable (fun z : X × X ↦ g z.2) := hg.comp measurable_snd
  have hm : ∫⁻ x, f x ∂m = ∫⁻ z, f z.1 ∂(γ : Measure (X × X)) := lintegral_map hf measurable_fst
  have hn : ∫⁻ y, g y ∂n = ∫⁻ z, g z.2 ∂(γ : Measure (X × X)) := lintegral_map hg measurable_snd
  rw [objective, klDiv_eq_inverseWeight_add_residual h₀, klDiv_eq_inverseWeight_add_residual h₁, hm, hn]
  change _ = (∫⁻ z, f z.1 + g z.2 + cost z ∂(γ : Measure (X × X))) + _
  have hsum : Measurable (fun z : X × X ↦ f z.1 + g z.2) := hf'.add hg'
  rw [lintegral_add_left hsum, lintegral_add_left hf']
  ac_rfl

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem measurable_inversePairObjective : Measurable (inversePairObjective μ ν γ) :=
  ((measurable_weightedEntropy ((measurable_inverseWeight _ _).comp measurable_fst) measurable_const).add
    (measurable_weightedEntropy ((measurable_inverseWeight _ _).comp measurable_snd) measurable_const)).add
    measurable_cost

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Pointwise cost comparison for the inverse lift, including its equality case. -/
theorem inversePair_cost_comparison (z : X × X) :
    let p := inversePair μ ν γ z
    PhysicalCone.cost p.1 p.2 ≤ inversePairObjective μ ν γ z ∧
      (PhysicalCone.cost p.1 p.2 = inversePairObjective μ ν γ z ↔
        matchedWeight (radius p.1) (radius p.2) z = 1) := by
  let m := (γ : Measure (X × X)).fst
  let n := (γ : Measure (X × X)).snd
  have ha := inverseWeight_pos m μ z.1
  have hb := inverseWeight_pos n ν z.2
  let p : X × Ioi (0 : ℝ) := (z.1, ⟨√(inverseWeight m μ z.1), Real.sqrt_pos.2 ha⟩)
  let q : X × Ioi (0 : ℝ) := (z.2, ⟨√(inverseWeight n ν z.2), Real.sqrt_pos.2 hb⟩)
  simpa only [p, q, inversePair, inverseLift, inversePairObjective, radius_positive,
    Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] using
    And.intro (positive_cost_le_entropy_add_cost p q) (positive_cost_eq_entropy_add_cost_iff p q)

/-- The residual apex legs are paid for exactly by the residual terms of the two entropies. -/
theorem conePlanOfOrdinary_cost_le
    (h₀ : (γ : Measure (X × X)).fst ≪ (μ : Measure X))
    (h₁ : (γ : Measure (X × X)).snd ≪ (ν : Measure X)) :
    conePlanCost (conePlanOfOrdinary μ ν γ) ≤ objective μ ν γ := by
  let m := (γ : Measure (X × X)).fst
  let n := (γ : Measure (X × X)).snd
  have hres := apexSplitPlan_cost_le (⟨μ.restrict (activeSet m μ)ᶜ⟩ : HKMeasure X)
    ⟨ν.restrict (activeSet n ν)ᶜ⟩
  change _ ≤ (μ : Measure X).restrict _ univ + (ν : Measure X).restrict _ univ at hres
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hres
  rw [conePlanOfOrdinary, conePlanCost_add, objective_eq_inversePairObjective_add_residuals μ ν γ h₀ h₁]
  apply add_le_add _ hres
  rw [conePlanCost, FiniteMeasure.toMeasure_map,
    lintegral_map PhysicalCone.measurable_cost (measurable_inversePair μ ν γ)]
  exact lintegral_mono fun z ↦ (inversePair_cost_comparison μ ν γ z).1

end EVIPaper.LogEntropyTransport
