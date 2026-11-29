module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConeDilation

/-! codex. The signed physical cosine in LMS18 (7.31b) and its exact relation
to the relaxed objective (7.31a) for all feasible finite plans. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*}

/-- The integrand of (7.31b), with its sign retained beyond a right angle. -/
noncomputable def physicalInteraction [Dist X] (z : PhysicalCone X × PhysicalCone X) : ℝ :=
  radius z.1 ^ 2 + radius z.2 ^ 2 - costSq z.1 z.2

theorem physicalInteraction_eq_cos [Dist X] (o : X) (p q : PhysicalCone X) :
    physicalInteraction (p, q) = 2 * radius p * radius q *
      Real.cos (min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi) := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩ <;>
    simp [physicalInteraction, radius, costSq, baseWithDefault]

variable [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem mass_deficit_add {η : FiniteMeasure X} {m : Measure X} [IsFiniteMeasure m]
    (hm : m ≤ (η : Measure X)) : (((η : Measure X) - m) univ).toReal + (m univ).toReal =
      ((η : Measure X) univ).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.add_apply, Measure.sub_add_cancel_of_le hm]

/-- For each relaxed competitor the signed interaction is integrable. Adding its integral
to the finite relaxed cost gives the total mass of the two prescribed endpoints. -/
theorem relaxedConeCost_add_integral_physicalInteraction
    (h₀ : homogeneousMarginalAt 0 β ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 β ≤ (ν : Measure X)) :
    Integrable physicalInteraction (β : Measure (PhysicalCone X × PhysicalCone X)) ∧
    relaxedConeCost μ ν β ≠ ⊤ ∧
    (relaxedConeCost μ ν β).toReal + ∫ z, physicalInteraction z ∂(β : Measure (PhysicalCone X × PhysicalCone X)) =
      ((μ : Measure X) univ).toReal + ((ν : Measure X) univ).toReal := by
  let m : FiniteMeasure X := ⟨_, isFiniteMeasure_of_le _ h₀⟩
  let n : FiniteMeasure X := ⟨_, isFiniteMeasure_of_le _ h₁⟩
  let ρ := (β : Measure (PhysicalCone X × PhysicalCone X))
  have ha : AdmissiblePlan ⟨m⟩ ⟨n⟩ β := ⟨rfl, rfl⟩
  let f := fun z : PhysicalCone X × PhysicalCone X ↦ radius z.1 ^ 2
  let g := fun z : PhysicalCone X × PhysicalCone X ↦ radius z.2 ^ 2
  let c := fun z : PhysicalCone X × PhysicalCone X ↦ costSq z.1 z.2
  have hf : Measurable f := (measurable_radius.comp measurable_fst).pow_const 2
  have hg : Measurable g := (measurable_radius.comp measurable_snd).pow_const 2
  have hc : Measurable c := measurable_costSq
  have hf₀ : (0 : PhysicalCone X × PhysicalCone X → ℝ) ≤ᵐ[ρ] f := ae_of_all _ fun z ↦ sq_nonneg _
  have hg₀ : (0 : PhysicalCone X × PhysicalCone X → ℝ) ≤ᵐ[ρ] g := ae_of_all _ fun z ↦ sq_nonneg _
  have hc₀ : (0 : PhysicalCone X × PhysicalCone X → ℝ) ≤ᵐ[ρ] c := ae_of_all _ fun z ↦ costSq_nonneg _ _
  have hm : (∫⁻ z, ENNReal.ofReal (f z) ∂ρ) = (m : Measure X) univ := ha.first_radial_moment
  have hn : (∫⁻ z, ENNReal.ofReal (g z) ∂ρ) = (n : Measure X) univ := ha.second_radial_moment
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hf₀).mp
    (hm.trans_ne (measure_ne_top _ _))
  have hj := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg₀).mp
    (hn.trans_ne (measure_ne_top _ _))
  have hk := (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable hc₀).mp
    ha.cost_ne_top_of_dist
  have hij : Integrable (fun z ↦ f z + g z) ρ := hi.add hj
  have hmμ := mass_deficit_add (m := (m : Measure X)) h₀
  have hnν := mass_deficit_add (m := (n : Measure X)) h₁
  have hd := ENNReal.add_ne_top.mpr
    ⟨measure_ne_top ((μ : Measure X) - (m : Measure X)) univ,
      measure_ne_top ((ν : Measure X) - (n : Measure X)) univ⟩
  refine ⟨(hi.add hj).sub hk, ENNReal.add_ne_top.mpr ⟨ha.cost_ne_top_of_dist, hd⟩, ?_⟩
  change (conePlanCost β + (((μ : Measure X) - (m : Measure X)) univ +
    ((ν : Measure X) - (n : Measure X)) univ)).toReal +
    (∫ z, (f z + g z) - c z ∂ρ) = _
  rw [ENNReal.toReal_add ha.cost_ne_top_of_dist hd, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), integral_sub hij hk, integral_add hi hj,
    integral_eq_lintegral_of_nonneg_ae hf₀ hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hg₀ hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hc₀ hc.aestronglyMeasurable, hm, hn]
  change _ + (_ + _) + (_ + _ - (conePlanCost β).toReal) = _
  linarith

/-- Every feasible minimizer of (7.31a) also maximizes the literal signed cosine
integral in (7.31b) over the same dominated-marginal class. -/
theorem physicalInteraction_max_of_relaxed_optimal
    (h₀ : homogeneousMarginalAt 0 β ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 β ≤ (ν : Measure X))
    (hopt : relaxedConeCost μ ν β = hkCostInf ⟨μ⟩ ⟨ν⟩)
    (π : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hπ₀ : homogeneousMarginalAt 0 π ≤ (μ : Measure X))
    (hπ₁ : homogeneousMarginalAt 1 π ≤ (ν : Measure X)) :
    (∫ z, physicalInteraction z ∂(π : Measure (PhysicalCone X × PhysicalCone X))) ≤
      ∫ z, physicalInteraction z ∂(β : Measure (PhysicalCone X × PhysicalCone X)) := by
  have hb := relaxedConeCost_add_integral_physicalInteraction h₀ h₁
  have hπ := relaxedConeCost_add_integral_physicalInteraction hπ₀ hπ₁
  have hc := ENNReal.toReal_mono hπ.2.1 (hopt.le.trans (hkCostInf_le_relaxedConeCost hπ₀ hπ₁))
  linarith [hb.2.2, hπ.2.2]

end EVIPaper.LogEntropyTransport
