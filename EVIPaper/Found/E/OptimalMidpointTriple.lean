module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.OptimalTriple
public import EVIPaper.Found.E.ConeObserverIntegration

/-! codex. A prescribed HK metric midpoint lifts to an optimal three-plan
concentrated on physical cone midpoints. This includes zero endpoint distance.
The argument is the integrated midpoint excess in antigravity's Lemma 145.5. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- Simultaneous optimality and pointwise midpoint equality over a prescribed HK midpoint. -/
theorem exists_optimal_midpoint_coneTriple {μ η ν : HKMeasure X}
    (h₀ : hkDistance μ η = hkDistance μ ν / 2) (h₁ : hkDistance η ν = hkDistance μ ν / 2) :
    ∃ γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X),
      AdmissiblePlan μ η (FinitePlan.first γ) ∧
      AdmissiblePlan η ν (γ.map (fun z ↦ (z.1.2, z.2))) ∧
      AdmissiblePlan μ ν (γ.map (fun z ↦ (z.1.1, z.2))) ∧
      conePlanCost (FinitePlan.first γ) = hkCostInf μ η ∧
      conePlanCost (γ.map (fun z ↦ (z.1.2, z.2))) = hkCostInf η ν ∧
      conePlanCost (γ.map (fun z ↦ (z.1.1, z.2))) = hkCostInf μ ν ∧
      ∀ᵐ z ∂γ.toMeasure, 2 * (dist z.1.1 z.1.2 ^ 2 + dist z.1.2 z.2 ^ 2) =
        dist z.1.1 z.2 ^ 2 := by
  obtain ⟨γ, a₀, a₁, c₀, c₁, c⟩ := exists_optimal_coneTriple (by linarith : hkDistance μ η +
    hkDistance η ν = hkDistance μ ν)
  have a := admissiblePlan_outer_of_adjacent a₀ a₁
  refine ⟨γ, a₀, a₁, a, c₀, c₁, c, ?_⟩
  let A (z : (PhysicalCone X × PhysicalCone X) × PhysicalCone X) := z.1.1
  let M (z : (PhysicalCone X × PhysicalCone X) × PhysicalCone X) := z.1.2
  let B (z : (PhysicalCone X × PhysicalCone X) × PhysicalCone X) := z.2
  have mA : Measurable A := measurable_fst.comp measurable_fst
  have mM : Measurable M := measurable_snd.comp measurable_fst
  have mB : Measurable B := measurable_snd
  have i₀ := integrable_sq_dist_of_admissible_pair γ mA mM a₀
  have i₁ := integrable_sq_dist_of_admissible_pair γ mM mB a₁
  have i := integrable_sq_dist_of_admissible_pair γ mA mB a
  let excess z := 2 * (dist (A z) (M z) ^ 2 + dist (M z) (B z) ^ 2) - dist (A z) (B z) ^ 2
  have hn : 0 ≤ᵐ[γ.toMeasure] excess := Filter.Eventually.of_forall fun z ↦ by
    change 0 ≤ 2 * (dist (A z) (M z) ^ 2 + dist (M z) (B z) ^ 2) - dist (A z) (B z) ^ 2
    have ht := dist_triangle (A z) (M z) (B z)
    have hs := pow_le_pow_left₀ dist_nonneg ht 2
    nlinarith [sq_nonneg (dist (A z) (M z) - dist (M z) (B z))]
  have hz : ∫ z, excess z ∂γ.toMeasure = 0 := by
    simp only [excess]
    have isum : Integrable (fun z ↦ 2 * (dist (A z) (M z) ^ 2 + dist (M z) (B z) ^ 2))
        γ.toMeasure := (i₀.add i₁).const_mul 2
    rw [integral_sub isum i, integral_const_mul, integral_add i₀ i₁,
      integral_sq_dist_eq_hkDistance_sq_of_optimal γ mA mM a₀ c₀,
      integral_sq_dist_eq_hkDistance_sq_of_optimal γ mM mB a₁ c₁,
      integral_sq_dist_eq_hkDistance_sq_of_optimal γ mA mB a c, h₀, h₁]
    ring
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (((i₀.add i₁).const_mul 2).sub i)).mp hz
  exact he.mono fun z hz ↦ sub_eq_zero.mp hz

end EVIPaper
