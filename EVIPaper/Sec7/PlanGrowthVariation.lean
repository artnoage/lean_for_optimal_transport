module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.GraphTargetVariation
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec7.Growth

/-! codex. The first-order energy variation on measurable cone events and
its source-set form for an optimal transport–growth graph. -/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2 Set Filter
open scoped Topology ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]
  {ν : SHKMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The normalized target-radius competitors close to factor one. The identity
fixes the probability exactly. The measure inequality records its domination
by the original probability divided by the surviving mass. -/
def IsTargetRadiusFamily (ν : SHKMeasure X) (bR b : FiniteMeasure X)
    (w : ℝ → SHKMeasure X) : Prop :=
  ∀ᶠ t in 𝓝[<] (1 : ℝ),
    let raw := bR + t.toNNReal ^ 2 • b
    (w t).toHKMeasure.toFiniteMeasure = raw.mass⁻¹ • raw ∧
    (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal ((1 - (1 - t ^ 2) * (b.mass : ℝ))⁻¹) • ν.toHKMeasure.toFiniteMeasure.toMeasure

/-- Hypothesis (G2) on subplans with positive target mass. The two marginal
identities specify exactly which part of the target is varied. -/
def HasPlanGrowthVariation (φ : SHKMeasure X → EReal) (ν : SHKMeasure X)
    (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (ω : ℝ) : Prop :=
  ∀ (A : Set (PhysicalCone X × PhysicalCone X)), MeasurableSet A →
    ∀ b bR : FiniteMeasure X, bR + b = ν.toHKMeasure.toFiniteMeasure →
      homogeneousMarginalAt 1 (P.restrict A) = b.toMeasure → 0 < b.mass →
      ∀ w : ℝ → SHKMeasure X, IsTargetRadiusFamily ν bR b w →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ dom φ ∧
          (φ (w t)).toReal - (φ ν).toReal ≤ (2 * ω * b.mass + ε) * (1 - t)

/-- A first-variation estimate for every dominated probability family applies
to the target-radius variation on every plan. -/
theorem hasPlanGrowthVariation_of_domination {φ : SHKMeasure X → EReal} {ω : ℝ}
    (h : ∀ (w : ℝ → SHKMeasure X) {n : ℝ}, 0 < n → n ≤ 1 →
      (∀ᶠ t in 𝓝[<] (1 : ℝ), (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤
        ENNReal.ofReal ((1 - (1 - t ^ 2) * n)⁻¹) • ν.toHKMeasure.toFiniteMeasure.toMeasure) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ dom φ ∧
        (φ (w t)).toReal - (φ ν).toReal ≤ (2 * ω * n + ε) * (1 - t)) :
    HasPlanGrowthVariation φ ν P ω := by
  intro _ _ b bR hsum _ hn w hw
  have hb : (b.mass : ℝ) ≤ 1 := by
    have heq := congrArg (fun z : FiniteMeasure X ↦ (z.mass : ℝ)) hsum
    change ((bR + b).mass : ℝ) = (ν.toProbabilityMeasure.toFiniteMeasure.mass : ℝ) at heq
    rw [ProbabilityMeasure.mass_toFiniteMeasure] at heq
    have hadd : ((bR + b).mass : ℝ) = (bR.mass : ℝ) + b.mass := by
      simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply, NNReal.coe_add]
    rw [hadd, NNReal.coe_one] at heq
    linarith only [heq, bR.mass.coe_nonneg]
  exact h w (show 0 < (b.mass : ℝ) from hn) hb (hw.mono fun _ ht ↦ ht.2)

end EVIPaper.Sec7

namespace EVIPaper.Sec7

open MeasureTheory PhysicalCone ConeCoordinates LogEntropyTransport Sec2 Set Filter
open scoped Topology NNReal

variable {X : Type*} [MeasurableSpace X]

/-- The source-set form of (G2). For the Borel set B the selected target
measure is exactly T applied to q² times the restricted source, and its
mass is the integral of q² over B. This is the epsilon form of the one-sided
upper derivative; the energy comparison is in extended reals. -/
def HasSourceGrowthVariation (φ : SHKMeasure X → EReal) (μ ν : SHKMeasure X)
    (T : X → X) (q : X → ℝ≥0) (ω : ℝ) : Prop :=
  ∀ B : Set X, MeasurableSet B →
    let n := ∫ x in B, (q x : ℝ) ^ 2 ∂μ.toHKMeasure.toFiniteMeasure.toMeasure
    0 < n → ∀ b bR : FiniteMeasure X, bR + b = ν.toHKMeasure.toFiniteMeasure →
      transportGrowthMeasure (μ.toHKMeasure.toFiniteMeasure.toMeasure.restrict B) T q = b.toMeasure →
      ∀ w : ℝ → SHKMeasure X, IsTargetRadiusFamily ν bR b w →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ),
          φ (w t) ≤ ((φ ν).toReal + (2 * ω * n + ε) * (1 - t) : ℝ)

variable {μ ν : SHKMeasure X} {φ : SHKMeasure X → EReal} {ω : ℝ}
  {T : X → X} {q : X → ℝ≥0}

/-- Every Borel subplan of a graph is its restriction to a Borel subset
of the source. Hence the printed source variation discharges (G2) on that graph. -/
theorem hasPlanGrowthVariation_of_source [Dist X]
    (hpair : IsOptimalMongePair μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q)
    (hsrc : HasSourceGrowthVariation φ μ ν T q ω) (hbot : NeverBot φ) :
    HasPlanGrowthVariation φ ν (halfConeGraph μ.toHKMeasure.toFiniteMeasure T q) ω := by
  intro A hA b bR hsum hm hn w hw ε hε
  obtain ⟨B, hB, _, htarget, hBn⟩ := hpair.exists_source_target_variation hA
  have hb := (integrable_radiusSq_moment
    ((halfConeGraph μ.toHKMeasure.toFiniteMeasure T q).restrict A) 1 b hm).2
  have hmass : (b.mass : ℝ) = ∫ x in B, (q x : ℝ) ^ 2 ∂μ.toHKMeasure.toFiniteMeasure.toMeasure :=
    hb.symm.trans hBn
  have hv := hsrc B hB (by rw [← hmass]; exact hn) b bR hsum
    (htarget.symm.trans hm) w hw ε hε
  filter_upwards [hv] with t ht
  rw [← hmass] at ht
  have hfin := ht.trans_lt (EReal.coe_lt_top _)
  refine ⟨hfin, ?_⟩
  rw [← EReal.coe_toReal hfin.ne (hbot _), EReal.coe_le_coe_iff] at ht
  linarith only [ht]

end EVIPaper.Sec7
