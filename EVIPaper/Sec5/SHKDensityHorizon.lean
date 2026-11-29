module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec5.RecoveryDensityClass
import Mathlib.Tactic

/-!
# Metric slope and density control on the spherical space

The mass-one embedding compares the angular and chordal slopes of any energy.
The density horizon records the bounds needed along partial spherical schemes.
Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section
namespace EVIPaper.E6

open MeasureTheory Set Filter Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

private theorem ereal_div_le_div_of_nonneg_left {a : EReal} {b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / (c : EReal) ≤ a / (b : EReal) := by
  induction a with
  | bot => exact absurd ha (by decide)
  | top =>
    have htop : (⊤ : EReal) / (b : EReal) = ⊤ := by
      rw [div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_coe_of_pos (inv_pos.mpr hb)]
    rw [htop]
    exact le_top
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp ha
    rw [← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_left hr hb hbc

/-- `[on actual measures]` **Unconditional `SHK`-vs-`HK` metric slope comparison.**
Because `dist μ.toHKMeasure ν.toHKMeasure ≤ dist μ ν` (`SHKMeasure.lipschitzWith_toHKMeasure`),
for EVERY functional `φ : HKMeasure X → EReal` and EVERY `ν : SHKMeasure X`,
`metricSlope (fun z : SHKMeasure X ↦ φ z.toHKMeasure) ν ≤ metricSlope φ ν.toHKMeasure`. -/
theorem metricSlope_shk_le_hk (φ : HKMeasure X → EReal) (ν : SHKMeasure X) :
    metricSlope (fun z : SHKMeasure X ↦ φ z.toHKMeasure) ν ≤ metricSlope φ ν.toHKMeasure := by
  by_cases hdom : ν.toHKMeasure ∈ dom φ
  · have hdom_shk : ν ∈ dom (fun z : SHKMeasure X ↦ φ z.toHKMeasure) := hdom
    rw [metricSlope_eq_of_mem_dom hdom_shk, metricSlope_eq_of_mem_dom hdom]
    refine max_le_max_left 0 ?_
    have hinj : Function.Injective (SHKMeasure.toHKMeasure (X := X)) := fun a b h ↦
      SHKMeasure.equivMassOne.injective (Subtype.ext h)
    have hmaps : MapsTo (SHKMeasure.toHKMeasure (X := X)) ({ν}ᶜ) ({ν.toHKMeasure}ᶜ) :=
      fun η hη hEq ↦ hη (hinj hEq)
    have htend : Tendsto (SHKMeasure.toHKMeasure (X := X)) (𝓝[≠] ν) (𝓝[≠] ν.toHKMeasure) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (SHKMeasure.lipschitzWith_toHKMeasure.continuous.tendsto ν |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with η hη; exact hmaps hη)
    have hpt : ∀ᶠ η in 𝓝[≠] ν,
        max (φ ν.toHKMeasure - φ η.toHKMeasure) 0 / ((dist ν η : ℝ) : EReal) ≤
          max (φ ν.toHKMeasure - φ η.toHKMeasure) 0 /
            ((dist ν.toHKMeasure η.toHKMeasure : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hne_hk : ν.toHKMeasure ≠ η.toHKMeasure := fun h ↦ hη (hinj h).symm
      exact ereal_div_le_div_of_nonneg_left (le_max_right _ _) (dist_pos.mpr hne_hk)
        (SHKMeasure.sphere.dist_toM_le ν η)
    have h1 : Filter.limsup
        (fun η : SHKMeasure X ↦ max (φ ν.toHKMeasure - φ η.toHKMeasure) 0 / ((dist ν η : ℝ) : EReal))
        (𝓝[≠] ν) ≤
        Filter.limsup
        (fun η : SHKMeasure X ↦ max (φ ν.toHKMeasure - φ η.toHKMeasure) 0 /
          ((dist ν.toHKMeasure η.toHKMeasure : ℝ) : EReal))
        (𝓝[≠] ν) :=
      Filter.limsup_le_limsup hpt
    have h2 : Filter.limsup
        (fun η : SHKMeasure X ↦ max (φ ν.toHKMeasure - φ η.toHKMeasure) 0 /
          ((dist ν.toHKMeasure η.toHKMeasure : ℝ) : EReal))
        (𝓝[≠] ν) ≤
        Filter.limsup
        (fun y : HKMeasure X ↦ max (φ ν.toHKMeasure - φ y) 0 / ((dist ν.toHKMeasure y : ℝ) : EReal))
        (𝓝[≠] ν.toHKMeasure) := by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun a ha ↦ htend.eventually ha
    exact h1.trans h2
  · rw [metricSlope_of_not_mem_dom φ hdom]
    exact le_top

/-- `[on actual measures]` Convexity-independent spherical density-horizon property:
for every initial density class `j₀`, every `ν₀` in `recoveryDensityClass m j₀`, and every horizon
`T > 0`, there exist `j₁` and `τd > 0` keeping all partial `SHK` minimizing-movement schemes up to
`⌈T / τ⌉₊` inside `recoveryDensityClass m j₁`. -/
def SHKDensityHorizon (φ : SHKMeasure X → EReal) (m : Measure X) [SigmaFinite m] : Prop :=
  ∀ j₀ : ℕ, ∀ ν₀ : SHKMeasure X, recoveryDensityClass m j₀ ν₀.toHKMeasure →
    ∀ T : ℝ, 0 < T → ∃ (j₁ : ℕ) (τd : ℝ), 0 < τd ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τd → ∀ U : ℕ → SHKMeasure X, U 0 = ν₀ →
        ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ → (∀ k < n, IsMMStep φ τ (U k) (U (k + 1))) →
          recoveryDensityClass m j₁ (U n).toHKMeasure

end EVIPaper.E6
