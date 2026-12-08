module

public import CurvatureSign.Transport.EnergyLowerSemicontinuity
public import CurvatureSign.Transport.PotentialInteractionComparison
public import CurvatureSign.Transport.GridRates
public import GradientFlows.Ch4.EVIUniqueness

/-!
# Common-base generation on an arbitrary complete separable CAT(0) base

The potential and interaction energy satisfies the all-step penalized
comparison. Its exact minimizing movements converge to the unique EVI
flow on the closure of the finite-energy domain, with first-order
grid error and the sharp constant for nonnegative modulus.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace Topology GradientFlows EVIPaper EVIPaper.Sec2

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

/-- The extended manuscript's common-base proposition, including convergence
for varying initial laws in the closure and both estimates on the same flow. -/
theorem potential_interaction_generation {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal}
    {lamV lamK : ℝ} (C : CAT0On (univ : Set Y)) (H : PotentialInteractionHypotheses V K lamV lamK) :
    let φ := potentialInteractionEnergy V K
    let lam := lamV+lamK
    HasConvexMMFunctionalAllBases φ lam ∧
    (∀ x ∈ closure (dom φ), ∀ P : Partition, (∀ n, 0 < 1+lam*P.step n) →
      ∃ U, U 0 = x ∧ IsDiscreteSolution φ 2 P U) ∧
    ∃ S : ℝ → Wasserstein Y 2 → Wasserstein Y 2, IsEVIFlow φ lam (closure (dom φ)) S ∧
      (∀ x ∈ closure (dom φ), IsMM inferInstance φ 2 x (fun t ↦ S t x) ∧
        ∀ v, IsEVISolution φ lam v → StartsAt v x → EqOn v (fun t ↦ S t x) (Ioi 0)) ∧
      (∀ {x : Wasserstein Y 2} {Ps : ℕ → Partition} {Us : ℕ → ℕ → Wasserstein Y 2},
        Tendsto (fun k ↦ (Ps k).mesh) atTop (𝓝 0) →
        (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ)) →
        Tendsto (fun k ↦ Us k 0) atTop (𝓝 x) → ∀ T : ℝ,
        TendstoUniformlyOn (fun k ↦ (Ps k).interp (Us k)) (fun t ↦ S t x) atTop (Icc 0 T)) ∧
      (∀ x ∈ dom φ, metricSlope φ x ≠ ⊤ → ∀ T ≥ 0, ∃ δ > 0, ∃ A ≥ 0,
        ∀ (P : Partition) (U : ℕ → Wasserstein Y 2), P.mesh ≤ δ → IsDiscreteSolution φ 2 P U →
          U 0 = x → ∀ n, P.t n ≤ T → dist (U n) (S (P.t n) x) ≤ A*P.mesh) ∧
      (0 ≤ lam → ∀ x ∈ dom φ, metricSlope φ x ≠ ⊤ → ∀ (P : Partition) (U : ℕ → Wasserstein Y 2),
        IsDiscreteSolution φ 2 P U → U 0 = x → ∀ n,
          dist (U n) (S (P.t n) x) ≤ P.mesh*(metricSlope φ x).toReal/Real.sqrt 2) := by
  let L := H.lowerSemicontinuous_energy
  let B := H.neverBot
  let A := H.all_base_comparison C
  obtain ⟨S,hS,M⟩ := exists_minimizingMovement_eviFlow L B A
  refine ⟨A,fun _ hx _ hP ↦ exists_isDiscreteSolution_of_convex L B A hP hx,S,hS,M,?_,?_,?_⟩
  · intro x Ps Us hs hU hstart T
    exact GradientFlows.IsEVIFlow.tendstoUniformlyOn_interp L B A hS hs hU hstart T
  · intro x hx hf T hT
    have hc := subset_closure hx
    exact first_order_grid_rate L B A hx hf (M x hc).1 (hS.map_zero x hc) T hT
  · intro hlam x hx hf P U hU h₀ n
    have hc := subset_closure hx
    exact sharp_grid_rate hlam L B A hx hf (M x hc).1 (hS.map_zero x hc) hU h₀ n

end CurvatureSign.Transport

