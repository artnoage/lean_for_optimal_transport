module

public import CurvatureSign.Transport.HyperbolicCAT0
public import CurvatureSign.Transport.HyperbolicGeneration

/-!
# Weak displacement convexity on Wasserstein space over the hyperbolic plane

The manuscript theorem on mathlib's concrete upper half-plane combines the
full-cost inequality for every coupling, the joint minimizing-movement
comparison, and convergence from every initial quadratic law.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped UpperHalfPlane Topology

/-- Theorem t:hyp-w2. A finite, continuous, weakly displacement-convex energy
on P₂ of the hyperbolic plane satisfies the inequality along every coupling
and generates the unique global EVI flow. The concrete base geometry is proved. -/
theorem hyperbolic_wasserstein {φ : Wasserstein ℍ 2 → ℝ} (hcont : Continuous φ) {lam : ℝ}
    (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam) :
    let ψ := fun μ ↦ (φ μ : EReal)
    (∀ (μ ν : Wasserstein ℍ 2) (π : ProbabilityMeasure (ℍ × ℍ))
      (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) (t : unitInterval),
      φ (couplingChord hyperbolic_cat0 hπ t) ≤ (1-(t:ℝ))*φ μ + (t:ℝ)*φ ν -
        lam/2*(t:ℝ)*(1-(t:ℝ)) * ∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (ℍ × ℍ))) ∧
    HasConvexMMFunctionalAllBases ψ lam ∧
    (∀ (x : Wasserstein ℍ 2) (P : Partition), (∀ n, 0 < 1 + lam * P.step n) →
      ∃ U, U 0 = x ∧ IsDiscreteSolution ψ 2 P U) ∧
    ∃ S : ℝ → Wasserstein ℍ 2 → Wasserstein ℍ 2, IsEVIFlow ψ lam univ S ∧
      (∀ x, IsMM inferInstance ψ 2 x (fun t ↦ S t x) ∧
        ∀ v, IsEVISolution ψ lam v → StartsAt v x → EqOn v (fun t ↦ S t x) (Ioi 0)) ∧
      ∀ {x : Wasserstein ℍ 2} {Ps : ℕ → Partition} {Us : ℕ → ℕ → Wasserstein ℍ 2},
        Tendsto (fun k ↦ (Ps k).mesh) atTop (𝓝 0) →
        (∀ᶠ k in atTop, IsDiscreteSolution ψ 2 (Ps k) (Us k)) →
        Tendsto (fun k ↦ Us k 0) atTop (𝓝 x) → ∀ T : ℝ,
        TendstoUniformlyOn (fun k ↦ (Ps k).interp (Us k)) (fun t ↦ S t x) atTop (Icc 0 T) :=
  ⟨fun _ _ _ hπ t ↦ energy_on_hyperbolic_coupling hyperbolic_cat0 hcont hφ hπ t,
    hyperbolic_generation hyperbolic_cat0 hcont hφ⟩

end CurvatureSign.Transport
