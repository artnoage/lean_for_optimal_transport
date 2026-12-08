module

public import CurvatureSign.Transport.FiniteCouplingLimit
public import CurvatureSign.Transport.CommonBaseComparison
public import GradientFlows.Ch4.EVIUniqueness

/-!
# Common-base comparison and EVI generation on the hyperbolic plane

The all-coupling energy inequality applies to the endpoint marginal of a
glued common-base plan. Its cost agrees with the cost in the anchor
comparison and yields exact minimizing movements from every initial law.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped UpperHalfPlane Topology

variable [GeodesicSpace ℍ] (C : CAT0On (univ : Set ℍ)) {φ : Wasserstein ℍ 2 → ℝ}
  (hcont : Continuous φ) {lam : ℝ} (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam)

include C hcont hφ

/-- The glued curve satisfies the AGS joint comparison for every admissible step. -/
theorem hyperbolic_all_base_comparison :
    HasConvexMMFunctionalAllBases (fun μ ↦ (φ μ : EReal)) lam := by
  apply hasConvexMMFunctionalAllBases_of_commonBase_energy C (fun x ↦ EReal.coe_ne_bot (φ x))
  intro a _ μ _ ν _
  obtain ⟨P⟩ := exists_commonBasePlan a μ ν
  refine ⟨P, fun t ↦ ?_⟩
  have B := energy_on_hyperbolic_coupling C hcont hφ P.endpointPlan_mem t
  rw [P.endpointPlan_cost] at B
  rw [P.atTime_eq_couplingChord C]
  simpa only [EReal.toReal_coe, EReal.coe_le_coe_iff] using B

/-- Assuming the concrete geodesic CAT(0) structure, a finite continuous weakly
displacement-convex energy generates a unique global EVI flow. Every admissible
exact scheme exists, and the interpolants converge uniformly on bounded time
intervals, also for converging initial laws. -/
theorem hyperbolic_generation :
    let ψ := fun μ ↦ (φ μ : EReal)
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
        TendstoUniformlyOn (fun k ↦ (Ps k).interp (Us k)) (fun t ↦ S t x) atTop (Icc 0 T) := by
  let ψ := fun μ ↦ (φ μ : EReal)
  have L : LowerSemicontinuous ψ := (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have B : NeverBot ψ := fun x ↦ EReal.coe_ne_bot (φ x)
  have A := hyperbolic_all_base_comparison C hcont hφ
  have full : closure (dom ψ) = univ := by
    rw [show dom ψ = univ from eq_univ_of_forall (fun x ↦ EReal.coe_lt_top (φ x)), closure_univ]
  have mem (x : Wasserstein ℍ 2) : x ∈ closure (dom ψ) := full.symm ▸ mem_univ x
  obtain ⟨S, hS, M⟩ := exists_minimizingMovement_eviFlow L B A
  refine ⟨A, fun x P hP ↦ exists_isDiscreteSolution_of_convex L B A hP (mem x),
    S, full ▸ hS, fun x ↦ M x (mem x), ?_⟩
  intro x Ps Us hs hU hstart T
  exact GradientFlows.IsEVIFlow.tendstoUniformlyOn_interp L B A hS hs
    (hU.mono fun k hk ↦ ⟨hk, mem (Us k 0)⟩) hstart T

end CurvatureSign.Transport
