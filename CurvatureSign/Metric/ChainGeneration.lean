module

public import CurvatureSign.Metric.LocalGridComparison
public import CurvatureSign.Metric.FlowRegularity

/-!
# Local hypotheses for generation from finite-chain comparison

The local comparison tests only finite-energy endpoints in the patch. Its chords are ambient.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- Standing hypotheses of the spatial and finite-chain generation theorems. Properness is
expressed by the exclusion of negative infinity everywhere and a nonempty effective domain. -/
structure GenerationStanding (φ : X → EReal) (lam : ℝ) : Prop where
  complete : CompleteSpace X
  geodesic : GeodesicSpace X
  neverBot : NeverBot φ
  domain_nonempty : (dom φ).Nonempty
  lsc : LowerSemicontinuous φ
  convex : MSConvex φ lam

/-- Every finite-energy point is interior to a bounded closed patch, and the comparison
property is evaluated on the intersection of that patch with the effective domain. -/
def OnEnergyPatches (φ : X → EReal) (P : Set X → Prop) : Prop :=
  ∀ p ∈ dom φ, ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧ P (dom φ ∩ K)

/-- The spatial assumptions (H) and (*) on a neighborhood of each point of the domain. -/
def SpatialPatches (φ : X → EReal) (lam : ℝ) : Prop :=
  OnEnergyPatches φ fun s ↦ ∃ back A G r L KA KG C, SpatialSplitOn s φ lam back A G r L KA KG C

/-- The hypothesis of Theorem `t:chain-generation`, including its patchwise selector, constants and modulus. -/
def FiniteChainPatches (φ : X → EReal) (lam : ℝ) : Prop :=
  OnEnergyPatches φ fun s ↦ ∃ back r Λ c ω, FiniteChainComparison s φ lam back r Λ c ω

/-- The patchwise reduction preserves the actual sets and their interior points. -/
theorem SpatialPatches.toFiniteChainPatches (h : SpatialPatches φ lam) :
    FiniteChainPatches φ lam := by
  intro p hp
  obtain ⟨K, hc, hb, hi, back, A, G, r, L, KA, KG, C, hs⟩ := h p hp
  exact ⟨K, hc, hb, hi, back, r, L, _, _, hs.toFiniteChainComparison⟩

/-- The existence clause for positive relaxation in Theorems `t:split` and `t:chain-generation`. Mesh size and
relaxation are independent, and the same threshold works throughout the effective domain. -/
theorem GenerationStanding.exists_relaxedMMScheme (h : GenerationStanding φ lam) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ ρ : ℝ, 0 < ρ → ∀ a ∈ dom φ,
      ∃ U : ℕ → X, U 0 = a ∧ ∀ n, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1)) := by
  let _ : CompleteSpace X := h.complete
  obtain ⟨x₀, hx₀⟩ := h.domain_nonempty
  exact exists_relaxedMMScheme_small h.neverBot h.lsc h.convex hx₀

/-- The unique contractive semigroup on the closure of the effective domain. Uniqueness
also covers trajectories starting at points of infinite energy in that closure. -/
def GeneratesEVI (φ : X → EReal) (lam : ℝ) (S : ℝ → X → X) : Prop :=
  IsEVIFlow φ lam (closure (dom φ)) S ∧
    (∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
      ∀ t : ℝ, 0 < t → u t = S t x) ∧
    (∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
      dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y) ∧
    ∀ x ∈ closure (dom φ), ∀ a b : ℝ, 0 < a → a ≤ b →
      (∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ S t x) (Icc a b)) ∧
        AbsolutelyContinuousOnInterval (fun t ↦ S t x) a b

/-- Local discrete comparisons around every finite-energy point generate the ambient flow. -/
theorem generatesEVI_of_localGrids (h : GenerationStanding φ lam)
    (patches : ∀ p ∈ dom φ, ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧
      ∃ r Λ, LocalGridComparison φ lam K r Λ) : ∃ S, GeneratesEVI φ lam S := by
  let _ : CompleteSpace X := h.complete
  have localSol (p : X) (hp : p ∈ dom φ) :
      ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → X, u 0 = p ∧ IsEVISolutionUpTo φ lam T u := by
    obtain ⟨K, hc, hb, hi, r, Λ, g⟩ := patches p hp
    exact local_solution_of_gridComparison h.neverBot h.lsc h.convex hp hc hb hi g
  obtain ⟨S, hS, huniq⟩ := evi_flow_of_local_upTo h.neverBot h.lsc h.convex localSol
  exact ⟨S, hS, huniq, fun _ hx _ hy _ ht ↦ evi_flow_contraction hS hx hy ht,
    fun x hx _ _ ha hab ↦ evi_regular_positive h.neverBot h.lsc (hS.solution x hx) ha hab⟩

/-- Theorem `t:chain-generation`, generation, uniqueness and contraction from finite-chain comparison. -/
theorem FiniteChainPatches.flow (H : FiniteChainPatches φ lam) (h : GenerationStanding φ lam) :
    ∃ S, GeneratesEVI φ lam S := by
  apply generatesEVI_of_localGrids h
  intro p hp
  obtain ⟨K, hc, hb, hi, back, r, Λ, c, ω, g⟩ := H p hp
  obtain ⟨D, diam⟩ := Metric.isBounded_iff.1 hb
  have hD := dist_nonneg.trans (diam (interior_subset hi) (interior_subset hi))
  exact ⟨K, hc, hb, hi, r, Λ, g.localGrids h.neverBot h.convex hD (fun _ hx _ hy ↦ diam hx hy)⟩

/-- Theorem `t:split`, generation, uniqueness and contraction from the spatial split. -/
theorem SpatialPatches.flow (H : SpatialPatches φ lam) (h : GenerationStanding φ lam) :
    ∃ S, GeneratesEVI φ lam S :=
  H.toFiniteChainPatches.flow h

end CurvatureSign
