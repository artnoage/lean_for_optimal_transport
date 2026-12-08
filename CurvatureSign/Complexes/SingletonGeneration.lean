module

public import CurvatureSign.Complexes.CommonPotential
public import CurvatureSign.Complexes.SimplicialWasserstein

/-!
# The one-point case of Theorem `t:compact-complex`

The zero potential gives the comparison on a space with at most one point.
On the one-vertex complex and its Wasserstein space the generated flow fixes that point.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows GradientFlows MeasureTheory

private theorem subsingleton_generation {X : Type*} [MetricSpace X] [Subsingleton X]
    [CompactSpace X] (g : GeodesicSpace X) {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    MovementConclusions φ lam (fun _ x ↦ x) ∧
      ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U := by
  have comparison : CommonPotentialBound (fun _ : X ↦ (0 : ℝ)) 0 := by
    intro a x b w ξ ζ η hξ _ hη
    have hpair := upProd_eq_zero_left hξ.1 hη.1 (Subsingleton.elim _ _)
      (dist_eq_zero.mpr (Subsingleton.elim _ _))
    simp [Subsingleton.elim b x, hpair]
  obtain ⟨⟨S,hS⟩,hsteps⟩ := comparison.compact_generation g le_rfl
    (LipschitzWith.const' (K := 0) 0) hbot hdom hlsc hφ
  have h : S = fun _ x ↦ x := by funext t x; exact Subsingleton.elim _ _
  exact ⟨h ▸ hS,hsteps⟩

namespace FiniteEuclideanComplex

variable {V : Type*} [Fintype V] [Subsingleton V] (K : FiniteEuclideanComplex V)

/-- Every barycentric point of a one-vertex complex has weight one at the vertex. -/
theorem subsingletonRealization : Subsingleton K.Point := by
  refine ⟨fun x y ↦ Point.ext ?_⟩
  funext i
  have coord_one (p : K.Point) : p.coord i = 1 := by
    obtain ⟨_,hs⟩ := p.supported
    exact (Fintype.sum_subsingleton p.coord i).symm.trans hs.2.1
  exact (coord_one x).trans (coord_one y).symm

/-- The Wasserstein diameter bound also identifies all measures on this realization. -/
theorem subsingletonWasserstein : Subsingleton (Wasserstein K.Point 2) := by
  let := K.subsingletonRealization
  have hdiam : Metric.diam (univ : Set K.Point) = 0 :=
    Metric.diam_subsingleton (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨fun μ ν ↦ dist_le_zero.mp ((wasserstein_two_dist_le_diam μ ν).trans_eq hdiam)⟩

/-- Full base generation for the one-point complex, including all positive exact meshes. -/
theorem singleton_generation {φ : K.Point → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    MovementConclusions φ lam (fun _ x ↦ x) ∧
      ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → K.Point, U 0 = x ∧ IsMMScheme φ h U := by
  let := K.subsingletonRealization
  exact subsingleton_generation K.geodesicRealization hbot hdom hlsc hφ

/-- Full generation on the Wasserstein space of the one-point complex. -/
theorem singleton_wasserstein_generation [Nonempty V] {φ : Wasserstein K.Point 2 → EReal}
    {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) :
    MovementConclusions φ lam (fun _ μ ↦ μ) ∧ ∀ μ ∈ dom φ, ∀ h : ℝ, 0 < h →
      ∃ U : ℕ → Wasserstein K.Point 2, U 0 = μ ∧ IsMMScheme φ h U := by
  let := K.subsingletonWasserstein
  let := K.wassersteinRealization.1
  exact subsingleton_generation K.wassersteinRealization.2.1 hbot hdom hlsc hφ

end FiniteEuclideanComplex

end CurvatureSign
