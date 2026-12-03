module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch5.WeakHilbert
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pullbacks of smooth cylindrical tests

For AGS Lemma 8.3.2(iv), composing a cylindrical test with an orthogonal projection
again gives a cylindrical test. More generally, this holds for every continuous linear
map between real Hilbert spaces. Factor the resulting coordinate map through the
orthogonal complement of its kernel. The remaining injective finite-dimensional map
is a closed embedding, so the new smooth profile still has compact support.
-/

@[expose] public section

open Set Topology
open scoped RealInnerProductSpace

namespace GradientFlows.CylindricalFun

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Cylindrical tests are stable under pullback even when the map drops rank. -/
theorem exists_comp_continuousLinearMap (φ : CylindricalFun Y) (T : X →L[ℝ] Y) :
    ∃ ψ : CylindricalFun X, ∀ x, ψ x = φ (T x) := by
  let A := φ.proj.toCLM.comp T
  let S := (ContinuousLinearMap.adjoint A).range
  let : FiniteDimensional ℝ S := inferInstanceAs (FiniteDimensional ℝ (ContinuousLinearMap.adjoint A).range)
  let b := stdOrthonormalBasis ℝ S
  let π : OrthonormalProj (Module.finrank ℝ S) X :=
    ⟨fun i ↦ (b i : X), b.orthonormal.comp_linearIsometry S.subtypeₗᵢ⟩
  have hspan : Submodule.span ℝ (range π.vec) = S := by
    change Submodule.span ℝ (range (S.subtype ∘ b)) = S
    rw [Set.range_comp, ← Submodule.map_span]
    have hb : Submodule.span ℝ (range b) = ⊤ := by simpa using b.toBasis.span_eq
    rw [hb, Submodule.map_top, Submodule.range_subtype]
  have hortho : Sᗮ = A.ker := by
    change (ContinuousLinearMap.adjoint A).rangeᗮ = A.ker
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
  let L := A.comp π.adjointCLM
  have hinj : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro y hy
    have hs : π.adjoint y ∈ S := hspan.le (π.range_adjoint.le ⟨y, rfl⟩)
    have hk : π.adjoint y ∈ Sᗮ := by rw [hortho]; exact hy
    have hz : π.adjoint y = 0 := by
      exact inner_self_eq_zero.1 (hk _ hs)
    exact π.adjoint.injective (by simpa using hz)
  refine ⟨⟨_, π, φ.profile ∘ L, φ.smooth.comp L.contDiff,
    φ.hasCompactSupport.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective hinj)⟩,
    fun x ↦ ?_⟩
  have hr : x - π.hat x ∈ (Submodule.span ℝ (range π.vec))ᗮ := by
    let : FiniteDimensional ℝ (Submodule.span ℝ (range π.vec)) :=
      FiniteDimensional.span_of_finite ℝ (finite_range π.vec)
    rw [π.hat_eq_starProjection]
    exact Submodule.sub_starProjection_mem_orthogonal x
  rw [hspan, hortho] at hr
  have he : A x - A (π.hat x) = 0 := (map_sub A x (π.hat x)).symm.trans hr
  exact congrArg φ.profile (sub_eq_zero.1 he).symm

/-- Translating the argument only translates the compactly supported profile. -/
noncomputable def translate (φ : CylindricalFun Y) (z : Y) : CylindricalFun Y where
  dim := φ.dim
  proj := φ.proj
  profile := fun y ↦ φ.profile (y + φ.proj.toCLM z)
  smooth := φ.smooth.comp (contDiff_id.add contDiff_const)
  hasCompactSupport := φ.hasCompactSupport.comp_isClosedEmbedding
    (Homeomorph.addRight (φ.proj.toCLM z)).isClosedEmbedding

theorem translate_apply (φ : CylindricalFun Y) (z y : Y) :
    φ.translate z y = φ (y + z) := by
  change φ.profile (φ.proj.toCLM y + φ.proj.toCLM z) = φ.profile (φ.proj.toCLM (y + z))
  rw [map_add]

/-- Chain rule for affine pullbacks of cylindrical tests. -/
theorem exists_affine_pullback [CompleteSpace Y] (φ : CylindricalFun Y) (T : X →L[ℝ] Y)
    (z : Y) : ∃ ψ : CylindricalFun X, ∀ x, ψ x = φ (T x + z) ∧
      gradient (ψ : X → ℝ) x = ContinuousLinearMap.adjoint T (gradient (φ : Y → ℝ) (T x + z)) := by
  obtain ⟨ψ, hψ⟩ := (φ.translate z).exists_comp_continuousLinearMap T
  have he (x : X) : ψ x = φ (T x + z) := (hψ x).trans (φ.translate_apply _ _)
  refine ⟨ψ, fun x ↦ ⟨he x, ?_⟩⟩
  rw [funext he]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  let g := gradient (φ : Y → ℝ) (T x + z)
  have hg := (φ.differentiable (T x + z)).hasGradientAt.hasFDerivAt
  have hchain := hg.comp x (T.hasFDerivAt.add_const z)
  have heq : (InnerProductSpace.toDual ℝ Y g).comp T =
      InnerProductSpace.toDual ℝ X (ContinuousLinearMap.adjoint T g) := by
    ext u
    exact (T.adjoint_inner_left u g).symm
  exact heq ▸ hchain

/-- A cylindrical test has a bounded continuous spatial gradient in the strong topology. -/
theorem continuous_gradient (φ : CylindricalFun X) : Continuous (gradient (φ : X → ℝ)) :=
  (InnerProductSpace.toDual ℝ X).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))

theorem exists_bound_gradient (φ : CylindricalFun X) :
    ∃ C : ℝ, ∀ x, ‖gradient (φ : X → ℝ) x‖ ≤ C := by
  obtain ⟨K, hK⟩ := φ.exists_lipschitzWith
  refine ⟨K, fun x ↦ ?_⟩
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    (norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hK)

end GradientFlows.CylindricalFun
