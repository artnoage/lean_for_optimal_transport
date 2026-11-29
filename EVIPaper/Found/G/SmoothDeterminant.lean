module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! codex. Smoothness of the determinant as a function of a real finite-dimensional
endomorphism, including the zeroth-dimensional determinant. -/

@[expose] public section

namespace EVIPaper

/-- In operator norm the determinant is a polynomial in the matrix entries of any basis. -/
theorem contDiff_det_endomorphism (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun L : E →L[ℝ] E ↦ L.det) := by
  classical
  let b := Module.finBasis ℝ E
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ n (fun L : E →L[ℝ] E ↦ LinearMap.toMatrix b b L.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    change ContDiff ℝ n ((b.coord i).toContinuousLinearMap ∘ (ContinuousLinearMap.apply ℝ E (b j)))
    exact ((b.coord i).toContinuousLinearMap.contDiff).comp
      ((ContinuousLinearMap.apply ℝ E (b j)).contDiff)
  change ContDiff ℝ n fun L : E →L[ℝ] E ↦ LinearMap.det L.toLinearMap
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  fun_prop

end EVIPaper
