module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ObserverAngleDerivatives
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! codex. The exact spherical-versus-Euclidean comparison-cosine bound used in
antigravity F1 §128.3. The zero comparison distance and both triangle-equality
endpoints are allowed; no derivative at the square-root endpoint is assumed. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Real Set

noncomputable def cosSqrt (q : ℝ) : ℝ := cos (sqrt q)
private noncomputable def cosSqrtSlope (q : ℝ) : ℝ := -sin (sqrt q) / (2 * sqrt q)

theorem hasDerivAt_cosSqrt {q : ℝ} (hq : 0 < q) :
    HasDerivAt cosSqrt (-sin (sqrt q) / (2 * sqrt q)) q := by
  convert (hasDerivAt_cos (sqrt q)).comp q (hasDerivAt_sqrt hq.ne') using 1
  · rfl
  · ring

private theorem hasDerivAt_cosSqrtSlope {q : ℝ} (hq : 0 < q) :
    HasDerivAt cosSqrtSlope ((sin (sqrt q) - sqrt q * cos (sqrt q)) /
      (4 * sqrt q ^ 3)) q := by
  have hr := hasDerivAt_sqrt hq.ne'
  have hpos := sqrt_pos.mpr hq
  convert (hr.sin.neg).div (hr.const_mul 2) (by positivity) using 1
  · rfl
  · dsimp
    field_simp [hpos.ne']
    ring

/-- Convexity of cosine of the square root on a closed squared-angle interval. -/
theorem convexOn_cosSqrt {D : ℝ} (hD : 0 < D) (hDπ : D < π) :
    ConvexOn ℝ (Icc 0 (D ^ 2)) cosSqrt := by
  have hroot (q : ℝ) (hq : q ∈ interior (Icc 0 (D ^ 2))) : sqrt q ∈ Ioo 0 π := by
    rw [interior_Icc] at hq
    exact ⟨sqrt_pos.mpr hq.1, ((sqrt_lt' hD).mpr hq.2).trans hDπ⟩
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := cosSqrtSlope)
    (f'' := fun q ↦ (sin (sqrt q) - sqrt q * cos (sqrt q)) / (4 * sqrt q ^ 3))
    (convex_Icc _ _) (by unfold cosSqrt; fun_prop)
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_cosSqrt hq.1).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_cosSqrtSlope hq.1).hasDerivWithinAt
  · intro q hq
    have hv := hroot q hq
    have hs := sin_pos_of_pos_of_lt_pi hv.1 hv.2
    have hc := ObserverAngle.curvature_nonneg hv
    unfold ObserverAngle.curvature at hc
    have hn : 0 ≤ sin (sqrt q) - sqrt q * cos (sqrt q) := by
      rcases div_nonneg_iff.mp hc with h | h
      · exact h.1
      · have hp : 0 < sin (sqrt q) ^ 3 := by positivity
        linarith only [hp, h.2]
    exact div_nonneg hn (by positivity)

/-- The spherical comparison cosine does not exceed the Euclidean comparison
cosine. The stronger domain α+β<π includes the source's α,β<π/2. -/
theorem sphericalCosine_le_euclideanCosine {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hπ : α + β < π)
    (hlo : |α - β| ≤ δ) (hhi : δ ≤ α + β) :
    (cos δ - cos α * cos β) / (sin α * sin β) ≤
      (α ^ 2 + β ^ 2 - δ ^ 2) / (2 * α * β) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hlo
  have hsum : 0 < α + β := add_pos hα hβ
  have hαπ : α < π := by linarith only [hπ, hβ]
  have hβπ : β < π := by linarith only [hπ, hα]
  have hsin : 0 < sin α * sin β :=
    mul_pos (sin_pos_of_pos_of_lt_pi hα hαπ) (sin_pos_of_pos_of_lt_pi hβ hβπ)
  have hprod : 0 < 2 * α * β := by positivity
  let a := (α ^ 2 + β ^ 2 - δ ^ 2) / (2 * α * β)
  have hslo : (α - β) ^ 2 ≤ δ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ).mpr hlo
  have hshi : δ ^ 2 ≤ (α + β) ^ 2 := (sq_le_sq₀ hδ hsum.le).mpr hhi
  have ha : a ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · dsimp [a]
      rw [le_div_iff₀ hprod]
      nlinarith only [hshi]
    · dsimp [a]
      rw [div_le_iff₀ hprod]
      nlinarith only [hslo]
  have hx : (α - β) ^ 2 ∈ Icc 0 ((α + β) ^ 2) := by
    exact ⟨sq_nonneg _, by nlinarith only [mul_pos hα hβ]⟩
  have hy : (α + β) ^ 2 ∈ Icc 0 ((α + β) ^ 2) := ⟨sq_nonneg _, le_rfl⟩
  have he : (1 + a) / 2 * (α - β) ^ 2 + (1 - a) / 2 * (α + β) ^ 2 = δ ^ 2 := by
    dsimp [a]
    field_simp
    ring
  have hc := (convexOn_cosSqrt hsum hπ).2 hx hy
    (show 0 ≤ (1 + a) / 2 by linarith only [ha.1])
    (show 0 ≤ (1 - a) / 2 by linarith only [ha.2])
    (show (1 + a) / 2 + (1 - a) / 2 = 1 by ring)
  simp only [smul_eq_mul, he, cosSqrt, sqrt_sq_eq_abs, cos_abs] at hc
  rw [cos_sub, cos_add] at hc
  rw [div_le_iff₀ hsin]
  change cos δ - cos α * cos β ≤ a * (sin α * sin β)
  nlinarith only [hc]

end EVIPaper.SphereAngle
