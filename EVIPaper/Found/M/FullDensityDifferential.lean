module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ContactDensity
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic

/-!
# Differentiating Lipschitz extensions at full-density points

codex, 2026-11-21. A finite covering of the unit ball upgrades the directional
approximation at a full-density point to a uniform estimate. Local Lipschitz continuity
then extends the relative differential to the whole ambient space, as used after (4.53)
in LMS23.
-/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Metric Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S U : Set E} {x : E}

/-- The distance to the set is arbitrarily small relative to the distance to the
full-density point, uniformly over nearby points in every direction. -/
theorem FullDensityAt.eventually_exists_dist_le_mul (hx : FullDensityAt μ S x)
    (hmem : x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ z ∈ S, dist y z ≤ ε * dist y x := by
  obtain ⟨D, -, hD, hcover⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls (half_pos hε)
  have hnet : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ D, ∃ w : E, x + r • w ∈ S ∧ dist w p ≤ ε / 2 :=
    (eventually_all_finite hD).mpr fun p _ ↦ hx.eventually_exists_direction p (half_pos hε)
  have hdist : Tendsto (fun y : E ↦ dist y x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.dist (continuous_const (y := x))).tendsto x
  filter_upwards [hdist.eventually (eventually_nhdsWithin_iff.mp hnet)] with y hy
  by_cases hyx : y = x
  · exact ⟨x, hmem, by simp [hyx]⟩
  let r := dist y x
  have hr : 0 < r := dist_pos.mpr hyx
  let v := r⁻¹ • (y - x)
  have hv : v ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ← dist_eq_norm, show dist y x = r from rfl, inv_mul_cancel₀ hr.ne']
  obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.mp (hcover hv)
  obtain ⟨w, hwS, hwp⟩ := hy hr p hp
  have hvw : dist v w ≤ ε := by
    have htri := dist_triangle v p w
    rw [dist_comm p w] at htri
    linarith only [htri, hwp, mem_ball.mp hvp]
  have hyrep : x + r • v = y := by rw [smul_inv_smul₀ hr.ne']; abel
  refine ⟨x + r • w, hwS, ?_⟩
  calc
    dist y (x + r • w) = r * dist v w := by
      conv_lhs => rw [← hyrep]
      rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ r * ε := mul_le_mul_of_nonneg_left hvw hr.le
    _ = ε * dist y x := mul_comm _ _

/-- A function Lipschitz on a neighborhood of a full-density point is differentiable there
with the same derivative as its restriction to the set. -/
theorem FullDensityAt.hasFDerivAt_of_lipschitzOnWith (hx : FullDensityAt μ S x)
    (hmem : x ∈ S) {K : NNReal} {f : E → F} {A : E →L[ℝ] F} (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K f U) (hA : HasFDerivWithinAt f A S x) : HasFDerivAt f A x := by
  let g (y : E) := f y - A y
  let C : ℝ := K + ‖A‖
  have hC : 0 ≤ C := add_nonneg K.coe_nonneg (norm_nonneg _)
  have hg (y : E) : dist (g y) (g x) = ‖f y - f x - A (y - x)‖ := by
    rw [dist_eq_norm, map_sub]
    exact congrArg norm (by dsimp [g]; abel)
  have hLip {y z : E} (hy : y ∈ U) (hz : z ∈ U) : dist (g y) (g z) ≤ C * dist y z := by
    calc
      dist (g y) (g z) ≤ dist (f y) (f z) + dist (A y) (A z) := dist_sub_sub_le _ _ _ _
      _ ≤ K * dist y z + ‖A‖ * dist y z :=
        add_le_add (hL.dist_le_mul y hy z hz) (A.lipschitzWith.dist_le_mul y z)
      _ = C * dist y z := (add_mul _ _ _).symm
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := min 1 ((ε / 2) / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hCδ : C * δ ≤ ε / 2 := calc
    C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = δ * (C + 1) := mul_comm _ _
    _ ≤ ε / 2 := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  have hD : ∀ᶠ z in 𝓝[S] x, z ∈ U ∧ dist (g z) (g x) ≤ ε / 4 * dist z x := by
    filter_upwards [nhdsWithin_le_nhds hU, hA.isLittleO.def (by positivity : 0 < ε / 4)]
      with z hz h
    exact ⟨hz, by simpa only [hg, dist_eq_norm] using h⟩
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp hD
  filter_upwards [hU, hx.eventually_exists_dist_le_mul hmem hδ,
    ball_mem_nhds x (half_pos hρ)] with y hyU hy hyρ
  obtain ⟨z, hzS, hyz⟩ := hy
  have hzx : dist z x ≤ 2 * dist y x := by
    have htri := dist_triangle z y x
    rw [dist_comm z y] at htri
    linarith only [htri, hyz, mul_le_mul_of_nonneg_right hδ₁ (dist_nonneg (x := y) (y := x))]
  obtain ⟨hzU, hzg⟩ := hlocal (show z ∈ ball x ρ ∩ S from
    ⟨mem_ball.mpr (by linarith only [hzx, mem_ball.mp hyρ]), hzS⟩)
  calc
    ‖f y - f x - A (y - x)‖ = dist (g y) (g x) := (hg y).symm
    _ ≤ dist (g y) (g z) + dist (g z) (g x) := dist_triangle _ _ _
    _ ≤ C * (δ * dist y x) + ε / 4 * (2 * dist y x) :=
      add_le_add ((hLip hyU hzU).trans (mul_le_mul_of_nonneg_left hyz hC))
        (hzg.trans (mul_le_mul_of_nonneg_left hzx (by positivity)))
    _ ≤ (ε / 2) * dist y x + ε / 4 * (2 * dist y x) := by
      rw [← mul_assoc]
      gcongr
    _ = ε * ‖y - x‖ := by rw [dist_eq_norm]; ring

/-- Global Lipschitz extensions inherit the given relative differential at every
point in the set of full density. -/
theorem FullDensityAt.hasFDerivAt_of_lipschitzWith (hx : FullDensityAt μ S x)
    (hmem : x ∈ S) {K : NNReal} {f : E → F} {A : E →L[ℝ] F} (hL : LipschitzWith K f)
    (hA : HasFDerivWithinAt f A S x) : HasFDerivAt f A x :=
  hx.hasFDerivAt_of_lipschitzOnWith hmem univ_mem hL.lipschitzOnWith hA

/-- Every locally Lipschitz extension agreeing on the set has its relative derivative. -/
theorem FullDensityAt.hasFDerivAt_extension (hx : FullDensityAt μ S x)
    (hmem : x ∈ S) {K : NNReal} {f g : E → F} {A : E →L[ℝ] F} (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K g U) (heq : EqOn g f S) (hA : HasFDerivWithinAt f A S x) :
    HasFDerivAt g A x :=
  hx.hasFDerivAt_of_lipschitzOnWith hmem hU hL (hA.congr' heq hmem)

/-- The relative chain rule (4.54) for the map from the set to its image. Full density
at the source makes the derivative of the composition unique. -/
theorem FullDensityAt.fderivWithin_comp_image {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hx : FullDensityAt μ S x) {f : E → F} {g : F → G} (hf : DifferentiableWithinAt ℝ f S x)
    (hg : DifferentiableWithinAt ℝ g (f '' S) (f x)) :
    fderivWithin ℝ (g ∘ f) S x =
      (fderivWithin ℝ g (f '' S) (f x)).comp (fderivWithin ℝ f S x) :=
  (hg.hasFDerivWithinAt.comp x hf.hasFDerivWithinAt (mapsTo_image f S)).fderivWithin
    hx.uniqueDiffWithinAt

end EVIPaper
