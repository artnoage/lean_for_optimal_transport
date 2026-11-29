module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic

/-!
# Relative derivatives at density points

codex, 2026-11-21. At a point of full Lebesgue density, the recentered dilates of the set
approximate every vector along any prescribed sequence of positive scales tending to zero.
This gives a common scale for a whole family of directions and proves uniqueness in (4.53)
of LMS23.
-/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

/-- The closed-ball measure fraction of the set tends to one from positive radii. -/
def FullDensityAt {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (x : E) : Prop :=
  Tendsto (fun r ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost every point of a set has full density for any locally finite Borel measure. -/
theorem ae_fullDensityAt (μ : Measure E) [IsLocallyFiniteMeasure μ] (S : Set E) :
    ∀ᵐ x ∂μ.restrict S, FullDensityAt μ S x :=
  Besicovitch.ae_tendsto_measure_inter_div μ S

/-- The part of the set excluded by the density-one test has measure zero. -/
theorem measure_sdiff_fullDensityAt (μ : Measure E) [IsLocallyFiniteMeasure μ] (S : Set E) :
    μ (S \ {x | FullDensityAt μ S x}) = 0 :=
  ae_le_set.mp (ae_imp_of_ae_restrict (ae_fullDensityAt μ S))

variable {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} {x : E}

/-- For every positive tolerance, the set meets every sufficiently small translated and
rescaled ball in the given direction. -/
theorem FullDensityAt.eventually_exists_direction (hx : FullDensityAt μ S x) (p : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : E, x + r • w ∈ S ∧ dist w p ≤ ε := by
  filter_upwards [Measure.eventually_nonempty_inter_smul_of_density_one μ S x hx
    (closedBall p ε) measurableSet_closedBall (measure_closedBall_pos μ p hε).ne'] with r hr
  obtain ⟨y, hyS, hy⟩ := hr
  simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
  obtain ⟨w, hw, hw'⟩ := hy
  have hxy : y = x + r • w := by simp only [hw', add_neg_cancel_left]
  exact ⟨w, hxy ▸ hyS, hw⟩

/-- Along any prescribed positive scales tending to zero, each direction admits approximating
points in the set. The same scales work for every index, with pointwise convergence. -/
theorem FullDensityAt.exists_points_at_scales {ι : Type*} (hx : FullDensityAt μ S x)
    (p : ι → E) {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ z : ℕ → ι → E, (∀ n i, z n i ∈ S) ∧
      (∀ i, Tendsto (fun n ↦ z n i) atTop (𝓝 x)) ∧
      ∀ i, Tendsto (fun n ↦ (h n)⁻¹ • (z n i - x)) atTop (𝓝 (p i)) := by
  let T (n : ℕ) : Set E := {w | x + h n • w ∈ S}
  have hposlim : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hp⟩
  obtain ⟨r, w₀, hw₀, -⟩ := (hx.eventually_exists_direction (0 : E) zero_lt_one).exists
  have hT (n : ℕ) : (T n).Nonempty :=
    ⟨(h n)⁻¹ • (r • w₀), by simpa only [T, mem_ofPred_eq, smul_inv_smul₀ (hp n).ne'] using hw₀⟩
  have approx (n : ℕ) (i : ι) :
      ∃ w ∈ T n, dist (p i) w < infDist (p i) (T n) + h n :=
    (infDist_lt_iff (hT n)).mp (lt_add_of_pos_right _ (hp n))
  choose w hw hdist using approx
  have hwlim (i : ι) : Tendsto (fun n ↦ w n i) atTop (𝓝 (p i)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have he := half_pos hε
    filter_upwards [hposlim.eventually (hx.eventually_exists_direction (p i) he),
      hlim.eventually (gt_mem_nhds he)] with n hn hhn
    obtain ⟨v, hv, hvdist⟩ := hn
    have hb : infDist (p i) (T n) ≤ ε / 2 :=
      (infDist_le_dist_of_mem (show v ∈ T n from hv)).trans (by rwa [dist_comm])
    rw [dist_comm]
    linarith only [hdist n i, hb, hhn]
  refine ⟨fun n i ↦ x + h n • w n i, hw, ?_, ?_⟩
  · intro i
    simpa using (tendsto_const_nhds (x := x)).add (hlim.smul (hwlim i))
  · intro i
    apply (hwlim i).congr
    intro n
    simp [inv_smul_smul₀ (hp n).ne']

/-- Common-scale approximation for a family of directions, including every finite cycle. -/
theorem FullDensityAt.exists_common_scale {ι : Type*} (hx : FullDensityAt μ S x)
    (p : ι → E) :
    ∃ (h : ℕ → ℝ) (z : ℕ → ι → E), (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ n i, z n i ∈ S) ∧ (∀ i, Tendsto (fun n ↦ z n i) atTop (𝓝 x)) ∧
      ∀ i, Tendsto (fun n ↦ (h n)⁻¹ • (z n i - x)) atTop (𝓝 (p i)) := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, hz⟩ := hx.exists_points_at_scales p hp hlim
  exact ⟨h, z, hp, hlim, hz⟩

/-- Every vector belongs to the tangent cone at a point of full density. -/
theorem FullDensityAt.tangentConeAt_eq_univ (hx : FullDensityAt μ S x) :
    tangentConeAt ℝ S x = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨h, z, -, -, hmem, hz, hdir⟩ := hx.exists_common_scale (fun _ : Unit ↦ v)
  apply mem_tangentConeAt_of_seq atTop (fun n ↦ (h n)⁻¹) (fun n ↦ z n () - x)
  · simpa using (hz ()).sub (tendsto_const_nhds (x := x))
  · exact Eventually.of_forall fun n ↦ by simpa using hmem n ()
  · exact hdir ()

/-- A full-density point has a unique relative differential. -/
theorem FullDensityAt.uniqueDiffWithinAt (hx : FullDensityAt μ S x) :
    UniqueDiffWithinAt ℝ S x := by
  have ht := hx.tangentConeAt_eq_univ
  have hc : x ∈ closure S := mem_closure_of_nonempty_tangentConeAt (𝕜 := ℝ) (ht ▸ univ_nonempty)
  simp [uniqueDiffWithinAt_iff, ht, hc]

/-- Any two derivatives relative to the set agree at a point of full density. -/
theorem FullDensityAt.eq_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hx : FullDensityAt μ S x) {f : E → F} {A B : E →L[ℝ] F}
    (hA : HasFDerivWithinAt f A S x) (hB : HasFDerivWithinAt f B S x) : A = B :=
  hx.uniqueDiffWithinAt.eq hA hB

end EVIPaper
