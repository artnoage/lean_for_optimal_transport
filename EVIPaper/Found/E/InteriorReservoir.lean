module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticCenterTest
import Mathlib.Tactic

/-! codex. Geometric parameters and unit reservoirs for the local SHK necessity test. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Metric Set Real Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Two separated test balls fit inside every nonempty interior in positive dimension.
The interval of admissible reaction parameters has strictly positive length. -/
theorem exists_separated_interior_test_balls {Ω : Set V} (hi : (interior Ω).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V) :
    ∃ (x y : V) (R αmax : ℝ), 0 < R ∧ 9 * R < 2 * π ∧
      ball x (2*R) ⊆ interior Ω ∧ ball y R ⊆ interior Ω ∧ 4*R ≤ dist x y ∧
      0 < αmax ∧ ∀ α : ℝ, |α| ≤ αmax →
        cos (min (dist x y - 3*R) (π/2)) < exp (-|α|) := by
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  obtain ⟨x, r, hr, hπ, hx⟩ := exists_center_test_ball hi
  obtain ⟨v, hv⟩ := exists_norm_eq V hr.le
  let y := x + v
  let R := r/4
  have hR : 0 < R := by dsimp [R]; positivity
  have hyx : dist y x = r := by simp [y, dist_eq_norm, hv]
  have hxy : dist x y = r := (dist_comm ..).trans hyx
  have hsep : 4*R ≤ dist x y := by rw [hxy]; dsimp [R]; linarith
  let L := min (dist x y - 3*R) (π/2)
  have hp : 0 < L := lt_min (by linarith) pi_div_two_pos
  have hL : L ≤ π/2 := min_le_right ..
  have hcos : cos L < 1 := by
    rw [← Real.cos_zero]
    exact strictAntiOn_cos ⟨le_refl 0, pi_pos.le⟩ ⟨hp.le, by linarith [pi_pos]⟩ hp
  have hcont : ContinuousAt (fun α : ℝ ↦ exp (-|α|)) 0 := by fun_prop
  have hn := hcont.tendsto.eventually (Ioi_mem_nhds (show cos L < exp (-|(0:ℝ)|) by simpa))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨x,y,R,δ/2,hR, by dsimp [R]; linarith, ?_, ?_, hsep, by positivity, ?_⟩
  · exact (ball_subset_ball (by dsimp [R]; linarith)).trans hx
  · intro z hz
    apply hx
    apply mem_ball.mpr
    have hz' := mem_ball.mp hz
    have ht := dist_triangle z y x
    rw [hyx] at ht
    dsimp [R] at hz'
    linarith
  · intro α hα
    exact hb (by rw [Real.dist_eq, sub_zero]; linarith)

variable [MeasurableSpace V] [BorelSpace V]

/-- For all sufficiently high densities, a compact ball strictly inside the chosen
open reservoir ball has the volume needed to give that density total mass one. -/
theorem exists_reservoir_volume_threshold (m : Measure V) [m.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ V) (y : V) {R : ℝ} (hR : 0 < R) :
    ∃ ρmin : ℝ, 0 < ρmin ∧ ∀ ρ > ρmin, ∃ U : Set V,
      IsCompact U ∧ U ⊆ ball y R ∧ m.real U = 1/ρ := by
  let f (r : ℝ) := r ^ Module.finrank ℝ V * m.real (closedBall (0 : V) 1)
  have hf (r : ℝ) (hr : 0 ≤ r) : m.real (closedBall y r) = f r :=
    m.addHaar_real_closedBall' y hr
  have hpos : 0 < f R := by
    rw [← hf R hR.le]
    exact ENNReal.toReal_pos (measure_closedBall_pos m y hR).ne'
      ((isCompact_closedBall y R).measure_lt_top (μ := m)).ne
  have hzero : f 0 = 0 := by simp [f, zero_pow (show Module.finrank ℝ V ≠ 0 by omega)]
  have hcont : Continuous f := by dsimp [f]; fun_prop
  refine ⟨1/f R, by positivity, ?_⟩
  intro ρ hρ
  have hρpos : 0 < ρ := lt_trans (by positivity) hρ
  have hvol : 1/ρ < f R := (div_lt_iff₀ hρpos).2
    (by have := (div_lt_iff₀ hpos).1 hρ; linarith [mul_comm ρ (f R)])
  have ht : 1/ρ ∈ Icc (f 0) (f R) := ⟨by rw [hzero]; positivity, hvol.le⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hR.le hcont.continuousOn ht
  have hrR : r < R := lt_of_le_of_ne hr.2 (fun e ↦ hvol.ne ((e ▸ he).symm))
  exact ⟨closedBall y r, isCompact_closedBall .., closedBall_subset_ball hrR, (hf r hr.1).trans he⟩

end EVIPaper.QuadraticTest
