module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CellPartition

/-! Author: codex. Narrow convergence of finite measures averaged over shrinking cells. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}

private theorem integral_dist_simple_le (p : PositiveCellPartition m)
    (ν : Measure X) [IsFiniteMeasure ν] (f : X →ᵇ ℝ) (v : Fin p.size → ℝ) {η : ℝ}
    (h : ∀ x, dist (f x) (p.simple v x) ≤ η) :
    dist (∫ x, f x ∂ν) (∫ x, p.simple v x ∂ν) ≤ η * ν.real univ := by
  rw [Real.dist_eq, ← integral_sub (f.integrable ν) (p.integrable_simple ν v)]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun x ↦ f x - p.simple v x)
      (ae_of_all _ fun x ↦ by simpa only [Real.dist_eq, Real.norm_eq_abs] using h x)

private theorem integral_dist_finiteAverage_le [IsFiniteMeasure m]
    (p : PositiveCellPartition m) (μ : FiniteMeasure X) (f : X →ᵇ ℝ) {η : ℝ}
    (h : ∀ i ⦃x y⦄, x ∈ p.cell i → y ∈ p.cell i → dist (f x) (f y) ≤ η) :
    dist (∫ x, f x ∂(p.finiteAverage μ : Measure X)) (∫ x, f x ∂(μ : Measure X)) ≤
      η * (μ : Measure X).real univ + η * (μ : Measure X).real univ := by
  have hcell (i : Fin p.size) : (p.cell i).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro heq
    have hi := p.positive i
    simp [heq] at hi
  choose center hcenter using hcell
  let v (i : Fin p.size) := f (center i)
  have hnear (x : X) : dist (f x) (p.simple v x) ≤ η := by
    obtain ⟨i, hx⟩ := p.exists_mem_cell x
    rw [p.simple_on v hx]
    exact h i hx (hcenter i)
  let ν := (p.finiteAverage μ : Measure X)
  have hmass : ν.real univ = (μ : Measure X).real univ :=
    congrArg ENNReal.toReal (p.average_mass (μ : Measure X))
  have hsimple : (∫ x, p.simple v x ∂ν) = ∫ x, p.simple v x ∂(μ : Measure X) := by
    rw [p.integral_simple ν v, p.integral_simple (μ : Measure X) v]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t ↦ ENNReal.toReal t * v i) (p.average_cell (μ : Measure X) i)
  have hleft := integral_dist_simple_le p ν f v hnear
  have hright := integral_dist_simple_le p (μ : Measure X) f v hnear
  rw [hmass, hsimple] at hleft
  rw [dist_comm] at hright
  exact le_trans (dist_triangle _ _ _) (add_le_add hleft hright)

/-- On a compact metric space, averaging a finite measure on positive Borel
cells of uniformly vanishing diameter converges narrowly to the measure. -/
theorem tendsto_finiteAverage_of_mesh [CompactSpace X] [IsFiniteMeasure m]
    (μ : FiniteMeasure X) (p : ℕ → PositiveCellPartition m)
    {mesh : ℕ → ℝ} (hlim : Tendsto mesh atTop (𝓝 0))
    (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i → y ∈ (p n).cell i → dist x y ≤ mesh n) :
    Tendsto (fun n ↦ (p n).finiteAverage μ) atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := (μ : Measure X).real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηε : η * M + η * M < ε := by
    have heq : η * (2 * (M + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [heq, hη]
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  apply lt_of_le_of_lt (integral_dist_finiteAverage_le (p n) μ f ?_) hηε
  intro i x y hx hy
  exact hosc ((hmesh n i hx hy).trans hn.le)

end EVIPaper
