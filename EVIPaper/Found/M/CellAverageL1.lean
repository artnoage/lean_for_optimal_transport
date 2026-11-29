module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CellPartition

/-! Author: codex. Strong L¹ approximation of integrable densities by cell averages. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]

namespace PositiveCellPartition

/-- Replace an integrable real function by its mean on each cell. -/
noncomputable def averageFunction (p : PositiveCellPartition m) (f : X → ℝ) : X → ℝ :=
  p.simple fun i ↦ ⨍ x in p.cell i, f x ∂m

theorem averageFunction_simple (p : PositiveCellPartition m) (v : Fin p.size → ℝ) :
    p.averageFunction (p.simple v) = p.simple v := by
  funext x
  obtain ⟨i, hi⟩ := p.exists_mem_cell x
  rw [averageFunction, p.simple_on _ hi, p.simple_on v hi]
  calc
    _ = ⨍ _y in p.cell i, v i ∂m :=
      setAverage_congr_fun (p.measurable i) (ae_of_all _ fun _ hx ↦ p.simple_on v hx)
    _ = v i := setAverage_const (p.positive i).ne' (measure_ne_top _ _) _

/-- Cell averaging is a contraction in integral norm, including signed functions. -/
theorem integral_abs_averageFunction_sub_le (p : PositiveCellPartition m) {f g : X → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) :
    (∫ x, |p.averageFunction f x - p.averageFunction g x| ∂m) ≤ ∫ x, |f x - g x| ∂m := by
  let v (i : Fin p.size) := |(⨍ x in p.cell i, f x ∂m) - ⨍ x in p.cell i, g x ∂m|
  have he : (fun x ↦ |p.averageFunction f x - p.averageFunction g x|) = p.simple v := by
    funext x
    obtain ⟨i, hi⟩ := p.exists_mem_cell x
    simp only [averageFunction, p.simple_on _ hi, v]
  have hcell (i : Fin p.size) : m.real (p.cell i) * v i ≤ ∫ x in p.cell i, |f x - g x| ∂m := by
    calc
      _ = |m.real (p.cell i) • (⨍ x in p.cell i, f x ∂m) -
          m.real (p.cell i) • (⨍ x in p.cell i, g x ∂m)| := by
        rw [smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
      _ = |∫ x in p.cell i, f x - g x ∂m| := by
        rw [measure_smul_setAverage _ (measure_ne_top _ _),
          measure_smul_setAverage _ (measure_ne_top _ _), integral_sub hf.integrableOn hg.integrableOn]
      _ ≤ _ := abs_integral_le_integral_abs
  rw [he, p.integral_simple]
  calc
    _ ≤ ∑ i, ∫ x in p.cell i, |f x - g x| ∂m := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = _ := by
      rw [← integral_iUnion_fintype (f := fun x ↦ |f x - g x|) p.measurable p.disjoint
        (fun _ ↦ (hf.sub hg).abs.integrableOn), p.cover, setIntegral_univ]

omit [IsFiniteMeasure m] in
private theorem integral_abs_sub_triangle {f g h : X → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) (hh : Integrable h m) :
    (∫ x, |f x - h x| ∂m) ≤ (∫ x, |f x - g x| ∂m) + ∫ x, |g x - h x| ∂m := by
  rw [← integral_add (f := fun x ↦ |f x - g x|) (g := fun x ↦ |g x - h x|)
    (hf.sub hg).abs (hg.sub hh).abs]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun x ↦ abs_sub_le _ _ _)

private theorem integral_abs_averageFunction_sub_self_le (p : PositiveCellPartition m) {f : X → ℝ}
    (hf : Integrable f m) (v : Fin p.size → ℝ) :
    (∫ x, |p.averageFunction f x - f x| ∂m) ≤ 2 * ∫ x, |f x - p.simple v x| ∂m := by
  have hv := p.integrable_simple m v
  have h := p.integral_abs_averageFunction_sub_le hf hv
  rw [p.averageFunction_simple] at h
  have htri := integral_abs_sub_triangle (f := p.averageFunction f)
    (p.integrable_simple m _) hv hf
  simp_rw [abs_sub_comm (p.simple v _) (f _)] at htri
  linarith

/-- The density of the averaged measure is almost everywhere the cell mean of
the original Radon–Nikodym density for absolutely continuous finite measures. -/
theorem toReal_rnDeriv_average_ae_averageFunction (p : PositiveCellPartition m)
    (μ : Measure X) [IsFiniteMeasure μ] (hac : μ ≪ m) :
    (fun x ↦ ((p.average μ).rnDeriv m x).toReal) =ᵐ[m]
      p.averageFunction (fun x ↦ (μ.rnDeriv m x).toReal) := by
  have hcell := ae_all_iff.mpr fun i ↦ (ae_restrict_iff' (p.measurable i)).mp
    (p.average_rnDeriv_on_cell μ i)
  filter_upwards [hcell] with x hall
  obtain ⟨i, hx⟩ := p.exists_mem_cell x
  rw [hall i hx, averageFunction, p.simple_on _ hx, setAverage_eq, smul_eq_mul,
    Measure.setIntegral_toReal_rnDeriv hac, weight, ENNReal.toReal_div,
    ← div_eq_inv_mul, measureReal_def, measureReal_def]

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- On a compact metric space, cell means converge in L¹ to every integrable
real function when the cell diameters tend uniformly to zero. The partitions need not be nested. -/
theorem tendsto_integral_abs_averageFunction_sub (p : ℕ → PositiveCellPartition m) {f : X → ℝ}
    (hf : Integrable f m) {mesh : ℕ → ℝ} (hlim : Tendsto mesh atTop (𝓝 0))
    (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i → y ∈ (p n).cell i → dist x y ≤ mesh n) :
    Tendsto (fun n ↦ ∫ x, |(p n).averageFunction f x - f x| ∂m) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by linarith)
  simp only [Real.norm_eq_abs] at hfg
  let η := ε / (4 * (m.real univ + 1))
  have hM : 0 ≤ m.real univ := measureReal_nonneg
  have hη : 0 < η := div_pos hε (by positivity)
  have hbudget : 2 * (ε / 4 + η * m.real univ) < ε := by
    have he : η * (4 * (m.real univ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [he, hη]
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  have hcell (i : Fin (p n).size) : ((p n).cell i).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hi := (p n).positive i
    simp [he] at hi
  choose center hcenter using hcell
  let v (i : Fin (p n).size) := g (center i)
  have hv := (p n).integrable_simple m v
  have hnear (x : X) : |g x - (p n).simple v x| ≤ η := by
    obtain ⟨i, hx⟩ := (p n).exists_mem_cell x
    rw [(p n).simple_on v hx]
    exact hosc ((hmesh n i hx (hcenter i)).trans hn.le)
  have hnearI := integral_mono (hg.sub hv).abs (integrable_const η) hnear
  rw [integral_const, smul_eq_mul, mul_comm] at hnearI
  simp only [Pi.sub_apply] at hnearI
  have htri := integral_abs_sub_triangle hf hg hv
  have havg := (p n).integral_abs_averageFunction_sub_self_le hf v
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact havg.trans_lt ((mul_le_mul_of_nonneg_left
    (htri.trans (add_le_add hfg hnearI)) (by norm_num)).trans_lt hbudget)

/-- The Radon–Nikodym densities of cell-averaged absolutely continuous measures
converge in L¹(m) to the input density as the mesh tends to zero. -/
theorem tendsto_integral_abs_rnDeriv_average_sub (p : ℕ → PositiveCellPartition m)
    (μ : Measure X) [IsFiniteMeasure μ] (hac : μ ≪ m) {mesh : ℕ → ℝ}
    (hlim : Tendsto mesh atTop (𝓝 0))
    (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i → y ∈ (p n).cell i → dist x y ≤ mesh n) :
    Tendsto (fun n ↦ ∫ x, |(((p n).average μ).rnDeriv m x).toReal - (μ.rnDeriv m x).toReal| ∂m)
      atTop (𝓝 0) := by
  refine (tendsto_integral_abs_averageFunction_sub p
    (f := fun x ↦ (μ.rnDeriv m x).toReal) Measure.integrable_toReal_rnDeriv hlim hmesh).congr
    (fun n ↦ integral_congr_ae ?_)
  filter_upwards [(p n).toReal_rnDeriv_average_ae_averageFunction μ hac] with x hx
  rw [hx]

end PositiveCellPartition
end EVIPaper
