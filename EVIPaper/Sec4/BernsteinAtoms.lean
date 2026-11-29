module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Bernstein

/-! codex. The finite positive mixtures in Example 4.13(d). -/

@[expose] public section

namespace EVIPaper.Sec4

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

/-- The finite measure with weights α at the scales b. Repeated scales are allowed. -/
noncomputable def bernsteinAtoms (α b : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (α i) • Measure.dirac (b i)

instance (α b : ι → ℝ) : IsFiniteMeasure (bernsteinAtoms α b) := by
  have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (α i) • Measure.dirac (b i)) :=
    fun _ ↦ Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold bernsteinAtoms
  infer_instance

theorem bernsteinAtoms_real_univ {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (b : ι → ℝ) :
    (bernsteinAtoms α b).real univ = ∑ i, α i := by
  simp [bernsteinAtoms, measureReal_def, Measure.finsetSum_apply, Measure.smul_apply,
    ENNReal.toReal_sum, ENNReal.toReal_ofReal, hα]

theorem ae_pos_bernsteinAtoms (α : ι → ℝ) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    ∀ᵐ x ∂bernsteinAtoms α b, 0 < x := by
  unfold bernsteinAtoms
  apply ae_finsetSum_measure_iff.mpr
  intro i _
  exact Measure.ae_smul_measure (by simpa using hb i) _

/-- At nonnegative density the Bernstein formula is the printed rational sum. -/
theorem bernstein_atoms_eq {n : ℕ} (hn : n ≠ 0) {α b : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 < b i) {c : ℝ} (hc : 0 ≤ c) :
    bernstein n 0 (bernsteinAtoms α b) c =
      -(∑ i, α i * b i * c / (b i + root n c)) := by
  rw [bernstein_eq hn (ae_pos_bernsteinAtoms α hb) 0 hc]
  simp only [zero_add, bernI, bernsteinAtoms]
  rw [integral_finsetSum_measure (fun i _ ↦
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hα _), smul_eq_mul,
    neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The scalar condition in Example 4.13(d) holds for the explicit density itself. -/
theorem lmsCondition_bernstein_atoms {n : ℕ} (hn : n ≠ 0) {α b : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 < b i) :
    Sec2.LMSCondition n (-2 * ∑ i, α i) (fun c ↦ -(∑ i, α i * b i * c / (b i + root n c))) := by
  have h := lmsCondition_bernstein hn (ae_pos_bernsteinAtoms α hb) 0
  rw [zero_add, bernsteinAtoms_real_univ hα] at h
  exact lmsCondition_congr_density h fun _ hc ↦ bernstein_atoms_eq hn hα hb hc.le

/-- In dimension one the finite rational sum saturates at minus the weighted
sum of the scales as the density tends to infinity. -/
theorem tendsto_bernstein_atoms_one (α b : ι → ℝ) :
    Filter.Tendsto (fun c : ℝ ↦ -(∑ i, α i * b i * c / (b i + root 1 c)))
      Filter.atTop (nhds (-(∑ i, α i * b i))) := by
  have hterm (i : ι) : Filter.Tendsto (fun c : ℝ ↦ α i * b i * c / (b i + c))
      Filter.atTop (nhds (α i * b i)) := by
    have hzero := (tendsto_atTop_add_const_left Filter.atTop (b i) Filter.tendsto_id).const_div_atTop (b i)
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).const_mul (α i * b i)
    simp only [sub_zero, mul_one] at hlim
    apply hlim.congr'
    filter_upwards [Filter.eventually_gt_atTop (-b i)] with c hc
    have hne : b i + c ≠ 0 := by linarith
    dsimp
    field_simp [hne]
    ring
  simpa [root] using (tendsto_finsetSum Finset.univ (fun i _ ↦ hterm i)).neg

end EVIPaper.Sec4
