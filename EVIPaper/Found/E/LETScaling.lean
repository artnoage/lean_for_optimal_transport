module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConcentration
public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.M.FinitePlans

/-! codex. Scaling of ordinary logarithmic entropy–transport plans (LaM19, Theorem 3.3). -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem klDiv_ne_top_smul_reference {m μ : Measure X}
    [IsFiniteMeasure m] [IsFiniteMeasure μ] {b : ℝ≥0} (hb : b ≠ 0)
    (h : klDiv m μ ≠ ⊤) : klDiv m (b • μ) ≠ ⊤ := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp h
  apply klDiv_ne_top
  · simpa only [Measure.coe_nnreal_smul] using hac.smul_right (show (b : ℝ≥0∞) ≠ 0 by simpa)
  rw [integrable_congr (llr_smul_nnreal_right hac b (by simpa using hb))]
  exact hint.sub (integrable_const _)

private theorem klDiv_top_smul_reference {m μ : Measure X}
    [IsFiniteMeasure m] [IsFiniteMeasure μ] {b : ℝ≥0} (hb : b ≠ 0)
    (h : klDiv m μ = ⊤) : klDiv m (b • μ) = ⊤ := by
  by_contra hfinite
  have hback := klDiv_ne_top_smul_reference (inv_ne_zero hb) hfinite
  simp [smul_smul, hb, h] at hback

/-- The two log corrections from rescaling the reference measures cancel because
the marginals of a plan have the same mass. The identity includes infinite entropies. -/
private theorem reciprocal_entropies (m n μ ν : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure n] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : m univ = n univ) {b : ℝ≥0} (hb : b ≠ 0) :
    (klDiv m (b • μ) + klDiv n (b⁻¹ • ν)) + (μ univ + ν univ) =
      (klDiv m μ + klDiv n ν) + ((b : ℝ≥0∞) * μ univ + ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * ν univ) := by
  by_cases hm : klDiv m μ = ⊤
  · simp [hm, klDiv_top_smul_reference hb hm]
  by_cases hn : klDiv n ν = ⊤
  · simp [hn, klDiv_top_smul_reference (inv_ne_zero hb) hn]
  have hm' := klDiv_ne_top_smul_reference hb hm
  have hn' := klDiv_ne_top_smul_reference (inv_ne_zero hb) hn
  have hμ := measure_ne_top μ univ
  have hν := measure_ne_top ν univ
  have hμ' := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b)) hμ
  have hν' := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b⁻¹)) hν
  have hleft := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hm', hn'⟩, ENNReal.add_ne_top.mpr ⟨hμ, hν⟩⟩
  have hright := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hm, hn⟩, ENNReal.add_ne_top.mpr ⟨hμ', hν'⟩⟩
  obtain ⟨ham, him⟩ := klDiv_ne_top_iff.mp hm
  obtain ⟨han, hin⟩ := klDiv_ne_top_iff.mp hn
  rw [← ENNReal.ofReal_toReal hleft, ← ENNReal.ofReal_toReal hright]
  congr 1
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mp hleft).1 (ENNReal.add_ne_top.mp hleft).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.mp hright).1 (ENNReal.add_ne_top.mp hright).2,
    ENNReal.toReal_add hm' hn', ENNReal.toReal_add hm hn, ENNReal.toReal_add hμ hν,
    ENNReal.toReal_add hμ' hν', ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_klDiv_smul_right ham him hb, toReal_klDiv_smul_right han hin (inv_ne_zero hb),
    NNReal.coe_inv, Real.log_inv, measureReal_def, hmass]
  ring

variable [Dist X]

/-- Scaling the plan and both endpoints by the same mass scales the extended objective. -/
theorem objective_smul_same (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (c : ℝ≥0) :
    objective (c • μ) (c • ν) (c • γ) = (c : ℝ≥0∞) * objective μ ν γ := by
  have hfst : ((c • γ : FiniteMeasure (X × X)) : Measure (X × X)).fst =
      c • (γ : Measure (X × X)).fst := Measure.map_smul c measurable_fst.aemeasurable
  have hsnd : ((c • γ : FiniteMeasure (X × X)) : Measure (X × X)).snd =
      c • (γ : Measure (X × X)).snd := Measure.map_smul c measurable_snd.aemeasurable
  unfold objective
  rw [hfst, hsnd]
  simp only [FiniteMeasure.toMeasure_smul, klDiv_smul_same, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul, mul_add]

private theorem objective_reciprocal (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {b : ℝ≥0} (hb : b ≠ 0) :
    objective (b • μ) (b⁻¹ • ν) γ + ((μ : Measure X) univ + (ν : Measure X) univ) =
      objective μ ν γ + ((b : ℝ≥0∞) * (μ : Measure X) univ +
        ((b⁻¹ : ℝ≥0) : ℝ≥0∞) * (ν : Measure X) univ) := by
  have h := reciprocal_entropies (γ : Measure (X × X)).fst (γ : Measure (X × X)).snd
    (μ : Measure X) (ν : Measure X) (by rw [Measure.fst_univ, Measure.snd_univ]) hb
  simpa only [objective, FiniteMeasure.toMeasure_smul, add_assoc, add_left_comm, add_comm] using
    congrArg (· + ∫⁻ z, cost z ∂(γ : Measure (X × X))) h

/-- LaM19's change of scale, with finite mass terms on both sides to avoid subtracting
infinities. It holds for every plan and every pair of nonnegative radii. -/
theorem objective_scale (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (r s : ℝ≥0) :
    objective (r ^ 2 • μ) (s ^ 2 • ν) ((r * s) • γ) +
        ((r * s : ℝ≥0) : ℝ≥0∞) * ((μ : Measure X) univ + (ν : Measure X) univ) =
      ((r * s : ℝ≥0) : ℝ≥0∞) * objective μ ν γ +
        (((r ^ 2 : ℝ≥0) : ℝ≥0∞) * (μ : Measure X) univ +
         ((s ^ 2 : ℝ≥0) : ℝ≥0∞) * (ν : Measure X) univ) := by
  by_cases hr : r = 0
  · simp [hr, objective_zero, Measure.smul_apply]
  by_cases hs : s = 0
  · simp [hs, objective_zero, Measure.smul_apply]
  let b := r / s
  have hb : b ≠ 0 := div_ne_zero hr hs
  have h₀ : r * s * b = r ^ 2 := by dsimp [b]; field_simp
  have h₁ : r * s * b⁻¹ = s ^ 2 := by dsimp [b]; field_simp
  have h := congrArg (((r * s : ℝ≥0) : ℝ≥0∞) * ·) (objective_reciprocal μ ν γ hb)
  simp only [mul_add, ← mul_assoc, ← ENNReal.coe_mul, h₀, h₁] at h
  rw [← objective_smul_same, smul_smul, smul_smul, h₀, h₁] at h
  simpa only [mul_add] using h

/-- If either endpoint is zero, every nonzero plan has infinite objective. -/
theorem objective_eq_top_of_zero_endpoint {μ ν : FiniteMeasure X} (hz : μ = 0 ∨ ν = 0)
    {γ : FiniteMeasure (X × X)} (hγ : γ ≠ 0) : objective μ ν γ = ⊤ := by
  by_contra h
  obtain ⟨h₀, h₁⟩ := marginals_ac_of_objective_ne_top h
  rcases hz with rfl | rfl
  · exact hγ ((FinitePlan.first_zero_iff _).mp
      (FiniteMeasure.toMeasure_injective (Measure.absolutelyContinuous_zero_iff.mp h₀)))
  · exact hγ ((FinitePlan.second_zero_iff _).mp
      (FiniteMeasure.toMeasure_injective (Measure.absolutelyContinuous_zero_iff.mp h₁)))

theorem minimizes_iff_eq_zero_of_zero_endpoint {μ ν : FiniteMeasure X} (hz : μ = 0 ∨ ν = 0)
    (γ : FiniteMeasure (X × X)) : (∀ π, objective μ ν γ ≤ objective μ ν π) ↔ γ = 0 := by
  constructor
  · intro hmin
    by_contra hγ
    exact objective_ne_top_of_minimizes hmin (objective_eq_top_of_zero_endpoint hz hγ)
  · rintro rfl π
    by_cases hπ : π = 0
    · simp [hπ]
    · rw [objective_eq_top_of_zero_endpoint hz hπ]
      exact le_top

/-- At a zero endpoint the ordinary LET minimum equals the cone-plan infimum. -/
theorem isLeast_hkCostInf_of_zero_endpoint (μ ν : FiniteMeasure X) (hz : μ = 0 ∨ ν = 0) :
    IsLeast (range (objective μ ν)) (hkCostInf ⟨μ⟩ ⟨ν⟩) := by
  have heq : objective μ ν 0 = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
    rw [objective_zero]
    rcases hz with rfl | rfl
    · simp [hkCostInf_zero_left]
    · simp [hkCostInf_zero_right]
  refine ⟨⟨0, heq⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  rw [← heq]
  exact (minimizes_iff_eq_zero_of_zero_endpoint hz 0).mpr rfl π

/-- The ordinary LET optimizer clause of LaM19 Theorem 3.3. A minimizing plan
scales by the product of the radii; either zero radius gives the unique zero optimizer. -/
theorem minimizes_scale {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) (r s : ℝ≥0) :
    ∀ π, objective (r ^ 2 • μ) (s ^ 2 • ν) ((r * s) • γ) ≤
      objective (r ^ 2 • μ) (s ^ 2 • ν) π := by
  by_cases hc : r * s = 0
  · have hz : r ^ 2 • μ = 0 ∨ s ^ 2 • ν = 0 := by
      rcases mul_eq_zero.mp hc with hr | hs <;> simp [*]
    exact (minimizes_iff_eq_zero_of_zero_endpoint hz _).mpr (by simp [hc])
  intro π
  let π₀ := (r * s)⁻¹ • π
  have hπ : (r * s) • π₀ = π := by
    dsimp only [π₀]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hfinite := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := r * s))
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (μ : Measure X) univ, measure_ne_top (ν : Measure X) univ⟩)
  have h := add_le_add_left (mul_le_mul_right (hmin π₀) ((r * s : ℝ≥0) : ℝ≥0∞))
    (((r ^ 2 : ℝ≥0) : ℝ≥0∞) * (μ : Measure X) univ + ((s ^ 2 : ℝ≥0) : ℝ≥0∞) * (ν : Measure X) univ)
  rw [← objective_scale μ ν γ r s, ← objective_scale μ ν π₀ r s, hπ] at h
  exact (WithTop.add_le_add_iff_right hfinite).mp h

end EVIPaper.LogEntropyTransport
