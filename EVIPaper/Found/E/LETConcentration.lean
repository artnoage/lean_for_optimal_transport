module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.LogEntropyTransport
public import EVIPaper.Found.E.FarCut
public import Mathlib.Topology.MetricSpace.Thickening

/-! codex. Concentration of the actual LET-selected source in Lemma 2.22. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The unnormalised marginal entropy in Definition 2.3, with its extended range. -/
theorem entropy_formula (η μ : Measure X) [IsFiniteMeasure η] [IsFiniteMeasure μ] (h : η ≪ μ) :
    klDiv η μ = ∫⁻ x,
      let t := (η.rnDeriv μ x).toReal
      ENNReal.ofReal (t * Real.log t - t + 1) ∂μ := by
  have hF (t : ℝ) : klFun t = t * Real.log t - t + 1 := by rw [klFun_apply]; ring
  simpa only [hF] using klDiv_eq_lintegral_klFun_of_ac h

theorem objective_zero [Dist X] (μ ν : FiniteMeasure X) :
    objective μ ν 0 = (μ : Measure X) univ + (ν : Measure X) univ := by
  simp [objective]

/-- A supplied minimizer has finite value since the zero plan is a competitor. -/
theorem objective_ne_top_of_minimizes [Dist X] {μ ν : FiniteMeasure X}
    {γ : FiniteMeasure (X × X)} (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) :
    objective μ ν γ ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (hmin 0)
  rw [objective_zero]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩

theorem marginals_ac_of_objective_ne_top [Dist X] {μ ν : FiniteMeasure X}
    {γ : FiniteMeasure (X × X)} (h : objective μ ν γ ≠ ⊤) :
    (γ : Measure (X × X)).fst ≪ (μ : Measure X) ∧ (γ : Measure (X × X)).snd ≪ (ν : Measure X) := by
  constructor <;> by_contra hbad <;> exact h (by simp [objective, klDiv_of_not_ac hbad])

theorem restrictedSource_le (γ : FiniteMeasure (X × X)) (F : Set X) :
    restrictedSource γ F ≤ (γ : Measure (X × X)).fst :=
  Measure.map_mono Measure.restrict_le_self measurable_fst

theorem measurable_selectedDensity (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (F : Set X) :
    Measurable (selectedDensity μ γ F) :=
  Measurable.ite ((Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)) measurable_const
    (Measure.measurable_rnDeriv _ _)

/-- Recover the underlying endpoint-a.e. statement wherever the marginal has
positive density. This also handles a zero marginal and uncoupled source mass. -/
private theorem ae_on_marginal_density {m μ : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : m ≪ μ) {P : X → Prop} (hp : ∀ᵐ x ∂m, P x) :
    ∀ᵐ x ∂μ, m.rnDeriv μ x ≠ 0 → P x := by
  apply (ae_withDensity_iff (Measure.measurable_rnDeriv m μ)).mp
  rwa [Measure.withDensity_rnDeriv_eq m μ h]

theorem selectedSource_le (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (F : Set X)
    (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    selectedSource μ γ F ≤ (μ : Measure X) := by
  calc
    _ ≤ (μ : Measure X).withDensity 1 := by
      apply withDensity_mono
      filter_upwards [ae_on_marginal_density h (Measure.rnDeriv_le_one_of_le
        (restrictedSource_le γ F))] with x hx
      by_cases hx₀ : (γ : Measure (X × X)).fst.rnDeriv μ x = 0
      · simp [selectedDensity, hx₀]
      · simpa [selectedDensity, hx₀] using hx hx₀
    _ = _ := withDensity_one

theorem selectedSource_ac_restrictedSource (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    (F : Set X) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    selectedSource μ γ F ≪ restrictedSource γ F := by
  have hθ := Measure.absolutelyContinuous_of_le (restrictedSource_le γ F)
  have : IsFiniteMeasure (restrictedSource γ F) := isFiniteMeasure_of_le _ (restrictedSource_le γ F)
  intro s hs
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (ae_withDensity_iff (measurable_selectedDensity μ γ F)).mpr
  filter_upwards [ae_on_marginal_density h
    (ae_on_marginal_density hθ (measure_eq_zero_iff_ae_notMem.mp hs))] with x hx
  by_cases hx₀ : (γ : Measure (X × X)).fst.rnDeriv μ x = 0
  · simp [selectedDensity, hx₀]
  · simpa [selectedDensity, hx₀] using hx hx₀

/-- The cut plan has the same first-marginal density relative to its selected
endpoint as the original plan has relative to its source, as asserted in (2.36). -/
theorem selectedSource_withDensity_marginal (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    (F : Set X) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    (selectedSource μ γ F).withDensity ((γ : Measure (X × X)).fst.rnDeriv μ) =
      restrictedSource γ F := by
  let m := (γ : Measure (X × X)).fst
  let θ := restrictedSource γ F
  have hθ : θ ≪ m := Measure.absolutelyContinuous_of_le (restrictedSource_le γ F)
  have : IsFiniteMeasure θ := isFiniteMeasure_of_le m (restrictedSource_le γ F)
  rw [selectedSource, ← withDensity_mul _ (measurable_selectedDensity μ γ F)
    (Measure.measurable_rnDeriv m μ)]
  have heq : selectedDensity μ γ F * m.rnDeriv μ = m.rnDeriv μ * θ.rnDeriv m := by
    funext x
    change (if m.rnDeriv μ x = 0 then 0 else θ.rnDeriv m x) * m.rnDeriv μ x =
      m.rnDeriv μ x * θ.rnDeriv m x
    by_cases hx : m.rnDeriv μ x = 0 <;> simp [hx, mul_comm]
  rw [heq, withDensity_mul _ (Measure.measurable_rnDeriv m μ) (Measure.measurable_rnDeriv θ m),
    Measure.withDensity_rnDeriv_eq m μ h, Measure.withDensity_rnDeriv_eq θ m hθ]

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem measurable_cost : Measurable (cost (X := X)) := by
  unfold cost
  apply Measurable.ite (measurableSet_lt measurable_dist measurable_const) _ measurable_const
  fun_prop

/-- Finite LET cost rules out every pair at distance ≥ π/2, including equality. -/
theorem ae_dist_lt_of_objective_ne_top {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) : ∀ᵐ z ∂(γ : Measure (X × X)), dist z.1 z.2 < Real.pi / 2 := by
  have hint := (ENNReal.add_ne_top.mp h).2
  filter_upwards [ae_lt_top measurable_cost hint] with z hz
  by_contra hfar
  simp [cost, hfar] at hz

/-- The first marginal of the cut plan is carried by the open π/2-neighborhood. -/
theorem restrictedSource_compl_thickening {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) (F : Set X) :
    restrictedSource γ F (Metric.thickening (Real.pi / 2) F)ᶜ = 0 := by
  have hA : MeasurableSet (Metric.thickening (Real.pi / 2) F)ᶜ :=
    Metric.isOpen_thickening.measurableSet.compl
  rw [restrictedSource, Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_dist_lt_of_objective_ne_top h] with z hz hpair
  exact hpair.1 (Metric.mem_thickening_iff.mpr ⟨z.2, hpair.2, hz⟩)

/-- The selected source gives zero mass to the complement of the open π/2-neighborhood
of the target. This holds for any plan of finite objective and includes the empty target. -/
theorem selectedSource_compl_thickening {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) (F : Set X) :
    selectedSource μ γ F (Metric.thickening (Real.pi / 2) F)ᶜ = 0 :=
  selectedSource_ac_restrictedSource μ γ F (marginals_ac_of_objective_ne_top h).1
    (restrictedSource_compl_thickening h F)

/-- The concentration clause of Lemma 2.22 for the source in (2.36). -/
theorem selectedSource_compl_thickening_of_minimizes {μ ν : FiniteMeasure X}
    {γ : FiniteMeasure (X × X)} (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) (F : Set X) :
    selectedSource μ γ F (Metric.thickening (Real.pi / 2) F)ᶜ = 0 :=
  selectedSource_compl_thickening (objective_ne_top_of_minimizes hmin) F

/-- A separated source set cannot contribute selected mass. The whole selected mass is
bounded by the original source mass outside that set. -/
theorem selectedSource_univ_le_of_separated {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) {S F : Set X} (hS : MeasurableSet S)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) :
    selectedSource μ γ F univ ≤ (μ : Measure X) Sᶜ := by
  have hz : selectedSource μ γ F S = 0 := by
    apply measure_mono_null _ (selectedSource_compl_thickening h F)
    intro x hx hnear
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hnear
    exact hd.not_ge (hsep x hx y hy)
  rw [← measure_add_measure_compl (μ := selectedSource μ γ F) hS, hz, zero_add]
  exact selectedSource_le μ γ F (marginals_ac_of_objective_ne_top h).1 _

/-- The bound μ₀″(Ω) ≤ ε in the manuscript, also for ambient balls whose centre
lies outside the base. The map to the ambient space can be any 1-Lipschitz map. -/
theorem selectedSource_farCut_preimage_ball {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : LipschitzWith 1 f) (o : Y) (r : ℝ) :
    selectedSource μ γ (f ⁻¹' Metric.ball o (r + Real.pi / 2))ᶜ univ ≤
      (μ : Measure X) (f ⁻¹' Metric.ball o r)ᶜ :=
  selectedSource_univ_le_of_separated h (Metric.isOpen_ball.preimage hf.continuous).measurableSet
    (farCut_preimage_ball_separated hf o r)

end EVIPaper.LogEntropyTransport
