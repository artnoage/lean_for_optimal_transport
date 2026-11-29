module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeGraph
public import EVIPaper.Found.E.TransportGrowth

/-! codex. The transport–growth Monge problem of LMS23, Definition 2.7 and Problem 2.9.
Its admissible maps may be measurable for the completion of the source measure. All defining
quantities are invariant under changes on a source-null set. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Filter
open scoped NNReal

variable {X : Type*} [MeasurableSpace X]
  {μ ν : FiniteMeasure X} {T S : X → X} {q p : X → ℝ≥0}

/-- Feasibility between finite measures gives the squared-amplitude bound even for
maps measured only with respect to the source. -/
theorem integrable_sq_of_transportGrowthMeasure_eq_ae (hT : AEMeasurable T μ.toMeasure)
    (hq : AEMeasurable q μ.toMeasure) (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure := by
  have hrep := (transportGrowthMeasure_congr_ae hT.ae_eq_mk hq.ae_eq_mk).symm.trans hpush
  apply (integrable_sq_of_transportGrowthMeasure_eq hT.measurable_mk hq.measurable_mk hrep).congr
  filter_upwards [hq.ae_eq_mk] with x hx using congrArg (fun r : ℝ≥0 ↦ (r : ℝ) ^ 2) hx.symm

section Cost

variable [Dist X]

/-- The cost of a transport–growth map from its source, with angular cutoff π/2. -/
noncomputable def mongeCost (μ : FiniteMeasure X) (T : X → X) (q : X → ℝ≥0) : ℝ :=
  ∫ x, 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x)) ∂μ.toMeasure

theorem mongeCost_congr_ae (hT : T =ᵐ[μ.toMeasure] S) (hq : q =ᵐ[μ.toMeasure] p) :
    mongeCost μ T q = mongeCost μ S p := by
  apply integral_congr_ae
  filter_upwards [hT, hq] with x hx hy
  rw [hx, hy]

/-- A source-measurable feasible pair attaining the squared HK value in Problem 2.9. -/
structure IsOptimalMongePair (μ ν : FiniteMeasure X) (T : X → X) (q : X → ℝ≥0) : Prop where
  aemeasurable_target : AEMeasurable T μ.toMeasure
  aemeasurable_growth : AEMeasurable q μ.toMeasure
  weightedImage : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure
  cost_eq : mongeCost μ T q = hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2

theorem IsOptimalMongePair.integrable_sq (h : IsOptimalMongePair μ ν T q) :
    Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure :=
  integrable_sq_of_transportGrowthMeasure_eq_ae h.aemeasurable_target h.aemeasurable_growth h.weightedImage

/-- Null modifications preserve the feasible target and attained cost. -/
theorem IsOptimalMongePair.of_congr_ae (h : IsOptimalMongePair μ ν T q) (hT : T =ᵐ[μ.toMeasure] S)
    (hq : q =ᵐ[μ.toMeasure] p) : IsOptimalMongePair μ ν S p :=
  ⟨h.aemeasurable_target.congr hT, h.aemeasurable_growth.congr hq,
    (transportGrowthMeasure_congr_ae hT hq).symm.trans h.weightedImage,
    (mongeCost_congr_ae hT hq).symm.trans h.cost_eq⟩

/-- Every completed-measurable optimal pair has globally measurable optimal representatives. -/
theorem IsOptimalMongePair.measurableRepresentatives (h : IsOptimalMongePair μ ν T q) :
    ∃ S p, Measurable S ∧ Measurable p ∧ T =ᵐ[μ.toMeasure] S ∧ q =ᵐ[μ.toMeasure] p ∧
      IsOptimalMongePair μ ν S p := by
  let ht := h.aemeasurable_target
  let hq := h.aemeasurable_growth
  exact ⟨ht.mk T, hq.mk q, ht.measurable_mk, hq.measurable_mk, ht.ae_eq_mk, hq.ae_eq_mk,
    h.of_congr_ae ht.ae_eq_mk hq.ae_eq_mk⟩

end Cost

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The physical transport–growth bound yields an integrable Monge cost and the universal lower
bound by squared HK, for any feasible pair in the completed-measurable class. -/
theorem integrable_and_hkDistance_sq_le_mongeCost_of_push (hT : AEMeasurable T μ.toMeasure)
    (hq : AEMeasurable q μ.toMeasure) (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    Integrable (fun x ↦ 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x))) μ.toMeasure ∧
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 ≤ mongeCost μ T q := by
  have hs := integrable_sq_of_transportGrowthMeasure_eq_ae hT hq hpush
  have hone : Integrable (fun _ : X ↦ ((1 : ℝ≥0) : ℝ) ^ 2) μ.toMeasure := integrable_const _
  have hid : transportGrowth μ id (fun _ ↦ 1) hone = μ := by
    apply FiniteMeasure.toMeasure_injective
    simp [transportGrowthMeasure, ← Pi.one_def]
  have himg : transportGrowth μ T q hs = ν := FiniteMeasure.toMeasure_injective hpush
  have h := hkDistance_sq_le_transportGrowth_of_aemeasurable μ (T₀ := id) (q₀ := fun _ ↦ 1)
    measurable_id.aemeasurable hT measurable_const.aemeasurable hq hone hs
  simpa only [hid, himg, mongeCost, hopfLaxCos, NNReal.coe_one, one_pow, mul_one, id_eq] using h

theorem hkDistance_sq_le_mongeCost_of_push (hT : AEMeasurable T μ.toMeasure)
    (hq : AEMeasurable q μ.toMeasure) (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 ≤ mongeCost μ T q :=
  (integrable_and_hkDistance_sq_le_mongeCost_of_push hT hq hpush).2

/-- Attainment of the HK value gives minimality among all completed-measurable feasible pairs. -/
theorem IsOptimalMongePair.minimizes (h : IsOptimalMongePair μ ν T q)
    (hS : AEMeasurable S μ.toMeasure) (hp : AEMeasurable p μ.toMeasure)
    (hpush : transportGrowthMeasure μ.toMeasure S p = ν.toMeasure) : mongeCost μ T q ≤ mongeCost μ S p :=
  h.cost_eq.le.trans (hkDistance_sq_le_mongeCost_of_push hS hp hpush)

end EVIPaper.LogEntropyTransport
