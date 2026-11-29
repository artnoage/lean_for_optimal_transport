module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.RelaxedEnergy
public import EVIPaper.Sec2.MeasureGeometry
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic

/-! Domination of SHK probabilities by a reference measure on unbounded domains.
Proofs by antigravity. Canonical integration and the sigma-finite density argument by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

section UnboundedDomination

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- Closedness of `{μ : SHKMeasure X | μ ≤ b • ref}` when `ref` is only finite on closed
balls (possibly infinite total mass). -/
theorem shk_isClosed_dominated_of_closedBall (ref : Measure X)
    (hball : ∀ (x : X) (r : ℝ), ref (closedBall x r) ≠ ⊤) (b : ℝ≥0) :
    IsClosed {μ : SHKMeasure X | μ.toProbabilityMeasure.toMeasure ≤ b • ref} := by
  apply IsSeqClosed.isClosed
  intro v μ hv hlim
  cases isEmpty_or_nonempty X with
  | inl hEmpty =>
    apply Measure.le_iff'.mpr
    intro A
    have hA : A = ∅ := Set.eq_empty_of_isEmpty A
    simp [hA]
  | inr hNonempty =>
    obtain ⟨o⟩ := hNonempty
    have hp := (SHKMeasure.continuous_toProbabilityMeasure.tendsto μ).comp hlim
    have hball_le : ∀ (k : ℕ) (A : Set X),
        μ.toProbabilityMeasure.toMeasure (A ∩ ball o (k : ℝ)) ≤
          (b • ref) (A ∩ ball o (k : ℝ)) := by
      intro k A
      let B : Set X := ball o (k : ℝ)
      let η : Measure X := (b • ref).restrict B
      have hη_fin : IsFiniteMeasure η := by
        refine ⟨?_⟩
        dsimp [η]
        rw [Measure.restrict_apply_univ]
        have hle : (b • ref) B ≤ (b • ref) (closedBall o (k : ℝ)) :=
          measure_mono ball_subset_closedBall
        refine hle.trans_lt ?_
        simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr (hball o (k : ℝ)))
      have hη_eq : η (A ∩ B) = (b • ref) (A ∩ B) := by
        change (b • ref).restrict B (A ∩ B) = (b • ref) (A ∩ B)
        rw [Measure.restrict_apply' isOpen_ball.measurableSet, inter_assoc, inter_self]
      rw [← hη_eq, (A ∩ B).measure_eq_iInf_isOpen η]
      refine le_iInf fun G ↦ le_iInf fun hAG ↦ le_iInf fun hG ↦ ?_
      have hU_open : IsOpen (G ∩ B) := hG.inter isOpen_ball
      have hAU : A ∩ B ⊆ G ∩ B := fun x hx ↦ ⟨hAG hx, hx.2⟩
      have hηG : (b • ref) (G ∩ B) = η G := by
        change (b • ref) (G ∩ B) = (b • ref).restrict B G
        rw [Measure.restrict_apply hG.measurableSet]
      refine (measure_mono hAU).trans
        ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hU_open).trans ?_)
      rw [← hηG]
      exact liminf_le_of_frequently_le'
        (Eventually.of_forall fun n ↦ (hv n : _ ≤ b • ref) (G ∩ B)).frequently
    apply Measure.le_iff'.mpr
    intro A
    have hunion : (⋃ k : ℕ, A ∩ ball o (k : ℝ)) = A := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ball, exists_and_left, and_iff_left_iff_imp]
      intro _
      exact exists_nat_gt (dist x o)
    have hmono : Monotone (fun k : ℕ ↦ A ∩ ball o (k : ℝ)) := fun i j hij ↦
      inter_subset_inter_right A (ball_subset_ball (Nat.cast_le.mpr hij))
    rw [← hunion, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_mono fun k ↦ hball_le k A

end UnboundedDomination

variable {X : Type*} [MeasurableSpace X]

/-- Domination by a multiple of a sigma-finite reference gives absolute continuity and the
same almost-everywhere upper bound for the real density. -/
theorem shk_ac_and_density_le_of_le_smul (ref : Measure X) [SigmaFinite ref]
    {μ : SHKMeasure X} {b : ℝ≥0} (hdom : μ.toProbabilityMeasure.toMeasure ≤ b • ref) :
    μ.toProbabilityMeasure.toMeasure ≪ ref ∧
      ∀ᵐ x ∂ref, measureDensity μ.toHKMeasure ref x ≤ (b : ℝ) := by
  refine ⟨hdom.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left b), ?_⟩
  let ν := μ.toProbabilityMeasure.toMeasure
  have hRN : ν.rnDeriv ref ≤ᵐ[ref] fun _ ↦ (b : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv ref)
    intro s hs _
    simpa only [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] using (Measure.setLIntegral_rnDeriv_le
        (μ := ν) (ν := ref) s).trans (hdom s)
  filter_upwards [hRN] with x hx
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hx

/-- Converse domination under `[SigmaFinite ref]`: absolute continuity and an a.e. density
cap `≤ b` imply `μ ≤ b • ref`. -/
theorem shk_le_smul_of_ac_and_density_le (ref : Measure X) [SigmaFinite ref]
    {μ : SHKMeasure X} (hac : μ.toProbabilityMeasure.toMeasure ≪ ref) {b : ℝ≥0}
    (hcap : ∀ᵐ x ∂ref, measureDensity μ.toHKMeasure ref x ≤ (b : ℝ)) :
    μ.toProbabilityMeasure.toMeasure ≤ b • ref := by
  have hac' : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ ref := hac
  have hμ := measureDensity_decomposition μ.toHKMeasure ref
  rw [Measure.singularPart_eq_zero_of_ac hac', zero_add] at hμ
  have hb : b • ref = ref.withDensity (fun _ ↦ (b : ℝ≥0∞)) := (withDensity_const _).symm
  change μ.toHKMeasure.toFiniteMeasure.toMeasure ≤ b • ref
  rw [hb, hμ]
  apply withDensity_mono
  filter_upwards [hcap] with x hx
  simpa only [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx

end EVIPaper.Sec8
