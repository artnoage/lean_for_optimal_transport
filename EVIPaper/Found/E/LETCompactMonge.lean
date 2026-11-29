module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxMongeRegular
public import EVIPaper.Found.E.LETTightHopfLax
public import EVIPaper.Found.E.LETTightOptimality
public import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! codex. First-order regularity for the logarithmic transport potential in Lemma 2.7.
A uniform upper bound on the target logarithm keeps its transformed potential below
the terminal ceiling. Rademacher then applies to the time-one backward profile. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Filter MeasureTheory Set
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The time-one backward logarithmic envelope has an a.e. regular domain on its active set. -/
theorem logBackward_exists_regularSet (m : Measure V) [m.IsAddHaarMeasure]
    (g : V → EReal) {C : ℝ} (hg : ∀ y, g y ≤ (C : EReal)) :
    ∃ D : Set V, MeasurableSet D ∧ LogMongeRegularOn (logBackward 1 g) D ∧
      ∀ᵐ x ∂m, ⊥ < logBackward 1 g x → x ∈ D := by
  let f := logBackward 1 g
  let b := fun x ↦ (dualSourcePotential 1 (f x)).toReal
  let a := -((1 - Real.exp (-2 * C)) / 2)
  have ha : 0 < 1 + 2 * 1 * a := by
    dsimp [a]
    linarith [Real.exp_pos (-2 * C)]
  have hterm (y : V) : dualTargetPotential 1 (g y) ≤ -(a : EReal) := by
    have h := strictMono_dualTargetPotential_one.monotone (hg y)
    rw [dualTargetPotential_one_coe] at h
    rw [← EReal.coe_neg]
    simpa only [a, neg_neg] using h
  have hback := lipschitzWith_backwardHopfLax (by norm_num : (0:ℝ) < 1) ha hterm
  have heq := dualSourcePotential_logBackward_one g
  have hlip : LipschitzWith (Real.toNNReal (hopfLaxLambda 1 a / 2)) b := by
    change LipschitzWith _ (fun x ↦ (dualSourcePotential 1 (logBackward 1 g x)).toReal)
    simpa only [← heq] using hback
  have hft (x : V) : f x < ⊤ :=
    (((le_iSup f x).trans (logBackward_extrema_bounds zero_lt_one g).2).trans (iSup_le hg)).trans_lt
      (EReal.coe_lt_top C)
  have inverse (x : V) : stepSourceLog 1 (b x) = f x := by
    apply strictMono_dualSourcePotential_one.injective
    rw [dualSourcePotential_stepSourceLog zero_lt_one (dualSourcePotential_one_admissible (f x)).2]
    apply EReal.coe_toReal
    · exact ((strictMono_dualSourcePotential_one (hft x)).trans_le le_top).ne
    · exact (dualSourcePotential_one_admissible (f x)).1
  refine ⟨{x | DifferentiableAt ℝ b x} ∩ {x | ⊥ < f x},
    (measurableSet_of_differentiableAt ℝ b).inter
      ((lowerSemicontinuous_logBackward 1 g).isOpen_preimage _).measurableSet, ?_, ?_⟩
  · intro x hx
    have hpos : 0 < 1 + 2 * 1 * b x := by
      have hb := (dualSourcePotential_one_admissible (f x)).2
      apply lt_of_le_of_ne hb
      intro hz
      have hp : ¬ 0 < 1 + 2 * 1 * b x := by linarith
      have hbot : stepSourceLog 1 (b x) = ⊥ := by simp only [stepSourceLog, hp, ↓reduceIte]
      exact hx.2.ne (hbot.symm.trans (inverse x))
    obtain ⟨hn, hd⟩ := stepSourceLog_regularAt zero_lt_one hx.1.hasGradientAt hpos
    exact ⟨by simpa only [inverse] using hn,
      by simpa only [inverse] using hd.hasFDerivAt.differentiableAt⟩
  · filter_upwards [hlip.ae_differentiableAt (μ := m)] with x hx
    exact fun h ↦ ⟨hx, h⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Clipping a target logarithm above its essential upper bound preserves duality. -/
private theorem optimal_clip_target {μ ν : FiniteMeasure V} {f g : V → EReal}
    (h : IsBorelOptimalDualPair μ ν 1 f g) {C : ℝ} (hC : ∀ᵐ y ∂ν.toMeasure, g y ≤ (C : EReal)) :
    IsBorelOptimalDualPair μ ν 1 f (fun y ↦ min (g y) (C : EReal)) := by
  have heq : (fun y ↦ min (g y) (C : EReal)) =ᵐ[ν.toMeasure] g :=
    hC.mono fun _ hy ↦ min_eq_left hy
  have hp : (fun y ↦ (dualTargetPotential 1 (min (g y) (C : EReal))).toReal) =ᵐ[ν.toMeasure]
      fun y ↦ (dualTargetPotential 1 (g y)).toReal :=
    heq.mono fun _ hy ↦ congrArg (fun v ↦ (dualTargetPotential 1 v).toReal) hy
  refine ⟨h.measurable_source, h.measurable_target.min measurable_const, h.sourceFactor_lt_top,
    ?_, fun x y hd ↦ (min_le_left _ _).trans (h.admissible x y hd),
    h.sourcePotential_integrable, h.targetPotential_integrable.congr hp.symm, ?_⟩
  · exact (lintegral_congr_ae (heq.mono fun _ hy ↦ congrArg (dualTargetFactor 1) hy)).trans_lt
      h.targetFactor_lt_top
  · rw [integral_congr_ae hp]
    exact h.value_eq

/-- An absolutely continuous source admits a Borel optimal transport-growth pair if
the target has compact support lying strictly within transport distance of the source.
Only first derivatives of a bounded-target envelope are needed. -/
theorem exists_borelOptimalMongePair_of_compactTarget (m : Measure V) [m.IsAddHaarMeasure]
    (μ ν : FiniteMeasure V) (hac : μ.toMeasure ≪ m) (hcompact : IsCompact ν.toMeasure.support)
    (hnear : ν.toMeasure.support ⊆ Metric.thickening (Real.pi / 2) μ.toMeasure.support) :
    ∃ (T : V → V) (q : V → ℝ≥0), Measurable T ∧ Measurable q ∧ IsOptimalMongePair μ ν T q := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair μ ν zero_lt_one
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ ν.toMeasure.support, g y ≤ (C : EReal) := by
    rcases ν.toMeasure.support.eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp [he]⟩
    obtain ⟨y, hy, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hcompact
      (h.semicontinuous.2.upperSemicontinuousOn _)
    obtain ⟨C, hC, _⟩ := EReal.exists_between_coe_real
      ((h.thickening_support_subset_domains zero_lt_one).2 (hnear hy))
    exact ⟨C, fun z hz ↦ (isMaxOn_iff.mp hmax z hz).trans hC.le⟩
  let G := fun y ↦ min (g y) (C : EReal)
  have hsup : ∀ᵐ y ∂ν.toMeasure, y ∈ ν.toMeasure.support := ν.toMeasure.support_mem_ae
  have hclip : IsBorelOptimalDualPair μ ν 1 f G := optimal_clip_target h.toIsBorelOptimalDualPair
    (hsup.mono fun y hy ↦ hC y hy)
  have hop := (hclip.tighten zero_lt_one).toIsBorelOptimalDualPair
  obtain ⟨D, hD, hreg, ha⟩ := logBackward_exists_regularSet m G (C := C) (fun _ ↦ min_le_right _ _)
  have hlift : ∀ᵐ x ∂μ.toMeasure, ⊥ < logBackward 1 G x → x ∈ D :=
    ha.filter_mono hac.ae_le
  have hpos : Metric.thickening (Real.pi / 2) ν.toMeasure.support ⊆
      {x | ⊥ < logBackward 1 G x} := (hop.thickening_support_subset_domains zero_lt_one).1
  have hactive : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D :=
    (ae_restrict_iff' (μ := μ.toMeasure) (p := fun x ↦ x ∈ D)
      (measurableSet_activeSupport μ.toMeasure ν.toMeasure)).2
      (hlift.mono fun _ hx hxA ↦ hx (hpos hxA.2))
  have hfar : ν.toMeasure (farSupport ν μ) = 0 := by
    rw [farSupport, sdiff_eq_empty.mpr hnear, measure_empty]
  exact ⟨_, _, measurable_logMongeTarget 1 _ hD,
    measurable_logMongeGrowth 1 hop.measurable_source hD,
    hop.isOptimalMongePair_logMonge zero_lt_one hD hactive hreg hfar⟩

end EVIPaper.LogEntropyTransport
