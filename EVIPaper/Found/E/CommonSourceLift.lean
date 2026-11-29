module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CommonSourceGluing
public import EVIPaper.Found.E.LETConeDilation
public import EVIPaper.Found.M.HomogeneousCalculus
public import EVIPaper.Found.G.Geometry
public import EVIPaper.Found.G.PhysicalScaling
import Mathlib.Tactic

/-! codex. A common cone path for each geodesic, including its creation labels. -/

@[expose] public section

namespace EVIPaper
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal

namespace CommonSourceLift
open PhysicalCone

variable {ι E : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace E]

/-- A joint label is either a family over the common source, or a label created
on one specified curve. -/
abbrev Labels (ι E : Type*) := (E × (ι → E)) ⊕ (ι × E)

/-- Complete label law. The disjoint copies keep every zero-source label. -/
noncomputable def law (π : FiniteMeasure (E × (ι → E))) (ν : ι → FiniteMeasure E)
    (q : ι → E → ℝ≥0) : FiniteMeasure (Labels ι E) :=
  ⟨π.toMeasure.map Sum.inl + ∑ j,
    ((ν j).toMeasure.restrict {y | q j y = 0}).map (fun y ↦ Sum.inr (j, y)), inferInstance⟩

/-- A source label carries every normalized curve. On creation copy j, only curve j moves. -/
noncomputable def path [DecidableEq ι] (q : ι → E → ℝ≥0)
    (P : ι → ℝ → E → PhysicalCone E) (i : ι) (z : Labels ι E) (t : ℝ) : PhysicalCone E :=
  z.elim (fun a ↦ scale (q i (a.2 i) : ℝ)⁻¹ (P i t (a.2 i)))
    (fun a ↦ if a.1 = i then P i t a.2 else apex)

omit [Fintype ι] in
theorem measurable_path [MeasurableSingletonClass ι] [DecidableEq ι]
    (q : ι → E → ℝ≥0) (P : ι → ℝ → E → PhysicalCone E) (i : ι) (t : ℝ)
    (hq : Measurable (q i)) (hP : Measurable (P i t)) :
    Measurable (fun z ↦ path q P i z t) := by
  let hlabel : Measurable (fun z : E × (ι → E) ↦ z.2 i) := (measurable_pi_apply i).comp measurable_snd
  apply Measurable.sumElim
  · exact measurable_scale_chart.comp ((((measurable_subtype_coe.comp hq).comp hlabel).inv).prodMk (hP.comp hlabel))
  · apply Measurable.ite _ (hP.comp measurable_snd) measurable_const
    exact measurable_fst (MeasurableSet.singleton i)

/-- Every two-time nonnegative observable homogeneous of degree two has its exact
original integral, for each curve separately, on the complete joint lift. -/
theorem lintegral_homogeneous_pair [MeasurableSingletonClass ι] [DecidableEq ι]
    {μ : FiniteMeasure E} {ν : ι → FiniteMeasure E} {T : ι → E → E} {q : ι → E → ℝ≥0}
    {π : FiniteMeasure (E × (ι → E))} (h : FinitePlan.IsWeightedSourceGluing μ ν T q π)
    (P : ι → ℝ → E → PhysicalCone E) (i : ι) (a b : ℝ) (hq : Measurable (q i))
    (ha : Measurable (P i a)) (hb : Measurable (P i b))
    (H : PhysicalCone E × PhysicalCone E → ℝ≥0∞) (hH : Measurable H)
    (hscale : ∀ r : ℝ, 0 ≤ r → ∀ p q, H (scale r p, scale r q) = ENNReal.ofReal (r ^ 2) * H (p, q)) :
    (∫⁻ z, H (path q P i z a, path q P i z b) ∂(law π ν q).toMeasure) =
      ∫⁻ y, H (P i a y, P i b y) ∂(ν i).toMeasure := by
  classical
  let F y := H (P i a y, P i b y)
  let G z := H (path q P i z a, path q P i z b)
  have hF : Measurable F := hH.comp (ha.prodMk hb)
  have hG : Measurable G := hH.comp ((measurable_path q P i a hq ha).prodMk (measurable_path q P i b hq hb))
  have hApex : H (apex, apex) = 0 := by simpa using hscale 0 le_rfl apex apex
  have hmain : (∫⁻ z, G z ∂π.toMeasure.map Sum.inl) =
      ∫⁻ z, ((q i (z.2 i) : ℝ≥0∞) ^ 2)⁻¹ * F (z.2 i) ∂π.toMeasure := by
    rw [lintegral_map hG measurable_inl]
    apply lintegral_congr_ae
    filter_upwards [h.ae_support] with z hz
    have hp : 0 < (q i (z.2 i) : ℝ) := by exact_mod_cast (hz i).1
    change H (scale _ _, scale _ _) = _
    rw [hscale _ (inv_nonneg.mpr hp.le), inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hp),
      ENNReal.ofReal_pow hp.le, ENNReal.ofReal_coe_nnreal]
  have hrest (j : ι) : (∫⁻ z, G z ∂((ν j).toMeasure.restrict {y | q j y = 0}).map
      (fun y ↦ Sum.inr (j, y))) = if j = i then ∫⁻ y in {y | q i y = 0}, F y ∂(ν i).toMeasure else 0 := by
    have htag : Measurable (fun y : E ↦ (Sum.inr (j, y) : Labels ι E)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hG htag]
    by_cases hji : j = i
    · subst j
      simp [G, F, path]
    · simp [G, path, hji, hApex]
  change (∫⁻ z, G z ∂(π.toMeasure.map Sum.inl + ∑ j, _)) = _
  rw [lintegral_add_measure, lintegral_finsetSum_measure, hmain]
  simp_rw [hrest]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    h.lintegral_deweight_add_creation i hq hF

/-- Complete label paths are geodesics with one common origin. Only one curve can
move on any creation fibre and all its other curves are identically the apex. -/
theorem ae_law_paths [MeasurableSingletonClass ι] [DecidableEq ι]
    [MetricSpace E] (π : FiniteMeasure (E × (ι → E))) (ν : ι → FiniteMeasure E)
    (q : ι → E → ℝ≥0) (P : ι → ℝ → E → PhysicalCone E) (T : ι → E → E)
    (hq : ∀ i, Measurable (q i)) (hstart : ∀ i y, P i 0 y = scale (q i y : ℝ) (unitLift (T i y)))
    (hraw : ∀ i, ∀ᵐ y ∂(ν i).toMeasure, Sec2.IsGeodesic (fun t ↦ P i t y))
    (hcommon : ∀ᵐ z ∂π.toMeasure, ∀ i, Sec2.IsGeodesic (fun t ↦ scale (q i (z.2 i) : ℝ)⁻¹ (P i t (z.2 i))) ∧
      scale (q i (z.2 i) : ℝ)⁻¹ (P i 0 (z.2 i)) = unitLift z.1) :
    ∀ᵐ z ∂(law π ν q).toMeasure, (∀ i, Sec2.IsGeodesic (path q P i z)) ∧
      ((∃ x, ∀ i, path q P i z 0 = unitLift x) ∨
        (∃ j, (∀ i, path q P i z 0 = apex) ∧ ∀ i, i ≠ j → ∀ t, path q P i z t = apex)) := by
  classical
  let Good (z : Labels ι E) := (∀ i, Sec2.IsGeodesic (path q P i z)) ∧
    ((∃ x, ∀ i, path q P i z 0 = unitLift x) ∨
      (∃ j, (∀ i, path q P i z 0 = apex) ∧ ∀ i, i ≠ j → ∀ t, path q P i z t = apex))
  change ∀ᵐ z ∂(π.toMeasure.map Sum.inl + ∑ j, _), Good z
  rw [ae_add_measure_iff, ae_finsetSum_measure_iff]
  have hl : MeasurableEmbedding (Sum.inl : E × (ι → E) → Labels ι E) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩
  have hr : MeasurableEmbedding (Sum.inr : ι × E → Labels ι E) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩
  refine ⟨hl.ae_map_iff.mpr (hcommon.mono fun z hz ↦
    ⟨fun i ↦ (hz i).1, Or.inl ⟨z.1, fun i ↦ (hz i).2⟩⟩), ?_⟩
  intro j _
  apply (hr.comp (measurableEmbedding_prodMk_left j)).ae_map_iff.mpr
  apply (ae_restrict_iff' (measurableSet_eq_fun (hq j) measurable_const)).mpr
  filter_upwards [hraw j] with y hy
  intro hzero
  change q j y = 0 at hzero
  have hzero' : P j 0 y = apex := by simp [hstart, hzero]
  refine ⟨fun i ↦ ?_, Or.inr ⟨j, fun i ↦ ?_, fun i hi t ↦ ?_⟩⟩
  · change Sec2.IsGeodesic (fun t ↦ if j = i then P i t y else apex)
    by_cases hi : j = i
    · subst i
      simpa using hy
    · simpa [hi] using Sec2.isGeodesic_const (apex : PhysicalCone E)
  · by_cases hi : j = i
    · subst i
      simpa [path] using hzero'
    · simp [path, hi]
  · simp [path, Ne.symm hi]

end CommonSourceLift

end EVIPaper
