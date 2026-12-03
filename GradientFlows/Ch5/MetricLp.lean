module

public import GradientFlows.Ch5.UnifIntegrable
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Metric-valued Lᵖ spaces

AGS, *Gradient Flows*, second edition, §5.4, p. 125, (5.4.3)–(5.4.5).
The Kuratowski isometry realizes the almost-everywhere quotient inside an ordinary
Banach-valued Lᵖ space.

Author: codex
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace lp
open scoped ENNReal NNReal

noncomputable section

namespace GradientFlows

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [SeparableSpace Y]
  {p : ℝ≥0∞} {μ : Measure X}

/-- A metric-valued map is in Lᵖ if its isometric image is in the usual Lᵖ class. -/
def MemMetricLp (f : X → Y) (p : ℝ≥0∞) (μ : Measure X) : Prop :=
  MemLp (fun x => kuratowskiEmbedding Y (f x)) p μ

/-- The Lᵖ space of maps into a separable metric target, modulo almost-everywhere equality. -/
abbrev MetricLp (Y : Type*) [MetricSpace Y] [SeparableSpace Y] (p : ℝ≥0∞) (μ : Measure X) :=
  {f : Lp (ℓ^∞(ℕ, ℝ)) p μ // ∀ᵐ x ∂μ, f x ∈ range (kuratowskiEmbedding Y)}

/-- An integrable metric-valued map gives an element of the a.e. quotient. -/
def MemMetricLp.toMetricLp {f : X → Y} (hf : MemMetricLp f p μ) : MetricLp Y p μ :=
  ⟨MemLp.toLp _ hf, hf.coeFn_toLp.mono fun x hx => ⟨f x, hx.symm⟩⟩

/-- The isometric image of a representative agrees a.e. with its Lᵖ representative. -/
theorem MemMetricLp.coeFn_toMetricLp {f : X → Y} (hf : MemMetricLp f p μ) :
    (fun x => hf.toMetricLp.val x) =ᵐ[μ] fun x => kuratowskiEmbedding Y (f x) :=
  MemLp.coeFn_toLp hf

/-- Every element of metric-valued Lᵖ has a metric-valued representative. -/
theorem MetricLp.exists_representative [Nonempty Y] (F : MetricLp Y p μ) :
    ∃ (f : X → Y) (hf : MemMetricLp f p μ), hf.toMetricLp = F := by
  let e := kuratowskiEmbedding Y
  let f (x : X) := Function.invFun e (F.val x)
  have he : (fun x => e (f x)) =ᵐ[μ] F.val :=
    F.property.mono fun _ hx => Function.invFun_eq hx
  have hf : MemMetricLp f p μ := (Lp.memLp F.val).ae_eq he.symm
  exact ⟨f, hf, Subtype.ext (Lp.ext (hf.coeFn_toMetricLp.trans he))⟩

theorem MemMetricLp.aestronglyMeasurable {f : X → Y} (hf : MemMetricLp f p μ) :
    AEStronglyMeasurable f μ :=
  (kuratowskiEmbedding.isometry Y).isUniformEmbedding.isEmbedding.aestronglyMeasurable_comp_iff.mp
    (MemLp.aestronglyMeasurable hf)

/-- **AGS (5.4.3).** Any base point tests the same Lᵖ condition on a finite measure space. -/
theorem memMetricLp_iff_dist [IsFiniteMeasure μ] {f : X → Y} (y : Y) :
    MemMetricLp f p μ ↔ AEStronglyMeasurable f μ ∧ MemLp (fun x => dist (f x) y) p μ := by
  let e := kuratowskiEmbedding Y
  have he := kuratowskiEmbedding.isometry Y
  have hnorm (x : X) : ‖e (f x) - e y‖ = dist (f x) y := by
    rw [← dist_eq_norm]; exact he.dist_eq ..
  constructor
  · intro hf
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    change MemLp (fun x => e (f x)) p μ at hf
    simpa only [Pi.sub_apply, hnorm] using (hf.sub (memLp_const (e y))).norm
  · rintro ⟨hf, hd⟩
    have hdiff : MemLp (fun x => e (f x) - e y) p μ := by
      apply (memLp_norm_iff ((he.continuous.comp_aestronglyMeasurable hf).sub aestronglyMeasurable_const)).1
      change MemLp (fun x => ‖e (f x) - e y‖) p μ
      simpa only [hnorm] using hd
    change MemLp (fun x => e (f x)) p μ
    convert hdiff.add (memLp_const (e y) (p := p) (μ := μ)) using 1
    funext x
    simp

/-- **AGS (5.4.4).** The Lᵖ distance is the scalar Lᵖ norm of the pointwise distance. -/
theorem MemMetricLp.edist_toMetricLp [Fact (1 ≤ p)] {f g : X → Y}
    (hf : MemMetricLp f p μ) (hg : MemMetricLp g p μ) :
    edist hf.toMetricLp hg.toMetricLp = eLpNorm (fun x => dist (f x) (g x)) p μ := by
  change edist (MemLp.toLp _ hf) (MemLp.toLp _ hg) = _
  refine (Lp.edist_toLp_toLp _ _ hf hg).trans ?_
  apply eLpNorm_congr_norm_ae ((MemLp.aestronglyMeasurable hf).sub (MemLp.aestronglyMeasurable hg))
    (hf.aestronglyMeasurable.dist hg.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.sub_apply, Real.norm_of_nonneg dist_nonneg, ← dist_eq_norm,
    (kuratowskiEmbedding.isometry Y).dist_eq]

private theorem isClosed_metricLp [Fact (1 ≤ p)] [CompleteSpace Y] :
    IsClosed {f : Lp (ℓ^∞(ℕ, ℝ)) p μ | ∀ᵐ x ∂μ, f x ∈ range (kuratowskiEmbedding Y)} := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp huf).exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ n : ℕ, u (k n) x ∈ range (kuratowskiEmbedding Y) :=
    ae_all_iff.2 (fun n => hu (k n))
  filter_upwards [hmem, hk] with x hx hlim
  exact (kuratowskiEmbedding.isometry Y).isClosedEmbedding.isClosed_range.mem_of_tendsto
    hlim (Eventually.of_forall hx)

instance [Fact (1 ≤ p)] [CompleteSpace Y] : CompleteSpace (MetricLp Y p μ) :=
  (isClosed_metricLp (p := p) (μ := μ) (Y := Y)).isComplete.completeSpace_coe

private theorem isometry_Lp_const [IsProbabilityMeasure μ] [hp : Fact (1 ≤ p)] :
    Isometry (Lp.const p μ : ℓ^∞(ℕ, ℝ) → Lp (ℓ^∞(ℕ, ℝ)) p μ) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, ← map_sub, Lp.norm_const _ _ _ (zero_lt_one.trans_le hp.out).ne', dist_eq_norm]
  simp

/-- Constant maps embed the metric target isometrically for probability measures. -/
def MetricLp.const [IsProbabilityMeasure μ] (y : Y) : MetricLp Y p μ :=
  ⟨Lp.const p μ (kuratowskiEmbedding Y y),
    (Lp.coeFn_const p μ _).mono fun _ hx => ⟨y, hx.symm⟩⟩

theorem MetricLp.isometry_const [IsProbabilityMeasure μ] [Fact (1 ≤ p)] :
    Isometry (MetricLp.const (p := p) (μ := μ) : Y → MetricLp Y p μ) :=
  (isometry_Lp_const (p := p) (μ := μ)).comp (kuratowskiEmbedding.isometry Y)

/-- Constant maps form a closed subset even when the target is incomplete. -/
theorem MetricLp.isClosed_range_const [IsProbabilityMeasure μ] [Fact (1 ≤ p)] :
    IsClosed (range (MetricLp.const (p := p) (μ := μ) : Y → MetricLp Y p μ)) := by
  have heq : range (MetricLp.const (p := p) (μ := μ) : Y → MetricLp Y p μ) =
      Subtype.val ⁻¹' range (Lp.const p μ : ℓ^∞(ℕ, ℝ) → Lp (ℓ^∞(ℕ, ℝ)) p μ) := by
    ext f
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨c, hc⟩
      have h := f.property
      rw [← hc] at h
      obtain ⟨y, hy⟩ : c ∈ range (kuratowskiEmbedding Y) := by
        have h' := Lp.coeFn_const p μ c
        obtain ⟨x, hx, hx'⟩ := (h.and h').exists
        change (Lp.const p μ c : Lp _ p μ) x = c at hx'
        rwa [← hx']
      exact ⟨y, Subtype.ext (by change Lp.const p μ _ = _; rw [hy, hc])⟩
  rw [heq]
  exact isometry_Lp_const.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val

/-- **AGS p. 125.** Metric-valued Lᵖ for a probability measure is complete precisely when
its target is complete. -/
theorem metricLp_completeSpace_iff [IsProbabilityMeasure μ] [Fact (1 ≤ p)] :
    CompleteSpace (MetricLp Y p μ) ↔ CompleteSpace Y := by
  constructor
  · intro h
    exact (completeSpace_iff_isComplete_range
      (MetricLp.isometry_const (Y := Y) (μ := μ) (p := p)).isUniformInducing).2
        MetricLp.isClosed_range_const.isComplete
  · intro h
    infer_instance

/-- **AGS (5.4.3).** The p-th moment about any base point characterizes membership. -/
theorem memMetricLp_iff_lintegral_dist_rpow [IsFiniteMeasure μ] {q : ℝ≥0} (hq : 0 < q)
    {f : X → Y} (y : Y) : MemMetricLp f q μ ↔ AEStronglyMeasurable f μ ∧
      (∫⁻ x, ENNReal.ofReal (dist (f x) y ^ (q : ℝ)) ∂μ) < ∞ := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [memMetricLp_iff_dist y]
  apply and_congr_right
  intro hf
  have hm := hf.dist (aestronglyMeasurable_const (b := y))
  rw [show (∫⁻ x, ENNReal.ofReal (dist (f x) y ^ (q : ℝ)) ∂μ) =
        eLpNorm (fun x => dist (f x) y) q μ ^ (q : ℝ) by
    rw [eLpNorm_nnreal_pow_eq_lintegral hq.ne' hm]; apply lintegral_congr; intro x
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq'.le], ENNReal.rpow_lt_top_iff_of_pos hq']
  rfl

/-- **AGS (5.4.4), integral formula.** Both representatives are evaluated at the same point. -/
theorem MemMetricLp.edist_rpow_toMetricLp {q : ℝ≥0} [h1 : Fact ((1 : ℝ≥0∞) ≤ q)]
    {f g : X → Y} (hf : MemMetricLp f q μ) (hg : MemMetricLp g q μ) :
    edist hf.toMetricLp hg.toMetricLp ^ (q : ℝ) =
      ∫⁻ x, ENNReal.ofReal (dist (f x) (g x) ^ (q : ℝ)) ∂μ := by
  have hq : (0 : ℝ≥0) < q := by exact_mod_cast zero_lt_one.trans_le h1.out
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [hf.edist_toMetricLp hg, eLpNorm_nnreal_pow_eq_lintegral hq.ne'
    (hf.aestronglyMeasurable.dist hg.aestronglyMeasurable)]
  apply lintegral_congr
  intro x
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq'.le]

/-- The metric distance in the usual real-valued integral form. -/
theorem MemMetricLp.dist_toMetricLp {q : ℝ≥0} [h1 : Fact ((1 : ℝ≥0∞) ≤ q)]
    {f g : X → Y} (hf : MemMetricLp f q μ) (hg : MemMetricLp g q μ) :
    dist hf.toMetricLp hg.toMetricLp =
      (∫⁻ x, ENNReal.ofReal (dist (f x) (g x) ^ (q : ℝ)) ∂μ).toReal ^ (1 / (q : ℝ)) := by
  have hq : (0 : ℝ≥0) < q := by exact_mod_cast zero_lt_one.trans_le h1.out
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [← hf.edist_rpow_toMetricLp hg, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq'.ne', ENNReal.rpow_one, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Convergence in metric Lᵖ can be tested on representatives by their pointwise distances. -/
theorem tendsto_toMetricLp_iff {ι : Type*} {l : Filter ι} [Fact (1 ≤ p)]
    {f : ι → X → Y} {r : X → Y} (hf : ∀ i, MemMetricLp (f i) p μ) (hr : MemMetricLp r p μ) :
    Tendsto (fun i => (hf i).toMetricLp) l (𝓝 hr.toMetricLp) ↔
      Tendsto (fun i => eLpNorm (fun x => dist (f i x) (r x)) p μ) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp only [MemMetricLp.edist_toMetricLp]

theorem MemMetricLp.toMetricLp_eq_iff {f g : X → Y} (hf : MemMetricLp f p μ) (hg : MemMetricLp g p μ) :
    hf.toMetricLp = hg.toMetricLp ↔ f =ᵐ[μ] g := by
  constructor
  · intro h
    have heq : (fun x => hf.toMetricLp.val x) =ᵐ[μ] fun x => hg.toMetricLp.val x := by rw [h]
    exact ((hf.coeFn_toMetricLp.symm.trans heq).trans hg.coeFn_toMetricLp).mono fun _ he =>
      (kuratowskiEmbedding.isometry Y).injective he
  · intro h
    apply Subtype.ext
    apply Lp.ext
    exact (hf.coeFn_toMetricLp.trans (h.fun_comp (kuratowskiEmbedding Y))).trans hg.coeFn_toMetricLp.symm

/-- For normed targets, the metric-valued and usual Lᵖ integrability conditions agree. -/
theorem memMetricLp_iff_memLp {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
    [IsFiniteMeasure μ] {f : X → E} : MemMetricLp f p μ ↔ MemLp f p μ := by
  rw [memMetricLp_iff_dist (0 : E)]
  simp only [dist_zero_right]
  exact ⟨fun ⟨hf, hnorm⟩ => (memLp_norm_iff hf).mp hnorm,
    fun hf => ⟨hf.aestronglyMeasurable, hf.norm⟩⟩

/-- **AGS (5.4.5).** For normed targets the usual Lᵖ space and the metric-valued construction
are canonically isometric. -/
noncomputable def lpIsometryEquivMetricLp (E : Type*) [NormedAddCommGroup E] [SeparableSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp E p μ ≃ᵢ MetricLp E p μ := by
  let j (F : Lp E p μ) := (memMetricLp_iff_memLp.2 (Lp.memLp F)).toMetricLp
  have hj : Isometry j := by
    intro F G
    rw [show edist (j F) (j G) = _ from MemMetricLp.edist_toMetricLp _ _, Lp.edist_def]
    refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable F).dist (Lp.aestronglyMeasurable G))
      ((Lp.aestronglyMeasurable F).sub (Lp.aestronglyMeasurable G)) ?_
    exact Eventually.of_forall fun x => by simp [dist_eq_norm]
  have hs : Function.Surjective j := by
    intro F
    obtain ⟨f, hf, rfl⟩ := F.exists_representative
    let hfn := memMetricLp_iff_memLp.1 hf
    exact ⟨hfn.toLp f, (MemMetricLp.toMetricLp_eq_iff _ _).2 hfn.coeFn_toLp⟩
  exact { toEquiv := Equiv.ofBijective j ⟨hj.injective, hs⟩, isometry_toFun := hj }

/-- **AGS (5.4.5).** The p-th power of the usual Lᵖ norm is the p-th moment of the norm. -/
theorem enorm_toLp_rpow_eq_lintegral {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0}
    (hq : 0 < q) {f : X → E} (hf : MemLp f q μ) :
    ‖hf.toLp f‖ₑ ^ (q : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (q : ℝ) ∂μ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_nnreal_pow_eq_lintegral hq.ne' hf.aestronglyMeasurable]

/-- **AGS (5.4.6).** Every scalar inner product commutes with the Bochner integral. -/
theorem integral_inner_left_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : X → H} (hf : Integrable f μ) (y : H) :
    ∫ x, inner ℝ y (f x) ∂μ = inner ℝ y (∫ x, f x ∂μ) := integral_inner hf y

private theorem exists_affine_minorant_of_closed_epigraph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hnb : ∀ x, φ x ≠ ⊥) (hx : ∃ x, φ x ≠ ⊤)
    (hc : Convex ℝ {z : E × ℝ | φ z.1 ≤ (z.2 : EReal)})
    (hclosed : IsClosed {z : E × ℝ | φ z.1 ≤ (z.2 : EReal)}) :
    ∃ (L : E × ℝ →L[ℝ] ℝ) (b d : ℝ), 0 < d ∧ ∀ x, (((b - L (x, 0)) / d : ℝ) : EReal) ≤ φ x := by
  obtain ⟨x₀, hx₀⟩ := hx
  let a := (φ x₀).toReal
  have ha : (a : EReal) = φ x₀ := EReal.coe_toReal hx₀ (hnb _)
  have hnot : (x₀, a - 1) ∉ {z : E × ℝ | φ z.1 ≤ (z.2 : EReal)} := by
    change ¬ φ x₀ ≤ ((a - 1 : ℝ) : EReal)
    rw [← ha, EReal.coe_le_coe_iff]; linarith
  obtain ⟨L, b, hb, hsep⟩ := geometric_hahn_banach_point_closed hc hclosed hnot
  let d := L (0, 1)
  have hsplit (x : E) (t : ℝ) : L (x, t) = L (x, 0) + t * d := by
    have heq : (x, t) = (x, 0) + t • ((0, 1) : E × ℝ) := by ext <;> simp
    rw [heq, map_add, map_smul]; rfl
  have hpos : 0 < d := by
    have hs := hsep (x₀, a) (show φ x₀ ≤ (a : EReal) from ha.ge)
    rw [hsplit] at hb hs
    nlinarith
  refine ⟨L, b, d, hpos, fun x => ?_⟩
  rcases eq_or_ne (φ x) ⊤ with ht | ht
  · rw [ht]; exact le_top
  · have hh := EReal.coe_toReal ht (hnb x)
    have hs := hsep (x, (φ x).toReal) (show φ x ≤ ((φ x).toReal : EReal) from hh.ge)
    rw [hsplit] at hs
    rw [← hh, EReal.coe_le_coe_iff, div_le_iff₀ hpos]
    linarith

/-- **AGS (5.4.7), extended-valued Jensen inequality.** Convexity is expressed by the real
 epigraph. The integrable lower bound is derived from propriety and lower semicontinuity. -/
theorem jensen_erealIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] {φ : E → EReal}
    (hnb : ∀ x, φ x ≠ ⊥) (hproper : ∃ x, φ x ≠ ⊤)
    (hc : Convex ℝ {z : E × ℝ | φ z.1 ≤ (z.2 : EReal)}) (hls : LowerSemicontinuous φ)
    {f : X → E} (hf : Integrable f μ) :
    φ (∫ x, f x ∂μ) ≤ erealIntegral μ (fun x => φ (f x)) := by
  borelize E
  have hclosed : IsClosed {z : E × ℝ | φ z.1 ≤ (z.2 : EReal)} :=
    hls.isClosed_epigraph.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  obtain ⟨L, b, d, hd, hlow⟩ := exists_affine_minorant_of_closed_epigraph hnb hproper hc hclosed
  let lower (x : X) := (b - L (f x, 0)) / d
  have hInt : Integrable lower μ :=
    ((integrable_const b).sub (L.integrable_comp (hf.prodMk (integrable_const 0)))).div_const _
  let F (x : X) := φ (f x)
  have hF : AEMeasurable F μ := hls.measurable.comp_aemeasurable hf.aemeasurable
  have hneg : (∫⁻ x, (-F x).toENNReal ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hInt.2.ne (lintegral_mono fun x => by
      calc (-F x).toENNReal ≤ (-((lower x : ℝ) : EReal)).toENNReal :=
              EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hlow (f x)))
        _ = ENNReal.ofReal (-lower x) := by simp
        _ ≤ ‖lower x‖ₑ := by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
  by_cases hpos : (∫⁻ x, (F x).toENNReal ∂μ) = ∞
  · change φ _ ≤ ((∫⁻ x, (F x).toENNReal ∂μ : ℝ≥0∞) : EReal) - _
    rw [hpos, EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg)]
    exact le_top
  have hfae : ∀ᵐ x ∂μ, ((F x).toReal : EReal) = F x :=
    (ae_lt_top' hF.ereal_toENNReal hpos).mono fun x hx =>
      EReal.coe_toReal (EReal.toENNReal_ne_top_iff.1 hx.ne) (hnb (f x))
  have hpreal := integrable_toReal_of_lintegral_ne_top hF.ereal_toENNReal hpos
  have hnreal := integrable_toReal_of_lintegral_ne_top hF.neg.ereal_toENNReal hneg
  have hreal : Integrable (fun x => (F x).toReal) μ := (hpreal.sub hnreal).congr (by
    filter_upwards [hfae] with x hx
    change (F x).toENNReal.toReal - (-F x).toENNReal.toReal = (F x).toReal
    conv_lhs => rw [← hx]
    simp [ENNReal.toReal_ofReal', max_def]
    split_ifs <;> linarith)
  have heq : erealIntegral μ F = erealIntegral μ (fun x => ((F x).toReal : EReal)) := by
    unfold erealIntegral
    congr 2
    · apply lintegral_congr_ae
      filter_upwards [hfae] with x hx using (congrArg EReal.toENNReal hx).symm
    · apply lintegral_congr_ae
      filter_upwards [hfae] with x hx using (congrArg (fun a : EReal => (-a).toENNReal) hx).symm
  change φ _ ≤ erealIntegral μ F
  rw [heq, erealIntegral_coe hreal]
  have hmem := hc.integral_mem hclosed (f := fun x => (f x, (F x).toReal))
    (hfae.mono fun _ hx => hx.ge) (hf.prodMk hreal)
  rw [integral_pair hf hreal] at hmem
  exact hmem

end GradientFlows
