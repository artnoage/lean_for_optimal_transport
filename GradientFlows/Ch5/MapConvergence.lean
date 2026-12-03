module

public import GradientFlows.Ch5.Plans
public import GradientFlows.Ch5.MetricLp
public import GradientFlows.Ch5.UnifIntegrable
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Convergence of graph plans

AGS, *Gradient Flows*, second edition, §5.4, pp. 124–126.

Author: codex
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GradientFlows

/-- **AGS (5.4.1).** Measurability and a.e. measurability can both be checked coordinatewise on countable products. -/
theorem measurable_and_aemeasurable_pi_iff {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] (μ : Measure X) (r : X → ∀ i, Y i) :
    (Measurable r ↔ ∀ i, Measurable (fun x => r x i)) ∧
    (AEMeasurable r μ ↔ ∀ i, AEMeasurable (fun x => r x i) μ) :=
  ⟨measurable_pi_iff, aemeasurable_pi_iff⟩

/-- **AGS (5.4.2).** Convergence in measure in the strict-threshold formulation. -/
theorem tendstoInMeasure_iff_measure_dist_gt {X Y ι : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] {μ : Measure X} {r : ι → X → Y} {s : X → Y} {l : Filter ι} :
    TendstoInMeasure μ r l s ↔
    ∀ ε > (0 : ℝ), Tendsto (fun n => μ {x | ε < dist (r n x) (s x)}) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  constructor <;> intro h ε hε
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) (fun n => measure_mono (fun x hx => (show ε < dist (r n x) (s x) from hx).le))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ => zero_le) (fun _ => measure_mono (fun _ hx => (half_lt_self hε).trans_le hx))

private theorem measure_dist_ge_triangle {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    (μ : Measure X) (f g h : X → Y) (ε : ℝ) :
    μ {x | ε ≤ dist (f x) (h x)} ≤
      μ {x | ε / 2 ≤ dist (f x) (g x)} + μ {x | ε / 2 ≤ dist (g x) (h x)} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  change ε ≤ dist (f x) (h x) at hx
  change ε / 2 ≤ dist (f x) (g x) ∨ ε / 2 ≤ dist (g x) (h x)
  by_contra! hbad
  linarith [dist_triangle (f x) (g x) (h x)]

/-- In a normed vector target, bounded continuous functions approximate strongly measurable
maps in measure, including maps which have no finite first moment. -/
private theorem exists_continuous_approx_measure {X E : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : StronglyMeasurable f) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : X →ᵇ E, μ {x | ε ≤ dist (f x) (g x)} ≤ δ := by
  have hs : TendstoInMeasure μ (fun k x => (hf.approx k) x) atTop f :=
    tendstoInMeasure_of_tendsto_ae (fun k => (hf.approx k).aestronglyMeasurable)
      (Eventually.of_forall hf.tendsto_approx)
  have hε' : 0 < ε / 2 := half_pos hε
  have hδ' : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1
    (tendstoInMeasure_iff_dist.1 hs (ε / 2) hε') (δ / 2) hδ').exists
  let t := ENNReal.ofReal (ε / 2)
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.2 hε').ne'
  have hInt : Integrable (hf.approx k) μ :=
    memLp_one_iff_integrable.1 ((hf.approx k).memLp_top μ |>.mono_exponent le_top)
  obtain ⟨g, hg, hgInt⟩ := hInt.exists_boundedContinuous_lintegral_sub_le
    (mul_ne_zero hδ'.ne' ht)
  refine ⟨g, (measure_dist_ge_triangle μ f (hf.approx k) g ε).trans ?_⟩
  rw [← ENNReal.add_halves δ]
  refine add_le_add (by simpa only [dist_comm] using hk) ?_
  have hmark := meas_ge_le_lintegral_div (μ := μ) (f := fun x => ‖hf.approx k x - g x‖ₑ)
    (hInt.sub hgInt).aestronglyMeasurable.enorm ht ENNReal.ofReal_ne_top
  have hset : {x | ε / 2 ≤ dist (hf.approx k x) (g x)} =
      {x | t ≤ ‖hf.approx k x - g x‖ₑ} := by
    ext x
    simp only [mem_ofPred_eq, t, ← edist_eq_enorm_sub, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist _ _)]
  rw [hset]
  exact hmark.trans ((ENNReal.div_le_div_right hg t).trans_eq
    (ENNReal.mul_div_cancel_right ht ENNReal.ofReal_ne_top))

/-- **AGS Lemma 5.4.1.** With fixed first marginal, narrow convergence to a graph plan
is equivalent to convergence in measure of its defining maps. -/
theorem tendsto_graphPlan_iff_tendstoInMeasure {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SeparableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
    (μ : ProbabilityMeasure X) {f : ℕ → X → Y} {r : X → Y}
    (hf : ∀ n, Measurable (f n)) (hr : Measurable r) :
    Tendsto (fun n => graphPlan μ (f n)) atTop (𝓝 (graphPlan μ r)) ↔
      TendstoInMeasure (μ : Measure X) f atTop r := by
  constructor
  · intro hnarrow
    unfold graphPlan at hnarrow
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply ENNReal.tendsto_nhds_zero.2
    intro δ hδ
    obtain ⟨θ, hθ, hθδ⟩ := exists_between (ENNReal.half_pos hδ.ne')
    let e := kuratowskiEmbedding Y
    have he := kuratowskiEmbedding.isometry Y
    obtain ⟨g, hg⟩ := exists_continuous_approx_measure (μ : Measure X)
      (he.continuous.comp_stronglyMeasurable hr.stronglyMeasurable) (half_pos hε) hθ
    let F : Set (X × Y) := {z | ε / 2 ≤ dist (e z.2) (g z.1)}
    have hF : IsClosed F := isClosed_le continuous_const
      ((he.continuous.comp continuous_snd).dist (g.continuous.comp continuous_fst))
    have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hnarrow hF
    rw [ProbabilityMeasure.map_apply' μ (f := fun x => (x, r x))
      (measurable_id.prodMk hr).aemeasurable hF.measurableSet] at hl
    have hlt : limsup (fun n => ((μ.map (fun x => (x, f n x)) : ProbabilityMeasure (X × Y)) :
        Measure (X × Y)) F) atTop < δ / 2 := hl.trans_lt (hg.trans_lt hθδ)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    rw [ProbabilityMeasure.map_apply' μ (f := fun x => (x, f n x))
      (measurable_id.prodMk (hf n)).aemeasurable hF.measurableSet] at hn
    have htri := measure_dist_ge_triangle (μ : Measure X) (fun x => e (f n x)) g
      (fun x => e (r x)) ε
    simp only [e, he.dist_eq] at htri
    refine htri.trans ((add_le_add hn.le ?_).trans_eq (ENNReal.add_halves δ))
    exact (by simpa only [dist_comm] using hg : (μ : Measure X) _ ≤ θ) |>.trans hθδ.le
  · intro h
    have hpair : TendstoInMeasure (μ : Measure X) (fun n x => (x, f n x)) atTop
        (fun x => (x, r x)) := by
      intro ε hε
      simpa only [Prod.edist_eq, edist_self, zero_le, max_eq_right] using h ε hε
    exact (hpair.tendstoInDistribution (fun n => (measurable_id.prodMk (hf n)).aemeasurable)).tendsto

section Moments

open lp

variable {X Y E : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y] [NormedAddCommGroup E]
  {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0}

private theorem uniformIntegrable_iff_of_tendstoInMeasure {v : ℕ → X → E} {w : X → E}
    (hp : 1 ≤ p) (h : TendstoInMeasure μ v atTop w) :
    UniformIntegrable v (p : ℝ≥0∞) μ ↔ (∀ n, MemLp (v n) p μ) ∧ MemLp w p μ ∧
      Tendsto (fun n => eLpNorm (v n - w) p μ) atTop (𝓝 0) := by
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  let : Fact ((1 : ℝ≥0∞) ≤ p) := ⟨hp'⟩
  constructor
  · intro hUI
    have hw := hUI.memLp_of_tendstoInMeasure h
    exact ⟨hUI.memLp, hw, (tendstoInMeasure_iff_tendsto_Lp_finite hp' ENNReal.coe_ne_top
      hUI.memLp hw).1 ⟨h, hUI.unifIntegrable⟩⟩
  · rintro ⟨hv, hw, hlim⟩
    refine ⟨unifIntegrable_of_tendsto_Lp hp' ENNReal.coe_ne_top hv hw hlim, ?_⟩
    let V (n : ℕ) := (hv n).toLp (v n)
    have hV : Tendsto V atTop (𝓝 (hw.toLp w)) := by
      apply tendsto_iff_edist_tendsto_0.2
      simpa only [V, Lp.edist_toLp_toLp] using hlim
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hV).exists_norm_le
    refine ⟨C.toNNReal, fun n => ?_⟩
    have hn := hC (V n) (mem_range_self n)
    rw [Lp.norm_toLp] at hn
    calc eLpNorm (v n) p μ = ENNReal.ofReal (eLpNorm (v n) p μ).toReal :=
          (ENNReal.ofReal_toReal (hv n).eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hn

omit [IsFiniteMeasure μ] in
private theorem tail_moment_eq {r : X → Y} (hr : Measurable r) (y : Y) (hp : 0 < p) (C : ℝ≥0)
    {e : Y → E} (he : Isometry e) (hey : e y = 0) :
    let g (z : Y) := ENNReal.ofReal (dist z y ^ (p : ℝ))
    (∫⁻ z in {z | ((C ^ (p : ℝ) : ℝ≥0) : ℝ≥0∞) ≤ g z}, g z ∂μ.map r) =
      eLpNorm ({x | C ≤ ‖e (r x)‖₊}.indicator (fun x => e (r x))) p μ ^ (p : ℝ) := by
  intro g
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hnorm (z : Y) : ‖e z‖ₑ = edist z y := by simpa [hey] using he.edist_eq z y
  have hg (z : Y) : g z = ‖e z‖ₑ ^ (p : ℝ) := by
    rw [hnorm, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp'.le]
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hm := he.continuous.comp_stronglyMeasurable hr.stronglyMeasurable
  have hset : r ⁻¹' {z | ((C ^ (p : ℝ) : ℝ≥0) : ℝ≥0∞) ≤ g z} = {x | C ≤ ‖e (r x)‖₊} := by
    ext x
    change ((C ^ (p : ℝ) : ℝ≥0) : ℝ≥0∞) ≤ g (r x) ↔ _
    rw [hg, ENNReal.coe_rpow_of_nonneg _ hp'.le, ENNReal.rpow_le_rpow_iff hp', enorm_eq_nnnorm]
    exact ENNReal.coe_le_coe
  rw [setLIntegral_map (measurableSet_le measurable_const hgm) hgm hr, hset,
    eLpNorm_indicator_eq_eLpNorm_restrict ((measurableSet_le measurable_const hm.nnnorm.measurable).nullMeasurableSet),
    eLpNorm_nnreal_pow_eq_lintegral hp.ne' hm.aestronglyMeasurable]
  exact lintegral_congr fun x => hg (r x)

/-- The uniform tail condition for the image measures is precisely uniform integrability of
an isometric realization that sends the base point to zero. -/
private theorem hasUnifIntegrableMoments_iff {r : ℕ → X → Y} (hr : ∀ n, Measurable (r n))
    (y : Y) (hp : 1 ≤ p) {e : Y → E} (he : Isometry e) (hey : e y = 0) :
    HasUnifIntegrableMoments (p : ℝ) y (range (fun n => μ.map (r n))) ↔
      UniformIntegrable (fun n x => e (r n x)) (p : ℝ≥0∞) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  constructor
  · intro h
    refine uniformIntegrable_of hp1 ENNReal.coe_ne_top
      (fun n => (he.continuous.comp_stronglyMeasurable (hr n).stronglyMeasurable).aestronglyMeasurable) ?_
    intro ε hε
    obtain ⟨k, hk⟩ := h (ε ^ (p : ℝ)) (ENNReal.rpow_pos_of_nonneg hε hp'.le)
    let C : ℝ≥0 := k ^ (1 / (p : ℝ))
    have hC : C ^ (p : ℝ) = k := NNReal.rpow_self_rpow_inv hp'.ne' k
    refine ⟨C, fun n => (ENNReal.rpow_le_rpow_iff hp').1 ?_⟩
    rw [← tail_moment_eq (hr n) y hp0 C he hey, hC]
    exact hk (μ.map (r n)) (mem_range_self n)
  · intro h ε hε
    obtain ⟨C, hC⟩ := h.spec (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
      (ENNReal.rpow_pos_of_nonneg hε (one_div_nonneg.2 hp'.le))
    refine ⟨C ^ (p : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [tail_moment_eq (hr n) y hp0 C he hey]
    calc _ ≤ (ε ^ (1 / (p : ℝ))) ^ (p : ℝ) := ENNReal.rpow_le_rpow (hC n) hp'.le
      _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'.ne', ENNReal.rpow_one]

/-- **AGS Lemma 5.4.1, moment criterion.** Under convergence in measure, the image laws have
uniformly integrable p-moments precisely when the maps belong to Lᵖ and converge there.
No integrability of the individual maps or of the limit is assumed. -/
theorem hasUnifIntegrableMoments_iff_tendsto_metricLp {f : ℕ → X → Y} {r : X → Y}
    (hf : ∀ n, Measurable (f n)) (hr : Measurable r) (y : Y) (hp : 1 ≤ p)
    (h : TendstoInMeasure μ f atTop r) :
    HasUnifIntegrableMoments (p : ℝ) y (range (fun n => μ.map (f n))) ↔
      (∀ n, MemMetricLp (f n) p μ) ∧ MemMetricLp r p μ ∧
      Tendsto (fun n => eLpNorm (fun x => dist (f n x) (r x)) p μ) atTop (𝓝 0) := by
  let e (z : Y) := kuratowskiEmbedding Y z - kuratowskiEmbedding Y y
  have he : Isometry e := fun a b => (edist_sub_right _ _ _).trans ((kuratowskiEmbedding.isometry Y) a b)
  have hey : e y = 0 := sub_self _
  have hv : TendstoInMeasure μ (fun n x => e (f n x)) atTop (fun x => e (r x)) := by
    intro ε hε
    simpa only [he.edist_eq] using h ε hε
  have hm (g : X → Y) : MemLp (fun x => e (g x)) p μ ↔ MemMetricLp g p μ := by
    change MemLp ((fun x => kuratowskiEmbedding Y (g x)) - fun _ => kuratowskiEmbedding Y y) p μ ↔ _
    constructor
    · intro hg
      simpa only [MemMetricLp, sub_add_cancel] using hg.add (memLp_const (kuratowskiEmbedding Y y))
    · intro hg
      exact MemLp.sub hg (memLp_const _)
  rw [hasUnifIntegrableMoments_iff hf y hp he hey, uniformIntegrable_iff_of_tendstoInMeasure hp hv]
  simp only [hm]
  have hnorm (n : ℕ) : eLpNorm ((fun x => e (f n x)) - (fun x => e (r x))) p μ =
      eLpNorm (fun x => dist (f n x) (r x)) p μ := by
    refine eLpNorm_congr_norm_ae
      (((he.continuous.comp_stronglyMeasurable (hf n).stronglyMeasurable).sub
        (he.continuous.comp_stronglyMeasurable hr.stronglyMeasurable)).aestronglyMeasurable)
      (((hf n).dist hr).stronglyMeasurable.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, Real.norm_of_nonneg dist_nonneg, ← dist_eq_norm, he.dist_eq]
  simp only [hnorm]

/-- **AGS (5.4.8).** Strong metric Lᵖ convergence implies convergence of the moments of the
pushforward measures, for every base point. -/
theorem tendsto_lintegral_map_dist_rpow_of_tendsto_metricLp {f : ℕ → X → Y} {r : X → Y}
    (hf : ∀ n, Measurable (f n)) (hr : Measurable r) (y : Y) (hp : 1 ≤ p)
    (hfn : ∀ n, MemMetricLp (f n) p μ) (hrp : MemMetricLp r p μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => dist (f n x) (r x)) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (dist z y ^ (p : ℝ)) ∂μ.map (f n)) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (dist z y ^ (p : ℝ)) ∂μ.map r)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp0
  let : Fact ((1 : ℝ≥0∞) ≤ p) := ⟨by exact_mod_cast hp⟩
  let c : X → Y := fun _ => y
  have hc : MemMetricLp c p μ := memLp_const (kuratowskiEmbedding Y y)
  have hV := (tendsto_toMetricLp_iff hfn hrp).2 hlim
  have heq (g : X → Y) (hg : Measurable g) (hgp : MemMetricLp g p μ) :
      ∫⁻ z, ENNReal.ofReal (dist z y ^ (p : ℝ)) ∂μ.map g = edist hgp.toMetricLp hc.toMetricLp ^ (p : ℝ) := by
    rw [lintegral_map (by fun_prop) hg, MemMetricLp.edist_toMetricLp,
      eLpNorm_nnreal_pow_eq_lintegral hp0.ne' ((hg.dist measurable_const).stronglyMeasurable.aestronglyMeasurable)]
    refine lintegral_congr fun x => ?_
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp'.le]
  simp only [heq _ hr hrp, fun n => heq _ (hf n) (hfn n)]
  exact (hV.edist (tendsto_const_nhds (x := hc.toMetricLp))).ennrpow_const (p : ℝ)

end Moments

end GradientFlows
