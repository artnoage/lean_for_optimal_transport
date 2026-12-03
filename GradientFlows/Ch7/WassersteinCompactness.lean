module

public import GradientFlows.Ch7.WassersteinConvergence

/-!
# Separability and relative compactness in Wasserstein space

AGS, *Gradient Flows*, second edition (2008), Proposition 7.1.5, pp. 154–155. On general
separable metric Radon spaces, the exact family criterion uses narrow relative compactness.
Uniform tightness is equivalent to that condition on Polish spaces. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace GradientFlows

/-- In a metric space, relative compactness can be checked on sequences from the set itself. -/
theorem isCompact_closure_of_subsequence_limits {A : Type*} [MetricSpace A] {K : Set A}
    (hK : ∀ u : ℕ → A, (∀ n, u n ∈ K) →
      ∃ a : A, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 a)) : IsCompact (closure K) := by
  apply IsSeqCompact.isCompact
  intro u hu
  choose v hv hd using fun n ↦ Metric.mem_closure_iff.1 (hu n) ((1/2 : ℝ)^n) (by positivity)
  obtain ⟨a, s, hs, ha⟩ := hK v hv
  have H := squeeze_zero (fun n ↦ dist_nonneg (x := u n) (y := v n)) (fun n ↦ (hd n).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hlim : Tendsto (u ∘ s) atTop (𝓝 a) := ha.congr_dist (by
    simpa only [Function.comp_def, dist_comm] using H.comp hs.tendsto_atTop)
  exact ⟨a, isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n ↦ subset_closure (hv (s n))),
    s, hs, hlim⟩

namespace Wasserstein

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ} [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]

/-- Narrow convergence together with convergence of a single p-moment is equivalent
to convergence in Wasserstein distance. -/
theorem tendsto_iff_narrow_lintegral {u : ℕ → Wasserstein X p} {μ : Wasserstein X p} (o : X) :
    Tendsto u atTop (𝓝 μ) ↔ Tendsto (toProbabilityMeasure ∘ u) atTop (𝓝 μ.toProbabilityMeasure) ∧
      Tendsto (fun n ↦ ∫⁻ x, edist x o ^ p ∂((u n).toProbabilityMeasure : Measure X)) atTop
        (𝓝 (∫⁻ x, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  constructor
  · intro h
    exact ⟨continuous_toProbabilityMeasure.continuousAt.tendsto.comp h,
      (continuous_lintegral_edist_rpow o).continuousAt.tendsto.comp h⟩
  · rintro ⟨h, hmoment⟩
    apply (tendsto_iff_narrow_unifIntegrable o).2 ⟨h, ?_⟩
    apply unifIntegrableWRT_of_limsup_le h ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp0.le))
    · intro n; simpa only [Function.comp_apply, id_eq, ofReal_dist_rpow hp0.le] using lintegral_edist_rpow_lt_top hp.out (u n).hasFiniteMoment o
    · simpa only [Function.comp_apply, id_eq, ofReal_dist_rpow hp0.le] using hmoment.limsup_eq.le
    · simpa only [Function.comp_apply, id_eq, ofReal_dist_rpow hp0.le] using lintegral_edist_rpow_lt_top hp.out μ.hasFiniteMoment o

/-- The probability marginal and one moment give a topological embedding of P_p. -/
theorem isEmbedding_probabilityMeasure_moment (o : X) :
    IsEmbedding (fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure,
      ∫⁻ x, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
  let F := fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure, ∫⁻ x, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X))
  have hF : Continuous F := continuous_toProbabilityMeasure.prodMk (continuous_lintegral_edist_rpow o)
  refine ⟨isInducing_iff_nhds.2 (fun μ ↦ le_antisymm (hF.tendsto μ).le_comap ?_), fun μ ν h ↦ ext' (congrArg Prod.fst h)⟩
  apply tendsto_id'.1
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have H := tendsto_comap_iff.1 hu
  exact (tendsto_iff_narrow_lintegral o).2 ⟨continuous_fst.continuousAt.tendsto.comp H,
    continuous_snd.continuousAt.tendsto.comp H⟩

/-- AGS 7.1.5: the Wasserstein space of a separable metric Radon space is separable. -/
instance : SeparableSpace (Wasserstein X p) := by
  rcases isEmpty_or_nonempty X with h | h
  · let : IsEmpty (Wasserstein X p) := ⟨fun μ ↦ h.false μ.hasFiniteMoment.choose⟩
    infer_instance
  · let := secondCountableTopology_probabilityMeasure (X := X)
    let := (isEmbedding_probabilityMeasure_moment (p := p) h.some).isInducing.secondCountableTopology
    infer_instance

/-- Compact Wasserstein families have uniformly integrable p-moments on every Radon base. -/
theorem hasUnifIntegrableMoments_of_isCompact_closure {K : Set (Wasserstein X p)}
    (hK : IsCompact (closure K)) (o : X) :
    HasUnifIntegrableMoments p o ((fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure : Measure X)) '' K) := by
  let f := fun x ↦ ENNReal.ofReal (dist x o ^ p)
  intro ε hε
  by_contra! h
  have H (n : ℕ) : ∃ μ ∈ K, ε < ∫⁻ x in {x | (n : ℝ≥0∞) ≤ f x}, f x ∂(μ.toProbabilityMeasure : Measure X) := by
    obtain ⟨_, ⟨μ, hμ, rfl⟩, htail⟩ := h n
    exact ⟨μ, hμ, by simpa only [ENNReal.coe_natCast] using htail⟩
  choose u hu hbad using H
  obtain ⟨μ, _, s, hs, hm⟩ := hK.tendsto_subseq fun n ↦ subset_closure (hu n)
  obtain ⟨k, hk⟩ := ((tendsto_iff_narrow_unifIntegrable o).1 hm).2 ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge k
  have hnk : k ≤ (s n : ℝ≥0) := hn.trans (Nat.cast_le.2 (hs.id_le n))
  have htail := hk _ ⟨n, rfl⟩
  have hm := setLIntegral_le_of_le (ν := ((u (s n)).toProbabilityMeasure : Measure X)) (g := f) hnk
  exact (hbad (s n)).not_ge (by simpa only [ENNReal.coe_natCast] using hm.trans htail)

/-- AGS 7.1.5 with the exact general-space family criterion. -/
theorem isCompact_closure_iff_narrow_unifIntegrable {K : Set (Wasserstein X p)} (o : X) :
    IsCompact (closure K) ↔ IsCompact (closure (toProbabilityMeasure '' K)) ∧
      HasUnifIntegrableMoments p o ((fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure : Measure X)) '' K) := by
  constructor
  · intro h
    have hc := h.image continuous_toProbabilityMeasure
    exact ⟨hc.of_isClosed_subset isClosed_closure (closure_minimal (image_mono subset_closure) hc.isClosed),
      hasUnifIntegrableMoments_of_isCompact_closure h o⟩
  · rintro ⟨hK, hI⟩
    apply isCompact_closure_of_subsequence_limits
    intro u hu
    obtain ⟨μ, _, s, hs, hμ⟩ := hK.tendsto_subseq
      (x := toProbabilityMeasure ∘ u) (fun n ↦ subset_closure ⟨u n, hu n, rfl⟩)
    have hIs : HasUnifIntegrableMoments p o (range fun n ↦ ((u (s n)).toProbabilityMeasure : Measure X)) :=
      hI.mono_set (by rintro _ ⟨n, rfl⟩; exact ⟨u (s n), hu _, rfl⟩)
    have hp0 : 0 < p := zero_lt_one.trans_le hp.out
    have hmeas : Measurable (fun x : X ↦ ENNReal.ofReal (dist x o ^ p)) := ENNReal.measurable_ofReal.comp
      ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp0.le)).measurable
    obtain ⟨C, hC⟩ := UnifIntegrableWRT.exists_lintegral_le hmeas
      (by rintro _ ⟨n, rfl⟩; infer_instance) hIs
    have hfin : HasFiniteMoment p (μ : Measure X) := by
      refine ⟨o, ?_⟩
      have hl := lintegral_le_liminf_of_lowerSemicontinuous hμ
        ((ENNReal.continuous_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
          (fun _ ↦ Or.inr hp0.le))).lowerSemicontinuous (f := fun x : X ↦ ENNReal.ofReal (dist x o ^ p)))
      have hb := liminf_le_liminf (f := atTop) (Eventually.of_forall (fun n ↦ hC _ ⟨n, rfl⟩))
      exact hl.trans_lt ((by simpa only [Function.comp_apply, liminf_const] using hb : _ ≤ (C : ℝ≥0∞)).trans_lt ENNReal.coe_lt_top)
    exact ⟨⟨μ, hfin⟩, s, hs, (tendsto_iff_narrow_unifIntegrable o).2 ⟨hμ, hIs⟩⟩

/-- The tightness formulation of AGS 7.1.5 holds on Polish bases. -/
theorem isCompact_closure_iff_tight_unifIntegrable [PolishSpace X] {K : Set (Wasserstein X p)} (o : X) :
    IsCompact (closure K) ↔
      IsTightMeasureSet (ProbabilityMeasure.toMeasure '' (toProbabilityMeasure '' K)) ∧
      HasUnifIntegrableMoments p o ((fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure : Measure X)) '' K) := by
  rw [isCompact_closure_iff_narrow_unifIntegrable o]
  exact and_congr_left' ⟨isTight_of_isCompact_closure, isCompact_closure_of_isTight⟩

end Wasserstein

end GradientFlows
