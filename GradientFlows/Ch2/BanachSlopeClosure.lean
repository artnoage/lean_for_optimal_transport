module

/- Written by codex. -/

public import GradientFlows.Ch2.Scheme
public import GradientFlows.Ch1.ConvexSubdiff

/-!
# Relaxed slopes and closure of the Fréchet subdifferential

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Lemma 2.3.6, p. 48.
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology EVIPaper.Sec2

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

-- The dual uses the norm topology on `B`, independently of the auxiliary topology `σ`.
local notation "τₙ" => @UniformSpace.toTopologicalSpace B PseudoMetricSpace.toUniformSpace
local notation "B⋆" => @WeakDual ℝ B _ _ _ _ _ _ τₙ
local notation "B′" => @StrongDual ℝ _ _ B τₙ _ _
local notation "toNormDual" => @WeakDual.toStrongDual ℝ B _ _ _ _ _ _ τₙ

/-- The subgradient graph is sequentially closed along sequences of bounded energy in the
product of `σ` and the weak-star topology, as in AGS (2.3.10b). -/
def SeqClosedSubdiffGraph (σ : TopologicalSpace B) (φ : B → EReal) : Prop :=
  ∀ ⦃v : ℕ → B⦄ ⦃x : B⦄ ⦃ξ : ℕ → B⋆⦄ ⦃ζ : B⋆⦄,
    Tendsto v atTop (@nhds B σ x) → Tendsto ξ atTop (𝓝 ζ) →
    (∃ C : ℝ, ∀ n, φ (v n) ≤ C) → (∀ n, toNormDual (ξ n) ∈ frechetSubdiff φ (v n)) →
    toNormDual ζ ∈ frechetSubdiff φ x

/-- Topological graph closure in the product of `σ` and the weak-star topology, restricted
to a fixed energy sublevel and a fixed dual ball. -/
def ClosedSubdiffGraphOnBoundedSublevels (σ : TopologicalSpace B) (φ : B → EReal) : Prop :=
  letI := σ
  ∀ C R : ℝ, closure {z : B × B⋆ | φ z.1 ≤ C ∧ ‖toNormDual z.2‖ ≤ R ∧
      toNormDual z.2 ∈ frechetSubdiff φ z.1} ⊆
    {z | toNormDual z.2 ∈ frechetSubdiff φ z.1}

private theorem relaxedSlope_eq_of_bounded_subgradients {σ : TopologicalSpace B}
    {φ : B → EReal} (hnb : NeverBot φ) (hid : ∀ x, metricSlope φ x = subdiffNorm φ x)
    (hselect : ∀ (v : ℕ → B) (x : B) (ξ : ℕ → B⋆) (C R : ℝ),
      Tendsto v atTop (@nhds B σ x) → (∀ n, φ (v n) ≤ C) →
      (∀ n, toNormDual (ξ n) ∈ frechetSubdiff φ (v n)) →
      (∀ n, ‖toNormDual (ξ n)‖ ≤ R) →
      ∃ ζ ∈ frechetSubdiff φ x, ‖ζ‖ ≤ R) (x : B) :
    relaxedSlope σ φ x = metricSlope φ x := by
  refine le_antisymm (relaxedSlope_le_metricSlope σ φ (hnb x)) ?_
  refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun ⟨C, hC⟩ ↦ ?_
  by_contra! h
  obtain ⟨R, hlo, hhi⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hfreq := frequently_lt_of_liminf_lt (h := hlo)
  obtain ⟨k, hk, hlt⟩ :=
    subseq_forall_of_frequently (p := fun y ↦ metricSlope φ y < (R : EReal)) hv hfreq
  have hsmall (n : ℕ) : ∃ ξ ∈ frechetSubdiff φ (v (k n)), ‖ξ‖ < R := by
    simpa only [hid, subdiffNorm, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop] using hlt n
  choose ξ hξ hnorm using hsmall
  obtain ⟨ζ, hζ, hζR⟩ := hselect (v ∘ k) x (fun n ↦ (toNormDual).symm (ξ n)) C R
    hk (fun n ↦ (hC (k n)).2) hξ (fun n ↦ (hnorm n).le)
  exact hhi.not_ge ((metricSlope_le_norm_of_mem_frechetSubdiff hnb hζ).trans
    (EReal.coe_le_coe_iff.mpr hζR))

/-- **AGS Lemma 2.3.6**, for spaces with weak-star sequentially compact dual balls. Equality
with the infimum of the subgradient norms suffices in (2.3.10a). -/
theorem relaxedSlope_eq_metricSlope_of_seqClosedSubdiffGraph {σ : TopologicalSpace B}
    {φ : B → EReal} (hnb : NeverBot φ) (hid : ∀ x, metricSlope φ x = subdiffNorm φ x)
    (hg : SeqClosedSubdiffGraph σ φ)
    (hball : ∀ R : ℝ, IsSeqCompact (toNormDual ⁻¹' Metric.closedBall (0 : B′) R))
    (x : B) : relaxedSlope σ φ x = metricSlope φ x := by
  apply relaxedSlope_eq_of_bounded_subgradients hnb hid _ x
  intro v x ξ C R hv hC hξ hR
  have hmem (n : ℕ) : ξ n ∈ toNormDual ⁻¹' Metric.closedBall (0 : B′) R := by
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hR n
  obtain ⟨ζ, hζR, k, hk, hζ⟩ := hball R hmem
  exact ⟨toNormDual ζ, hg (hv.comp hk.tendsto_atTop) hζ
    ⟨C, fun n ↦ hC (k n)⟩ (fun n ↦ hξ (k n)), by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hζR⟩

/-- **AGS Lemma 2.3.6** with the sequential graph condition on a separable normed space. -/
theorem relaxedSlope_eq_metricSlope_of_separable [TopologicalSpace.SeparableSpace B]
    {σ : TopologicalSpace B} {φ : B → EReal} (hnb : NeverBot φ)
    (hid : ∀ x, metricSlope φ x = subdiffNorm φ x) (hg : SeqClosedSubdiffGraph σ φ) (x : B) :
    relaxedSlope σ φ x = metricSlope φ x :=
  relaxedSlope_eq_metricSlope_of_seqClosedSubdiffGraph hnb hid hg
    (WeakDual.isSeqCompact_closedBall ℝ B 0) x

/-- **AGS Lemma 2.3.6** with topological graph closure on energy sublevels and dual balls.
Banach–Alaoglu gives this form on an arbitrary real normed space. -/
theorem relaxedSlope_eq_metricSlope_of_closedSubdiffGraphOnBoundedSublevels {σ : TopologicalSpace B}
    {φ : B → EReal} (hnb : NeverBot φ) (hid : ∀ x, metricSlope φ x = subdiffNorm φ x)
    (hg : ClosedSubdiffGraphOnBoundedSublevels σ φ) (x : B) :
    relaxedSlope σ φ x = metricSlope φ x := by
  apply relaxedSlope_eq_of_bounded_subgradients hnb hid _ x
  intro v x ξ C R hv hC hξ hR
  have hmem (n : ℕ) : ξ n ∈ toNormDual ⁻¹' Metric.closedBall (0 : B′) R := by
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hR n
  have hseq : Tendsto ξ atTop (𝓟 (toNormDual ⁻¹' Metric.closedBall (0 : B′) R)) :=
    tendsto_principal.mpr (.of_forall hmem)
  obtain ⟨ζ, hζR, hcluster⟩ := WeakDual.isCompact_closedBall (0 : B′) R hseq
  obtain ⟨U, hU, hζ⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨toNormDual ζ, ?_, ?_⟩
  · let := σ
    apply hg C R (a := (x, ζ))
    exact mem_closure_of_tendsto ((hv.mono_left hU).prodMk_nhds hζ)
      (.of_forall fun n ↦ ⟨hC n, hR n, hξ n⟩)
  · simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hζR

end GradientFlows
