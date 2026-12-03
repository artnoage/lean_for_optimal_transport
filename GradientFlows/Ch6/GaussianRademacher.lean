module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch6.GaussianSlice

/-!
# AGS Theorem 6.2.3: Rademacher's theorem for Gaussian null sets

AGS (p. 140) cite this theorem from Bogachev, *Gaussian Measures*, Theorem 5.11.1: on a separable
Hilbert space, a locally Lipschitz function is Gâteaux differentiable off a Gaussian null set.
We prove it by Phelps's slicing argument, reduced to the finite-dimensional Rademacher theorem.

* **Extension from a dense subgroup** (`exists_hasLineDerivAt_of_dense`). For a Lipschitz `f`,
  line derivatives that exist and are additive on a dense additive subgroup of directions come
  from a continuous linear `L`, with `HasLineDerivAt f (L v) x v` for every `v`.
* **Borel measurability** (`measurableSet_gateauxSet`). Applied to a countable dense subgroup,
  the extension lemma describes the Gâteaux set by countably many Borel conditions.
* **Null for every nondegenerate Gaussian `μ`** (`measure_compl_gateauxSet_eq_zero`). Fix a
  countable linearly independent family `u` with dense span. For each finite `J`, `f` is
  Fréchet differentiable along `x + span (C u_j)_{j ∈ J}` at `x` off a set whose slices are
  Lebesgue null (finite-dimensional Rademacher), hence `μ`-null (`measure_eq_zero_of_slices`).
  The covariance directions `C u_j` span a dense subgroup, because `C` is injective and
  symmetric.
* **Theorem 6.2.3** (`isGaussianNull_compl_gateauxSet`). For locally Lipschitz `φ`: a countable
  cover by balls on which `φ` is Lipschitz, and McShane extensions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

section Extension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The difference quotient `t⁻¹ (f (x + t v) − f x)`. -/
noncomputable def diffQuot (f : X → ℝ) (x v : X) (t : ℝ) : ℝ := t⁻¹ * (f (x + t • v) - f x)

theorem hasLineDerivAt_iff_tendsto_diffQuot {f : X → ℝ} {x v : X} {L : ℝ} :
    HasLineDerivAt ℝ f L x v ↔ Tendsto (diffQuot f x v) (𝓝[≠] 0) (𝓝 L) :=
  hasLineDerivAt_iff_tendsto_slope_zero

theorem abs_diffQuot_sub_le {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x v w : X) {t : ℝ}
    (ht : t ≠ 0) : |diffQuot f x v t - diffQuot f x w t| ≤ K * ‖v - w‖ := by
  have h := hf.dist_le_mul (x + t • v) (x + t • w)
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs] at h
  have e : diffQuot f x v t - diffQuot f x w t = t⁻¹ * (f (x + t • v) - f (x + t • w)) := by
    unfold diffQuot; ring
  rw [e, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 ht)]
  calc |f (x + t • v) - f (x + t • w)| ≤ K * (|t| * ‖v - w‖) := h
    _ = |t| * (K * ‖v - w‖) := by ring

/-- Line differentiability in a dense set of directions gives it in every direction. -/
theorem lineDifferentiableAt_of_dense {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {D : Set X}
    (hD : Dense D) {x : X} (h : ∀ w ∈ D, LineDifferentiableAt ℝ f x w) (v : X) :
    LineDifferentiableAt ℝ f x v := by
  have hlim : ∀ w ∈ D, Tendsto (diffQuot f x w) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ f x w)) := fun w hw ↦
    hasLineDerivAt_iff_tendsto_diffQuot.1 (h w hw).hasLineDerivAt
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (diffQuot f x v) (𝓝[≠] 0) (𝓝 L) := by
    refine cauchy_map_iff_exists_tendsto.1 ?_
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨w, hwD, hw⟩ : ∃ w ∈ D, K * ‖v - w‖ < ε / 4 := by
      by_cases hK : (K : ℝ) = 0
      · obtain ⟨w, hw⟩ := hD.nonempty
        exact ⟨w, hw, by rw [hK, zero_mul]; linarith⟩
      · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
        obtain ⟨w, hwball, hwD⟩ := Metric.dense_iff.1 hD v (ε / 4 / K) (by positivity)
        refine ⟨w, hwD, ?_⟩
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hwball
        calc (K : ℝ) * ‖v - w‖ < K * (ε / 4 / K) := mul_lt_mul_of_pos_left hwball hKpos
          _ = ε / 4 := by field_simp
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), dist (diffQuot f x w t) (lineDeriv ℝ f x w) < ε / 4 :=
      (hlim w hwD) (Metric.ball_mem_nhds _ (by positivity))
    refine ⟨diffQuot f x v '' {t | t ≠ 0 ∧ dist (diffQuot f x w t) (lineDeriv ℝ f x w) < ε / 4},
      ?_, ?_⟩
    · rw [Filter.mem_map]
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
      exact ⟨t, ⟨ht0, ht⟩, rfl⟩
    · rintro _ ⟨t, ⟨ht0, ht⟩, rfl⟩ _ ⟨s, ⟨hs0, hs⟩, rfl⟩
      have h1 := abs_le.1 (abs_diffQuot_sub_le hf x v w ht0)
      have h2 := abs_le.1 (abs_diffQuot_sub_le hf x v w hs0)
      rw [Real.dist_eq] at ht hs ⊢
      have h3 := abs_lt.1 ht
      have h4 := abs_lt.1 hs
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  exact (hasLineDerivAt_iff_tendsto_diffQuot.2 hL).lineDifferentiableAt

/-- Line derivatives of a `K`-Lipschitz function are `K`-Lipschitz in the direction. -/
theorem abs_lineDeriv_sub_le {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {x v w : X}
    (hv : LineDifferentiableAt ℝ f x v) (hw : LineDifferentiableAt ℝ f x w) :
    |lineDeriv ℝ f x v - lineDeriv ℝ f x w| ≤ K * ‖v - w‖ := by
  have h := ((hasLineDerivAt_iff_tendsto_diffQuot.1 hv.hasLineDerivAt).sub
    (hasLineDerivAt_iff_tendsto_diffQuot.1 hw.hasLineDerivAt)).abs
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact abs_diffQuot_sub_le hf x v w ht

/-- **Extension from a dense subgroup**: line derivatives existing and additive on a dense
additive subgroup of directions are given by a continuous linear functional in every direction. -/
theorem exists_hasLineDerivAt_of_dense {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {D : AddSubgroup X} (hD : Dense (D : Set X)) {x : X}
    (hdiff : ∀ w ∈ D, LineDifferentiableAt ℝ f x w)
    (hadd : ∀ v ∈ D, ∀ w ∈ D, lineDeriv ℝ f x (v + w) = lineDeriv ℝ f x v + lineDeriv ℝ f x w) :
    ∃ L : StrongDual ℝ X, ∀ v, HasLineDerivAt ℝ f (L v) x v := by
  have hall : ∀ v, LineDifferentiableAt ℝ f x v := lineDifferentiableAt_of_dense hf hD hdiff
  have hΛlip : LipschitzWith K fun v ↦ lineDeriv ℝ f x v :=
    LipschitzWith.of_dist_le_mul fun v w ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_lineDeriv_sub_le hf (hall v) (hall w)
  have hΛc := hΛlip.continuous
  have hΛadd : ∀ v w, lineDeriv ℝ f x (v + w) = lineDeriv ℝ f x v + lineDeriv ℝ f x w := by
    have hclosed : IsClosed {p : X × X |
        lineDeriv ℝ f x (p.1 + p.2) = lineDeriv ℝ f x p.1 + lineDeriv ℝ f x p.2} :=
      isClosed_eq (hΛc.comp (continuous_fst.add continuous_snd))
        ((hΛc.comp continuous_fst).add (hΛc.comp continuous_snd))
    intro v w
    have hmem : (v, w) ∈ closure ((D : Set X) ×ˢ (D : Set X)) := by
      rw [(hD.prod hD).closure_eq]; exact mem_univ _
    exact (hclosed.closure_subset_iff.2 fun p hp ↦ hadd p.1 hp.1 p.2 hp.2) hmem
  refine ⟨AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun v ↦ lineDeriv ℝ f x v) hΛadd) hΛc,
    fun v ↦ (hall v).hasLineDerivAt⟩

end Extension

section Measurability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The points where `f` is Gâteaux differentiable. -/
def gateauxSet (f : X → ℝ) : Set X :=
  {x | ∃ L : StrongDual ℝ X, ∀ v, HasLineDerivAt ℝ f (L v) x v}

/-- Characterisation of the Gâteaux set by a dense additive subgroup of directions. -/
theorem gateauxSet_eq_of_dense {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {D : AddSubgroup X}
    (hD : Dense (D : Set X)) :
    gateauxSet f = {x | (∀ w ∈ D, LineDifferentiableAt ℝ f x w) ∧
      ∀ v ∈ D, ∀ w ∈ D, lineDeriv ℝ f x (v + w) = lineDeriv ℝ f x v + lineDeriv ℝ f x w} := by
  ext x
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun w _ ↦ (hL w).lineDifferentiableAt, fun v _ w _ ↦ ?_⟩
    rw [(hL _).lineDeriv, (hL v).lineDeriv, (hL w).lineDeriv, map_add]
  · rintro ⟨h1, h2⟩
    exact exists_hasLineDerivAt_of_dense hf hD h1 h2

/-- The Gâteaux set of a Lipschitz function on a separable space is Borel. -/
theorem measurableSet_gateauxSet [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    MeasurableSet (gateauxSet f) := by
  set D : AddSubgroup X :=
    (Submodule.span ℤ (range (TopologicalSpace.denseSeq X))).toAddSubgroup with hDdef
  have hD : Dense (D : Set X) :=
    (TopologicalSpace.denseRange_denseSeq X).mono Submodule.subset_span
  have hDc : (D : Set X).Countable := Set.countable_coe_iff.1
    (inferInstance : Countable (Submodule.span ℤ (range (TopologicalSpace.denseSeq X))))
  rw [gateauxSet_eq_of_dense hf hD, ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall]
    exact MeasurableSet.biInter hDc fun w _ ↦ measurableSet_lineDifferentiableAt hf.continuous
  · simp only [ofPred_forall]
    refine MeasurableSet.biInter hDc fun v _ ↦ MeasurableSet.biInter hDc fun w _ ↦ ?_
    exact measurableSet_eq_fun (measurable_lineDeriv hf.continuous)
      ((measurable_lineDeriv hf.continuous).add (measurable_lineDeriv hf.continuous))

/-- Gâteaux differentiability is local. -/
theorem gateauxSet_inter_eq_of_eqOn {f g : X → ℝ} {U : Set X} (hU : IsOpen U) (h : EqOn f g U) :
    gateauxSet f ∩ U = gateauxSet g ∩ U := by
  have key : ∀ {f g : X → ℝ}, EqOn f g U → gateauxSet f ∩ U ⊆ gateauxSet g ∩ U := by
    rintro f g h y ⟨⟨L, hL⟩, hy⟩
    have heq : f =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) h
    exact ⟨⟨L, fun v ↦ heq.hasLineDerivAt_iff.1 (hL v)⟩, hy⟩
  exact (key h).antisymm (key h.symm)

end Measurability

section Translation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem differentiableAt_comp_const_add_zero_iff (g : E → F) (s : E) :
    DifferentiableAt ℝ (fun t ↦ g (s + t)) 0 ↔ DifferentiableAt ℝ g s := by
  constructor
  · intro h
    have h' : DifferentiableAt ℝ (fun t ↦ g (s + t)) (s - s) := by rwa [sub_self]
    have hcomp := h'.comp (f := fun r : E ↦ r - s) s (differentiableAt_id.sub_const s)
    simpa [Function.comp_def] using hcomp
  · intro h
    have h' : DifferentiableAt ℝ g (s + 0) := by rwa [add_zero]
    have hcomp := h'.comp (f := fun t : E ↦ s + t) (0 : E)
      ((differentiableAt_const s).add differentiableAt_id)
    simpa [Function.comp_def] using hcomp

end Translation

section GaussianNull

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- For a nondegenerate Gaussian measure the covariance form is positive definite. -/
theorem IsNondegenerateGaussian.eq_zero_of_covarianceBilin_self {μ : Measure X}
    (hμ : IsNondegenerateGaussian μ) {z : X} (hz : covarianceBilin μ z z = 0) : z = 0 := by
  have := hμ.toIsGaussian
  by_contra hne
  have hL : innerSL ℝ z ≠ 0 := by
    intro h0
    have := congrArg (fun L : StrongDual ℝ X ↦ L z) h0
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at this
    exact hne (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  apply hμ.variance_ne_zero _ hL
  rw [covarianceBilin_self IsGaussian.memLp_two_id] at hz
  exact hz

/-- The covariance operator of a nondegenerate Gaussian measure has dense range. -/
theorem IsNondegenerateGaussian.denseRange_covOp {μ : Measure X} (hμ : IsNondegenerateGaussian μ) :
    DenseRange (covOp μ) := by
  have hrange : Set.range (covOp μ) = (LinearMap.range (covOp μ).toLinearMap : Set X) :=
    (LinearMap.coe_range _).symm
  rw [DenseRange, hrange, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  apply hμ.eq_zero_of_covarianceBilin_self
  rw [← inner_covOp]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ z) hz

/-- The covariance directions `C u_j`, `j ∈ J`, as a linear map `ℝ^J → X`. -/
noncomputable def covSpan (μ : Measure X) {ι : Type*} (u : ι → X) (J : Finset ι) :
    EuclideanSpace ℝ J →L[ℝ] X :=
  covOp μ ∘L spanMap fun j : J ↦ u j

/-- Points where `f` is not differentiable along `x + span (C u_j)_{j ∈ J}`. -/
def sliceBad (f : X → ℝ) (μ : Measure X) {ι : Type*} (u : ι → X) (J : Finset ι) : Set X :=
  {x | ¬ DifferentiableAt ℝ (fun t ↦ f (x + covSpan μ u J t)) 0}

omit [SecondCountableTopology X] in
theorem measurableSet_sliceBad {f : X → ℝ} (hf : Continuous f) (μ : Measure X) {ι : Type*}
    (u : ι → X) (J : Finset ι) : MeasurableSet (sliceBad f μ u J) := by
  have hg : Continuous (Function.uncurry
      fun (x : X) (t : EuclideanSpace ℝ J) ↦ f (x + covSpan μ u J t)) :=
    hf.comp (continuous_fst.add ((covSpan μ u J).continuous.comp continuous_snd))
  exact (measurable_prodMk_right (y := (0 : EuclideanSpace ℝ J))
    (measurableSet_of_differentiableAt_with_param ℝ hg)).compl

/-- The slice bad sets are null for the Gaussian measure that defines them. -/
theorem measure_sliceBad_eq_zero {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {μ : Measure X}
    (hμ : IsNondegenerateGaussian μ) {ι : Type*} {u : ι → X} (hu : LinearIndependent ℝ u)
    (J : Finset ι) : μ (sliceBad f μ u J) = 0 := by
  refine hμ.measure_eq_zero_of_slices (u := fun j : J ↦ u j) (hu.comp _ Subtype.val_injective)
    (measurableSet_sliceBad hf.continuous μ u J) fun y ↦ ?_
  change volume {s | y + covSpan μ u J s ∈ sliceBad f μ u J} = 0
  set H := covSpan μ u J with hH
  have hset : {s : EuclideanSpace ℝ J | y + H s ∈ sliceBad f μ u J} =
      {s | ¬ DifferentiableAt ℝ (fun t ↦ f (y + H t)) s} := by
    ext s
    simp only [mem_ofPred_eq, sliceBad]
    rw [← differentiableAt_comp_const_add_zero_iff (fun t ↦ f (y + H t)) s]
    simp only [map_add, add_assoc, hH]
  rw [hset]
  have hlipH : LipschitzWith ‖H‖₊ (fun t ↦ y + H t) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub, coe_nnnorm]
    exact H.le_opNorm (a - b)
  have hae := (hf.comp hlipH).ae_differentiableAt (μ := (volume : Measure (EuclideanSpace ℝ J)))
  exact ae_iff.1 hae

/-- Off the countably many slice bad sets, `f` is Gâteaux differentiable. -/
theorem measure_compl_gateauxSet_eq_zero {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {μ : Measure X} (hμ : IsNondegenerateGaussian μ) {ι : Type*} [Countable ι] {u : ι → X}
    (hu : LinearIndependent ℝ u) (hdense : Dense (Submodule.span ℝ (range u) : Set X)) :
    μ (gateauxSet f)ᶜ = 0 := by
  classical
  refine measure_mono_null (t := ⋃ J : Finset ι, sliceBad f μ u J) ?_
    (measure_iUnion_null fun J ↦ measure_sliceBad_eq_zero hf hμ hu J)
  intro x hx
  by_contra hxJ
  simp only [mem_iUnion, not_exists, sliceBad, mem_ofPred_eq, not_not] at hxJ
  apply hx
  set D : Submodule ℝ X := Submodule.span ℝ (range fun i ↦ covOp μ (u i)) with hDdef
  have hD : Dense (D : Set X) := by
    have : (D : Set X) = covOp μ '' (Submodule.span ℝ (range u) : Set X) := by
      have h1 : D = (Submodule.span ℝ (range u)).map (covOp μ).toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [h1, Submodule.map_coe]
      rfl
    rw [this]
    exact hμ.denseRange_covOp.dense_image (covOp μ).continuous hdense
  have hrep : ∀ v ∈ D, ∃ J₀ : Finset ι, ∀ J, J₀ ⊆ J →
      ∃ s : EuclideanSpace ℝ J, covSpan μ u J s = v := by
    intro v hv
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
    refine ⟨c.support, fun J hJ ↦ ⟨WithLp.toLp 2 (fun j : J ↦ c j), ?_⟩⟩
    rw [Finsupp.sum_of_support_subset c hJ (fun i a ↦ a • covOp μ (u i)) (fun i _ ↦ zero_smul ℝ _),
      covSpan,
      ContinuousLinearMap.comp_apply, spanMap_apply, map_sum, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [map_smul]
  have hline : ∀ (J : Finset ι) (s : EuclideanSpace ℝ J),
      HasLineDerivAt ℝ f (fderiv ℝ (fun t ↦ f (x + covSpan μ u J t)) 0 s) x (covSpan μ u J s) := by
    intro J s
    have hs : HasDerivAt (fun r : ℝ ↦ r • s) s 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const s
    have h0 : HasFDerivAt (fun t ↦ f (x + covSpan μ u J t))
        (fderiv ℝ (fun t ↦ f (x + covSpan μ u J t)) 0) ((fun r : ℝ ↦ r • s) 0) := by
      simpa using (hxJ J).hasFDerivAt
    have hc := h0.comp_hasDerivAt (0 : ℝ) hs
    unfold HasLineDerivAt
    convert hc using 1
    funext r
    simp [map_smul]
  refine exists_hasLineDerivAt_of_dense hf (D := D.toAddSubgroup) hD (fun w hw ↦ ?_)
    (fun v hv w hw ↦ ?_)
  · obtain ⟨J₀, hJ₀⟩ := hrep w hw
    obtain ⟨s, rfl⟩ := hJ₀ J₀ subset_rfl
    exact (hline J₀ s).lineDifferentiableAt
  · obtain ⟨J₁, hJ₁⟩ := hrep v hv
    obtain ⟨J₂, hJ₂⟩ := hrep w hw
    obtain ⟨s, hs⟩ := hJ₁ (J₁ ∪ J₂) Finset.subset_union_left
    obtain ⟨s', hs'⟩ := hJ₂ (J₁ ∪ J₂) Finset.subset_union_right
    rw [← hs, ← hs', ← map_add, (hline _ (s + s')).lineDeriv, (hline _ s).lineDeriv,
      (hline _ s').lineDeriv, map_add]

omit [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A countable orthonormal family with dense span (Gram–Schmidt applied to a dense sequence). -/
theorem exists_countable_linearIndependent_dense_span :
    ∃ (ι : Type) (_ : Countable ι) (u : ι → X), LinearIndependent ℝ u ∧
      Dense (Submodule.span ℝ (range u) : Set X) := by
  set g := InnerProductSpace.gramSchmidtNormed ℝ (TopologicalSpace.denseSeq X) with hg
  refine ⟨{i : ℕ | g i ≠ 0}, inferInstance, fun i ↦ g i,
    (InnerProductSpace.gramSchmidtNormed_orthonormal' _).linearIndependent, ?_⟩
  have h1 : Submodule.span ℝ (range fun i : {i : ℕ | g i ≠ 0} ↦ g i) =
      Submodule.span ℝ (range g) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : g i = 0
      · rw [hi]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hspan : Submodule.span ℝ (range fun i : {i : ℕ | g i ≠ 0} ↦ g i) =
      Submodule.span ℝ (range (TopologicalSpace.denseSeq X)) := by
    rw [h1, hg, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  rw [hspan]
  exact (TopologicalSpace.denseRange_denseSeq X).mono Submodule.subset_span

/-- **Theorem 6.2.3 for Lipschitz functions.** -/
theorem isGaussianNull_compl_gateauxSet_of_lipschitz {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : IsGaussianNull (gateauxSet f)ᶜ := by
  obtain ⟨ι, _, u, hu, hdense⟩ := exists_countable_linearIndependent_dense_span (X := X)
  exact ⟨(measurableSet_gateauxSet hf).compl, fun μ hμ ↦
    measure_compl_gateauxSet_eq_zero hf hμ hu hdense⟩

/-- **AGS Theorem 6.2.3** (Rademacher's theorem for Gaussian null sets): on a separable real
Hilbert space, a locally Lipschitz function is Gâteaux differentiable off a Gaussian null set;
precisely, the set of points where it is not Gâteaux differentiable is a Gaussian null set. -/
theorem isGaussianNull_compl_gateauxSet {φ : X → ℝ} (hφ : LocallyLipschitz φ) :
    IsGaussianNull (gateauxSet φ)ᶜ := by
  choose K U hU hlip using hφ
  choose r hr hrU using fun x ↦ Metric.mem_nhds_iff.1 (hU x)
  choose g hg hgeq using fun x ↦ ((hlip x).mono (hrU x)).extend_real
  obtain ⟨T, hTc, hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x ↦ Metric.ball x (r x)) fun x ↦ Metric.isOpen_ball
  have hcover : ∀ y, ∃ x ∈ T, y ∈ Metric.ball x (r x) := by
    intro y
    have : y ∈ ⋃ x ∈ T, Metric.ball x (r x) := by
      rw [hTcover]; exact mem_iUnion.2 ⟨y, Metric.mem_ball_self (hr y)⟩
    simpa using this
  have heq : (gateauxSet φ)ᶜ = ⋃ x : T, Metric.ball (x : X) (r x) ∩ (gateauxSet (g x))ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨x, hxT, hyx⟩ := hcover y
      refine ⟨⟨x, hxT⟩, hyx, fun hyg ↦ hy ?_⟩
      have hE := gateauxSet_inter_eq_of_eqOn Metric.isOpen_ball (hgeq x)
      have hmem : y ∈ gateauxSet φ ∩ Metric.ball x (r x) := by rw [hE]; exact ⟨hyg, hyx⟩
      exact hmem.1
    · rintro ⟨x, hyx, hyg⟩ hy
      have hE := gateauxSet_inter_eq_of_eqOn Metric.isOpen_ball (hgeq x)
      have hmem : y ∈ gateauxSet (g x) ∩ Metric.ball (x : X) (r x) := by
        rw [← hE]; exact ⟨hy, hyx⟩
      exact hyg hmem.1
  have : Countable T := hTc.to_subtype
  rw [heq]
  exact isGaussianNull_iUnion fun x ↦ (isGaussianNull_compl_gateauxSet_of_lipschitz (hg x)).subset
    (Metric.isOpen_ball.measurableSet.inter (measurableSet_gateauxSet (hg x)).compl)
    inter_subset_right

end GaussianNull

end GradientFlows
