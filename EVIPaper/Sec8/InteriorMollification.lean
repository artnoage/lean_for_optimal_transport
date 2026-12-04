module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.ClosedDomainSobolev
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! Interior approximations and quadratic estimates for normalized convolution.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.InteriorMollification

open MeasureTheory Set Metric Filter Topology
open scoped Convolution ContDiff ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Points separated from the exterior by a buffer of radius twice the smoothing radius. -/
def inset (K : Set V) (r : ℝ) : Set V := {x | ∀ z ∈ closedBall (0 : V) (2*r), x+z ∈ K}

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem inset_subset {K : Set V} {r : ℝ} (hr : 0 ≤ r) : inset K r ⊆ K := by
  intro x hx
  simpa using hx 0 (mem_closedBall_self (by linarith : 0 ≤ 2*r))

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem isCompact_inset {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (inset K r) := by
  have he : inset K r = ⋂ z ∈ closedBall (0 : V) (2*r), (fun x ↦ x+z) ⁻¹' K := by
    ext x; simp [inset]
  apply hK.of_isClosed_subset _ (inset_subset hr)
  rw [he]
  exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ hK.isClosed.preimage (continuous_add_const z)

omit [FiniteDimensional ℝ V] in
theorem convex_inset {K : Set V} (hc : Convex ℝ K) (r : ℝ) : Convex ℝ (inset K r) := by
  intro x hx y hy a b ha hb hab z hz
  have h := hc (hx z hz) (hy z hz) ha hb hab
  have heq : a • (x+z)+b • (y+z) = (a • x+b • y)+z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rwa [heq] at h

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem closedBall_subset_interior {K : Set V} {r : ℝ} (hr : 0 < r) {x : V} (hx : x ∈ inset K r) :
    closedBall x r ⊆ interior K := by
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  have hh : dist t x ≤ 2*r := (dist_triangle t y x).trans (by linarith [mem_ball.mp ht, mem_closedBall.mp hy])
  have hz : t-x ∈ closedBall (0 : V) (2*r) := by simpa [mem_closedBall, dist_eq_norm] using hh
  simpa using hx (t-x) hz

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem eventually_mem_inset {K : Set V} {x : V} (hx : x ∈ interior K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) : ∀ᶠ n in atTop, x ∈ inset K (r n) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [hr.eventually_lt_const (show 0 < δ/2 by linarith)] with n hn
  intro z hz
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hle : ‖z‖ ≤ 2*r n := by simpa [mem_closedBall] using hz
  linarith

noncomputable def kernel (V : Type*) [NormedAddCommGroup V] (n : ℕ) : ContDiffBump (0 : V) :=
  ⟨1/((n:ℝ)+1), 2/((n:ℝ)+1), by positivity, div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem radius_tendsto : Tendsto (fun n ↦ (kernel V n).rOut) atTop (𝓝 0) := by
  simpa [kernel, div_eq_mul_inv] using (tendsto_const_nhds (x := (2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat

variable [MeasurableSpace V] [BorelSpace V]

noncomputable abbrev mollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ContDiffBump (0 : V)) (f : V → F) : V → F :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem ae_mollify_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : V → F} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ mollify (kernel V n) f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) radius_tendsto _ hf.locallyIntegrable
  exact Eventually.of_forall fun n ↦ by change (2:ℝ)/((n:ℝ)+1) ≤ 2*(1/((n:ℝ)+1)); rw [mul_one_div]

/-- Pointwise Jensen estimate for the actual vector-valued convolution. -/
theorem norm_mollify_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : V)) {g : V → F} (hg : Integrable g volume)
    (hg₂ : Integrable (fun z ↦ ‖g z‖^2) volume) (x : V) :
    ‖mollify φ g x‖^2 ≤ mollify φ (fun z ↦ ‖g z‖^2) x := by
  let k := φ.normed (volume : Measure V)
  let a := ∫ y, k y*‖g (x-y)‖ ∂volume
  have hnn := φ.nonneg_normed (μ := (volume : Measure V))
  have hav : 0 ≤ a := integral_nonneg fun y ↦ mul_nonneg (hnn y) (norm_nonneg _)
  have he : ‖mollify φ g x‖ ≤ a := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with y
    change ‖k y • g (x-y)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn y)]
  have hi {u : V → ℝ} (hu : Integrable u volume) : Integrable (fun y ↦ k y*u (x-y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hu.locallyIntegrable x
  have h₀ : Integrable k volume := φ.integrable_normed
  have h₁ := hi hg.norm
  have h₂ := hi hg₂
  have hpoint (y : V) : 0 ≤ k y*‖g (x-y)‖^2 - 2*a*(k y*‖g (x-y)‖) + a^2*k y := by
    nlinarith only [mul_nonneg (hnn y) (sq_nonneg (‖g (x-y)‖-a))]
  have hsub : Integrable (fun y ↦ k y*‖g (x-y)‖^2 - 2*a*(k y*‖g (x-y)‖)) volume := h₂.sub (h₁.const_mul _)
  have hbound := integral_nonneg (μ := (volume : Measure V))
    (f := fun y ↦ k y*‖g (x-y)‖^2 - 2*a*(k y*‖g (x-y)‖) + a^2*k y) hpoint
  rw [integral_add hsub (h₀.const_mul _), integral_sub h₂ (h₁.const_mul _), integral_const_mul, integral_const_mul] at hbound
  have hmass : ∫ y, k y ∂volume = 1 := φ.integral_normed
  rw [hmass, mul_one] at hbound
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  change a^2 ≤ ∫ y, k y*‖g (x-y)‖^2 ∂volume
  change 0 ≤ _ - 2*a*a + a^2 at hbound
  linarith

/-- Global contraction of the squared norm. -/
theorem integral_norm_mollify_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : V)) {g : V → F} (hg : Integrable g volume)
    (hg₂ : Integrable (fun z ↦ ‖g z‖^2) volume) :
    Integrable (fun x ↦ ‖mollify φ g x‖^2) volume ∧
    ∫ x, ‖mollify φ g x‖^2 ∂volume ≤ ∫ x, ‖g x‖^2 ∂volume := by
  have hright : Integrable (mollify φ (fun z ↦ ‖g z‖^2)) volume :=
    φ.integrable_normed.integrable_convolution _ hg₂
  have hcont : Continuous (mollify φ g) :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed hg.locallyIntegrable
  have hbound := norm_mollify_sq_le φ hg hg₂
  have hleft : Integrable (fun x ↦ ‖mollify φ g x‖^2) volume := by
    apply hright.mono' (hcont.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x
  refine ⟨hleft, (integral_mono hleft hright hbound).trans_eq ?_⟩
  rw [mollify, integral_convolution _ φ.integrable_normed hg₂, φ.integral_normed, ContinuousLinearMap.lsmul_apply, one_smul]

end EVIPaper.Sec8.InteriorMollification
