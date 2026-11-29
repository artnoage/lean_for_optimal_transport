module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureTimeSigmaFinite
public import EVIPaper.Sec8.PressureGradientBochner
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Distributional gradients on closed convex Euclidean domains, their time measurability,
and the closed Sobolev graph. Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace Convolution

section UnboundedInteriorTestDensity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Any continuous function `f : V → E` with compact support restricts to an `L²(ref)` function on
every closed subset `Ω ⊆ V`, even when `ref Ω = ∞`. -/
private theorem memLp_two_of_continuous_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} [hΩ : IsClosed Ω]
    {f : V → E} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp (fun x : Ω ↦ f x) 2 (m.comap (Subtype.val : Ω → V)) := by
  let ref := m.comap (Subtype.val : Ω → V)
  obtain ⟨R, hR⟩ := hf_supp.isBounded.subset_closedBall (0 : V)
  obtain ⟨B, hB⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let K : Set V := Ω ∩ closedBall (0 : V) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset
      (hΩ.inter isClosed_closedBall) inter_subset_right
  let A : Set Ω := Subtype.val ⁻¹' K
  have hA_meas : MeasurableSet A := (hK.isClosed.preimage continuous_subtype_val).measurableSet
  have hA_fin : ref A < ⊤ := by
    rw [comap_subtype_coe_apply hΩ.measurableSet]
    exact (measure_mono (show Subtype.val '' A ⊆ K by rintro _ ⟨x, hx, rfl⟩; exact hx)).trans_lt
      hK.measure_lt_top
  refine (memLp_two_iff_integrable_sq_norm
    (hf_cont.comp continuous_subtype_val).aestronglyMeasurable).mpr ?_
  have hintA : IntegrableOn (fun x : Ω ↦ ‖f x‖ ^ 2) A ref := by
    let _ : IsFiniteMeasure (ref.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hA_fin⟩
    exact (integrable_const (B ^ 2)).mono'
      ((hf_cont.comp continuous_subtype_val).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
  have hzero_out : ∀ x ∉ A, ‖f x‖ ^ 2 = 0 := by
    intro x hx
    have hnot : (x : V) ∉ tsupport f := fun h ↦ hx ⟨x.2, hR h⟩
    simp [image_eq_zero_of_notMem_tsupport hnot]
  exact hintA.integrable_of_forall_notMem_eq_zero hzero_out

/-- Submodule of `Lp V 2 ref` formed by compactly supported smooth interior test fields
`IsCompactInteriorPressureTest Ω`. -/
noncomputable def compactInteriorPressureTestSubmodule (m : Measure V) {Ω : Set V} :
    let ref := m.comap (Subtype.val : Ω → V)
    Submodule ℝ (Lp V 2 ref) :=
  let ref := m.comap (Subtype.val : Ω → V)
  { carrier := {f : Lp V 2 ref | ∃ ξ : V → V, IsCompactInteriorPressureTest Ω ξ ∧
      (f : Ω → V) =ᵐ[ref] fun x : Ω ↦ ξ x}
    zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, Lp.coeFn_zero V 2 ref⟩
    add_mem' := by
      rintro f g ⟨ξ, hξ, hf⟩ ⟨η, hη, hg⟩
      refine ⟨ξ + η, ⟨hξ.1.add hη.1, hξ.2.1.add hη.2.1,
        (tsupport_add ξ η).trans (union_subset hξ.2.2 hη.2.2)⟩, ?_⟩
      filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd h1 h2
      change ((f + g : Lp V 2 ref) : Ω → V) x = ξ x + η x
      rw [hadd, Pi.add_apply, h1, h2]
    smul_mem' := by
      rintro a f ⟨ξ, hξ, hf⟩
      refine ⟨a • ξ, ⟨hξ.1.const_smul a, hξ.2.1.smul_left,
        (tsupport_smul_subset_right (fun _ ↦ a) ξ).trans hξ.2.2⟩, ?_⟩
      filter_upwards [Lp.coeFn_smul a f, hf] with x hsmul h1
      change ((a • f : Lp V 2 ref) : Ω → V) x = a • ξ x
      rw [hsmul, Pi.smul_apply, h1] }

/-- **Fundamental lemma on an arbitrary (possibly unbounded) closed convex Euclidean domain `Ω`:**
if `h : Lp V 2 ref` is orthogonal to every compactly supported smooth interior test field
`IsCompactInteriorPressureTest Ω ξ`, then `h = 0` in `Lp V 2 ref`. -/
theorem compactInteriorPressureTests_orthogonal_eq_bot (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) :
    let ref := m.comap (Subtype.val : Ω → V)
    ∀ h : Lp V 2 ref,
      (∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ → ∫ x : Ω, ⟪(h : Ω → V) x, ξ x⟫ ∂ref = 0) →
      h = 0 := by
  classical
  intro ref h h_orth
  -- Extend `h : Ω → V` by zero outside `Ω` to an `L²(m)` (hence locally integrable) function `f : V → V`.
  let f : V → V := fun x ↦ if hx : x ∈ Ω then (h : Ω → V) ⟨x, hx⟩ else 0
  have hf_comp : f ∘ (Subtype.val : Ω → V) = (h : Ω → V) := by
    funext x; exact dite_eq_left x.2
  have h_map : ref.map (Subtype.val : Ω → V) = m.restrict Ω :=
    map_comap_subtype_coe hΩ.measurableSet m
  have hf_memLp_Ω : MemLp f 2 (m.restrict Ω) := by
    rw [← h_map, memLp_iff]
    have hemb : MeasurableEmbedding (Subtype.val : Ω → V) :=
      MeasurableEmbedding.subtype_coe hΩ.measurableSet
    have hf_asm : AEStronglyMeasurable f (ref.map (Subtype.val : Ω → V)) := by
      rw [hemb.aestronglyMeasurable_map_iff, hf_comp]
      exact Lp.aestronglyMeasurable h
    rw [eLpNorm_map_measure hf_asm hemb.measurable.aemeasurable, hf_comp]
    exact Lp.eLpNorm_lt_top h
  have hf_memLp : MemLp f 2 m := by
    have hind : Ω.indicator f = f := by
      funext x
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        dsimp only [f]
        rw [dite_eq_right hx]
    rw [← hind, memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
    exact hf_memLp_Ω.eLpNorm_lt_top
  have hf_loc : LocallyIntegrable f m := hf_memLp.locallyIntegrable one_le_two
  -- Smooth bump sequence `φ n` with `rIn = 1/(2(n+1))`, `rOut = 1/(n+1)`.
  let φ (n : ℕ) : ContDiffBump (0 : V) :=
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]
        linarith }
  have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; linarith
  have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := m) (g := f) (K := 2) hφ_lim hφ_ratio hf_loc
  -- Show `f x₀ = 0` for `m`-a.e. `x₀ ∈ interior Ω`.
  have hf_zero_int : ∀ᵐ x₀ ∂m, x₀ ∈ interior Ω → f x₀ = 0 := by
    filter_upwards [hconv_ae] with x₀ hx₀_lim hx₀_int
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hev_zero : ∀ᶠ n : ℕ in atTop,
        ((φ n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] f) x₀ = 0 := by
      filter_upwards [hφ_lim.eventually (gt_mem_nhds hε)] with n hn
      let Bn : Set V := closedBall x₀ (φ n).rOut
      have hBn_sub : Bn ⊆ interior Ω := (closedBall_subset_ball hn).trans hball_sub
      let c : V := ((φ n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] f) x₀
      have hc_eq : c = ∫ y, (φ n).normed m (x₀ - y) • f y ∂m := by
        dsimp [c]; rw [convolution_eq_swap]; rfl
      have hψ_cont : ContDiff ℝ (⊤ : ℕ∞) (fun y : V ↦ (φ n).normed m (x₀ - y)) :=
        ((φ n).contDiff_normed (n := (⊤ : ℕ∞)) (μ := m)).comp (contDiff_const.sub contDiff_id)
      have hψ_supp : tsupport (fun y : V ↦ (φ n).normed m (x₀ - y)) ⊆ Bn := by
        refine closure_minimal ?_ isClosed_closedBall
        intro y hy
        have hy' : x₀ - y ∈ Function.support ((φ n).normed m) := hy
        rw [(φ n).support_normed_eq, mem_ball_zero_iff] at hy'
        rw [mem_closedBall, dist_eq_norm_sub']
        exact hy'.le
      have hψ_comp : HasCompactSupport (fun y : V ↦ (φ n).normed m (x₀ - y)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (φ n).rOut)
          ((subset_tsupport _).trans hψ_supp)
      have hξ_test : IsCompactInteriorPressureTest Ω (fun y : V ↦ (φ n).normed m (x₀ - y) • c) :=
        ⟨hψ_cont.smul contDiff_const, hψ_comp.smul_right,
          (tsupport_smul_subset_left _ _).trans (hψ_supp.trans hBn_sub)⟩
      obtain ⟨B, hB⟩ := hψ_comp.exists_bound_of_continuous hψ_cont.continuous
      have hf_int_Bn : IntegrableOn f Bn m := hf_loc.integrableOn_isCompact (isCompact_closedBall _ _)
      have hint_smul_Bn : IntegrableOn (fun y : V ↦ (φ n).normed m (x₀ - y) • f y) Bn m := by
        refine (hf_int_Bn.norm.const_mul B).mono'
          (hψ_cont.continuous.aestronglyMeasurable.smul hf_int_Bn.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
      have hint_smul : Integrable (fun y : V ↦ (φ n).normed m (x₀ - y) • f y) m := by
        refine hint_smul_Bn.integrable_of_forall_notMem_eq_zero fun y hy ↦ ?_
        have hnot : y ∉ tsupport (fun z : V ↦ (φ n).normed m (x₀ - z)) := fun h ↦ hy (hψ_supp h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      have hinner_zero : ⟪c, c⟫ = 0 := by
        calc ⟪c, c⟫
            = ⟪∫ y, (φ n).normed m (x₀ - y) • f y ∂m, c⟫ := by rw [hc_eq]
          _ = ⟪c, ∫ y, (φ n).normed m (x₀ - y) • f y ∂m⟫ := real_inner_comm _ _
          _ = ∫ y, ⟪c, (φ n).normed m (x₀ - y) • f y⟫ ∂m :=
                ((innerSL ℝ c).integral_comp_comm hint_smul).symm
          _ = ∫ y, ⟪f y, (φ n).normed m (x₀ - y) • c⟫ ∂m := by
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                dsimp only
                rw [inner_smul_right, inner_smul_right, real_inner_comm]
          _ = ∫ y in Ω, ⟪f y, (φ n).normed m (x₀ - y) • c⟫ ∂m := by
                have hind : Ω.indicator (fun y ↦ ⟪f y, (φ n).normed m (x₀ - y) • c⟫) =
                    fun y ↦ ⟪f y, (φ n).normed m (x₀ - y) • c⟫ := by
                  funext y
                  by_cases hy : y ∈ Ω
                  · rw [indicator_of_mem hy]
                  · rw [indicator_of_notMem hy]
                    simp [f, dite_eq_right hy]
                rw [← integral_indicator hΩ.measurableSet, hind]
          _ = ∫ y : Ω, ⟪(h : Ω → V) y, (φ n).normed m (x₀ - y) • c⟫ ∂ref := by
                rw [← integral_subtype_comap hΩ.measurableSet]
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                simp [f, dite_eq_left y.2]
          _ = 0 := h_orth _ hξ_test
      exact inner_self_eq_zero.mp hinner_zero
    exact tendsto_nhds_unique hx₀_lim (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  -- Combine with `m (frontier Ω) = 0` (`Convex.addHaar_frontier`) to conclude `h = 0`.
  have hfront : m (Ω \ interior Ω) = 0 := by
    have hsub : Ω \ interior Ω ⊆ frontier Ω := by rw [frontier, hΩ.closure_eq]
    exact measure_mono_null hsub (hc.addHaar_frontier m)
  have hf_zero_Ω : ∀ᵐ x ∂m.restrict Ω, f x = 0 := by
    have h1 : ∀ᵐ x ∂m.restrict Ω, x ∈ interior Ω → f x = 0 := ae_restrict_of_ae hf_zero_int
    have h2 : ∀ᵐ x ∂m.restrict Ω, x ∈ interior Ω := by
      rw [ae_restrict_iff' hΩ.measurableSet]
      have : {x | ¬(x ∈ Ω → x ∈ interior Ω)} = Ω \ interior Ω := by ext x; simp [not_imp]
      rw [ae_iff, this]
      exact hfront
    filter_upwards [h1, h2] with x hx1 hx2 using hx1 hx2
  rw [Lp.ext_iff]
  have h_zero_ref : ∀ᵐ x : Ω ∂ref, (h : Ω → V) x = 0 := by
    rw [← h_map, (MeasurableEmbedding.subtype_coe hΩ.measurableSet).ae_map_iff] at hf_zero_Ω
    filter_upwards [hf_zero_Ω] with x hx
    simpa [f, dite_eq_left x.2] using hx
  exact EventuallyEq.trans h_zero_ref (Lp.coeFn_zero V 2 ref).symm

/-- On any closed convex Euclidean domain `Ω` (possibly unbounded), the submodule of `Lp V 2 ref`
generated by compactly supported smooth interior tests is dense in `Lp V 2 ref`. -/
theorem compactInteriorPressureTests_dense_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) :
    (compactInteriorPressureTestSubmodule m (Ω := Ω)).topologicalClosure = ⊤ := by
  let ref := m.comap (Subtype.val : Ω → V)
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  apply compactInteriorPressureTests_orthogonal_eq_bot m hc h
  intro ξ hξ
  have hξ_memLp : MemLp (fun x : Ω ↦ ξ x) 2 ref :=
    memLp_two_of_continuous_hasCompactSupport m hξ.1.continuous hξ.2.1
  have hξ_in : hξ_memLp.toLp (fun x : Ω ↦ ξ x) ∈ compactInteriorPressureTestSubmodule m (Ω := Ω) :=
    ⟨ξ, hξ, hξ_memLp.coeFn_toLp⟩
  have hinner : ⟪hξ_memLp.toLp (fun x : Ω ↦ ξ x), h⟫ = 0 :=
    (Submodule.mem_orthogonal _ h).mp hh _ hξ_in
  rw [real_inner_comm, MeasureTheory.L2.inner_def] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [hξ_memLp.coeFn_toLp] with x hx
  rw [hx]

/-- Two `Lp V 2 ref` weak gradients of the same pressure `w` on an arbitrary closed convex
Euclidean domain `Ω` are equal in `Lp V 2 ref`. -/
theorem unboundedWeakGradient_unique_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) :
    let ref := m.comap (Subtype.val : Ω → V)
    ∀ {w : Ω → ℝ} {g₁ g₂ : Lp V 2 ref},
      (∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
        -pressurePairing ref w ξ = ∫ x : Ω, ⟪(g₁ : Ω → V) x, ξ x⟫ ∂ref) →
      (∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
        -pressurePairing ref w ξ = ∫ x : Ω, ⟪(g₂ : Ω → V) x, ξ x⟫ ∂ref) →
      g₁ = g₂ := by
  intro ref w g₁ g₂ hg₁ hg₂
  apply sub_eq_zero.mp
  apply compactInteriorPressureTests_orthogonal_eq_bot m hc (g₁ - g₂)
  intro ξ hξ
  have hξ_mem : MemLp (fun x : Ω ↦ ξ x) 2 ref :=
    memLp_two_of_continuous_hasCompactSupport m hξ.1.continuous hξ.2.1
  have hint1 : Integrable (fun x : Ω ↦ ⟪(g₁ : Ω → V) x, ξ x⟫) ref := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) g₁ (hξ_mem.toLp (fun x : Ω ↦ ξ x))
    refine hi.congr ?_
    filter_upwards [hξ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hint2 : Integrable (fun x : Ω ↦ ⟪(g₂ : Ω → V) x, ξ x⟫) ref := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) g₂ (hξ_mem.toLp (fun x : Ω ↦ ξ x))
    refine hi.congr ?_
    filter_upwards [hξ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hsub_ae : (fun x : Ω ↦ ⟪((g₁ - g₂ : Lp V 2 ref) : Ω → V) x, ξ x⟫) =ᵐ[ref]
      fun x : Ω ↦ ⟪(g₁ : Ω → V) x, ξ x⟫ - ⟪(g₂ : Ω → V) x, ξ x⟫ := by
    filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left]
  rw [integral_congr_ae hsub_ae, integral_sub hint1 hint2, ← hg₁ ξ hξ, ← hg₂ ξ hξ, sub_self]

end UnboundedInteriorTestDensity

/-! ### Unbounded Bochner weak-gradient curve and closed-graph `H¹(int Ω)` -/

section UnboundedWeakGradientBochner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Abstract unbounded weak-gradient Bochner `L²` theorem:** on an arbitrary closed convex
Euclidean domain `Ω` (possibly unbounded), given an `AEStronglyMeasurable` `L²(ref)` pressure
curve `P_L2` on `[a, b]` agreeing with `w t` `ref`-a.e. for `volume`-a.e. `t ∈ [a, b]`, together
with pointwise `L²(ref; V)` weak gradients bounded by an integrable majorant `B` on `(a, b]`,
there exists a unique (up to a.e. equality on `[a, b]`) `Lp V 2 ref`-valued weak-gradient curve `G`
which is `AEStronglyMeasurable`, `MemLp G 2`, and `IntegrableOn` on both `Icc a b` and `Ioc a b`,
satisfies both the pointwise bound `‖G t‖² ≤ B t` and the distributional identity at **every**
`t ∈ Icc a b`, and satisfies `(∫ t in a..b, ‖G t‖²) ≤ C_drop`. -/
theorem unboundedWeakGradient_bochner_of_pressure_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) :
    let ref := m.comap (Subtype.val : Ω → V)
    ∀ {a b : ℝ}, a ≤ b →
      ∀ {w : ℝ → Ω → ℝ} {P_L2 : ℝ → Lp ℝ 2 ref} {B : ℝ → ℝ} {C_drop : ℝ},
      AEStronglyMeasurable P_L2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : Ω → ℝ) =ᵐ[ref] w t) →
      (∀ t ∈ Icc a b, ∃ g : Ω → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ B t ∧
        ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref) →
      IntegrableOn B (Ioc a b) volume →
      (∫ t in a..b, B t) ≤ C_drop →
      (∃ G : ℝ → Lp V 2 ref,
        AEStronglyMeasurable G (volume.restrict (Icc a b)) ∧
        AEStronglyMeasurable G (volume.restrict (Ioc a b)) ∧
        MemLp G 2 (volume.restrict (Icc a b)) ∧
        MemLp G 2 (volume.restrict (Ioc a b)) ∧
        IntegrableOn G (Icc a b) volume ∧
        IntegrableOn G (Ioc a b) volume ∧
        (∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ B t ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ C_drop) ∧
      (∀ G₁ G₂ : ℝ → Lp V 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G₁ t : Ω → V) x, ξ x⟫ ∂ref) →
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G₂ t : Ω → V) x, ξ x⟫ ∂ref) →
        G₁ =ᵐ[volume.restrict (Icc a b)] G₂) := by
  classical
  intro ref a b hab w P_L2 B C_drop hP_asm hP_ae hgrad hB_int hB_drop
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : SeparableSpace (Lp V 2 ref) := separableSpace_Lp_closed_subset_vec m (by norm_num)
  let G : ℝ → Lp V 2 ref := fun t ↦
    if ht : t ∈ Icc a b then (hgrad t ht).choose_spec.1.toLp (hgrad t ht).choose else 0
  have hG_prop : ∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ B t ∧
      ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
        -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref := by
    intro t ht
    have hgt : G t = (hgrad t ht).choose_spec.1.toLp (hgrad t ht).choose := dite_eq_left ht
    have hcoe : (G t : Ω → V) =ᵐ[ref] (hgrad t ht).choose := by
      rw [hgt]; exact (hgrad t ht).choose_spec.1.coeFn_toLp
    constructor
    · have hsq : ‖G t‖ ^ 2 = ∫ x, ‖(G t : Ω → V) x‖ ^ 2 ∂ref := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
      rw [hsq, integral_congr_ae (hcoe.mono fun x hx ↦ congrArg (fun y : V ↦ ‖y‖ ^ 2) hx)]
      exact (hgrad t ht).choose_spec.2.1
    · intro ξ hξ
      rw [(hgrad t ht).choose_spec.2.2 ξ hξ]
      exact integral_congr_ae (hcoe.mono fun x hx ↦ congrArg (fun y : V ↦ ⟪y, ξ x⟫) hx.symm)
  -- Separable Hilbert Pettis measurability on `Icc a b`.
  have hG_asm_Icc : AEStronglyMeasurable G (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_aemeasurable_inner_dense
      (compactInteriorPressureTests_dense_L2 m hc) ?_
    rintro η ⟨ξ, hξ, hη_ae⟩
    let divξ : Ω → ℝ := fun x ↦ LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
    have hdiv_mem : MemLp divξ 2 ref :=
      memLp_two_of_continuous_hasCompactSupport m
        hξ.continuous_divergence hξ.hasCompactSupport_divergence
    let divξ_L2 : Lp ℝ 2 ref := hdiv_mem.toLp divξ
    have hpair_asm : AEStronglyMeasurable (fun t : ℝ ↦ -⟪P_L2 t, divξ_L2⟫)
        (volume.restrict (Icc a b)) :=
      ((continuous_id.inner continuous_const).neg).comp_aestronglyMeasurable hP_asm
    refine hpair_asm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hP_ae] with t ht hPt
    have h1 : ⟪G t, η⟫ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae (hη_ae.mono fun x hx ↦ congrArg (inner ℝ ((G t : Ω → V) x)) hx)
    have h2 : ⟪P_L2 t, divξ_L2⟫ = pressurePairing ref (w t) ξ := by
      rw [MeasureTheory.L2.inner_def, pressurePairing]
      refine integral_congr_ae ?_
      filter_upwards [hPt, hdiv_mem.coeFn_toLp] with x hx1 hx2
      dsimp only [divξ_L2]
      simp only [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, divξ]
    rw [h1, h2, ← (hG_prop t ht).2 ξ hξ]
  have hres_eq : volume.restrict (Ioc a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hG_asm_Ioc : AEStronglyMeasurable G (volume.restrict (Ioc a b)) := by rwa [hres_eq]
  have hnorm_sq_int_Ioc : IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume := by
    refine hB_int.mono' (hG_asm_Ioc.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hG_prop t (Ioc_subset_Icc_self ht)).1
  have hG_memLp_Ioc : MemLp G 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hG_asm_Ioc).mpr hnorm_sq_int_Ioc
  have hG_memLp_Icc : MemLp G 2 (volume.restrict (Icc a b)) := by rwa [← hres_eq]
  let _ : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hG_int_Icc : IntegrableOn G (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hG_memLp_Icc.mono_exponent one_le_two)
  have hG_int_Ioc : IntegrableOn G (Ioc a b) volume :=
    memLp_one_iff_integrable.mp (hG_memLp_Ioc.mono_exponent one_le_two)
  have hG_drop : (∫ t in a..b, ‖G t‖ ^ 2) ≤ C_drop := by
    rw [intervalIntegral.integral_of_le hab]
    calc (∫ t in Ioc a b, ‖G t‖ ^ 2)
        ≤ ∫ t in Ioc a b, B t :=
          setIntegral_mono_on hnorm_sq_int_Ioc hB_int measurableSet_Ioc fun t ht ↦
            (hG_prop t (Ioc_subset_Icc_self ht)).1
      _ = ∫ t in a..b, B t := (intervalIntegral.integral_of_le hab).symm
      _ ≤ C_drop := hB_drop
  refine ⟨⟨G, hG_asm_Icc, hG_asm_Ioc, hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc,
    hG_prop, hnorm_sq_int_Ioc, hG_drop⟩, ?_⟩
  intro G₁ G₂ hG₁ hG₂
  filter_upwards [hG₁, hG₂] with t h1 h2
  exact unboundedWeakGradient_unique_L2 m hc h1 h2

/-! ### Closed-graph `H¹(int Ω)` Sobolev space on arbitrary closed Euclidean domains -/

/-- A compactly supported smooth interior test defines a continuous linear constraint on
`Lp ℝ 2 ref × Lp V 2 ref`, even when `Ω` is unbounded and `ref Ω = ∞`. -/
theorem exists_compactPressureTestFunctional (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] {ξ : V → V} (hξ : IsCompactInteriorPressureTest Ω ξ) :
    let ref := m.comap (Subtype.val : Ω → V)
    ∃ L : (Lp ℝ 2 ref × Lp V 2 ref) →L[ℝ] ℝ, ∀ z,
      L z = pressurePairing ref (z.1 : Ω → ℝ) ξ + ∫ x : Ω, ⟪(z.2 : Ω → V) x, ξ x⟫ ∂ref := by
  intro ref
  let d : Ω → ℝ := fun x ↦ LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
  have hd₂ : MemLp d 2 ref :=
    memLp_two_of_continuous_hasCompactSupport m
      hξ.continuous_divergence hξ.hasCompactSupport_divergence
  have hξ₂ : MemLp (fun x : Ω ↦ ξ x) 2 ref :=
    memLp_two_of_continuous_hasCompactSupport m hξ.1.continuous hξ.2.1
  let D := hd₂.toLp d
  let Y := hξ₂.toLp (fun x : Ω ↦ ξ x)
  refine ⟨((innerSL ℝ D).comp (ContinuousLinearMap.fst ℝ _ _)) +
    ((innerSL ℝ Y).comp (ContinuousLinearMap.snd ℝ _ _)), fun z ↦ ?_⟩
  change ⟪D, z.1⟫ + ⟪Y, z.2⟫ = _
  rw [real_inner_comm z.1 D, real_inner_comm z.2 Y]
  congr 1
  · rw [MeasureTheory.L2.inner_def, pressurePairing]
    apply integral_congr_ae
    filter_upwards [hd₂.coeFn_toLp] with x hx
    simp only [D, hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, d, mul_comm]
  · rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hξ₂.coeFn_toLp] with x hx
    rw [show (Y : Ω → V) x = ξ x from hx]

/-- Scalar and vector `L²(ref)` pairs satisfying the compactly supported interior test identities
for `ref = m.comap Subtype.val` on an arbitrary closed Euclidean domain `Ω`. For closed convex `Ω`
this is `H¹(int Ω)` in its weak-gradient graph representation (`m(∂Ω) = 0`, unique weak gradient). -/
noncomputable def unboundedInteriorPressureH1 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] :
    Submodule ℝ (Lp ℝ 2 (m.comap (Subtype.val : Ω → V)) × Lp V 2 (m.comap (Subtype.val : Ω → V))) :=
  ⨅ (ξ : V → V) (hξ : IsCompactInteriorPressureTest Ω ξ),
    (exists_compactPressureTestFunctional m hξ).choose.ker

/-- Membership in `unboundedInteriorPressureH1` is exactly the distributional weak-gradient
identity against all compactly supported smooth interior tests. -/
theorem mem_unboundedInteriorPressureH1_iff (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω]
    (z : Lp ℝ 2 (m.comap (Subtype.val : Ω → V)) × Lp V 2 (m.comap (Subtype.val : Ω → V))) :
    z ∈ unboundedInteriorPressureH1 m (Ω := Ω) ↔
      ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
        -pressurePairing (m.comap (Subtype.val : Ω → V)) (z.1 : Ω → ℝ) ξ =
          ∫ x : Ω, ⟪(z.2 : Ω → V) x, ξ x⟫ ∂(m.comap (Subtype.val : Ω → V)) := by
  simp only [unboundedInteriorPressureH1, Submodule.mem_iInf]
  constructor
  · intro h ξ hξ
    have he := h ξ hξ
    change (exists_compactPressureTestFunctional m hξ).choose z = 0 at he
    rw [(exists_compactPressureTestFunctional m hξ).choose_spec z] at he
    linarith
  · intro h ξ hξ
    change (exists_compactPressureTestFunctional m hξ).choose z = 0
    rw [(exists_compactPressureTestFunctional m hξ).choose_spec z, ← h ξ hξ, add_neg_cancel]

/-- The unbounded Sobolev graph `unboundedInteriorPressureH1` is closed in the product `L²` norm. -/
theorem isClosed_unboundedInteriorPressureH1 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] :
    IsClosed (unboundedInteriorPressureH1 m (Ω := Ω) :
      Set (Lp ℝ 2 (m.comap (Subtype.val : Ω → V)) × Lp V 2 (m.comap (Subtype.val : Ω → V)))) := by
  simp only [unboundedInteriorPressureH1, Submodule.coe_iInf]
  exact isClosed_iInter fun ξ ↦ isClosed_iInter fun hξ ↦
    (exists_compactPressureTestFunctional m hξ).choose.isClosed_ker

instance unboundedInteriorPressureH1_completeSpace (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] :
    CompleteSpace (unboundedInteriorPressureH1 m (Ω := Ω)) :=
  (isClosed_unboundedInteriorPressureH1 m (Ω := Ω)).completeSpace_coe

/-- Square-integrable scalar and gradient `L²(ref)` curves satisfying the weak-gradient identity
at **every** `t ∈ Icc a b` assemble into a single Bochner `MemLp ... 2` curve valued in the
closed Sobolev graph `unboundedInteriorPressureH1`, agreeing in both coordinates at **every**
`t ∈ Icc a b` (including endpoints). -/
theorem exists_memLp_unboundedInteriorPressureH1 (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] {a b : ℝ}
    {P : ℝ → Lp ℝ 2 (m.comap (Subtype.val : Ω → V))}
    {G : ℝ → Lp V 2 (m.comap (Subtype.val : Ω → V))}
    (hP : MemLp P 2 (volume.restrict (Icc a b)))
    (hG : MemLp G 2 (volume.restrict (Icc a b)))
    (htest : ∀ t ∈ Icc a b, ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing (m.comap (Subtype.val : Ω → V)) (P t : Ω → ℝ) ξ =
        ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂(m.comap (Subtype.val : Ω → V))) :
    ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
      MemLp U 2 (volume.restrict (Icc a b)) ∧
      ∀ t ∈ Icc a b, (U t).val = (P t, G t) := by
  classical
  let U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω) := fun t ↦ if h : t ∈ Icc a b then
    ⟨(P t, G t), (mem_unboundedInteriorPressureH1_iff m _).2 (htest t h)⟩ else 0
  have hU : ∀ t ∈ Icc a b, (U t).val = (P t, G t) := fun t ht ↦ by simp only [U, dite_eq_left ht]
  have hsm : AEStronglyMeasurable U (volume.restrict (Icc a b)) := by
    have hemb : Topology.IsEmbedding
        (Subtype.val : unboundedInteriorPressureH1 m (Ω := Ω) → _) := .subtypeVal
    apply hemb.aestronglyMeasurable_comp_iff.mp
    refine (hP.aestronglyMeasurable.prodMk hG.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (hU t ht).symm
  refine ⟨U, (hP.norm.add hG.norm).mono' hsm ?_, hU⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖(U t).val‖ ≤ ‖P t‖ + ‖G t‖
  rw [hU t ht, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end UnboundedWeakGradientBochner

end EVIPaper.Sec8
