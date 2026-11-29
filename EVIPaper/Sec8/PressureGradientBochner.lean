module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureTimeMeasurability
public import EVIPaper.Sec8.PressureGradient
public import EVIPaper.Found.M.SeparatedBlocks
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-! Time measurability and uniqueness of interior weak pressure gradients.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Convolution

/-! ### Measurability from pairings in a separable real Hilbert space -/

section HilbertPettis

/-- In any real inner product space, `edist x y` is the supremum of `ENNReal.ofReal (⟪x, s⟫ - ⟪y, s⟫)`
over any subset `S` of the closed unit ball whose closure contains the closed unit ball. -/
theorem edist_eq_iSup_inner_dense_unitBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS_sub : S ⊆ closedBall (0 : H) 1)
    (hS_dense : closedBall (0 : H) 1 ⊆ closure S) (x y : H) :
    edist x y = ⨆ s : S, ENNReal.ofReal (⟪x, (s : H)⟫ - ⟪y, (s : H)⟫) := by
  have hupper : (⨆ t : S, ENNReal.ofReal (⟪x, (t : H)⟫ - ⟪y, (t : H)⟫)) ≤
      ENNReal.ofReal (dist x y) := by
    refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← inner_sub_left, dist_eq_norm]
    have ht : ‖(t : H)‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hS_sub t.2
    exact (real_inner_le_norm (x - y) t).trans (by nlinarith [norm_nonneg (x - y)])
  have hne_top : (⨆ t : S, ENNReal.ofReal (⟪x, (t : H)⟫ - ⟪y, (t : H)⟫)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  rw [edist_dist]
  refine le_antisymm ?_ hupper
  rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : H := ‖x - y‖⁻¹ • (x - y)
    have hu_mem : u ∈ closedBall (0 : H) 1 := by
      simp only [mem_closedBall, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', le_refl]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hu_clos : u ∈ closure S := hS_dense hu_mem
    obtain ⟨s, hsS, hsu⟩ := Metric.mem_closure_iff.mp hu_clos (ε / ‖x - y‖) (div_pos hε hpos)
    have hdiff : |⟪x - y, u⟫ - ⟪x - y, s⟫| ≤ ‖x - y‖ * dist u s := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm (x - y) (u - s)).trans_eq (by rw [dist_eq_norm])
    have hinner_u : ⟪x - y, u⟫ = ‖x - y‖ := by
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hlt : ‖x - y‖ - ε < ⟪x - y, s⟫ := by
      have h1 : ‖x - y‖ * dist u s < ε := by
        have := mul_lt_mul_of_pos_left hsu hpos
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      have h2 : ⟪x - y, u⟫ - ⟪x - y, s⟫ ≤ |⟪x - y, u⟫ - ⟪x - y, s⟫| := le_abs_self _
      linarith
    have hle_iSup : ENNReal.ofReal (⟪x, s⟫ - ⟪y, s⟫) ≤
        ⨆ t : S, ENNReal.ofReal (⟪x, (t : H)⟫ - ⟪y, (t : H)⟫) :=
      le_iSup (fun t : S ↦ ENNReal.ofReal (⟪x, (t : H)⟫ - ⟪y, (t : H)⟫)) ⟨s, hsS⟩
    have hreal : ⟪x, s⟫ - ⟪y, s⟫ ≤
        (⨆ t : S, ENNReal.ofReal (⟪x, (t : H)⟫ - ⟪y, (t : H)⟫)).toReal := by
      by_cases hnn : 0 ≤ ⟪x, s⟫ - ⟪y, s⟫
      · rw [← ENNReal.toReal_ofReal hnn]
        exact ENNReal.toReal_mono hne_top hle_iSup
      · exact (le_of_not_ge hnn).trans ENNReal.toReal_nonneg
    rw [dist_eq_norm]
    rw [← inner_sub_left] at hreal
    linarith

/-- **Separable Hilbert Pettis measurability:** in a separable real inner product space `H`,
if `M : Submodule ℝ H` is dense (`M.topologicalClosure = ⊤`) and `t ↦ ⟪G t, ξ⟫` is `AEMeasurable`
for every `ξ ∈ M`, then `G : T → H` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_of_aemeasurable_inner_dense {T H : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
    {M : Submodule ℝ H} (hM_dense : M.topologicalClosure = ⊤)
    {G : T → H} (hG : ∀ ξ ∈ M, AEMeasurable (fun t : T ↦ ⟪G t, ξ⟫) μ) :
    AEStronglyMeasurable G μ := by
  classical
  let _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  -- Step 1: Pass `AEMeasurable (t ↦ ⟪G t, y⟫)` from dense `M` to all `y : H`.
  have hG_all : ∀ y : H, AEMeasurable (fun t : T ↦ ⟪G t, y⟫) μ := by
    intro y
    have hy_clos : y ∈ closure (M : Set H) := by
      change y ∈ (M.topologicalClosure : Set H)
      rw [hM_dense]
      trivial
    obtain ⟨ξ, hξM, hξ_lim⟩ := mem_closure_iff_seq_limit.mp hy_clos
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ hG (ξ n) (hξM n)) ?_
    exact ae_of_all _ fun t ↦ (continuous_const.inner continuous_id).tendsto y |>.comp hξ_lim
  -- Step 2: Countable dense subset `S` of the closed unit ball yields `AEMeasurable (edist (G ·) y)`.
  obtain ⟨S, hS_cnt, hS_sub, hS_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (closedBall (0 : H) 1)
  have : Countable S := hS_cnt.to_subtype
  have hG_edist : ∀ y : H, AEMeasurable (fun t : T ↦ edist (G t) y) μ := by
    intro y
    have hrew : (fun t : T ↦ edist (G t) y) =
        fun t : T ↦ ⨆ s : S, ENNReal.ofReal (⟪G t, (s : H)⟫ - ⟪y, (s : H)⟫) :=
      funext fun t ↦ edist_eq_iSup_inner_dense_unitBall hS_sub hS_dense (G t) y
    rw [hrew]
    exact AEMeasurable.iSup fun s : S ↦
      ENNReal.measurable_ofReal.comp_aemeasurable ((hG_all s).sub aemeasurable_const)
  -- Step 3: Pick a countable dense `D ⊆ H`, excise a single measurable null set `N`, and modify `G`.
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  let f : ∀ y : D, T → ℝ≥0∞ := fun y ↦ (hG_edist y).mk (fun t ↦ edist (G t) y)
  have hf_meas : ∀ y : D, Measurable (f y) := fun y ↦ (hG_edist y).measurable_mk
  have hf_ae : ∀ y : D, ∀ᵐ t ∂μ, edist (G t) y = f y t := fun y ↦ (hG_edist y).ae_eq_mk
  let E_bad : Set T := ⋃ y : D, {t | edist (G t) y ≠ f y t}
  have : Countable D := hD_cnt.to_subtype
  have hE_null : μ E_bad = 0 := measure_iUnion_null fun y ↦ ae_iff.mp (hf_ae y)
  let N : Set T := toMeasurable μ E_bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ E_bad
  have hN_null : μ N = 0 := by rw [measure_toMeasurable]; exact hE_null
  have hEN : E_bad ⊆ N := subset_toMeasurable μ E_bad
  let G' : T → H := fun t ↦ if t ∈ N then 0 else G t
  have hGG' : G' =ᵐ[μ] G := by
    have hcompl : ∀ᵐ t ∂μ, t ∉ N := ae_iff.mpr (by simpa using hN_null)
    filter_upwards [hcompl] with t ht
    simp [G', ht]
  have hG'_meas : Measurable G' := by
    apply measurable_of_measurable_edist_dense hD_cnt hD_dense
    intro y hyD
    have heq : (fun t : T ↦ edist (G' t) y) = fun t : T ↦ if t ∈ N then edist (0 : H) y else f ⟨y, hyD⟩ t := by
      funext t
      by_cases ht : t ∈ N
      · simp [G', ht]
      · simp only [G', ht, ↓reduceIte]
        by_contra hne
        exact ht (hEN (mem_iUnion.mpr ⟨⟨y, hyD⟩, hne⟩))
    rw [heq]
    exact Measurable.ite hN_meas measurable_const (hf_meas ⟨y, hyD⟩)
  exact hG'_meas.stronglyMeasurable.aestronglyMeasurable.congr hGG'

end HilbertPettis

/-! ### Density of interior smooth test fields and uniqueness of weak gradients -/

section InteriorTestDensity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Submodule of `Lp V 2 ref` formed by interior smooth pressure test fields `IsInteriorPressureTest K`. -/
noncomputable def interiorPressureTestSubmodule (m : Measure V) {K : Set V} (hK : IsCompact K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    Submodule ℝ (Lp V 2 ref) :=
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap (Subtype.val : K → V)
  { carrier := {f : Lp V 2 ref | ∃ ξ : V → V, IsInteriorPressureTest K ξ ∧
      (f : K → V) =ᵐ[ref] fun x : K ↦ ξ x}
    zero_mem' := ⟨0, ⟨contDiff_const, by simp⟩, Lp.coeFn_zero V 2 ref⟩
    add_mem' := by
      rintro f g ⟨ξ, hξ, hf⟩ ⟨η, hη, hg⟩
      refine ⟨ξ + η, ⟨hξ.1.add hη.1, (tsupport_add ξ η).trans (union_subset hξ.2 hη.2)⟩, ?_⟩
      filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd h1 h2
      change ((f + g : Lp V 2 ref) : K → V) x = ξ x + η x
      rw [hadd, Pi.add_apply, h1, h2]
    smul_mem' := by
      rintro a f ⟨ξ, hξ, hf⟩
      refine ⟨a • ξ, ⟨hξ.1.const_smul a, (tsupport_smul_subset_right (fun _ ↦ a) ξ).trans hξ.2⟩, ?_⟩
      filter_upwards [Lp.coeFn_smul a f, hf] with x hsmul h1
      change ((a • f : Lp V 2 ref) : K → V) x = a • ξ x
      rw [hsmul, Pi.smul_apply, h1] }

/-- **Fundamental lemma on a compact convex Euclidean body:** if `h : Lp V 2 ref` is orthogonal
to every interior smooth test field `ξ` (`IsInteriorPressureTest K ξ`), then `h = 0` in `Lp V 2 ref`. -/
theorem interiorPressureTests_orthogonal_eq_bot (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    ∀ h : Lp V 2 ref,
      (∀ ξ : V → V, IsInteriorPressureTest K ξ → ∫ x : K, ⟪(h : K → V) x, ξ x⟫ ∂ref = 0) →
      h = 0 := by
  classical
  intro hspace ref h h_orth
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  -- Extend `h : K → V` by zero outside `K` to an integrable function `f : V → V`.
  let f : V → V := fun x ↦ if hx : x ∈ K then (h : K → V) ⟨x, hx⟩ else 0
  have hf_comp : f ∘ (Subtype.val : K → V) = (h : K → V) := by
    funext x
    simp [f, x.2]
  have h_int_ref : Integrable (h : K → V) ref := (Lp.memLp h).integrable one_le_two
  have h_map : ref.map (Subtype.val : K → V) = m.restrict K :=
    map_comap_subtype_coe hK.measurableSet m
  have hf_intOn : IntegrableOn f K m := by
    rw [IntegrableOn, ← h_map, (MeasurableEmbedding.subtype_coe hK.measurableSet).integrable_map_iff]
    simpa only [hf_comp] using h_int_ref
  have hf_int : Integrable f m := by
    have hind : K.indicator f = f := by
      funext x
      by_cases hx : x ∈ K <;> simp [f, hx]
    rw [← hind, integrable_indicator_iff hK.measurableSet]
    exact hf_intOn
  -- Sequence of smooth bumps at `0` with `rIn = 1/(2(n+1))`, `rOut = 1/(n+1)`.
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
    Eventually.of_forall fun n ↦ by
      dsimp [φ]
      field_simp
      linarith
  have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := m) (g := f) (K := 2) hφ_lim hφ_ratio hf_int.locallyIntegrable
  -- For every `x₀ ∈ interior K` and large `n`, `((φ n).normed m ⋆ f) x₀ = 0`.
  have hf_zero_int : ∀ᵐ x₀ ∂m, x₀ ∈ interior K → f x₀ = 0 := by
    filter_upwards [hconv_ae] with x₀ hx₀_lim hx₀_int
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hev_zero : ∀ᶠ n : ℕ in atTop, ((φ n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] f) x₀ = 0 := by
      filter_upwards [hφ_lim.eventually (gt_mem_nhds hε)] with n hn
      have hcb_sub : closedBall x₀ (φ n).rOut ⊆ interior K :=
        (closedBall_subset_ball hn).trans hball_sub
      let c : V := ((φ n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] f) x₀
      have hc_eq : c = ∫ y, (φ n).normed m (x₀ - y) • f y ∂m := by
        dsimp [c]
        rw [convolution_eq_swap]
        rfl
      have hψ_cont : ContDiff ℝ ∞ (fun y : V ↦ (φ n).normed m (x₀ - y)) :=
        ((φ n).contDiff_normed (n := (⊤ : ℕ∞)) (μ := m)).comp (contDiff_const.sub contDiff_id)
      have hψ_supp : tsupport (fun y : V ↦ (φ n).normed m (x₀ - y)) ⊆ closedBall x₀ (φ n).rOut := by
        refine closure_minimal ?_ isClosed_closedBall
        intro y hy
        have hy' : x₀ - y ∈ Function.support ((φ n).normed m) := hy
        rw [(φ n).support_normed_eq, mem_ball_zero_iff] at hy'
        rw [mem_closedBall, dist_eq_norm_sub']
        exact hy'.le
      have hξ_test : IsInteriorPressureTest K (fun y : V ↦ (φ n).normed m (x₀ - y) • c) := by
        refine ⟨hψ_cont.smul contDiff_const, ?_⟩
        exact (tsupport_smul_subset_left _ _).trans (hψ_supp.trans hcb_sub)
      have hψ_bdd : ∃ B : ℝ, ∀ y : V, ‖(φ n).normed m (x₀ - y)‖ ≤ B := by
        have hcomp : HasCompactSupport (fun y : V ↦ (φ n).normed m (x₀ - y)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (φ n).rOut)
            (subset_tsupport _ |>.trans hψ_supp)
        obtain ⟨B, hB⟩ := hψ_cont.continuous.bounded_above_of_compact_support hcomp
        exact ⟨B, hB⟩
      obtain ⟨B, hB⟩ := hψ_bdd
      have hint_smul : Integrable (fun y : V ↦ (φ n).normed m (x₀ - y) • f y) m := by
        refine (hf_int.norm.const_mul B).mono'
          (hψ_cont.continuous.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
      have hinner_zero : ⟪c, c⟫ = 0 := by
        calc ⟪c, c⟫
            = ⟪∫ y, (φ n).normed m (x₀ - y) • f y ∂m, c⟫ := by rw [hc_eq]
          _ = ⟪c, ∫ y, (φ n).normed m (x₀ - y) • f y ∂m⟫ := real_inner_comm _ _
          _ = ∫ y, ⟪c, (φ n).normed m (x₀ - y) • f y⟫ ∂m := by
                exact ((innerSL ℝ c).integral_comp_comm hint_smul).symm
          _ = ∫ y, ⟪f y, (φ n).normed m (x₀ - y) • c⟫ ∂m := by
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                dsimp only
                rw [inner_smul_right, inner_smul_right, real_inner_comm]
          _ = ∫ y in K, ⟪f y, (φ n).normed m (x₀ - y) • c⟫ ∂m := by
                have hind : K.indicator (fun y ↦ ⟪f y, (φ n).normed m (x₀ - y) • c⟫) =
                    fun y ↦ ⟪f y, (φ n).normed m (x₀ - y) • c⟫ := by
                  funext y
                  by_cases hy : y ∈ K <;> simp [f, hy]
                rw [← integral_indicator hK.measurableSet, hind]
          _ = ∫ y : K, ⟪(h : K → V) y, (φ n).normed m (x₀ - y) • c⟫ ∂ref := by
                rw [← integral_subtype_comap hK.measurableSet]
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                simp [f, y.2]
          _ = 0 := h_orth _ hξ_test
      exact inner_self_eq_zero.mp hinner_zero
    exact tendsto_nhds_unique hx₀_lim (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  -- Combine with `m (frontier K) = 0` (`Convex.addHaar_frontier`) to get `f = 0` a.e. on `K`.
  have hfront : m (K \ interior K) = 0 := by
    have hsub : K \ interior K ⊆ frontier K := by
      rw [frontier, hK.isClosed.closure_eq]
    exact measure_mono_null hsub (hc.addHaar_frontier m)
  have hf_zero_K : ∀ᵐ x ∂m.restrict K, f x = 0 := by
    have h1 : ∀ᵐ x ∂m.restrict K, x ∈ interior K → f x = 0 :=
      ae_restrict_of_ae hf_zero_int
    have h2 : ∀ᵐ x ∂m.restrict K, x ∈ interior K := by
      rw [ae_restrict_iff' hK.measurableSet]
      have : {x | ¬(x ∈ K → x ∈ interior K)} = K \ interior K := by
        ext x; simp [not_imp]
      rw [ae_iff, this]
      exact hfront
    filter_upwards [h1, h2] with x hx1 hx2 using hx1 hx2
  -- Pull back `f = 0` a.e. on `m.restrict K` to `h = 0` a.e. on `ref`, hence `h = 0` in `Lp V 2 ref`.
  rw [Lp.ext_iff]
  have h_zero_ref : ∀ᵐ x : K ∂ref, (h : K → V) x = 0 := by
    rw [← h_map, (MeasurableEmbedding.subtype_coe hK.measurableSet).ae_map_iff] at hf_zero_K
    filter_upwards [hf_zero_K] with x hx
    simpa [f, x.2] using hx
  exact EventuallyEq.trans h_zero_ref (Lp.coeFn_zero V 2 ref).symm

/-- The submodule of `Lp V 2 ref` given by interior smooth pressure test fields is dense in `Lp V 2 ref`. -/
theorem interiorPressureTests_dense_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (interiorPressureTestSubmodule m hK).topologicalClosure = ⊤ := by
  intro hspace
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro h hh
  apply interiorPressureTests_orthogonal_eq_bot m hK hc h
  intro ξ hξ
  have hξ_memLp : MemLp (fun x : K ↦ ξ x) 2 ref :=
    (hξ.1.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hξ_in : hξ_memLp.toLp (fun x : K ↦ ξ x) ∈ interiorPressureTestSubmodule m hK :=
    ⟨ξ, hξ, hξ_memLp.coeFn_toLp⟩
  have hinner : ⟪hξ_memLp.toLp (fun x : K ↦ ξ x), h⟫ = 0 :=
    (Submodule.mem_orthogonal _ h).mp hh _ hξ_in
  rw [real_inner_comm, MeasureTheory.L2.inner_def] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [hξ_memLp.coeFn_toLp] with x hx
  rw [hx]

/-- Two `Lp V 2 ref` weak gradients of the same pressure `w` on a compact convex body are equal. -/
theorem weakGradient_unique_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    ∀ {w : K → ℝ} {g₁ g₂ : Lp V 2 ref},
      (∀ ξ : V → V, IsInteriorPressureTest K ξ →
        -pressurePairing ref w ξ = ∫ x : K, ⟪(g₁ : K → V) x, ξ x⟫ ∂ref) →
      (∀ ξ : V → V, IsInteriorPressureTest K ξ →
        -pressurePairing ref w ξ = ∫ x : K, ⟪(g₂ : K → V) x, ξ x⟫ ∂ref) →
      g₁ = g₂ := by
  intro hspace ref w g₁ g₂ hg₁ hg₂
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  apply sub_eq_zero.mp
  apply interiorPressureTests_orthogonal_eq_bot m hK hc (g₁ - g₂)
  intro ξ hξ
  have hξ_mem : MemLp (fun x : K ↦ ξ x) 2 ref :=
    (hξ.1.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun x : K ↦ ⟪(g₁ : K → V) x, ξ x⟫) ref := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) g₁ (hξ_mem.toLp (fun x : K ↦ ξ x))
    refine hi.congr ?_
    filter_upwards [hξ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hint2 : Integrable (fun x : K ↦ ⟪(g₂ : K → V) x, ξ x⟫) ref := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) g₂ (hξ_mem.toLp (fun x : K ↦ ξ x))
    refine hi.congr ?_
    filter_upwards [hξ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hsub_ae : (fun x : K ↦ ⟪((g₁ - g₂ : Lp V 2 ref) : K → V) x, ξ x⟫) =ᵐ[ref]
      fun x : K ↦ ⟪(g₁ : K → V) x, ξ x⟫ - ⟪(g₂ : K → V) x, ξ x⟫ := by
    filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left]
  rw [integral_congr_ae hsub_ae, integral_sub hint1 hint2, ← hg₁ ξ hξ, ← hg₂ ξ hξ, sub_self]

end InteriorTestDensity

/-! ### Bochner square-integrability of weak gradients -/

section WeakGradientBochner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_pressureTestDivergence {K : Set V} {ξ : V → V}
    (hξ : IsInteriorPressureTest K ξ) :
    Continuous (fun x : K ↦ LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap) := by
  simp only [← fderiv_det_endomorphism_one_apply]
  exact (fderiv ℝ (fun A : V →L[ℝ] V ↦ A.det) 1).continuous.comp
    ((hξ.1.continuous_fderiv (by norm_num)).comp continuous_subtype_val)

/-- **Abstract compact weak-gradient Bochner `L²` theorem:** given an `AEStronglyMeasurable`
`L²(ref)` pressure curve `P_L2` on `[a, b]` agreeing with `w t` a.e. in space for a.e. `t ∈ [a, b]`,
together with pointwise `L²(ref)` weak gradients bounded by an integrable majorant `B` on `(a, b]`,
there is a unique (up to a.e. equality on `[a, b]`) `Lp V 2 ref`-valued weak-gradient curve `G`
which is `AEStronglyMeasurable`, `MemLp G 2`, and `IntegrableOn` on both `Icc a b` and `Ioc a b`,
with `(∫ t in a..b, ‖G t‖ ^ 2) ≤ C_drop`. -/
theorem weakGradient_bochner_of_pressure_L2 (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    ∀ {a b : ℝ}, a ≤ b →
      ∀ {w : ℝ → K → ℝ} {P_L2 : ℝ → Lp ℝ 2 ref} {B : ℝ → ℝ} {C_drop : ℝ},
      AEStronglyMeasurable P_L2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : K → ℝ) =ᵐ[ref] w t) →
      (∀ t ∈ Icc a b, ∃ g : K → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ B t ∧
        ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref (w t) ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref) →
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
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ C_drop) ∧
      (∀ G₁ G₂ : ℝ → Lp V 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G₁ t : K → V) x, ξ x⟫ ∂ref) →
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G₂ t : K → V) x, ξ x⟫ ∂ref) →
        G₁ =ᵐ[volume.restrict (Icc a b)] G₂) := by
  intro hspace ref a b hab w P_L2 B C_drop hP_asm hP_ae hgrad hB_int hB_drop
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : SeparableSpace (Lp V 2 ref) := separableSpace_Lp_compact_vec ref (by norm_num)
  -- Construct G : ℝ → Lp V 2 ref via pointwise choice on Icc a b.
  let G : ℝ → Lp V 2 ref := fun t ↦
    if ht : t ∈ Icc a b then (hgrad t ht).choose_spec.1.toLp (hgrad t ht).choose else 0
  have hG_prop : ∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ B t ∧
      ∀ ξ : V → V, IsInteriorPressureTest K ξ →
        -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref := by
    intro t ht
    have hgt : G t = (hgrad t ht).choose_spec.1.toLp (hgrad t ht).choose := by
      dsimp only [G]; split_ifs; rfl
    have hcoe : (G t : K → V) =ᵐ[ref] (hgrad t ht).choose := by
      rw [hgt]; exact (hgrad t ht).choose_spec.1.coeFn_toLp
    constructor
    · have hsq : ‖G t‖ ^ 2 = ∫ x, ‖(G t : K → V) x‖ ^ 2 ∂ref := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
      rw [hsq, integral_congr_ae (hcoe.mono fun x hx ↦ congrArg (fun y : V ↦ ‖y‖ ^ 2) hx)]
      exact (hgrad t ht).choose_spec.2.1
    · intro ξ hξ
      rw [(hgrad t ht).choose_spec.2.2 ξ hξ]
      exact integral_congr_ae (hcoe.mono fun x hx ↦ congrArg (fun y : V ↦ ⟪y, ξ x⟫) hx.symm)
  -- Prove AEStronglyMeasurable G (volume.restrict (Icc a b)) via Hilbert Pettis on interior test fields.
  have hG_asm_Icc : AEStronglyMeasurable G (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_aemeasurable_inner_dense
      (interiorPressureTests_dense_L2 m hK hc) ?_
    rintro η ⟨ξ, hξ, hη_ae⟩
    let divξ : K → ℝ := fun x ↦ LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
    have hdiv_cont : Continuous divξ := continuous_pressureTestDivergence hξ
    have hdiv_mem : MemLp divξ 2 ref :=
      hdiv_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let divξ_L2 : Lp ℝ 2 ref := hdiv_mem.toLp divξ
    have hpair_asm : AEStronglyMeasurable (fun t : ℝ ↦ -⟪P_L2 t, divξ_L2⟫)
        (volume.restrict (Icc a b)) :=
      ((continuous_id.inner continuous_const).neg).comp_aestronglyMeasurable hP_asm
    refine hpair_asm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hP_ae] with t ht hPt
    have h1 : ⟪G t, η⟫ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae (hη_ae.mono fun x hx ↦ congrArg (inner ℝ ((G t : K → V) x)) hx)
    have h2 : ⟪P_L2 t, divξ_L2⟫ = pressurePairing ref (w t) ξ := by
      rw [MeasureTheory.L2.inner_def, pressurePairing]
      refine integral_congr_ae ?_
      filter_upwards [hPt, hdiv_mem.coeFn_toLp] with x hx1 hx2
      dsimp only [divξ_L2]
      simp only [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, divξ]
    rw [h1, h2, ← (hG_prop t ht).2 ξ hξ]
  -- Identify `volume.restrict (Ioc a b)` and `volume.restrict (Icc a b)`.
  have hres_eq : volume.restrict (Ioc a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hG_asm_Ioc : AEStronglyMeasurable G (volume.restrict (Ioc a b)) := by
    rwa [hres_eq]
  have hnorm_sq_int_Ioc : IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume := by
    refine hB_int.mono' (hG_asm_Ioc.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hG_prop t (Ioc_subset_Icc_self ht)).1
  have hG_memLp_Ioc : MemLp G 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hG_asm_Ioc).mpr hnorm_sq_int_Ioc
  have hG_memLp_Icc : MemLp G 2 (volume.restrict (Icc a b)) := by
    rwa [← hres_eq]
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
        ≤ ∫ t in Ioc a b, B t := by
          refine setIntegral_mono_on hnorm_sq_int_Ioc hB_int measurableSet_Ioc fun t ht ↦ ?_
          exact (hG_prop t (Ioc_subset_Icc_self ht)).1
      _ = ∫ t in a..b, B t := (intervalIntegral.integral_of_le hab).symm
      _ ≤ C_drop := hB_drop
  refine ⟨⟨G, hG_asm_Icc, hG_asm_Ioc, hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc,
    hG_prop, hnorm_sq_int_Ioc, hG_drop⟩, ?_⟩
  intro G₁ G₂ hG₁ hG₂
  filter_upwards [hG₁, hG₂] with t h1 h2
  exact weakGradient_unique_L2 m hK hc h1 h2

end WeakGradientBochner

section InteriorSobolevSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (ref : Measure K) [IsFiniteMeasure ref]

/-- An interior test defines a continuous linear constraint on the pressure and gradient.
Author: codex. -/
theorem exists_pressureTestFunctional {ξ : V → V} (hξ : IsInteriorPressureTest K ξ) :
    ∃ L : (Lp ℝ 2 ref × Lp V 2 ref) →L[ℝ] ℝ, ∀ z,
      L z = pressurePairing ref (z.1 : K → ℝ) ξ + ∫ x : K, ⟪(z.2 : K → V) x, ξ x⟫ ∂ref := by
  let d : K → ℝ := fun x ↦ LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
  have hd : Continuous d := continuous_pressureTestDivergence hξ
  have hd₂ : MemLp d 2 ref := hd.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hξ₂ : MemLp (fun x : K ↦ ξ x) 2 ref :=
    (hξ.1.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let D := hd₂.toLp d
  let Y := hξ₂.toLp (fun x : K ↦ ξ x)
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
    rw [show (Y : K → V) x = ξ x from hx]

/-- Scalar and vector `L²` pairs satisfying the interior test identities for `ref`.
For a convex body with restricted Haar measure this is `H¹(int K)` in its weak-gradient
graph representation: the boundary is null and the gradient is unique. The product norm
is the maximum of the two coordinate norms, equivalent to the square-sum norm.
Author: codex. -/
noncomputable def interiorPressureH1 : Submodule ℝ (Lp ℝ 2 ref × Lp V 2 ref) :=
  ⨅ (ξ : V → V) (hξ : IsInteriorPressureTest K ξ), (exists_pressureTestFunctional ref hξ).choose.ker

/-- Membership is exactly the distributional identity against all smooth interior tests. -/
theorem mem_interiorPressureH1_iff (z : Lp ℝ 2 ref × Lp V 2 ref) :
    z ∈ interiorPressureH1 ref ↔ ∀ ξ : V → V, IsInteriorPressureTest K ξ →
      -pressurePairing ref (z.1 : K → ℝ) ξ = ∫ x : K, ⟪(z.2 : K → V) x, ξ x⟫ ∂ref := by
  simp only [interiorPressureH1, Submodule.mem_iInf]
  constructor
  · intro h ξ hξ
    have he := h ξ hξ
    change (exists_pressureTestFunctional ref hξ).choose z = 0 at he
    rw [(exists_pressureTestFunctional ref hξ).choose_spec z] at he
    linarith
  · intro h ξ hξ
    change (exists_pressureTestFunctional ref hξ).choose z = 0
    rw [(exists_pressureTestFunctional ref hξ).choose_spec z, ← h ξ hξ, add_neg_cancel]

/-- The Sobolev graph is closed in the product norm. -/
theorem isClosed_interiorPressureH1 :
    IsClosed (interiorPressureH1 ref : Set (Lp ℝ 2 ref × Lp V 2 ref)) := by
  simp only [interiorPressureH1, Submodule.coe_iInf]
  exact isClosed_iInter fun ξ ↦ isClosed_iInter fun hξ ↦
    (exists_pressureTestFunctional ref hξ).choose.isClosed_ker

instance interiorPressureH1_completeSpace : CompleteSpace (interiorPressureH1 ref) :=
  (isClosed_interiorPressureH1 ref).completeSpace_coe

/-- Square-integrable coordinates satisfying the weak derivative identity on `[a,b]`
give a square-integrable map into the Sobolev graph itself. The construction preserves
both coordinates at every time of the interval, including its endpoints. -/
theorem exists_memLp_interiorPressureH1 {a b : ℝ} {P : ℝ → Lp ℝ 2 ref} {G : ℝ → Lp V 2 ref}
    (hP : MemLp P 2 (volume.restrict (Icc a b))) (hG : MemLp G 2 (volume.restrict (Icc a b)))
    (htest : ∀ t ∈ Icc a b, ∀ ξ : V → V, IsInteriorPressureTest K ξ →
      -pressurePairing ref (P t : K → ℝ) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref) :
    ∃ U : ℝ → interiorPressureH1 ref, MemLp U 2 (volume.restrict (Icc a b)) ∧
      ∀ t ∈ Icc a b, (U t).val = (P t, G t) := by
  classical
  let U : ℝ → interiorPressureH1 ref := fun t ↦ if h : t ∈ Icc a b then
    ⟨(P t, G t), (mem_interiorPressureH1_iff ref _).2 (htest t h)⟩ else 0
  have hU : ∀ t ∈ Icc a b, (U t).val = (P t, G t) := fun t ht ↦ by simp only [U, dite_eq_left ht]
  have hsm : AEStronglyMeasurable U (volume.restrict (Icc a b)) := by
    have hemb : Topology.IsEmbedding (Subtype.val : interiorPressureH1 ref → _) := .subtypeVal
    apply hemb.aestronglyMeasurable_comp_iff.mp
    refine (hP.aestronglyMeasurable.prodMk hG.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (hU t ht).symm
  refine ⟨U, (hP.norm.add hG.norm).mono' hsm ?_, hU⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖(U t).val‖ ≤ ‖P t‖ + ‖G t‖
  rw [hU t ht, Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end InteriorSobolevSpace

end EVIPaper.Sec8
