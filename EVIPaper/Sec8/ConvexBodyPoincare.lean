module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Sec8.InteriorMollification
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Convex-domain Poincaré inequality by integration over line segments.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.ConvexPoincare

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pairwise variance identity for a finite nonzero measure. -/
theorem variance_identity {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf₂ : Integrable (fun x ↦ f x^2) μ)
    (hμ : 0 < μ.real univ) :
    (∫ x, ∫ y, (f x-f y)^2 ∂μ ∂μ) =
      2 * μ.real univ * ∫ x, (f x - (∫ y, f y ∂μ)/μ.real univ)^2 ∂μ := by
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x^2 ∂μ
  let v := μ.real univ
  have hpol (s : ℝ) : (∫ y, (f y-s)^2 ∂μ) = b-2*s*a+v*s^2 := by
    have hsub : Integrable (fun y ↦ f y^2 - 2*s*f y) μ := hf₂.sub (hf.const_mul _)
    have h (y : X) : (f y-s)^2 = (f y)^2-2*s*f y+s^2 := by ring
    simp_rw [h]
    rw [integral_add hsub (integrable_const _), integral_sub hf₂ (hf.const_mul _),
      integral_const_mul, integral_const, smul_eq_mul]
  have hdouble (x : X) : (∫ y, (f x-f y)^2 ∂μ) = b-2*a*f x+v*f x^2 := by
    simp_rw [show ∀ y, (f x-f y)^2 = (f y-f x)^2 by intro y; ring]
    rw [hpol]; ring
  simp_rw [hdouble]
  have hsub : Integrable (fun x ↦ b-2*a*f x) μ := (integrable_const b).sub (hf.const_mul _)
  rw [hpol, integral_add hsub (hf₂.const_mul v),
    integral_sub (integrable_const b) (hf.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul]
  change v*b-2*a*a+v*b = 2*v*(b-2*(a/v)*a+v*(a/v)^2)
  have hv : v ≠ 0 := hμ.ne'
  field_simp
  ring

private theorem unit_integral_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t)^2 ≤ ∫ t in Icc (0:ℝ) 1, f t^2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  let a := ∫ t, f t ∂μ
  have hi : Integrable f μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hi₂ : Integrable (fun t ↦ f t^2) μ := (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hn := integral_nonneg (μ := μ) fun t ↦ sq_nonneg (f t-a)
  have he (t : ℝ) : (f t-a)^2 = f t^2 - (2*a)*f t + a^2 := by ring
  simp_rw [he] at hn
  have hsub : Integrable (fun t ↦ f t^2-2*a*f t) μ := hi₂.sub (hi.const_mul _)
  rw [integral_add hsub (integrable_const (a^2)), integral_sub hi₂ (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hn
  change a^2 ≤ _
  change 0 ≤ _ - 2*a*a + a^2 at hn
  linarith

private def segmentPoint (t : ℝ) (x y : V) : V := (1-t) • x+t • y

omit [FiniteDimensional ℝ V] in
private theorem segment_sq (f : V → ℝ) (hf : ContDiff ℝ 1 f) (x y : V) :
    (f x-f y)^2 ≤ ‖y-x‖^2 * ∫ t in Icc (0:ℝ) 1, ‖fderiv ℝ f (segmentPoint t x y)‖^2 := by
  let D (t : ℝ) := fderiv ℝ f (segmentPoint t x y) (y-x)
  have hpath (t : ℝ) : segmentPoint t x y = x + t • (y-x) := by
    dsimp [segmentPoint]; module
  have hder (t : ℝ) : HasDerivAt (fun s ↦ f (segmentPoint s x y)) (D t) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ x+s • (y-x)) (y-x) t := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const (y-x)).const_add x)
    change HasDerivAt (fun s ↦ f (segmentPoint s x y)) ((fderiv ℝ f (segmentPoint t x y)) (y-x)) t
    simp_rw [hpath]
    exact (hf.differentiable one_ne_zero (x+t • (y-x))).hasFDerivAt.comp_hasDerivAt t hl
  have hcont : Continuous (fun t ↦ segmentPoint t x y) := by unfold segmentPoint; fun_prop
  have hd : Continuous D := ((hf.continuous_fderiv one_ne_zero).comp hcont).clm_apply continuous_const
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ ↦ hder t) (hd.intervalIntegrable _ _)
  simp [segmentPoint] at hh
  have hupper (t : ℝ) : D t^2 ≤ ‖y-x‖^2 * ‖fderiv ℝ f (segmentPoint t x y)‖^2 := by
    have h := (fderiv ℝ f (segmentPoint t x y)).le_opNorm (y-x)
    change ‖D t‖ ≤ _ at h
    have hz := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, mul_comm (‖y-x‖^2)] using hz
  calc (f x-f y)^2 = (∫ t in (0:ℝ)..1, D t)^2 := by rw [hh]; ring
       _ ≤ ∫ t in Icc (0:ℝ) 1, D t^2 := unit_integral_sq _ hd
       _ ≤ ∫ t in Icc (0:ℝ) 1, ‖y-x‖^2 * ‖fderiv ℝ f (segmentPoint t x y)‖^2 := by
         apply integral_mono ((hd.pow 2).continuousOn.integrableOn_compact isCompact_Icc) _ hupper
         exact ((continuous_const.mul (((hf.continuous_fderiv one_ne_zero).comp hcont).norm.pow 2)).continuousOn).integrableOn_compact isCompact_Icc
       _ = _ := integral_const_mul ..

variable [MeasurableSpace V] [BorelSpace V]

private theorem half_segment (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) {F : V → ℝ} (hf : Continuous F) (hn : ∀ x, 0 ≤ F x)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) {y : V} (hy : y ∈ K) :
    (∫ x in K, F (segmentPoint t x y) ∂m) ≤ 2^Module.finrank ℝ V * ∫ x in K, F x ∂m := by
  let v := t • y
  let a := 1-t
  have ha : 0 < a := by dsimp [a]; linarith
  let g := K.indicator F
  have hgi : Integrable g m := (integrable_indicator_iff hK.measurableSet).mpr
    (hf.continuousOn.integrableOn_compact hK)
  have hA : Integrable (fun z ↦ g (z+v)) m :=
    ((measurePreserving_add_right m v).integrable_comp_emb (Homeomorph.addRight v).measurableEmbedding).mpr hgi
  have hgl := setIntegral_le_integral (s := K) (hA.comp_smul ha.ne')
    (ae_of_all _ fun z ↦ indicator_nonneg (fun x _ ↦ hn x) _)
  have he (x : V) (hx : x ∈ K) : F (segmentPoint t x y) = g (a • x + v) :=
    (indicator_of_mem (hc hx hy ha.le ht (by dsimp [a]; ring)) F).symm
  have hmul : a⁻¹ ≤ 2 := (inv_le_comm₀ ha (by norm_num : (0:ℝ)<2)).mpr (by dsimp [a]; linarith)
  rw [setIntegral_congr_fun hK.measurableSet he]
  calc _ ≤ ∫ x, g (a • x+v) ∂m := hgl
       _ = (a^Module.finrank ℝ V)⁻¹ * ∫ x in K, F x ∂m := by
         rw [m.integral_comp_smul_of_nonneg (fun z ↦ g (z+v)) a (hR := ha.le)]
         rw [integral_add_right_eq_self, integral_indicator hK.measurableSet]; rfl
       _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hmul _)
         (integral_nonneg hn)

private theorem swap_compact {E F : Type*} [MetricSpace E] [MetricSpace F] [MeasurableSpace E]
    [MeasurableSpace F] [BorelSpace E] [BorelSpace F] [SecondCountableTopology E]
    [SecondCountableTopology F] (μ : Measure E) (ν : Measure F)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] [SFinite μ] [SFinite ν]
    {A : Set E} {B : Set F} (hA : IsCompact A) (hB : IsCompact B)
    {f : E → F → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in A, ∫ y in B, f x y ∂ν ∂μ) = ∫ y in B, ∫ x in A, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hA.prod hB)

private theorem av_cont {E : Type*} [MetricSpace E] [LocallyCompactSpace E] (m : Measure V)
    [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K) {f : E → V → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun z ↦ ∫ x in K, f z x ∂m :=
  continuous_parametric_integral_of_continuous hf hK

/-- Mean occupation of straight segments, with the dimension factor from the change
of variables in the endpoint whose coefficient is at least one half. -/
private theorem average_segments (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) {F : V → ℝ} (hf : Continuous F)
    (hn : ∀ x, 0 ≤ F x) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x in K, ∫ y in K, F (segmentPoint t x y) ∂m ∂m) ≤
      m.real K * (2^Module.finrank ℝ V * ∫ z in K, F z ∂m) := by
  have bound {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1/2) :
      (∫ y in K, ∫ x in K, F (segmentPoint s x y) ∂m ∂m) ≤
        m.real K * (2^Module.finrank ℝ V * ∫ z in K, F z ∂m) := by
    let B := 2^Module.finrank ℝ V * ∫ z in K, F z ∂m
    have hc' : Continuous (fun y ↦ ∫ x in K, F (segmentPoint s x y) ∂m) :=
      av_cont m hK (by unfold Function.uncurry segmentPoint; fun_prop)
    have h := setIntegral_mono_on (hc'.continuousOn.integrableOn_compact hK)
      (integrableOn_const (μ := m) (C := B) hK.measure_ne_top) hK.measurableSet
      (fun y hy ↦ half_segment m hK hc hf hn h₀ h₁ hy)
    simpa only [setIntegral_const, smul_eq_mul] using h
  by_cases h : t ≤ 1/2
  · rw [swap_compact m m hK hK (f := fun x y ↦ F (segmentPoint t x y))
      (by unfold Function.uncurry segmentPoint; fun_prop)]
    exact bound ht.1 h
  · have hother (x y : V) : segmentPoint t x y = segmentPoint (1-t) y x := by
      dsimp [segmentPoint]; rw [sub_sub_cancel]; apply add_comm
    simp_rw [hother]
    exact bound (sub_nonneg.mpr ht.2) (by linarith)

theorem smooth_pairwise (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in K, ∫ y in K, (f x-f y)^2 ∂m ∂m) ≤
      diam K^2 * (m.real K * (2^Module.finrank ℝ V * ∫ z in K, ‖fderiv ℝ f z‖^2 ∂m)) := by
  let T := Icc (0:ℝ) 1
  let D := diam K^2
  let F (z : V) := ‖fderiv ℝ f z‖^2
  have hF : Continuous F := (hf.continuous_fderiv one_ne_zero).norm.pow 2
  have hpos (z : V) : 0 ≤ F z := sq_nonneg _
  let A (x y : V) (t : ℝ) := F (segmentPoint t x y)
  have hcA : Continuous (fun z : (V × V) × ℝ ↦ A z.1.1 z.1.2 z.2) := by
    dsimp [A, segmentPoint]; fun_prop
  have hcInt : Continuous (fun z : V × V ↦ ∫ t in T, A z.1 z.2 t) :=
    continuous_parametric_integral_of_continuous hcA isCompact_Icc
  have he (x y : V) (hx : x ∈ K) (hy : y ∈ K) :
      (f x-f y)^2 ≤ D*(∫ t in T, A x y t) := by
    have hd : ‖y-x‖ ≤ diam K := by simpa [dist_eq_norm] using dist_le_diam_of_mem hK.isBounded hy hx
    exact (segment_sq f hf x y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (integral_nonneg fun _ ↦ hpos _))
  have hi {u : V → ℝ} (h : Continuous u) : IntegrableOn u K m := h.continuousOn.integrableOn_compact hK
  have hbound (x : V) (hx : x ∈ K) :
      (∫ y in K, (f x-f y)^2 ∂m) ≤ ∫ y in K, D*(∫ t in T, A x y t) ∂m := by
    have hl : Continuous (fun y ↦ (f x-f y)^2) := (continuous_const.sub hf.continuous).pow 2
    have hr : Continuous (fun y ↦ D*(∫ t in T, A x y t)) :=
      (continuous_const (y := D)).mul (hcInt.comp (f := fun y : V ↦ (x,y))
        ((continuous_const (y := x)).prodMk (continuous_id (X := V))))
    exact setIntegral_mono_on (hi hl) (hi hr) hK.measurableSet (fun y hy ↦ he x y hx hy)
  have hl : Continuous (fun x ↦ ∫ y in K, (f x-f y)^2 ∂m) :=
    av_cont m hK (f := fun x y ↦ (f x-f y)^2)
      (((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).pow 2)
  have hr : Continuous (fun x ↦ ∫ y in K, D*(∫ t in T, A x y t) ∂m) :=
    av_cont m hK (f := fun x y ↦ D*(∫ t in T, A x y t)) ((continuous_const (y := D)).mul hcInt)
  have hb := setIntegral_mono_on (hi hl) (hi hr) hK.measurableSet hbound
  simp_rw [integral_const_mul] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hinner (x : V) : (∫ y in K, ∫ t in T, A x y t ∂volume ∂m) = ∫ t in T, ∫ y in K, A x y t ∂m :=
    swap_compact m volume hK isCompact_Icc (f := fun y t ↦ A x y t) (by dsimp [Function.uncurry, A, segmentPoint]; fun_prop)
  simp_rw [hinner]
  have hcY : Continuous (fun z : V × ℝ ↦ ∫ y in K, A z.1 y z.2 ∂m) :=
    av_cont m hK (f := fun (z : V × ℝ) y ↦ A z.1 y z.2) (by dsimp [Function.uncurry, A, segmentPoint]; fun_prop)
  rw [swap_compact m volume hK isCompact_Icc (f := fun x t ↦ ∫ y in K, A x y t ∂m) hcY]
  have hcXY : Continuous (fun t ↦ ∫ x in K, ∫ y in K, A x y t ∂m ∂m) :=
    av_cont m hK (f := fun t x ↦ ∫ y in K, A x y t ∂m) (hcY.comp (f := Prod.swap) continuous_swap)
  have bound := setIntegral_mono_on (hcXY.continuousOn.integrableOn_compact isCompact_Icc)
    (integrableOn_const (μ := volume) (C := m.real K * (2^Module.finrank ℝ V * ∫ z in K, F z ∂m)) isCompact_Icc.measure_ne_top)
    measurableSet_Icc (fun t ht ↦ average_segments m hK hc hF hpos ht)
  simpa only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_mul] using bound

/-- Lemma 8.14 for a continuously differentiable function, with the exact geometric constant. -/
theorem smooth (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hvol : 0 < m.real K) (hd : 1 ≤ Module.finrank ℝ V)
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in K, (f x - (∫ y in K, f y ∂m)/m.real K)^2 ∂m) ≤
      2^(Module.finrank ℝ V-1)*diam K^2 * (∫ z in K, ‖fderiv ℝ f z‖^2 ∂m) := by
  let μ := m.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hμ : μ.real univ = m.real K := by simp [μ, Measure.real]
  have hround := variance_identity μ (hf.continuous.continuousOn.integrableOn_compact hK)
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact hK) (hμ ▸ hvol)
  rw [hμ] at hround
  have hpair := smooth_pairwise m hK hc hf
  change (∫ x, ∫ y, (f x-f y)^2 ∂μ ∂μ) ≤ _ at hpair
  rw [hround] at hpair
  have hpow : (2:ℝ)^Module.finrank ℝ V = 2^(Module.finrank ℝ V-1)*2 := by
    nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ]
  rw [hpow] at hpair
  apply (le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ)<2) hvol))
  exact hpair.trans_eq (by ring)

open InteriorMollification
open scoped ENNReal InnerProductSpace

/-- Pass a nonnegative estimate on inset pairs to the original convex body.
The integrand may depend on both endpoints. -/
theorem integrable_pair_exhaustion {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hr₀ : Tendsto r atTop (𝓝 0))
    {F : V × V → ℝ} {Fₙ : ℕ → V × V → ℝ} (hcont : ∀ n, Continuous (Fₙ n))
    (hpos : ∀ n z, 0 ≤ Fₙ n z) (hF : AEStronglyMeasurable F ((volume.restrict K).prod (volume.restrict K)))
    (hlim : ∀ᵐ z ∂(volume.restrict K).prod (volume.restrict K), Tendsto (fun n ↦ Fₙ n z) atTop (𝓝 (F z)))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, (∫ x in inset K (r n), ∫ y in inset K (r n), Fₙ n (x,y)) ≤ B) :
    Integrable F ((volume.restrict K).prod (volume.restrict K)) ∧ (∫ x in K, ∫ y in K, F (x,y)) ≤ B := by
  classical
  let μ : Measure V := volume.restrict K
  let S n := inset K (r n)
  have hcS n : IsCompact (S n) := isCompact_inset hK (hr n)
  have hsub n : S n ⊆ K := inset_subset (hr n)
  let H n := (S n ×ˢ S n).indicator (Fₙ n)
  have hi n : Integrable (H n) (μ.prod μ) :=
    (integrable_indicator_iff ((hcS n).prod (hcS n)).measurableSet).mpr
      ((hcont n).continuousOn.integrableOn_compact ((hcS n).prod (hcS n)))
  have hn n z : 0 ≤ H n z := indicator_nonneg (fun z _ ↦ hpos n z) z
  have heq : K =ᵐ[(volume : Measure V)] interior K := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (by rw [frontier, hK.isClosed.closure_eq]) (hc.addHaar_frontier volume),
      by simp [sdiff_eq_empty.mpr interior_subset]⟩
  have hint : ∀ᵐ x ∂μ, x ∈ interior K := by
    change ∀ᵐ x ∂volume.restrict K, x ∈ interior K
    rw [Measure.restrict_congr_set heq]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hlimH : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n ↦ H n z) atTop (𝓝 (F z)) := by
    filter_upwards [hlim, Measure.quasiMeasurePreserving_fst.ae hint,
      Measure.quasiMeasurePreserving_snd.ae hint] with z hz hx hy
    apply hz.congr'
    filter_upwards [eventually_mem_inset hx hr₀, eventually_mem_inset hy hr₀] with n hn₁ hn₂
    exact (indicator_of_mem (show z ∈ S n ×ˢ S n from ⟨hn₁,hn₂⟩) _).symm
  have hbound' n : (∫ z, H n z ∂μ.prod μ) ≤ B := by
    rw [show (∫ z, H n z ∂μ.prod μ) = ∫ z in S n ×ˢ S n, Fₙ n z ∂μ.prod μ from
      integral_indicator ((hcS n).prod (hcS n)).measurableSet]
    rw [setIntegral_prod _ ((hcont n).continuousOn.integrableOn_compact ((hcS n).prod (hcS n)))]
    simpa only [μ, Measure.restrict_restrict_of_subset (hsub n)] using hbound n
  have hlim' : ∀ᵐ z ∂μ.prod μ, ENNReal.ofReal (F z) =
      liminf (fun n ↦ ENNReal.ofReal (H n z)) atTop := by
    filter_upwards [hlimH] with z hz
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm
  have hnn : 0 ≤ᵐ[μ.prod μ] F := hlimH.mono fun z hz ↦ ge_of_tendsto' hz fun n ↦ hn n z
  have he : (∫⁻ z, ENNReal.ofReal (F z) ∂μ.prod μ) ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae hlim']
    refine (lintegral_liminf_le' fun n ↦ (hi n).aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
    exact ENNReal.ofReal_le_ofReal (hbound' n)
  have hInt : Integrable F (μ.prod μ) := by
    refine ⟨hF, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae (hnn.mono fun z hz ↦ Real.enorm_eq_ofReal hz)]
    exact he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [← integral_prod F hInt]
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_integral_eq_lintegral_ofReal hInt hnn).le.trans he)

/-- Pairwise integral bound when integrability of the limit is already available. -/
theorem integral_pair_exhaustion {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (hr₀ : Tendsto r atTop (𝓝 0))
    {F : V × V → ℝ} {Fₙ : ℕ → V × V → ℝ} (hcont : ∀ n, Continuous (Fₙ n))
    (hpos : ∀ n z, 0 ≤ Fₙ n z) (hF : Integrable F ((volume.restrict K).prod (volume.restrict K)))
    (hlim : ∀ᵐ z ∂(volume.restrict K).prod (volume.restrict K), Tendsto (fun n ↦ Fₙ n z) atTop (𝓝 (F z)))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, (∫ x in inset K (r n), ∫ y in inset K (r n), Fₙ n (x,y)) ≤ B) :
    (∫ x in K, ∫ y in K, F (x,y)) ≤ B :=
  (integrable_pair_exhaustion hK hc hr hr₀ hcont hpos hF.aestronglyMeasurable hlim hB hbound).2

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_sq_zeroExt {F : Type*} [NormedAddCommGroup F] {K : Set V} (f : K → F) :
    (fun x ↦ ‖DomainSobolev.zeroExt f x‖^2) = DomainSobolev.zeroExt (fun x ↦ ‖f x‖^2) := by
  classical
  funext x
  by_cases hx : x ∈ K <;> simp [DomainSobolev.zeroExt, hx]

/-- Lemma 8.14 for signed Sobolev functions. The gradient is specified by integration
against all smooth, compactly supported vector fields in the interior. -/
theorem weak {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ V) {w : K → ℝ} {g : K → V} :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    MemLp w 2 ref → MemLp g 2 ref →
    (∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref w ξ = ∫ x : K, ⟪g x, ξ x⟫_ℝ ∂ref) →
    (∫ x : K, (w x-(∫ y : K, w y ∂ref)/volume.real K)^2 ∂ref) ≤
      2^(Module.finrank ℝ V-1)*diam K^2*(∫ z : K, ‖g z‖^2 ∂ref) := by
  classical
  intro ref hw hg hweak
  let _ : IsClosed K := hK.isClosed
  let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
  let μ : Measure V := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  let W := DomainSobolev.zeroExt w
  let G := DomainSobolev.zeroExt g
  have hw₁ := hw.integrable (by norm_num)
  have hg₁ := hg.integrable (by norm_num)
  have hW : Integrable W volume := DomainSobolev.integrable_zeroExt hw₁
  have hG : Integrable G volume := DomainSobolev.integrable_zeroExt hg₁
  have hG₂ : Integrable (fun z ↦ ‖G z‖^2) volume := by
    rw [show (fun z ↦ ‖G z‖^2) = _ from norm_sq_zeroExt g]
    exact DomainSobolev.integrable_zeroExt hg.norm.integrable_sq
  have hW₂ : MemLp W 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hW.integrableOn.aestronglyMeasurable).mpr
    change Integrable (fun z ↦ ‖DomainSobolev.zeroExt w z‖^2) μ
    rw [norm_sq_zeroExt]
    exact (DomainSobolev.integrable_zeroExt hw.norm.integrable_sq).integrableOn
  let φ := kernel V
  let u (n : ℕ) := mollify (φ n) W
  let S n := inset K (φ n).rOut
  have hu n : ContDiff ℝ 1 (u n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hW.locallyIntegrable
  have hbudget n : (∫ z in S n, ‖fderiv ℝ (u n) z‖^2) ≤ ∫ z, ‖G z‖^2 := by
    have hcS : IsCompact (S n) := isCompact_inset hK (φ n).rOut_pos.le
    obtain ⟨hi, hglobal⟩ := integral_norm_mollify_sq_le (φ n) hG hG₂
    apply le_trans _ ((setIntegral_le_integral (s := S n) hi (ae_of_all _ fun z ↦ sq_nonneg _)).trans hglobal)
    apply setIntegral_mono_on (((hu n).continuous_fderiv one_ne_zero).norm.pow 2
      |>.continuousOn.integrableOn_compact hcS) hi.integrableOn hcS.measurableSet
    intro x hx
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [DomainSobolev.fderiv_mollified_of_weak_gradient hw₁ hg₁ hweak (φ n) x
      (closedBall_subset_interior (φ n).rOut_pos hx) v]
    exact abs_real_inner_le_norm _ _
  let B := diam K^2 * (volume.real K * (2^Module.finrank ℝ V * ∫ z, ‖G z‖^2))
  have hbound n : (∫ x in S n, ∫ y in S n, (u n x-u n y)^2) ≤ B := by
    have hs : S n ⊆ K := inset_subset (φ n).rOut_pos.le
    apply (smooth_pairwise volume (isCompact_inset hK (φ n).rOut_pos.le) (convex_inset hc _) (hu n)).trans
    have hv : volume.real (S n) ≤ volume.real K :=
      ENNReal.toReal_mono hK.measure_ne_top (measure_mono hs)
    have hdiam := pow_le_pow_left₀ (diam_nonneg (s := S n)) (diam_mono hs hK.isBounded) 2
    dsimp [B]
    gcongr
    exact hbudget n
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (W x)) :=
    ae_restrict_of_ae (ae_mollify_tendsto hW)
  have hpair := integral_pair_exhaustion hK hc (fun n ↦ (φ n).rOut_pos.le) radius_tendsto
    (F := fun z ↦ (W z.1-W z.2)^2) (Fₙ := fun n z ↦ (u n z.1-u n z.2)^2)
    (fun n ↦ (((hu n).continuous.comp continuous_fst).sub ((hu n).continuous.comp continuous_snd)).pow 2)
    (fun _ _ ↦ sq_nonneg _) (((hW₂.comp_fst μ).sub (hW₂.comp_snd μ)).integrable_sq)
    (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconv,
          Measure.quasiMeasurePreserving_snd.ae hconv] with z hx hy; exact (hx.sub hy).pow 2)
    (show 0 ≤ B by dsimp [B]; positivity) hbound
  have hμ : μ.real univ = volume.real K := by simp [μ, Measure.real]
  have hid := variance_identity μ (hW₂.integrable (by norm_num)) hW₂.integrable_sq (hμ ▸ hvol)
  rw [hμ] at hid
  change (∫ x, ∫ y, (W x-W y)^2 ∂μ ∂μ) ≤ B at hpair
  rw [hid] at hpair
  have hwint : ∫ y, W y ∂μ = ∫ y : K, w y ∂ref := by
    rw [← integral_subtype_comap hK.measurableSet]
    simp [W, DomainSobolev.zeroExt, ref]
  have heq (c : ℝ) : ∫ x, (W x-c)^2 ∂μ = ∫ x : K, (w x-c)^2 ∂ref := by
    rw [← integral_subtype_comap hK.measurableSet]
    simp [W, DomainSobolev.zeroExt, ref]
  rw [hwint, heq] at hpair
  have hpow : (2:ℝ)^Module.finrank ℝ V = 2^(Module.finrank ℝ V-1)*2 := by
    nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ]
  dsimp only [B] at hpair
  rw [show (fun z ↦ ‖G z‖^2) = _ from norm_sq_zeroExt g, DomainSobolev.integral_zeroExt, hpow] at hpair
  apply le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ)<2) hvol)
  exact hpair.trans_eq (by ring)
end EVIPaper.Sec8.ConvexPoincare
