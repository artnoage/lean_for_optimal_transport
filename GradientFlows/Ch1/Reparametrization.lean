module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.MetricDerivative

/-!
# AGS Chapter 1.1: length and reparametrisation of absolutely continuous curves

* `IsACp.eVariationOn_eq` : the variation (length) of an `AC^p` curve on `[s, t] ⊆ I` is
  `∫_s^t |v'|`. The book uses this as the definition of the length `L` in Lemma 1.1.4.
* `IsACp.exists_arcLength_reparam` : **Lemma 1.1.4 (b)** — an `AC^p` curve on `[a, b]` is a
  `1`-Lipschitz curve `ŵ` on `[0, L]` with `|ŵ'| = 1` a.e., composed with the arc-length
  `s(t) = ∫_a^t |v'|`.

## Representation

As in `MetricDerivative.lean`. Lemma 1.1.4 is stated on a compact interval `[a, b] ⊆ I` (the book:
on the open interval `(a, b)`, extending `v` to the endpoints by completeness). Part (b) needs
`X` to be a metric space (in a pseudometric space `v = ŵ ∘ s` holds only up to distance zero).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- If the increments of `f` are dominated by those of `G` on `s`, so is the variation. -/
theorem _root_.eVariationOn_le_of_edist_le {α E F : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {f : α → E} {G : α → F} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ edist (G x) (G y)) :
    eVariationOn f s ≤ eVariationOn G s := by
  refine iSup_le fun p => ?_
  exact (Finset.sum_le_sum fun i _ => h _ (p.2.2.2 _) _ (p.2.2.2 _)).trans
    (eVariationOn.sum_le p.2.2.1 p.2.2.2)

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Variation of curves dominated by a nonnegative locally integrable function -/

section Dominated

variable {v : ℝ → X} {I : Set ℝ} {g : ℝ → ℝ}

/-- The variation of `v` on `[s, t]` is at most `∫_s^t g`. -/
theorem eVariationOn_le_integral (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (hg0 : ∀ x, 0 ≤ g x)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    eVariationOn v (Icc s t) ≤ ENNReal.ofReal (∫ r in s..t, g r) := by
  have hgi := intervalIntegrable_of_locallyIntegrable hg
  set G : ℝ → ℝ := fun x => ∫ r in s..x, g r with hG
  have hGsub : ∀ x y, G y - G x = ∫ r in x..y, g r := fun x y =>
    intervalIntegral.integral_interval_sub_left (hgi s y) (hgi s x)
  have hmono : MonotoneOn G univ := fun x _ y _ hxy => by
    have := hGsub x y
    have : 0 ≤ ∫ r in x..y, g r := intervalIntegral.integral_nonneg hxy fun u _ => hg0 u
    linarith
  calc eVariationOn v (Icc s t) ≤ eVariationOn G (Icc s t) := by
        refine eVariationOn_le_of_edist_le fun x hx y hy => ?_
        have hxI : x ∈ I := hI.out hs ht hx
        have hyI : y ∈ I := hI.out hs ht hy
        rw [edist_dist, edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal ((dist_le_abs_integral h hxI hyI).trans_eq
          (by rw [← hGsub x y, abs_sub_comm]))
    _ = ENNReal.ofReal (G t - G s) := by
        simpa using hmono.eVariationOn_eq (mem_univ s) (mem_univ t)
    _ = ENNReal.ofReal (∫ r in s..t, g r) := by simp [hG]

end Dominated

/-! ### Admissible densities of `AC^p` curves built from `|v'|` -/

section ACp

variable {p : ℝ≥0∞} {v : ℝ → X} {I : Set ℝ}

/-- `1_I |v'|` is a nonnegative locally integrable admissible density of `v ∈ AC^p(I)`. -/
theorem IsACp.locallyIntegrable_indicator_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) :
    LocallyIntegrable (I.indicator fun r => (metricDeriv v r).toReal) volume :=
  locallyIntegrable_indicator_of_memLp hI hp (hv.memLp_metricDeriv hI hp)

theorem IsACp.dist_le_integral_indicator_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) :
    ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      dist (v s) (v t) ≤ ∫ r in s..t, I.indicator (fun r => (metricDeriv v r).toReal) r := by
  intro s hs t ht hst
  rw [intervalIntegral.integral_congr fun x hx =>
    indicator_of_mem (hI.uIcc_subset hs ht hx) (fun r => (metricDeriv v r).toReal)]
  exact hv.dist_le_integral_metricDeriv hI hp hs ht hst

theorem IsACp.intervalIntegrable_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    IntervalIntegrable (fun r => (metricDeriv v r).toReal) volume s t := by
  have h := intervalIntegrable_of_locallyIntegrable
    (hv.locallyIntegrable_indicator_metricDeriv hI hp) s t
  rw [intervalIntegrable_iff] at h ⊢
  refine h.congr_fun (fun x hx => indicator_of_mem
    (hI.uIcc_subset hs ht (uIoc_subset_uIcc hx)) (fun r => (metricDeriv v r).toReal))
    measurableSet_uIoc

/-- The variation of an `AC^p` curve on `[s, t]` is at most `∫_s^t |v'|`. -/
theorem IsACp.eVariationOn_le (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    eVariationOn v (Icc s t) ≤ ENNReal.ofReal (∫ r in s..t, (metricDeriv v r).toReal) := by
  have hloc := hv.locallyIntegrable_indicator_metricDeriv hI hp
  refine (eVariationOn_le_integral hI hloc (fun x => indicator_nonneg
    (fun _ _ => ENNReal.toReal_nonneg) x) (hv.dist_le_integral_indicator_metricDeriv hI hp)
    hs ht).trans_eq ?_
  congr 1
  exact intervalIntegral.integral_congr fun x hx =>
    indicator_of_mem (hI.uIcc_subset hs ht hx) (fun r => (metricDeriv v r).toReal)

/-- **Length of an `AC^p` curve.** The variation of `v ∈ AC^p(I; X)` on `[s, t] ⊆ I` equals
`∫_s^t |v'|`. -/
theorem IsACp.eVariationOn_eq (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    eVariationOn v (Icc s t) = ENNReal.ofReal (∫ r in s..t, (metricDeriv v r).toReal) := by
  refine le_antisymm (hv.eVariationOn_le hI hp hs ht) ?_
  have hsub : Icc s t ⊆ I := hI.out hs ht
  -- the variation function `V x = Var(v, [s, x])`
  set V : ℝ → ℝ := fun x => (eVariationOn v (Icc s x)).toReal with hV
  have hfin : ∀ x ∈ Icc s t, eVariationOn v (Icc s x) ≠ ⊤ := fun x hx =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv.eVariationOn_le hI hp hs (hsub hx))
  have hadd : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y →
      V y - V x = (eVariationOn v (Icc x y)).toReal := by
    intro x hx y hy hxy
    have h := eVariationOn.Icc_add_Icc v (s := univ) hx.1 hxy (mem_univ x)
    simp only [univ_inter] at h
    have hxy' : eVariationOn v (Icc x y) ≠ ⊤ := ne_top_of_le_ne_top (hfin y hy)
      (h ▸ le_add_self)
    simp only [hV]
    rw [← h, ENNReal.toReal_add (hfin x hx) hxy']
    ring
  have hVs : V s = 0 := by simp [hV]
  have hfinxy : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, eVariationOn v (Icc x y) ≠ ⊤ :=
    fun x hx y hy => ne_top_of_le_ne_top (hfin y hy)
      (eVariationOn.mono v (Icc_subset_Icc_left hx.1))
  set m : ℝ → ℝ := fun r => (metricDeriv v r).toReal with hm
  have hmi : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, IntervalIntegrable m volume x y := fun x hx y hy =>
    hv.intervalIntegrable_metricDeriv hI hp (hsub hx) (hsub hy)
  have hmsub : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, (∫ r in s..y, m r) - ∫ r in s..x, m r =
      ∫ r in x..y, m r := fun x hx y hy =>
    intervalIntegral.integral_interval_sub_left (hmi s ⟨le_rfl, hst⟩ y hy)
      (hmi s ⟨le_rfl, hst⟩ x hx)
  have hdistV : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → dist (v x) (v y) ≤ V y - V x := by
    intro x hx y hy hxy
    rw [hadd x hx y hy hxy, dist_edist]
    exact ENNReal.toReal_mono (hfinxy x hx y hy)
      (eVariationOn.edist_le v ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩)
  have hVle : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → V y - V x ≤ ∫ r in x..y, m r := by
    intro x hx y hy hxy
    rw [hadd x hx y hy hxy]
    exact ENNReal.toReal_le_of_le_ofReal
      (intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg)
      (hv.eVariationOn_le hI hp (hsub hx) (hsub hy))
  have hVnn : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y → 0 ≤ V y - V x := fun x hx y hy hxy => by
    rw [hadd x hx y hy hxy]; exact ENNReal.toReal_nonneg
  -- `V` is absolutely continuous on `[s, t]`
  have hVAC : AbsolutelyContinuousOnInterval V s t := by
    refine ((hmi s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).of_dist_le ?_
    intro x hx y hy
    rw [uIcc_of_le hst] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (hVnn x hx y hy hxy), abs_sub_comm, hmsub x hx y hy,
        abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg)]
      exact hVle x hx y hy hxy
    · rw [abs_of_nonneg (hVnn y hy x hx hyx), hmsub y hy x hx,
        abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => ENNReal.toReal_nonneg)]
      exact hVle y hy x hx hyx
  -- `V'` is an admissible density for `v` on `[s, t]`
  set g' : ℝ → ℝ := (Icc s t).indicator (deriv V) with hg'
  have hVint := hVAC.intervalIntegrable_deriv
  have hg'loc : LocallyIntegrable g' volume := by
    have : IntegrableOn (deriv V) (Icc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hst).1 hVint
    exact ((integrable_indicator_iff measurableSet_Icc).2 this).locallyIntegrable
  have hg'dom : ∀ ⦃x⦄, x ∈ Icc s t → ∀ ⦃y⦄, y ∈ Icc s t → x ≤ y →
      dist (v x) (v y) ≤ ∫ r in x..y, g' r := by
    intro x hx y hy hxy
    rw [intervalIntegral.integral_congr fun r hr =>
      indicator_of_mem ((ordConnected_Icc).uIcc_subset hx hy hr) (deriv V)]
    have hsubxy : uIcc x y ⊆ uIcc s t := by
      rw [uIcc_of_le hst]; exact (ordConnected_Icc).uIcc_subset hx hy
    rw [(hVAC.mono hsubxy).integral_deriv_eq_sub]
    exact hdistV x hx y hy hxy
  have hmin := metricDeriv_le_of_dist_le_integral ordConnected_Icc hg'loc hg'dom
  have hnn := ae_nonneg_of_dist_le_integral ordConnected_Icc hg'loc hg'dom
  have hle : ∫ r in s..t, m r ≤ ∫ r in s..t, deriv V r := by
    refine intervalIntegral.integral_mono_ae_restrict hst (hmi s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩)
      hVint ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hmin, hnn] with r h1 h2 hr
    have h1 := h1 hr
    have h2 := h2 hr
    rw [hg', indicator_of_mem hr] at h1 h2
    exact ENNReal.toReal_le_of_le_ofReal h2 h1
  rw [hVAC.integral_deriv_eq_sub, hVs, sub_zero] at hle
  exact ENNReal.ofReal_le_of_le_toReal hle

end ACp

/-! ### Lemma 1.1.4 (b): arc-length reparametrisation -/

section ArcLength

variable {Y : Type*} [MetricSpace Y] {p : ℝ≥0∞} {v : ℝ → Y} {I : Set ℝ}

/-- **AGS Lemma 1.1.4 (b).** Let `v ∈ AC^p(I; Y)`, `[a, b] ⊆ I`, and let
`σ(t) = ∫_a^t |v'|` be the arc length, `L = σ(b)`. There is a `1`-Lipschitz curve `w` on
`[0, L]` with `v = w ∘ σ` on `[a, b]` and `|w'| = 1` a.e. on `[0, L]`. -/
theorem IsACp.exists_arcLength_reparam (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∃ w : ℝ → Y, LipschitzOnWith 1 w (Icc 0 (∫ r in a..b, (metricDeriv v r).toReal)) ∧
      (∀ t ∈ Icc a b, v t = w (∫ r in a..t, (metricDeriv v r).toReal)) ∧
      ∀ᵐ s, s ∈ Icc 0 (∫ r in a..b, (metricDeriv v r).toReal) → metricDeriv w s = 1 := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  set m : ℝ → ℝ := fun r => (metricDeriv v r).toReal with hm
  set σ : ℝ → ℝ := fun t => ∫ r in a..t, m r with hσ
  set L : ℝ := σ b with hL
  have hmi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable m volume x y := fun x hx y hy =>
    hv.intervalIntegrable_metricDeriv hI hp (hsub hx) (hsub hy)
  have haa : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hσsub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, σ y - σ x = ∫ r in x..y, m r := fun x hx y hy =>
    intervalIntegral.integral_interval_sub_left (hmi a haa y hy) (hmi a haa x hx)
  have hσmono : MonotoneOn σ (Icc a b) := fun x hx y hy hxy => by
    have := hσsub x hx y hy
    have : 0 ≤ ∫ r in x..y, m r :=
      intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (v x) (v y) ≤ |σ y - σ x| := by
    intro x hx y hy
    rw [hσsub x hx y hy]
    exact dist_le_abs_integral
      (fun s hs t ht hst => hv.dist_le_integral_metricDeriv hI hp hs ht hst)
      (hsub hx) (hsub hy)
  have hσcont : ContinuousOn σ (Icc a b) := by
    have hio : IntegrableOn m (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hmi a haa b hbb)
    have := intervalIntegral.continuousOn_primitive_interval hio
    rwa [uIcc_of_le hab] at this
  have hσa : σ a = 0 := by simp [hσ]
  have himage : σ '' Icc a b = Icc 0 L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hσa ▸ hσmono haa hx hx.1, hσmono hx hbb hx.2⟩
    · rw [← hσa]; exact intermediate_value_Icc hab hσcont
  -- the inverse of the arc length
  set τ : ℝ → ℝ := Function.invFunOn σ (Icc a b) with hτ
  have hτmem : ∀ s ∈ Icc 0 L, τ s ∈ Icc a b ∧ σ (τ s) = s := by
    intro s hs
    have hex : ∃ x ∈ Icc a b, σ x = s := by rw [← himage] at hs; exact hs
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  set w : ℝ → Y := fun s => v (τ s) with hw
  have hvw : ∀ t ∈ Icc a b, v t = w (σ t) := by
    intro t ht
    have hst : σ t ∈ Icc 0 L := himage ▸ mem_image_of_mem σ ht
    obtain ⟨hmem, heq⟩ := hτmem (σ t) hst
    have := hdist t ht (τ (σ t)) hmem
    rw [heq, sub_self, abs_zero] at this
    exact dist_le_zero.1 this
  have hLip : LipschitzOnWith 1 w (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    obtain ⟨h1, h2⟩ := hτmem s hs
    obtain ⟨h1', h2'⟩ := hτmem s' hs'
    have := hdist _ h1 _ h1'
    rw [h2, h2'] at this
    simpa [hw, Real.dist_eq, abs_sub_comm] using this
  refine ⟨w, hLip, hvw, ?_⟩
  -- `|w'| = 1` a.e.: `|w'| ≤ 1` and `∫_0^L |w'| = L`.
  have hL0 : 0 ≤ L := hσa ▸ hσmono haa hbb hab
  have hwdist : ∀ ⦃x⦄, x ∈ Icc 0 L → ∀ ⦃y⦄, y ∈ Icc 0 L → x ≤ y →
      dist (w x) (w y) ≤ ∫ _ in x..y, (1 : ℝ) := by
    intro x hx y hy hxy
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)] using hLip.dist_le_mul x hx y hy
  have hwle := metricDeriv_le_of_dist_le_integral ordConnected_Icc
    (locallyIntegrable_const (1 : ℝ)) hwdist
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) L)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hwAC : IsACp 1 w (Icc 0 L) := ⟨fun _ => 1, memLp_const 1, hwdist⟩
  have hvar : ENNReal.ofReal (∫ r in (0 : ℝ)..L, (metricDeriv w r).toReal) = ENNReal.ofReal L := by
    rw [← hwAC.eVariationOn_eq ordConnected_Icc le_rfl ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩ hL0, ← himage,
      ← eVariationOn.comp_eq_of_monotoneOn w σ hσmono,
      eVariationOn.congr (f := w ∘ σ) (g := v) (fun t ht => (hvw t ht).symm),
      hv.eVariationOn_eq hI hp ha hb hab]
  have hint : ∫ r in (0 : ℝ)..L, (metricDeriv w r).toReal = L :=
    (ENNReal.ofReal_eq_ofReal_iff
      (intervalIntegral.integral_nonneg hL0 fun _ _ => ENNReal.toReal_nonneg) hL0).1 hvar
  have hwi : IntervalIntegrable (fun r => (metricDeriv w r).toReal) volume 0 L :=
    hwAC.intervalIntegrable_metricDeriv ordConnected_Icc le_rfl ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩
  set f : ℝ → ℝ := fun r => 1 - (metricDeriv w r).toReal with hf
  have hfint : ∫ r in (0 : ℝ)..L, f r = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hwi, hint]
    simp
  have hfnn : ∀ᵐ r ∂volume.restrict (Ioc 0 L), 0 ≤ f r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hwle] with r hr hrI
    have := ENNReal.toReal_le_of_le_ofReal zero_le_one (hr (Ioc_subset_Icc_self hrI))
    simp only [hf]; linarith
  have hzero : f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
    rw [intervalIntegral.integral_of_le hL0] at hfint
    exact (setIntegral_eq_zero_iff_of_nonneg_ae hfnn
      ((intervalIntegrable_const.sub hwi).1)).1 hfint
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hzero
  have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hzero, h0] with r hr hr0 hrI
  have := hr ⟨lt_of_le_of_ne hrI.1 (Ne.symm hr0), hrI.2⟩
  simp only [hf, Pi.zero_apply, sub_eq_zero] at this
  exact (ENNReal.toReal_eq_one_iff _).1 this.symm

end ArcLength

/-! ### Lemma 1.1.4 (a): Lipschitz reparametrisation with `ε > 0` -/

/-- `s_ε(t) = ∫_a^t (ε + |v'|)` (AGS (1.1.11)). -/
noncomputable def epsArcLength (v : ℝ → X) (a ε t : ℝ) : ℝ :=
  ∫ r in a..t, (ε + (metricDeriv v r).toReal)

/-- The inverse `t_ε` of `s_ε` on `[a, b]` (any right inverse; it is unique on `[0, L_ε]`). -/
noncomputable def epsArcLengthInv (v : ℝ → X) (a b ε : ℝ) : ℝ → ℝ :=
  Function.invFunOn (epsArcLength v a ε) (Icc a b)

section EpsReparam

variable {p : ℝ≥0∞} {v : ℝ → X} {I : Set ℝ} {a b ε : ℝ}

theorem IsACp.epsArcLength_sub (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    (ha : a ∈ I) (hb : b ∈ I) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    epsArcLength v a ε y - epsArcLength v a ε x =
      ε * (y - x) + ∫ r in x..y, (metricDeriv v r).toReal := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hmi : ∀ c d, c ∈ Icc a b → d ∈ Icc a b →
      IntervalIntegrable (fun r => ε + (metricDeriv v r).toReal) volume c d := fun c d hc hd =>
    intervalIntegrable_const.add (hv.intervalIntegrable_metricDeriv hI hp (hsub hc) (hsub hd))
  have haa : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  rw [epsArcLength, epsArcLength, intervalIntegral.integral_interval_sub_left (hmi a y haa hy)
    (hmi a x haa hx), intervalIntegral.integral_add intervalIntegrable_const
    (hv.intervalIntegrable_metricDeriv hI hp (hsub hx) (hsub hy))]
  simp [mul_comm]

theorem IsACp.le_epsArcLength_sub (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    (ha : a ∈ I) (hb : b ∈ I) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    ε * (y - x) ≤ epsArcLength v a ε y - epsArcLength v a ε x ∧
      dist (v x) (v y) ≤ epsArcLength v a ε y - epsArcLength v a ε x - ε * (y - x) := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  rw [hv.epsArcLength_sub hI hp ha hb hx hy]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ ∫ r in x..y, (metricDeriv v r).toReal :=
      intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg
    linarith
  · have := hv.dist_le_integral_metricDeriv hI hp (hsub hx) (hsub hy) hxy
    linarith

/-- **AGS Lemma 1.1.4 (a).** Let `v ∈ AC^p(I; X)`, `[a, b] ⊆ I`, `ε > 0`. Then
`s_ε(t) = ∫_a^t (ε + |v'|)` is strictly increasing on `[a, b]` and maps it onto `[0, L_ε]`,
`L_ε = L + ε(b - a)`; its inverse `t_ε` is `ε⁻¹`-Lipschitz on `[0, L_ε]`; `v̂_ε = v ∘ t_ε` is
`1`-Lipschitz on `[0, L_ε]`, `v = v̂_ε ∘ s_ε` on `[a, b]`, and
`|v̂_ε'| ∘ s_ε = |v'| / (ε + |v'|)` a.e. on `[a, b]`. -/
theorem IsACp.exists_epsReparam (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (hε : 0 < ε) :
    StrictMonoOn (epsArcLength v a ε) (Icc a b) ∧
    epsArcLength v a ε '' Icc a b = Icc 0 (epsArcLength v a ε b) ∧
    epsArcLength v a ε b = (∫ r in a..b, (metricDeriv v r).toReal) + ε * (b - a) ∧
    (∀ t ∈ Icc a b, epsArcLengthInv v a b ε (epsArcLength v a ε t) = t) ∧
    MapsTo (epsArcLengthInv v a b ε) (Icc 0 (epsArcLength v a ε b)) (Icc a b) ∧
    LipschitzOnWith (Real.toNNReal ε⁻¹) (epsArcLengthInv v a b ε)
      (Icc 0 (epsArcLength v a ε b)) ∧
    LipschitzOnWith 1 (fun s => v (epsArcLengthInv v a b ε s)) (Icc 0 (epsArcLength v a ε b)) ∧
    ∀ᵐ t, t ∈ Icc a b →
      metricDeriv (fun s => v (epsArcLengthInv v a b ε s)) (epsArcLength v a ε t) =
        ENNReal.ofReal ((metricDeriv v t).toReal / (ε + (metricDeriv v t).toReal)) := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  set σ := epsArcLength v a ε with hσ
  set τ := epsArcLengthInv v a b ε with hτ
  set Lε := σ b with hLε
  have haa : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hkey : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      ε * (y - x) ≤ σ y - σ x ∧ dist (v x) (v y) ≤ σ y - σ x - ε * (y - x) :=
    fun hx hy hxy => hv.le_epsArcLength_sub hI hp ha hb hx hy hxy
  have hσa : σ a = 0 := by simp [hσ, epsArcLength]
  have hmono : StrictMonoOn σ (Icc a b) := fun x hx y hy hxy => by
    have := (hkey hx hy hxy.le).1
    have : 0 < ε * (y - x) := mul_pos hε (sub_pos.2 hxy)
    linarith
  have hσi : IntervalIntegrable (fun r => ε + (metricDeriv v r).toReal) volume a b :=
    intervalIntegrable_const.add (hv.intervalIntegrable_metricDeriv hI hp ha hb)
  have hcont : ContinuousOn σ (Icc a b) := by
    have hio : IntegrableOn (fun r => ε + (metricDeriv v r).toReal) (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hσi
    have := intervalIntegral.continuousOn_primitive_interval hio
    rwa [uIcc_of_le hab] at this
  have himage : σ '' Icc a b = Icc 0 Lε := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hσa ▸ hmono.monotoneOn haa hx hx.1, hmono.monotoneOn hx hbb hx.2⟩
    · rw [← hσa]; exact intermediate_value_Icc hab hcont
  have hLεval : Lε = (∫ r in a..b, (metricDeriv v r).toReal) + ε * (b - a) := by
    have := hv.epsArcLength_sub hI hp ha hb (ε := ε) haa hbb
    rw [← hσ, hσa, sub_zero] at this
    show σ b = _
    linarith
  have hinv : ∀ t ∈ Icc a b, τ (σ t) = t := by
    intro t ht
    have hex : ∃ x ∈ Icc a b, σ x = σ t := ⟨t, ht, rfl⟩
    exact hmono.injOn (Function.invFunOn_mem hex) ht (Function.invFunOn_eq hex)
  have hτmem : ∀ s ∈ Icc 0 Lε, τ s ∈ Icc a b ∧ σ (τ s) = s := by
    intro s hs
    have hex : ∃ x ∈ Icc a b, σ x = s := by rw [← himage] at hs; exact hs
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hτLip : LipschitzOnWith (Real.toNNReal ε⁻¹) τ (Icc 0 Lε) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    obtain ⟨h1, h2⟩ := hτmem s hs
    obtain ⟨h1', h2'⟩ := hτmem s' hs'
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hε.le), Real.dist_eq, Real.dist_eq, le_inv_mul_iff₀ hε]
    rcases le_total (τ s) (τ s') with h | h
    · have := (hkey h1 h1' h).1
      rw [h2, h2'] at this
      rw [abs_of_nonpos (sub_nonpos.2 h)]
      linarith [neg_le_abs (s - s')]
    · have := (hkey h1' h1 h).1
      rw [h2, h2'] at this
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      linarith [le_abs_self (s - s')]
  have hwLip : LipschitzOnWith 1 (fun s => v (τ s)) (Icc 0 Lε) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    obtain ⟨h1, h2⟩ := hτmem s hs
    obtain ⟨h1', h2'⟩ := hτmem s' hs'
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total (τ s) (τ s') with h | h
    · have := (hkey h1 h1' h).2
      rw [h2, h2'] at this
      have : 0 ≤ ε * (τ s' - τ s) := mul_nonneg hε.le (sub_nonneg.2 h)
      linarith [neg_le_abs (s - s')]
    · have := (hkey h1' h1 h).2
      rw [h2, h2', dist_comm] at this
      have : 0 ≤ ε * (τ s - τ s') := mul_nonneg hε.le (sub_nonneg.2 h)
      linarith [le_abs_self (s - s')]
  refine ⟨hmono, himage, hLεval, hinv, fun s hs => (hτmem s hs).1, hτLip, hwLip, ?_⟩
  -- the metric derivative of `v̂_ε` at `s_ε(t)`
  have hna : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hv.ae_tendsto_dist_div hI hp, hσi.ae_hasDerivAt_integral, hna, hnb] with
    t hT hD hta htb ht
  have htI : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  set m := (metricDeriv v t).toReal with hm
  have hderiv : HasDerivAt σ (ε + m) t := hD (by rwa [uIcc_of_le hab]) a left_mem_uIcc
  have hpos : 0 < ε + m := by have : 0 ≤ m := ENNReal.toReal_nonneg; linarith
  have hG : Tendsto (fun t' => |slope σ t t'|⁻¹) (𝓝[≠] t) (𝓝 (ε + m)⁻¹) := by
    have := ((hasDerivAt_iff_tendsto_slope.1 hderiv).abs).inv₀ (abs_pos.2 hpos.ne').ne'
    rwa [abs_of_pos hpos] at this
  have hFG := (hT (hsub ht)).mul hG
  set s0 := σ t with hs0
  have hs0mem : s0 ∈ Ioo 0 Lε := ⟨hσa ▸ hmono haa ht htI.1, hmono ht hbb htI.2⟩
  have hIccnhds : Icc 0 Lε ∈ 𝓝 s0 := Icc_mem_nhds hs0mem.1 hs0mem.2
  have hτt : τ s0 = t := hinv t ht
  have hτcont : Tendsto τ (𝓝 s0) (𝓝 t) := by
    have := (hτLip.continuousOn.continuousAt hIccnhds).tendsto
    rwa [hτt] at this
  have hτne : Tendsto τ (𝓝[≠] s0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hτcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIccnhds] with s hs hsI
    intro h
    exact hs (by rw [mem_singleton_iff, ← (hτmem s hsI).2, show τ s = t from h])
  have hlim := hFG.comp hτne
  have heq : (fun s => edist (v (τ s)) (v (τ s0)) / ENNReal.ofReal |s - s0|) =ᶠ[𝓝[≠] s0]
      (fun s => ENNReal.ofReal (dist (v (τ s)) (v t) / |τ s - t| * |slope σ t (τ s)|⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIccnhds] with s hs hsI
    obtain ⟨h1, h2⟩ := hτmem s hsI
    have hne : τ s ≠ t := fun h => hs (by rw [mem_singleton_iff, ← h2, h])
    rw [edist_div_ofReal_abs (v := fun x => v (τ x)) hs, hτt]
    congr 1
    simp only [slope_def_field, h2, ← hs0]
    have h3 : |τ s - t| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hne)
    have h4 : |s - s0| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hs)
    rw [abs_div, inv_div]
    field_simp
  show limsup _ _ = _
  rw [div_eq_mul_inv]
  exact (limsup_congr heq).trans (ENNReal.tendsto_ofReal hlim).limsup_eq

end EpsReparam


end GradientFlows
