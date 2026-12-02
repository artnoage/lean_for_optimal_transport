module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.EVI
public import GradientFlows.Ch1.MetricDerivative

/-!
# AGS Chapter 1.2: Strong and weak upper gradients (Definitions 1.2.1 and 1.2.2)

Formalises `AGS-1.2.1` (Definition 1.2.1, p. 27, (1.2.3)–(1.2.4)) and `AGS-1.2.2`
(Definition 1.2.2, p. 27, (1.2.5)).

## Main definitions
* `IsStrongUpperGradient φ g` : `g : X → [0, +∞]` is a strong upper gradient of `φ : X → EReal`
  (along every `AC` curve on an open interval `I`, `g ∘ v` is Borel on `I` and
  `φ (v t) - φ (v s) ≤ ∫⁻ r in Ioc s t, g (v r) * |v'|(r)` for `s ≤ t` in `I`).
* `IsWeakUpperGradient φ g` : `g : X → [0, +∞]` is a weak upper gradient of `φ : X → EReal`
  (along every `AC` curve on an open interval `I` with `∫⁻_I g(v) |v'| < ∞` and `φ ∘ v = ϕ` a.e.
  for `ϕ` of finite pointwise variation on `I`, `|ϕ'(t)| ≤ g(v t) * |v'|(t)` for a.e. `t ∈ I`
  with `g (v t) < ∞`).

## Note on the `g (v t) < ⊤` guard in `IsWeakUpperGradient`
Under the standard measure-theoretic convention `∞ · 0 = 0` (`ENNReal`), omitting `g (v t) < ⊤`
from (1.2.5) makes AGS Theorem 1.2.5 part 1 ("`|∂φ|` is a weak upper gradient") false: for a fat
Cantor set `K ⊂ [0, 1]` of measure `1/2`, `v(t) = ∫_0^t 1_{[0,1]\K}` and `φ = v⁻¹` on `[0, 1/2]`
(`+∞` outside), `|∂φ|(v t) = ∞` and `|v'|(t) = 0` a.e. on `K`, so `∫_0^1 |∂φ|(v) |v'| = 1/2 < ∞`
and `ϕ = φ ∘ v = id` has `ϕ' = 1`, violating `1 ≤ ∞ · 0 = 0` on `K`. Guarding `g (v t) < ⊤`
restores Theorem 1.2.5 while remaining sufficient for Remark 1.3.3 (`AGS-1.3.3`).

## Main theorems
* `aemeasurable_of_measurable_restrict` : Borel measurability on `I` gives `AEMeasurable` on
  `volume.restrict I`.
* `IsStrongUpperGradient.sub_le_symm`, `IsStrongUpperGradient.abs_sub_le` : time reversal yields
  the symmetric bound `|φ(v t) - φ(v s)| ≤ ∫⁻_s^t g(v) |v'|`.
* `IsStrongUpperGradient.mem_dom_of_lintegral_lt_top`, `IsStrongUpperGradient.isACp_comp`,
  `IsStrongUpperGradient.ae_abs_deriv_le` : AGS (1.2.4).
* `IsStrongUpperGradient.isWeakUpperGradient` : every strong upper gradient is a weak upper
  gradient (for `NeverBot φ`).
* `IsWeakUpperGradient.mono` : monotonicity in `g`.
* `IsWeakUpperGradient.abs_sub_le_of_isACp` : remark after Definition 1.2.2 (with `g(v t) < ⊤`
  a.e.).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Definitions 1.2.1 and 1.2.2 -/

/-- **AGS Definition 1.2.1 (Strong upper gradients, p. 27, (1.2.3)).**
`g : X → [0, +∞]` is a strong upper gradient for `φ : X → (-∞, +∞]` if for every open interval
`I` and every `v ∈ AC(I; X)`, `g ∘ v` is Borel measurable on `I` and
`φ(v(t)) - φ(v(s)) ≤ ∫_s^t g(v(r)) |v'|(r) dr` for all `s ≤ t` in `I`.
By time reversal (`IsStrongUpperGradient.sub_le_symm`), this implies the symmetric bound
`|φ(v(t)) - φ(v(s))| ≤ ∫_s^t g(v(r)) |v'|(r) dr`. -/
def IsStrongUpperGradient (φ : X → EReal) (g : X → ℝ≥0∞) : Prop :=
  ∀ ⦃I : Set ℝ⦄, IsOpen I → I.OrdConnected → ∀ ⦃v : ℝ → X⦄, IsACp 1 v I →
    Measurable (I.domRestrict (g ∘ v)) ∧
    ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      φ (v t) - φ (v s) ≤ ((∫⁻ r in Ioc s t, g (v r) * metricDeriv v r : ℝ≥0∞) : EReal)

/-- **AGS Definition 1.2.2 (Weak upper gradients, p. 27, (1.2.5)).**
`g : X → [0, +∞]` is a weak upper gradient for `φ : X → (-∞, +∞]` if for every open interval `I`,
every `v ∈ AC(I; X)` with `∫_I g(v(r)) |v'|(r) dr < ∞`, and every `ϕ : ℝ → ℝ` of finite pointwise
variation on `I` agreeing a.e. on `I` with `φ ∘ v`, we have `|ϕ'(t)| ≤ g(v(t)) |v'|(t)` for
a.e. `t ∈ I` with `g(v(t)) < ∞`. -/
def IsWeakUpperGradient (φ : X → EReal) (g : X → ℝ≥0∞) : Prop :=
  ∀ ⦃I : Set ℝ⦄, IsOpen I → I.OrdConnected → ∀ ⦃v : ℝ → X⦄, IsACp 1 v I →
    (∫⁻ r in I, g (v r) * metricDeriv v r < ⊤) →
    ∀ ⦃ϕ : ℝ → ℝ⦄, BoundedVariationOn ϕ I →
      (∀ᵐ t, t ∈ I → φ (v t) = (ϕ t : EReal)) →
      ∀ᵐ t, t ∈ I → g (v t) < ⊤ →
        ENNReal.ofReal |deriv ϕ t| ≤ g (v t) * metricDeriv v t

/-! ### Measurability and time-reversal helpers -/

/-- Borel measurability on a measurable set `I` yields `AEMeasurable` on `volume.restrict I`. -/
theorem aemeasurable_of_measurable_restrict {α : Type*} [MeasurableSpace α]
    {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → α} (hf : Measurable (I.domRestrict f)) :
    AEMeasurable f (volume.restrict I) :=
  (aemeasurable_restrict_iff_comap_subtype hI).2 hf.aemeasurable

/-- `metricDeriv v` is `AEMeasurable` on `I` whenever `v ∈ AC^1(I; X)`. -/
private theorem aemeasurable_metricDeriv {I : Set ℝ} (hI : I.OrdConnected) {v : ℝ → X}
    (hv : IsACp 1 v I) : AEMeasurable (metricDeriv v) (volume.restrict I) := by
  obtain ⟨_, _, δ, hδm, _, hδae⟩ := hv.exists_measurable_ae_eq hI le_rfl
  refine hδm.aemeasurable.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hI.measurableSet]
  filter_upwards [hδae] with r hr hrI
  exact (hr hrI).1.symm

/-- Negating an open interval produces an open interval. -/
private theorem isOpen_neg_set {I : Set ℝ} (hI : IsOpen I) : IsOpen (-I) :=
  hI.preimage continuous_neg

/-- Negating an `OrdConnected` set produces an `OrdConnected` set. -/
private theorem ordConnected_neg_set {I : Set ℝ} (hI : I.OrdConnected) : (-I).OrdConnected := by
  refine ⟨fun a ha b hb x hx => ?_⟩
  change -x ∈ I
  exact hI.out hb ha ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-- Reversing time preserves `AC^1`. -/
theorem IsACp.comp_neg {v : ℝ → X} {I : Set ℝ} (hI : I.OrdConnected) (hv : IsACp 1 v I) :
    IsACp 1 (fun r => v (-r)) (-I) := by
  obtain ⟨m, hm, hdist⟩ := hv
  refine ⟨fun r => m (-r), ?_, ?_⟩
  · have hmp : MeasurePreserving Neg.neg (volume.restrict (-I)) (volume.restrict I) := by
      have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' I = -I := rfl
      simpa [hpre] using h1.restrict_preimage hI.measurableSet
    exact hm.comp_measurePreserving hmp
  · intro s hs t ht hst
    rw [intervalIntegral.integral_comp_neg, dist_comm]
    exact hdist ht hs (neg_le_neg hst)

/-- The metric derivative of the time-reversed curve `r ↦ v (-r)` at `t` equals `|v'|(-t)`. -/
theorem metricDeriv_comp_neg (v : ℝ → X) (t : ℝ) :
    metricDeriv (fun r => v (-r)) t = metricDeriv v (-t) := by
  unfold metricDeriv
  have htend : Tendsto (fun s : ℝ => -s) (𝓝[≠] t) (𝓝[≠] (-t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun h => hs (neg_inj.1 h)
  have hmap : Filter.map (fun s : ℝ => -s) (𝓝[≠] t) = 𝓝[≠] (-t) := by
    refine le_antisymm htend ?_
    have h2 : Tendsto (fun s : ℝ => -s) (𝓝[≠] (-t)) (𝓝[≠] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (continuous_neg.tendsto (-t)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun h => hs (show s = -t by rw [← neg_neg s, show -s = t from h])
    calc 𝓝[≠] (-t) = Filter.map (fun s : ℝ => -(-s)) (𝓝[≠] (-t)) := by simp
      _ = Filter.map (fun s : ℝ => -s) (Filter.map (fun s : ℝ => -s) (𝓝[≠] (-t))) := by
        rw [Filter.map_map]; rfl
      _ ≤ Filter.map (fun s : ℝ => -s) (𝓝[≠] t) := Filter.map_mono h2
  rw [← hmap]
  change limsup (fun s => edist (v (-s)) (v (-t)) / ENNReal.ofReal |s - t|) (𝓝[≠] t) =
    limsup (fun s => edist (v (-s)) (v (-t)) / ENNReal.ofReal |-s - -t|) (𝓝[≠] t)
  refine Filter.limsup_congr (Eventually.of_forall fun s => ?_)
  have habs : |-s - -t| = |s - t| := by
    rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  rw [habs]

/-- `lintegral` over `Ioc (-t) (-s)` of `f (-r)` equals `lintegral` over `Ioc s t` of `f r`. -/
private theorem lintegral_Ioc_comp_neg (f : ℝ → ℝ≥0∞) (s t : ℝ) :
    ∫⁻ r in Ioc (-t) (-s), f (-r) = ∫⁻ r in Ioc s t, f r := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hpre : Neg.neg ⁻¹' Ioo s t = Ioo (-t) (-s) := by
    ext r
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioo (-t) (-s)))
      (volume.restrict (Ioo s t)) := by
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    simpa [hpre] using h1.restrict_preimage measurableSet_Ioo
  exact hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f

/-! ### Consequences of `IsStrongUpperGradient` (AGS Definition 1.2.1, (1.2.3)–(1.2.4)) -/

/-- **Time-reversed bound of (1.2.3):** a strong upper gradient also controls `φ(v s) - φ(v t)`. -/
theorem IsStrongUpperGradient.sub_le_symm {φ : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIopen : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → X} (hv : IsACp 1 v I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    φ (v s) - φ (v t) ≤ ((∫⁻ r in Ioc s t, g (v r) * metricDeriv v r : ℝ≥0∞) : EReal) := by
  have hrev := (hg (isOpen_neg_set hIopen) (ordConnected_neg_set hI) (hv.comp_neg hI)).2
    (show -t ∈ -I by simpa) (show -s ∈ -I by simpa) (neg_le_neg hst)
  simp only [neg_neg, metricDeriv_comp_neg] at hrev
  rwa [lintegral_Ioc_comp_neg (fun r => g (v r) * metricDeriv v r) s t] at hrev

/-- **Symmetric real-valued bound of (1.2.3):** for `s ≤ t` in `I` with `v s, v t ∈ dom φ`,
`|φ(v t) - φ(v s)| ≤ ∫⁻_s^t g(v) |v'|`. -/
theorem IsStrongUpperGradient.abs_sub_le {φ : X → EReal} (hnb : NeverBot φ) {g : X → ℝ≥0∞}
    (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIopen : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → X} (hv : IsACp 1 v I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    (hvs : v s ∈ dom φ) (hvt : v t ∈ dom φ) :
    ENNReal.ofReal |(φ (v t)).toReal - (φ (v s)).toReal| ≤
      ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r := by
  have h1 := (hg hIopen hI hv).2 hs ht hst
  have h2 := hg.sub_le_symm hIopen hI hv hs ht hst
  have hvs_eq : φ (v s) = ((φ (v s)).toReal : EReal) := (EReal.coe_toReal hvs.ne (hnb _)).symm
  have hvt_eq : φ (v t) = ((φ (v t)).toReal : EReal) := (EReal.coe_toReal hvt.ne (hnb _)).symm
  set L := ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  · have hL_eq : (L : EReal) = ((L.toReal : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hL]
    rw [hvs_eq, hvt_eq, ← EReal.coe_sub, hL_eq, EReal.coe_le_coe_iff] at h1 h2
    have habs : |(φ (v t)).toReal - (φ (v s)).toReal| ≤ L.toReal := abs_le.2 ⟨by linarith, h1⟩
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_toReal hL)

/-- If `g` is a strong upper gradient, `∫⁻_I g(v) |v'| < ∞`, and `v t₀ ∈ dom φ` at some `t₀ ∈ I`,
then `v t ∈ dom φ` for EVERY `t ∈ I`. -/
theorem IsStrongUpperGradient.mem_dom_of_lintegral_lt_top {φ : X → EReal} (hnb : NeverBot φ)
    {g : X → ℝ≥0∞} (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIopen : IsOpen I)
    (hI : I.OrdConnected) {v : ℝ → X} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, g (v r) * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) {t : ℝ} (ht : t ∈ I) :
    v t ∈ dom φ := by
  have hv₀_eq : φ (v t₀) = ((φ (v t₀)).toReal : EReal) := (EReal.coe_toReal hv₀.ne (hnb _)).symm
  have hbound : φ (v t) - φ (v t₀) < ⊤ := by
    rcases le_total t₀ t with hle | hle
    · have h1 := (hg hIopen hI hv).2 ht₀ ht hle
      have hsub : Ioc t₀ t ⊆ I := Ioc_subset_Icc_self.trans (hI.out ht₀ ht)
      have hfin : ∫⁻ r in Ioc t₀ t, g (v r) * metricDeriv v r < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set hsub) hint
      exact lt_of_le_of_lt h1 (EReal.coe_ennreal_strictMono hfin)
    · have h1 := hg.sub_le_symm hIopen hI hv ht ht₀ hle
      have hsub : Ioc t t₀ ⊆ I := Ioc_subset_Icc_self.trans (hI.out ht ht₀)
      have hfin : ∫⁻ r in Ioc t t₀, g (v r) * metricDeriv v r < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set hsub) hint
      exact lt_of_le_of_lt h1 (EReal.coe_ennreal_strictMono hfin)
  by_contra hnt
  have htop : φ (v t) = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hnt
  rw [htop, hv₀_eq, EReal.top_sub_coe] at hbound
  exact lt_irrefl _ hbound

/-- **AGS (1.2.4), absolute continuity:** if `g` is a strong upper gradient for `φ`,
`∫⁻_I g(v) |v'| < ∞`, and `v t₀ ∈ dom φ` for some `t₀ ∈ I`, then `t ↦ (φ (v t)).toReal` is in
`AC(I; ℝ)` with admissible `L¹(I)` density `(g (v r) * metricDeriv v r).toReal`. -/
theorem IsStrongUpperGradient.isACp_comp {φ : X → EReal} (hnb : NeverBot φ) {g : X → ℝ≥0∞}
    (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIopen : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → X} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, g (v r) * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) :
    IsACp 1 (fun t => (φ (v t)).toReal) I ∧
      MemLp (fun r => (g (v r) * metricDeriv v r).toReal) 1 (volume.restrict I) ∧
      ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
        |(φ (v t)).toReal - (φ (v s)).toReal| ≤
          ∫ r in s..t, (g (v r) * metricDeriv v r).toReal := by
  have hgm : AEMeasurable (g ∘ v) (volume.restrict I) :=
    aemeasurable_of_measurable_restrict hIopen.measurableSet (hg hIopen hI hv).1
  have hprod_meas : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict I) :=
    hgm.mul (aemeasurable_metricDeriv hI hv)
  have hmemLp : MemLp (fun r => (g (v r) * metricDeriv v r).toReal) 1 (volume.restrict I) := by
    rw [memLp_one_iff_integrable]
    refine integrable_toReal_of_lintegral_ne_top hprod_meas hint.ne
  have hdom : ∀ t ∈ I, v t ∈ dom φ :=
    fun t ht => hg.mem_dom_of_lintegral_lt_top hnb hIopen hI hv hint ht₀ hv₀ ht
  have hineq : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      |(φ (v t)).toReal - (φ (v s)).toReal| ≤
        ∫ r in s..t, (g (v r) * metricDeriv v r).toReal := by
    intro s hs t ht hst
    have habs := hg.abs_sub_le hnb hIopen hI hv hs ht hst (hdom s hs) (hdom t ht)
    have hsub : Ioc s t ⊆ I := Ioc_subset_Icc_self.trans (hI.out hs ht)
    have hfin : ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set hsub) hint).ne
    have hprod_sub : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) :=
      hprod_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hint_eq : ∫ r in s..t, (g (v r) * metricDeriv v r).toReal =
        (∫⁻ r in Ioc s t, g (v r) * metricDeriv v r).toReal := by
      rw [intervalIntegral.integral_of_le hst]
      exact integral_toReal hprod_sub (ae_lt_top' hprod_sub hfin)
    rw [hint_eq]
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 habs
  refine ⟨⟨fun r => (g (v r) * metricDeriv v r).toReal, hmemLp, fun s hs t ht hst => ?_⟩,
    hmemLp, hineq⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact hineq hs ht hst

/-- **AGS (1.2.4), derivative bound:** under the hypotheses of `isACp_comp`,
`|(φ ∘ v)'(t)| ≤ g(v(t)) |v'|(t)` for a.e. `t ∈ I`. -/
theorem IsStrongUpperGradient.ae_abs_deriv_le {φ : X → EReal} (hnb : NeverBot φ) {g : X → ℝ≥0∞}
    (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIopen : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → X} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, g (v r) * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) :
    ∀ᵐ t, t ∈ I →
      ENNReal.ofReal |deriv (fun r => (φ (v r)).toReal) t| ≤ g (v t) * metricDeriv v t := by
  obtain ⟨_, hmemLp, hineq⟩ := hg.isACp_comp hnb hIopen hI hv hint ht₀ hv₀
  have hgm : AEMeasurable (g ∘ v) (volume.restrict I) :=
    aemeasurable_of_measurable_restrict hIopen.measurableSet (hg hIopen hI hv).1
  have hprod_meas : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict I) :=
    hgm.mul (aemeasurable_metricDeriv hI hv)
  have hfin_ae : ∀ᵐ t, t ∈ I → g (v t) * metricDeriv v t < ⊤ :=
    (ae_restrict_iff' hIopen.measurableSet).1 (ae_lt_top' hprod_meas hint.ne)
  have hmd_le := metricDeriv_le_ofReal_of_memLp hI le_rfl hmemLp
    (fun s hs t ht hst => by rw [Real.dist_eq, abs_sub_comm]; exact hineq hs ht hst)
  filter_upwards [hmd_le, hfin_ae] with t hle hfin htI
  have hderiv_le : ENNReal.ofReal |deriv (fun r => (φ (v r)).toReal) t| ≤
      metricDeriv (fun r => (φ (v r)).toReal) t := by
    by_cases hd : DifferentiableAt ℝ (fun r => (φ (v r)).toReal) t
    · have hT : Tendsto (fun s => ENNReal.ofReal |slope (fun r => (φ (v r)).toReal) t s|) (𝓝[≠] t)
          (𝓝 (ENNReal.ofReal |deriv (fun r => (φ (v r)).toReal) t|)) :=
        ENNReal.tendsto_ofReal (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).abs
      rw [← hT.limsup_eq]
      unfold metricDeriv
      refine limsup_le_limsup ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [edist_dist, ← ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 hs)),
        slope_def_field, abs_div, Real.dist_eq]
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  refine hderiv_le.trans ((hle htI).trans ?_)
  rw [ENNReal.ofReal_toReal (hfin htI).ne]

/-- Every strong upper gradient of a `NeverBot` functional is a weak upper gradient. -/
theorem IsStrongUpperGradient.isWeakUpperGradient {φ : X → EReal} (hnb : NeverBot φ)
    {g : X → ℝ≥0∞} (hg : IsStrongUpperGradient φ g) :
    IsWeakUpperGradient φ g := by
  intro I hIopen hI v hv hint ϕ _ hϕ_ae
  by_cases hIemp : I = ∅
  · subst hIemp
    exact Eventually.of_forall fun _ h => False.elim h
  have hIpos : 0 < volume I := hIopen.measure_pos volume (Set.nonempty_iff_ne_empty.2 hIemp)
  have hA_ae : ∀ᵐ t, t ∈ I → φ (v t) = (ϕ t : EReal) := hϕ_ae
  have hex : ∃ t₀ ∈ I, φ (v t₀) = (ϕ t₀ : EReal) := by
    by_contra h
    push Not at h
    have hnull : volume I = 0 := by
      rw [ae_iff] at hA_ae
      refine measure_mono_null (fun t ht => ?_) hA_ae
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨ht, h t ht⟩
    exact hIpos.ne' hnull
  obtain ⟨t₀, ht₀, hφ₀⟩ := hex
  have hv₀ : v t₀ ∈ dom φ := by rw [mem_dom, hφ₀]; exact EReal.coe_lt_top _
  set A : Set ℝ := {t ∈ I | (φ (v t)).toReal = ϕ t}
  have hA_full : ∀ᵐ t, t ∈ I → t ∈ A := by
    filter_upwards [hϕ_ae] with t ht htI
    refine ⟨htI, ?_⟩
    rw [ht htI, EReal.toReal_coe]
  obtain ⟨_, hmemLp, hineq⟩ := hg.isACp_comp hnb hIopen hI hv hint ht₀ hv₀
  have hgm : AEMeasurable (g ∘ v) (volume.restrict I) :=
    aemeasurable_of_measurable_restrict hIopen.measurableSet (hg hIopen hI hv).1
  have hprod_meas : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict I) :=
    hgm.mul (aemeasurable_metricDeriv hI hv)
  have hfin_ae : ∀ᵐ t, t ∈ I → g (v t) * metricDeriv v t < ⊤ :=
    (ae_restrict_iff' hIopen.measurableSet).1 (ae_lt_top' hprod_meas hint.ne)
  have hloc := locallyIntegrable_indicator_of_memLp hI le_rfl hmemLp
  filter_upwards [hA_full, hfin_ae, LocallyIntegrable.ae_hasDerivAt_integral hloc] with
    t htA hfin hderivG htI _
  by_cases hdϕ : DifferentiableAt ℝ ϕ t
  · have hA_mem : t ∈ A := htA htI
    have hfreq : ∃ᶠ s in 𝓝[≠] t, s ∈ A := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, htV, hVU⟩ := hU
      have hWopen : IsOpen (V ∩ I) := hVopen.inter hIopen
      have hWpos : 0 < volume (V ∩ I) := hWopen.measure_pos volume ⟨t, htV, htI⟩
      have hdiff_null : volume ((V ∩ I) \ (A \ {t})) = 0 := by
        have hsub : (V ∩ I) \ (A \ {t}) ⊆ (I \ A) ∪ {t} := by
          intro x ⟨⟨_, hxI⟩, hxnot⟩
          by_cases hxt : x = t
          · exact Or.inr hxt
          · exact Or.inl ⟨hxI, fun hxA => hxnot ⟨hxA, hxt⟩⟩
        refine measure_mono_null hsub (measure_union_null ?_ (measure_singleton t))
        rw [ae_iff] at hA_full
        refine measure_mono_null (fun x ⟨hxI, hxA⟩ => ?_) hA_full
        simp only [mem_ofPred_eq, Classical.not_imp]
        exact ⟨hxI, hxA⟩
      have hne : ((V ∩ I) ∩ (A \ {t})).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : V ∩ I ⊆ (V ∩ I) \ (A \ {t}) := fun x hx =>
          ⟨hx, fun hx2 => Set.eq_empty_iff_forall_notMem.1 hemp x ⟨hx, hx2⟩⟩
        exact hWpos.ne' (measure_mono_null hsub hdiff_null)
      obtain ⟨s, ⟨hsV, _⟩, hsA, hst⟩ := hne
      exact ⟨s, hVU ⟨hsV, hst⟩, hsA⟩
    have hslope_le : ∀ s ∈ A, s ≠ t →
        |slope ϕ t s| ≤ slope (fun x => ∫ r in (0 : ℝ)..x, I.indicator
          (fun r => (g (v r) * metricDeriv v r).toReal) r) t s := by
      intro s hsA hst
      rw [slope_def_field, abs_div, ← hsA.2, ← hA_mem.2]
      have hdom' : ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → a ≤ b →
          dist ((φ (v a)).toReal) ((φ (v b)).toReal) ≤
            ∫ r in a..b, I.indicator (fun r => (g (v r) * metricDeriv v r).toReal) r := by
        intro a ha b hb hab
        rw [intervalIntegral.integral_congr fun x hx =>
          indicator_of_mem (hI.uIcc_subset ha hb hx) _]
        rw [Real.dist_eq, abs_sub_comm]
        exact hineq ha hb hab
      have hq := quot_le_slope hloc hdom' hsA.1 htI hst
      rwa [Real.dist_eq] at hq
    have hT1 : Tendsto (fun s => |slope ϕ t s|) (𝓝[≠] t) (𝓝 |deriv ϕ t|) :=
      (hasDerivAt_iff_tendsto_slope.1 hdϕ.hasDerivAt).abs
    have hT2 : Tendsto (fun s => slope (fun x => ∫ r in (0 : ℝ)..x, I.indicator
        (fun r => (g (v r) * metricDeriv v r).toReal) r) t s) (𝓝[≠] t)
        (𝓝 (I.indicator (fun r => (g (v r) * metricDeriv v r).toReal) t)) :=
      hasDerivAt_iff_tendsto_slope.1 (hderivG 0)
    have hle_real : |deriv ϕ t| ≤ (g (v t) * metricDeriv v t).toReal := by
      rw [← indicator_of_mem htI (fun r => (g (v r) * metricDeriv v r).toReal)]
      have hnebot : (𝓝[A \ {t}] t).NeBot := by
        rw [nhdsWithin_neBot]
        intro U hU
        obtain ⟨s, ⟨hst, hsU⟩, hsA⟩ := (Filter.frequently_iff.1 hfreq) (inter_mem_nhdsWithin _ hU)
        exact ⟨s, hsU, hsA, hst⟩
      have hsub_nhds : 𝓝[A \ {t}] t ≤ 𝓝[≠] t :=
        nhdsWithin_mono t (fun _ hx => hx.2)
      refine le_of_tendsto_of_tendsto (hT1.mono_left hsub_nhds) (hT2.mono_left hsub_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s ⟨hsA, hst⟩
      exact hslope_le s hsA hst
    exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_toReal (hfin htI).ne)
  · rw [deriv_zero_of_not_differentiableAt hdϕ, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

/-! ### Properties of `IsWeakUpperGradient` (AGS Definition 1.2.2) -/

/-- Monotonicity of weak upper gradients: if `g₁ ≤ g₂` and `g₁` is a weak upper gradient,
then `g₂` is also a weak upper gradient. -/
theorem IsWeakUpperGradient.mono {φ : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (hg₁ : IsWeakUpperGradient φ g₁) (hle : ∀ x, g₁ x ≤ g₂ x) :
    IsWeakUpperGradient φ g₂ := by
  intro I hIopen hI v hv hint₂ ϕ hbv hϕ
  have hint₁ : ∫⁻ r in I, g₁ (v r) * metricDeriv v r < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun r => mul_le_mul_left (hle (v r)) _) hint₂
  filter_upwards [hg₁ hIopen hI hv hint₁ hbv hϕ] with t ht htI hg₂fin
  have hg₁fin : g₁ (v t) < ⊤ := lt_of_le_of_lt (hle (v t)) hg₂fin
  exact (ht htI hg₁fin).trans (mul_le_mul_left (hle (v t)) _)

/-- **AGS p. 27, remark after Definition 1.2.2 (with `g(v t) < ⊤` a.e.):**
if `g` is a weak upper gradient of `φ`, `v ∈ AC(I; X)`, `∫⁻_I g(v) |v'| < ∞`, `g(v t) < ∞` a.e.
on `I`, and `t ↦ (φ (v t)).toReal` is in `AC(I; ℝ)` with `v t ∈ dom φ` on `I`, then
`|φ(v t) - φ(v s)| ≤ ∫⁻_s^t g(v) |v'|` for all `s ≤ t` in `I`. -/
theorem IsWeakUpperGradient.abs_sub_le_of_isACp {φ : X → EReal} (hnb : NeverBot φ)
    {g : X → ℝ≥0∞} (hg : IsWeakUpperGradient φ g)
    {I : Set ℝ} (hIopen : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → X} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, g (v r) * metricDeriv v r < ⊤)
    (hfin_g : ∀ᵐ t, t ∈ I → g (v t) < ⊤)
    (hdom : ∀ t ∈ I, v t ∈ dom φ)
    (hACφ : IsACp 1 (fun t => (φ (v t)).toReal) I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    ENNReal.ofReal |(φ (v t)).toReal - (φ (v s)).toReal| ≤
      ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r := by
  set f : ℝ → ℝ := fun r => (φ (v r)).toReal
  obtain ⟨m, hm, hmf⟩ := hACφ
  -- `f` has bounded variation on `I` since `m ∈ L¹(I)`
  have hbv : BoundedVariationOn f I := by
    rw [BoundedVariationOn, eVariationOn]
    have hm_int : IntegrableOn m I volume := memLp_one_iff_integrable.1 hm
    have hmem_int : IntegrableOn (fun r => |m r|) I volume := hm_int.abs
    have htop : ∫⁻ r in I, ENNReal.ofReal |m r| < ⊤ := by
      have h2 : HasFiniteIntegral (fun r => |m r|) (volume.restrict I) := hmem_int.2
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_abs] using h2
    refine ne_top_of_le_ne_top htop.ne ?_
    refine iSup_le fun ⟨n, ⟨u, hu_mono, hu_mem⟩⟩ => ?_
    have hstep : ∀ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
        ∫⁻ r in Ioc (u i) (u (i + 1)), ENNReal.ofReal |m r| := by
      intro i _
      have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have h1 := hmf (hu_mem i) (hu_mem (i + 1)) hle
      rw [edist_dist, dist_comm]
      have hsub : Ioc (u i) (u (i + 1)) ⊆ I :=
        Ioc_subset_Icc_self.trans (hI.out (hu_mem i) (hu_mem (i + 1)))
      have hint_i : IntegrableOn (fun r => |m r|) (Ioc (u i) (u (i + 1))) volume :=
        hmem_int.mono_set hsub
      have h2 : ∫ r in u i..u (i + 1), m r ≤ ∫ r in u i..u (i + 1), |m r| := by
        have hint_m : IntervalIntegrable m volume (u i) (u (i + 1)) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
          exact hm_int.mono_set hsub
        exact intervalIntegral.integral_mono_on hle hint_m hint_m.abs fun x _ => le_abs_self _
      have h3 : ENNReal.ofReal (∫ r in u i..u (i + 1), |m r|) =
          ∫⁻ r in Ioc (u i) (u (i + 1)), ENNReal.ofReal |m r| := by
        rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal hint_i
          (Eventually.of_forall fun _ => abs_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans_eq h3
    calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
        ≤ ∑ i ∈ Finset.range n, ∫⁻ r in Ioc (u i) (u (i + 1)), ENNReal.ofReal |m r| :=
          Finset.sum_le_sum hstep
      _ = ∫⁻ r in ⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1)), ENNReal.ofReal |m r| := by
          symm
          refine lintegral_biUnion_finset ?_ (fun _ _ => measurableSet_Ioc) _
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro r hri hrj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : u (i + 1) ≤ u j := hu_mono hlt
            linarith [hri.2, hrj.1]
          · have : u (j + 1) ≤ u i := hu_mono hgt
            linarith [hrj.2, hri.1]
      _ ≤ ∫⁻ r in I, ENNReal.ofReal |m r| := by
          refine lintegral_mono_set (iUnion₂_subset fun i _ => ?_)
          exact Ioc_subset_Icc_self.trans (hI.out (hu_mem i) (hu_mem (i + 1)))
  have hϕ_ae : ∀ᵐ r, r ∈ I → φ (v r) = (f r : EReal) :=
    Eventually.of_forall fun r hr => (EReal.coe_toReal (hdom r hr).ne (hnb _)).symm
  have hderiv_le : ∀ᵐ r, r ∈ I → ENNReal.ofReal |deriv f r| ≤ g (v r) * metricDeriv v r := by
    filter_upwards [hg hIopen hI hv hint hbv hϕ_ae, hfin_g] with r hr hfg hrI
    exact hr hrI (hfg hrI)
  have hloc := locallyIntegrable_abs (locallyIntegrable_indicator_of_memLp hI le_rfl hm)
  have hdom_abs := dist_le_integral_abs_indicator hI le_rfl hm hmf
  have hAC_int : AbsolutelyContinuousOnInterval f s t := by
    have hgi := intervalIntegrable_of_locallyIntegrable hloc
    refine ((hgi s t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).of_dist_le ?_
    intro x hx x' hx'
    have hxI := hI.uIcc_subset hs ht hx
    have hx'I := hI.uIcc_subset hs ht hx'
    rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hgi s x) (hgi s x')]
    have h1 := dist_le_abs_integral hdom_abs hx'I hxI
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact h1
  have hFTC := hAC_int.integral_deriv_eq_sub
  have habs_le : |f t - f s| ≤ ∫ r in s..t, |deriv f r| := by
    rw [← hFTC]
    exact intervalIntegral.abs_integral_le_integral_abs hst
  have hint_deriv : IntegrableOn (fun r => |deriv f r|) (Ioc s t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hAC_int.intervalIntegrable_deriv.abs
  calc ENNReal.ofReal |f t - f s|
      ≤ ENNReal.ofReal (∫ r in s..t, |deriv f r|) := ENNReal.ofReal_le_ofReal habs_le
    _ = ∫⁻ r in Ioc s t, ENNReal.ofReal |deriv f r| := by
        rw [intervalIntegral.integral_of_le hst,
          ofReal_integral_eq_lintegral_ofReal hint_deriv (Eventually.of_forall fun _ => abs_nonneg _)]
    _ ≤ ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hderiv_le] with r hr hrst
        exact hr (hI.out hs ht (Ioc_subset_Icc_self hrst))

end GradientFlows
