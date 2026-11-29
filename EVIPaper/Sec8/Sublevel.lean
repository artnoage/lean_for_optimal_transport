module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Flow
public import EVIPaper.Sec2.MS.Convex
public import EVIPaper.Sec6.EVILimits

/-!
# Section 8.1: sublevel semiconvexity and sublevel solutions

Paper: `sec-sublevel.tex`, Section `sub:ss-def`: Definition `sub:SL` (hypothesis (SL)),
Definition `sub:def-sol` (sublevel solution), Lemma `sub:restrict`.

The space is a `MetricSpace X`; functionals are `φ : X → EReal` with `NeverBot φ`, as in
Section 2.  Nothing of the earlier sections is restated: geodesics are Sec2 `IsGeodesic`,
sublevels are Sec2 `sublevel φ c` (the paper's `𝒳_c`), convexity is Sec2
`IsLamConvexBetween` (Definition `prelim:convexity`(a) along every geodesic between two
points of a set), the integrated inequality is Sec2 `EVIInequality`.

## Design

* `SL φ lamc g`: hypothesis (SL) with the functions `c ↦ λ_c` (`lamc`) and `g`.
* `IsBaseSolution φ C κ u`: the hypothesis of Lemma `sub:restrict` — a continuous curve
  `u : [0,∞) → 𝒳_C` satisfying the integrated inequality `sub:eq-base` with the constant `κ`
  for all observers in `𝒳_C` and all `0 ≤ s < t`.
* `IsSublevelSolution φ lamc u`: Definition `sub:def-sol`.
* **"The functional `φ|𝒳_C` on the metric space `(𝒳_C, d)`"** is represented by the
  functional `restrictTo φ (sublevel φ C)` of Section 6 (`φ` on `𝒳_C`, `+∞` outside) on the
  ambient space `X`: its domain is `𝒳_C`, an `EVI_κ` solution of it is a curve in `𝒳_C` with
  observers in `𝒳_C`, and for lower semicontinuous `φ` it is lower semicontinuous because
  `𝒳_C` is closed.  The theorems of `Sec2/MS/` (contraction, monotone energy, exponential
  form, Dini form) are applied to this functional; none of them needs a geodesic or a length
  space.

## Results

* `IsBaseSolution.isEVISolution`, `IsBaseSolution.startsAt` — Lemma `sub:restrict`, first
  assertion; `isBaseSolution_of_isEVISolution` is the converse.
* `IsBaseSolution.dini`, `.expEVI`, `.energy_antitone`, `.dist_le`, `.eq_of_init` — the
  consequences listed in Lemma `sub:restrict` (differential inequality, exponential estimate
  for `0 ≤ s < t`, monotone energy on `[0,∞)`, contraction for `0 ≤ s ≤ t`, uniqueness).
  `sub_restrict` collects them.
* `IsBaseSolution.mono_lam`, `.mono_level`, `.shift`, `.congr` — smaller constant, smaller
  level, time shift, dependence on the values on `[0,∞)` only.
* `IsBaseSolution.isEVISolution_subtype` — the first assertion of Lemma `sub:restrict` stated
  literally on the metric space `↥(sublevel φ C)`.
* `IsSublevelSolution.isBaseSolution`, `IsSublevelSolution.dist_le` — a sublevel solution is
  a base solution on every level `c ≥ φ(u 0)` with the constant `λ_c`; two sublevel solutions
  starting in `𝒳_c` contract with the constant `λ_c`.

The module `Sec8.SublevelRegularity` proves positive-time local Lipschitz continuity,
square-integrable metric speed and the action bound from time zero (codex).
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec6

variable {X : Type*} [MetricSpace X]

/-! ### Hypothesis (SL) -/

/-- **Definition `sub:SL`: hypothesis (SL).**  There are a non-increasing function
`c ↦ λ_c ∈ (-∞, 0]` (`lamc`) and a non-decreasing function `g` with `g(c) ≥ c` such that for
every `c`, all `x, y ∈ 𝒳_c` and **every** geodesic `γ` from `x` to `y`: `φ(γ_s) ≤ g(c)` on
`[0,1]`, and `φ` is `λ_c`-convex along `γ` (inequality `sub:eq-SL`, which is Sec2
`IsLamConvexAlong`: the three-point inequality for all `s₀, s₁, ϑ ∈ [0,1]`). -/
structure SL (φ : X → EReal) (lamc g : ℝ → ℝ) : Prop where
  /-- `λ_c ≤ 0`. -/
  lam_nonpos : ∀ c : ℝ, lamc c ≤ 0
  /-- `c ↦ λ_c` is non-increasing. -/
  lam_antitone : Antitone lamc
  /-- `g` is non-decreasing. -/
  g_mono : Monotone g
  /-- `g(c) ≥ c`. -/
  le_g : ∀ c : ℝ, c ≤ g c
  /-- A geodesic between two points of `𝒳_c` stays in `𝒳_{g(c)}`. -/
  energy_le : ∀ c : ℝ, ∀ γ : ℝ → X, IsGeodesic γ → γ 0 ∈ sublevel φ c → γ 1 ∈ sublevel φ c →
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ sublevel φ (g c)
  /-- `sub:eq-SL`: `λ_c`-convexity along every geodesic between two points of `𝒳_c`. -/
  convex : ∀ c : ℝ, IsLamConvexBetween φ (lamc c) (sublevel φ c)

namespace SL

variable {φ : X → EReal} {lamc g : ℝ → ℝ}

/-- The convexity clause of hypothesis (SL), Definition `sub:SL`, gives semiconvexity on
sublevels with constant `lamc c` at level `c`. -/
theorem semiconvexOnSublevels (h : SL φ lamc g) : SemiconvexOnSublevels φ :=
  fun c => ⟨lamc c, h.convex c⟩

/-- **`sub:eq-SL-end`**: the endpoint inequality along a geodesic between two points of
`𝒳_c`. -/
theorem endpointInequality (h : SL φ lamc g) {c : ℝ} {γ : ℝ → X} (hγ : IsGeodesic γ)
    (h0 : γ 0 ∈ sublevel φ c) (h1 : γ 1 ∈ sublevel φ c) : EndpointInequality φ (lamc c) γ :=
  (h.convex c γ hγ h0 h1).endpointInequality

/-- Convexity between points of `𝒳_c` with the constant of a higher level. -/
theorem convex_of_le (h : SL φ lamc g) {c c' : ℝ} (hc : c ≤ c') :
    IsLamConvexBetween φ (lamc c') (sublevel φ c) :=
  (h.convex c).mono_lam (h.lam_antitone hc)

end SL

/-- Sublevels of a lower semicontinuous functional are closed. -/
theorem isClosed_sublevel {φ : X → EReal} (hlsc : LowerSemicontinuous φ) (c : ℝ) :
    IsClosed (sublevel φ c) :=
  hlsc.isClosed_preimage (c : EReal)

/-! ### Real-variable and integrability tools -/

/-- A curve that is continuous on `[0,∞)` starts at `u 0`. -/
theorem startsAt_of_continuousOn {u : ℝ → X} (hc : ContinuousOn u (Ici (0 : ℝ))) :
    StartsAt u (u 0) :=
  (hc 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- **Integrability of the energy along a continuous curve in a sublevel**: the values are
bounded above by the level and below because the image is compact and `φ` is lower
semicontinuous (the argument in the proof of Lemma `sub:restrict`). -/
theorem intervalIntegrable_energy_of_mem {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} {C s t : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn u (Icc s t)) (hm : ∀ r ∈ Icc s t, u r ∈ sublevel φ C) :
    IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t := by
  obtain ⟨c, hlow⟩ := exists_lower_on_curve hbot hlsc hc
  exact intervalIntegrable_energy hlsc hst hc (a := -c) (b := C) fun r hr =>
    ⟨coe_le_toReal (hlow r hr) (sublevel_subset_dom φ C (hm r hr)),
      toReal_le_of_le_coe hbot (hm r hr)⟩

/-- The integrated inequality of the functional restricted to `A` is that of `φ`, for a curve
with values in `A` on `[s,t]` and an observer in `A`. -/
theorem eviInequality_restrictTo_iff {φ : X → EReal} {A : Set X} {lam : ℝ} {u : ℝ → X} {w : X}
    {s t : ℝ} (hst : s ≤ t) (hu : ∀ r ∈ Icc s t, u r ∈ A) (hw : w ∈ A) :
    EVIInequality (restrictTo φ A) lam u w s t ↔ EVIInequality φ lam u w s t := by
  unfold EVIInequality
  rw [restrictTo_of_mem hw]
  have h2 : ∫ r in s..t, ((restrictTo φ A (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
      = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [uIcc_of_le hst] at hr
    show (restrictTo φ A (u r)).toReal + lam / 2 * dist (u r) w ^ 2
      = (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2
    rw [restrictTo_of_mem (hu r hr)]
  rw [h2]

/-- The integrated inequality on `[s,t]` depends only on the values of the curve on `[s,t]`. -/
theorem eviInequality_congr {φ : X → EReal} {lam : ℝ} {u u' : ℝ → X} {w : X} {s t : ℝ}
    (hst : s ≤ t) (h : ∀ r ∈ Icc s t, u' r = u r) :
    EVIInequality φ lam u' w s t ↔ EVIInequality φ lam u w s t := by
  unfold EVIInequality
  rw [h t (right_mem_Icc.2 hst), h s (left_mem_Icc.2 hst)]
  have h2 : ∫ r in s..t, ((φ (u' r)).toReal + lam / 2 * dist (u' r) w ^ 2)
      = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [uIcc_of_le hst] at hr
    show (φ (u' r)).toReal + lam / 2 * dist (u' r) w ^ 2
      = (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2
    rw [h r hr]
  rw [h2]

/-- **The integrated inequality on `[0,t]` from the inequalities on `[s,t]`, `0 < s < t`**,
for a curve that is continuous on `[0,t]` and has integrable energy there. -/
theorem eviInequality_zero_of_pos {φ : X → EReal} {lam : ℝ} {u : ℝ → X} {w : X} {t : ℝ}
    (ht : 0 < t) (hc : ContinuousOn u (Icc 0 t))
    (hint : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume 0 t)
    (h : ∀ s : ℝ, 0 < s → s < t → EVIInequality φ lam u w s t) :
    EVIInequality φ lam u w 0 t := by
  have hd : ContinuousOn (fun r : ℝ => dist (u r) w ^ 2) (Icc 0 t) :=
    (continuousOn_dist hc continuousOn_const).pow 2
  have hf : IntervalIntegrable
      (fun r : ℝ => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume 0 t := by
    refine hint.add (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le ht.le]
    exact continuousOn_const.mul hd
  have hprim : ContinuousOn
      (fun x : ℝ => ∫ r in x..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))
      (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).1 hf |>.mono_set
        (by rw [uIcc_of_le ht.le]))
  rw [uIcc_of_le ht.le] at hprim
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 t] (0 : ℝ) :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Ico 0 t))
  have hL : Tendsto (fun s : ℝ => 1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u 0) w ^ 2
      + ∫ r in (0 : ℝ)..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))) :=
    ((tendsto_const_nhds.sub (((hd 0 h0).tendsto.mono_left hnhds).const_mul (1 / 2))).add
      ((hprim 0 h0).tendsto.mono_left hnhds))
  have hR : Tendsto (fun s : ℝ => (t - s) * (φ w).toReal) (𝓝[>] 0)
      (𝓝 ((t - 0) * (φ w).toReal)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
      ≤ (t - s) * (φ w).toReal := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact h s hs.1 hs.2
  exact le_of_tendsto_of_tendsto hL hR hev

/-! ### Base solutions: the hypothesis of Lemma `sub:restrict` -/

/-- **The hypothesis of Lemma `sub:restrict`**: a continuous curve `u : [0,∞) → 𝒳_C` such
that the integrated inequality `sub:eq-base` with the constant `κ` holds for all observers
`v ∈ 𝒳_C` and all `0 ≤ s < t`. -/
structure IsBaseSolution (φ : X → EReal) (C κ : ℝ) (u : ℝ → X) : Prop where
  /-- The curve is continuous on `[0,∞)`. -/
  continuousOn : ContinuousOn u (Ici (0 : ℝ))
  /-- The curve stays in `𝒳_C`. -/
  mem : ∀ t : ℝ, 0 ≤ t → u t ∈ sublevel φ C
  /-- `sub:eq-base`. -/
  evi : ∀ v ∈ sublevel φ C, ∀ s t : ℝ, 0 ≤ s → s < t → EVIInequality φ κ u v s t

/-- **Lemma `sub:restrict`, converse direction**: an `EVI_κ` solution of the restricted
functional that starts at `u 0 ∈ 𝒳_C` satisfies `sub:eq-base`, including `s = 0`. -/
theorem isBaseSolution_of_isEVISolution {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {C κ : ℝ} {u : ℝ → X}
    (h : IsEVISolution (restrictTo φ (sublevel φ C)) κ u) (h0 : StartsAt u (u 0))
    (hu0 : u 0 ∈ sublevel φ C) : IsBaseSolution φ C κ u := by
  have hsol := isEVISolutionOn_of_restrictTo h
  have hcont : ContinuousOn u (Ici (0 : ℝ)) := continuousOn_Ici_of_startsAt h.continuousOn h0
  have hmem : ∀ t : ℝ, 0 ≤ t → u t ∈ sublevel φ C := by
    intro t ht
    rcases eq_or_lt_of_le ht with h1 | h1
    · rw [← h1]
      exact hu0
    · have := h.mem_dom t h1
      rw [dom_restrictTo] at this
      exact this.1
  refine ⟨hcont, hmem, fun v hv s t hs hst => ?_⟩
  have hv' : v ∈ sublevel φ C ∩ dom φ := ⟨hv, sublevel_subset_dom φ C hv⟩
  rcases eq_or_lt_of_le hs with h1 | h1
  · rw [← h1]
    have ht : 0 < t := by rw [h1]; exact hst
    refine eviInequality_zero_of_pos ht (hcont.mono Icc_subset_Ici_self)
      (intervalIntegrable_energy_of_mem hbot hlsc ht.le (hcont.mono Icc_subset_Ici_self)
        (fun r hr => hmem r hr.1)) (fun s' hs' hs't => hsol.evi v hv' s' t hs' hs't)
  · exact hsol.evi v hv' s t h1 hst

namespace IsBaseSolution

variable {φ : X → EReal} {C κ : ℝ} {u : ℝ → X}

theorem mem_dom (h : IsBaseSolution φ C κ u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ dom φ :=
  sublevel_subset_dom φ C (h.mem t ht)

/-- Only the values of the curve on `[0,∞)` matter. -/
theorem congr (h : IsBaseSolution φ C κ u) {u' : ℝ → X} (heq : ∀ t : ℝ, 0 ≤ t → u' t = u t) :
    IsBaseSolution φ C κ u' :=
  ⟨h.continuousOn.congr fun t ht => heq t ht, fun t ht => by rw [heq t ht]; exact h.mem t ht,
    fun v hv s t hs hst =>
      (eviInequality_congr hst.le fun r hr => heq r (hs.trans hr.1)).2 (h.evi v hv s t hs hst)⟩

/-- A base solution starts at `u 0`. -/
theorem startsAt (h : IsBaseSolution φ C κ u) : StartsAt u (u 0) :=
  startsAt_of_continuousOn h.continuousOn

/-- The energy along a base solution is locally integrable on `[0,∞)`. -/
theorem intervalIntegrable (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t :=
  intervalIntegrable_energy_of_mem hbot hlsc hst
    (h.continuousOn.mono fun _ hr => hs.trans hr.1) fun r hr => h.mem r (hs.trans hr.1)

/-- **Lemma `sub:restrict`, first assertion**: a curve satisfying `sub:eq-base` is an `EVI_κ`
solution, in the integral form of Proposition `prelim:EVIprop`, of the functional restricted
to `𝒳_C`. -/
theorem isEVISolution (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) : IsEVISolution (restrictTo φ (sublevel φ C)) κ u := by
  have hA : ∀ r : ℝ, 0 ≤ r → restrictTo φ (sublevel φ C) (u r) = φ (u r) := fun r hr =>
    restrictTo_of_mem (h.mem r hr)
  refine ⟨fun t ht => ?_, h.continuousOn.mono Ioi_subset_Ici_self, fun s t hs hst => ?_,
    fun w hw s t hs hst => ?_, Subset.rfl⟩
  · rw [dom_restrictTo]
    exact ⟨h.mem t ht.le, h.mem_dom ht.le⟩
  · have h1 := h.intervalIntegrable hbot hlsc hs.le hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h1 ⊢
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioc
    show (φ (u r)).toReal = (restrictTo φ (sublevel φ C) (u r)).toReal
    rw [hA r (hs.le.trans hr.1.le)]
  · rw [dom_restrictTo] at hw
    have h1 := h.evi w hw.1 s t hs.le hst
    unfold EVIInequality at h1 ⊢
    rw [restrictTo_of_mem hw.1]
    have h2 : ∫ r in s..t, ((restrictTo φ (sublevel φ C) (u r)).toReal
          + κ / 2 * dist (u r) w ^ 2)
        = ∫ r in s..t, ((φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2) := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hst.le] at hr
      show (restrictTo φ (sublevel φ C) (u r)).toReal + κ / 2 * dist (u r) w ^ 2
        = (φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2
      rw [hA r (hs.le.trans hr.1)]
    rw [h2]
    exact h1

/-- **Lemma `sub:restrict`, first assertion, on the metric space `(𝒳_C, d)` itself.**  If
`u' : ℝ → 𝒳_C` is a curve in the subtype `↥(sublevel φ C)` (with the induced distance) whose
values at times `t ≥ 0` are those of `u`, then `u'` is an `EVI_κ` solution, in the integral
form, of the functional `φ|𝒳_C` on that metric space, and it starts at `u' 0`.  (The other
statements of this file use the equivalent ambient formulation `restrictTo φ (sublevel φ C)`.) -/
theorem isEVISolution_subtype (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) {u' : ℝ → sublevel φ C}
    (hu' : ∀ t : ℝ, 0 ≤ t → (u' t : X) = u t) :
    IsEVISolution (fun y : sublevel φ C => φ (y : X)) κ u' ∧ StartsAt u' (u' 0) := by
  refine ⟨⟨fun t _ => ?_, ?_, fun s t hs hst => ?_, fun w _ s t hs hst => ?_, Subset.rfl⟩, ?_⟩
  · exact lt_of_le_of_lt (u' t).2 (EReal.coe_lt_top C)
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (h.continuousOn.mono Ioi_subset_Ici_self).congr fun t ht => hu' t (le_of_lt ht)
  · have h1 := h.intervalIntegrable hbot hlsc hs.le hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h1 ⊢
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioc
    show (φ (u r)).toReal = (φ (u' r : X)).toReal
    rw [hu' r (hs.le.trans hr.1.le)]
  · have h1 := h.evi (w : X) w.2 s t hs.le hst
    unfold EVIInequality at h1 ⊢
    rw [Subtype.dist_eq, Subtype.dist_eq, hu' t (hs.le.trans hst.le), hu' s hs.le]
    have h2 : ∫ r in s..t, ((φ (u' r : X)).toReal + κ / 2 * dist (u' r) w ^ 2)
        = ∫ r in s..t, ((φ (u r)).toReal + κ / 2 * dist (u r) (w : X) ^ 2) := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      rw [uIcc_of_le hst.le] at hr
      show (φ (u' r : X)).toReal + κ / 2 * dist (u' r) w ^ 2
        = (φ (u r)).toReal + κ / 2 * dist (u r) (w : X) ^ 2
      rw [Subtype.dist_eq, hu' r (hs.le.trans hr.1)]
    rw [h2]
    exact h1
  · show Tendsto u' (𝓝[>] 0) (𝓝 (u' 0))
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have h1 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := h.startsAt
    rw [← hu' 0 le_rfl] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hu' t (le_of_lt ht)).symm

/-- **Lemma `sub:restrict`, the differential inequality `prelim:eq-EVI`** for all observers
`v ∈ 𝒳_C`, at every `t > 0`, with the upper right Dini derivative. -/
theorem dini (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (h : IsBaseSolution φ C κ u)
    {v : X} (hv : v ∈ sublevel φ C) {t : ℝ} (ht : 0 < t) :
    ((1 / 2 : ℝ) : EReal) * upperRightDini (fun r : ℝ => dist (u r) v ^ 2) t
        + ((κ / 2 * dist (u t) v ^ 2 : ℝ) : EReal)
      ≤ (((φ v).toReal - (φ (u t)).toReal : ℝ) : EReal) := by
  have hψ := (h.isEVISolution hbot hlsc).isEVISolutionDini (neverBot_restrictTo hbot _)
    (lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc C))
  have hv' : v ∈ dom (restrictTo φ (sublevel φ C)) := by
    rw [dom_restrictTo]
    exact ⟨hv, sublevel_subset_dom φ C hv⟩
  have key := hψ.evi v hv' t ht
  rw [restrictTo_of_mem hv, restrictTo_of_mem (h.mem t ht.le)] at key
  exact key

/-- **Lemma `sub:restrict`, the exponential estimate `prelim:eq-expEVI`** for all observers
`v ∈ 𝒳_C` and all `0 ≤ s < t`. -/
theorem expEVI (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (h : IsBaseSolution φ C κ u)
    {v : X} (hv : v ∈ sublevel φ C) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ExpEVIInequality φ κ u v s t := by
  have hψbot := neverBot_restrictTo hbot (sublevel φ C)
  have hψlsc := lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc C)
  have hsol := h.isEVISolution hbot hlsc
  have hv' : v ∈ dom (restrictTo φ (sublevel φ C)) := by
    rw [dom_restrictTo]
    exact ⟨hv, sublevel_subset_dom φ C hv⟩
  have ht : 0 < t := lt_of_le_of_lt hs hst
  unfold ExpEVIInequality
  rcases eq_or_lt_of_le hs with h1 | h1
  · have key := prelim_eq_expEVI_start hψbot hψlsc hsol h.startsAt hv' ht
    rw [restrictTo_of_mem hv, restrictTo_of_mem (h.mem t ht.le)] at key
    rw [← h1, sub_zero]
    exact key
  · have key := prelim_eq_expEVI hψbot hψlsc hsol hv' h1 hst.le
    unfold ExpEVIInequality at key
    rw [restrictTo_of_mem hv, restrictTo_of_mem (h.mem t ht.le)] at key
    exact key

/-- **Lemma `sub:restrict`, monotonicity of `t ↦ φ(u(t))` on `[0,∞)`** (including
`φ(u(t)) ≤ φ(u(0))`, which is not a consequence of lower semicontinuity). -/
theorem energy_antitone (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : φ (u b) ≤ φ (u a) := by
  have hψbot := neverBot_restrictTo hbot (sublevel φ C)
  have hψlsc := lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc C)
  have hsol := h.isEVISolution hbot hlsc
  rcases eq_or_lt_of_le hab with h2 | h2
  · rw [h2]
  have hb : 0 < b := lt_of_le_of_lt ha h2
  rcases eq_or_lt_of_le ha with h1 | h1
  · have hx : u 0 ∈ dom (restrictTo φ (sublevel φ C)) := by
      rw [dom_restrictTo]
      exact ⟨h.mem 0 le_rfl, h.mem_dom le_rfl⟩
    have key := hsol.energy_le_initial' hψbot hψlsc h.startsAt hx hb
    rw [restrictTo_of_mem (h.mem b hb.le), restrictTo_of_mem (h.mem 0 le_rfl)] at key
    rw [← h1]
    exact key
  · have key := hsol.energy_antitone' hψbot hψlsc h1 hab
    rw [restrictTo_of_mem (h.mem b hb.le), restrictTo_of_mem (h.mem a ha)] at key
    exact key

/-- `φ(u(t)) ≤ φ(u(0))`. -/
theorem energy_le_init (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) {t : ℝ} (ht : 0 ≤ t) : φ (u t) ≤ φ (u 0) :=
  h.energy_antitone hbot hlsc le_rfl ht

/-- **Lemma `sub:restrict`, the contraction `prelim:eq-contraction`** between two curves
satisfying `sub:eq-base` on the same level with the same constant, for `0 ≤ s ≤ t`. -/
theorem dist_le (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {u' : ℝ → X}
    (h : IsBaseSolution φ C κ u) (h' : IsBaseSolution φ C κ u') {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : dist (u t) (u' t) ≤ Real.exp (-κ * (t - s)) * dist (u s) (u' s) := by
  have hsol := h.isEVISolution hbot hlsc
  have hsol' := h'.isEVISolution hbot hlsc
  rcases eq_or_lt_of_le hs with h1 | h1
  · rcases eq_or_lt_of_le hst with h2 | h2
    · rw [← h2, sub_self, mul_zero, Real.exp_zero, one_mul]
    · have ht : 0 < t := by rw [h1]; exact h2
      have key := evi_contraction_of_startsAt hsol hsol' h.startsAt h'.startsAt ht
      rw [← h1, sub_zero]
      exact key
  · exact evi_contraction hsol hsol' h1 hst

/-- **Uniqueness**: two curves satisfying `sub:eq-base` on the same level with the same
constant and with the same initial point coincide on `[0,∞)`. -/
theorem eq_of_init (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {u' : ℝ → X}
    (h : IsBaseSolution φ C κ u) (h' : IsBaseSolution φ C κ u') (h0 : u 0 = u' 0) {t : ℝ}
    (ht : 0 ≤ t) : u t = u' t := by
  have key := h.dist_le hbot hlsc h' le_rfl ht
  rw [h0, dist_self, mul_zero] at key
  exact dist_le_zero.1 key

/-- A base solution satisfies `sub:eq-base` with every smaller constant. -/
theorem mono_lam (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsBaseSolution φ C κ u) {κ' : ℝ} (hκ : κ' ≤ κ) : IsBaseSolution φ C κ' u :=
  isBaseSolution_of_isEVISolution hbot hlsc ((h.isEVISolution hbot hlsc).mono_lam hκ)
    h.startsAt (h.mem 0 le_rfl)

/-- A base solution on the level `C` that stays in a lower level `C'` is a base solution on
`C'` (fewer observers). -/
theorem mono_level (h : IsBaseSolution φ C κ u) {C' : ℝ} (hC : C' ≤ C)
    (hmem : ∀ t : ℝ, 0 ≤ t → u t ∈ sublevel φ C') : IsBaseSolution φ C' κ u :=
  ⟨h.continuousOn, hmem, fun v hv s t hs hst => h.evi v (sublevel_mono φ hC hv) s t hs hst⟩

/-- A time shift of a base solution is a base solution. -/
theorem shift (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (h : IsBaseSolution φ C κ u)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsBaseSolution φ C κ (fun t : ℝ => u (t + δ)) := by
  have hc : ContinuousOn (fun t : ℝ => u (t + δ)) (Ici (0 : ℝ)) :=
    h.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => by
        have : (0 : ℝ) ≤ t := ht
        show (0 : ℝ) ≤ t + δ
        linarith)
  exact isBaseSolution_of_isEVISolution hbot hlsc ((h.isEVISolution hbot hlsc).shift hδ)
    (startsAt_of_continuousOn hc) (h.mem (0 + δ) (by linarith))

end IsBaseSolution

/-- **Lemma `sub:restrict`** (without the regularity assertion).  Let `φ : X → (-∞,+∞]` be
lower semicontinuous and let `u : [0,∞) → 𝒳_C` be a continuous curve satisfying
`sub:eq-base` with the constant `κ`.  Then

1. `u` is an `EVI_κ` solution (integral form) of the functional restricted to `𝒳_C`, and it
   starts at `u 0`;
2. the differential inequality `prelim:eq-EVI` holds for all observers `v ∈ 𝒳_C`, `t > 0`;
3. the exponential estimate `prelim:eq-expEVI` holds for all observers `v ∈ 𝒳_C`,
   `0 ≤ s < t`;
4. `t ↦ φ(u(t))` is non-increasing on `[0,∞)`;
5. the contraction `prelim:eq-contraction` holds, for `0 ≤ s ≤ t`, between `u` and any second
   curve satisfying `sub:eq-base` on the same level with the same constant. -/
theorem sub_restrict {φ : X → EReal} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {C κ : ℝ} {u : ℝ → X} (h : IsBaseSolution φ C κ u) :
    (IsEVISolution (restrictTo φ (sublevel φ C)) κ u ∧ StartsAt u (u 0)) ∧
    (∀ v ∈ sublevel φ C, ∀ t : ℝ, 0 < t →
      ((1 / 2 : ℝ) : EReal) * upperRightDini (fun r : ℝ => dist (u r) v ^ 2) t
          + ((κ / 2 * dist (u t) v ^ 2 : ℝ) : EReal)
        ≤ (((φ v).toReal - (φ (u t)).toReal : ℝ) : EReal)) ∧
    (∀ v ∈ sublevel φ C, ∀ s t : ℝ, 0 ≤ s → s < t → ExpEVIInequality φ κ u v s t) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (u b) ≤ φ (u a)) ∧
    (∀ u' : ℝ → X, IsBaseSolution φ C κ u' → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      dist (u t) (u' t) ≤ Real.exp (-κ * (t - s)) * dist (u s) (u' s)) :=
  ⟨⟨h.isEVISolution hbot hlsc, h.startsAt⟩, fun _ hv _ ht => h.dini hbot hlsc hv ht,
    fun _ hv _ _ hs hst => h.expEVI hbot hlsc hv hs hst,
    fun _ _ ha hab => h.energy_antitone hbot hlsc ha hab,
    fun _ h' _ _ hs hst => h.dist_le hbot hlsc h' hs hst⟩

/-! ### Sublevel solutions -/

/-- **Definition `sub:def-sol`: sublevel solution** of the evolution variational inequality
for `(X, φ, d)` with the constants `c ↦ λ_c` (`lamc`): a continuous curve
`u : [0,∞) → dom φ` with `φ(u(t)) ≤ φ(u(0))` such that, for every level `c ≥ φ(u(0))`, every
observer `v ∈ 𝒳_c` and all `0 ≤ s < t`, the integrated inequality `sub:eq-EVI` holds with the
constant `λ_c`. -/
structure IsSublevelSolution (φ : X → EReal) (lamc : ℝ → ℝ) (u : ℝ → X) : Prop where
  /-- The curve is continuous on `[0,∞)`. -/
  continuousOn : ContinuousOn u (Ici (0 : ℝ))
  /-- The initial point has finite energy. -/
  init_mem_dom : u 0 ∈ dom φ
  /-- `φ(u(t)) ≤ φ(u(0))`. -/
  energy_le : ∀ t : ℝ, 0 ≤ t → φ (u t) ≤ φ (u 0)
  /-- `sub:eq-EVI` on every level `c ≥ φ(u(0))`. -/
  evi : ∀ c : ℝ, φ (u 0) ≤ (c : EReal) → ∀ v ∈ sublevel φ c, ∀ s t : ℝ, 0 ≤ s → s < t →
    EVIInequality φ (lamc c) u v s t

namespace IsSublevelSolution

variable {φ : X → EReal} {lamc : ℝ → ℝ} {u : ℝ → X}

/-- The curve takes values in `dom φ`. -/
theorem mem_dom (h : IsSublevelSolution φ lamc u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ dom φ :=
  lt_of_le_of_lt (h.energy_le t ht) h.init_mem_dom

/-- On every level `c ≥ φ(u(0))` a sublevel solution satisfies `sub:eq-base` with the
constant `λ_c`. -/
theorem isBaseSolution (h : IsSublevelSolution φ lamc u) {c : ℝ} (hc : φ (u 0) ≤ (c : EReal)) :
    IsBaseSolution φ c (lamc c) u :=
  ⟨h.continuousOn, fun t ht => (h.energy_le t ht).trans hc, h.evi c hc⟩

/-- **Two sublevel solutions that start in `𝒳_c` contract with the constant `λ_c`** (the
remark before Lemma `sub:restrict`). -/
theorem dist_le (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {u' : ℝ → X}
    (h : IsSublevelSolution φ lamc u) (h' : IsSublevelSolution φ lamc u') {c : ℝ}
    (hc : φ (u 0) ≤ (c : EReal)) (hc' : φ (u' 0) ≤ (c : EReal)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    dist (u t) (u' t) ≤ Real.exp (-lamc c * (t - s)) * dist (u s) (u' s) :=
  (h.isBaseSolution hc).dist_le hbot hlsc (h'.isBaseSolution hc') hs hst

/-- The energy along a sublevel solution is non-increasing on `[0,∞)`. -/
theorem energy_antitone (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h : IsSublevelSolution φ lamc u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    φ (u b) ≤ φ (u a) := by
  have hc : φ (u 0) ≤ (((φ (u 0)).toReal : ℝ) : EReal) :=
    le_of_eq (coe_toReal_of_mem_dom hbot h.init_mem_dom).symm
  exact (h.isBaseSolution hc).energy_antitone hbot hlsc ha hab

end IsSublevelSolution

end EVIPaper.Sec8
