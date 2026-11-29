module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.LaM22Normalization
public import EVIPaper.Sec8.Sublevel
import Mathlib.Tactic

/-!
# Additive shifts of sublevel EVI solutions

A finite shift translates the sublevel index. For the raw EVI the full integrand
must be integrable on the time interval. Along continuous sublevel solutions the
energy bound and lower semicontinuity give this integrability.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec8

section ConstantShift

variable {X : Type*} [MetricSpace X]

private theorem intervalIntegrable_sublevel_evi {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} {C κ s t : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn u (Icc s t)) (hmem : ∀ r ∈ Icc s t, u r ∈ sublevel φ C) (w : X) :
    IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2) volume s t := by
  apply (intervalIntegrable_energy_of_mem hbot hlsc hst hc hmem).add
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst]
  exact continuousOn_const.mul ((continuousOn_dist hc continuousOn_const).pow 2)

/-- Adding a finite constant preserves the raw integral EVI when the observer and the
curve have finite energy and the full EVI integrand is interval integrable. -/
theorem eviInequality_add_coe_iff {φ : X → EReal} (hbot : NeverBot φ) {M κ : ℝ}
    {u : ℝ → X} {w : X} {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ r ∈ Icc s t, u r ∈ dom φ) (hw : w ∈ dom φ)
    (hint : IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2) volume s t) :
    EVIInequality (fun x ↦ φ x + (M : EReal)) κ u w s t ↔ EVIInequality φ κ u w s t := by
  simpa only [EReal.coe_neg, sub_eq_add_neg, neg_neg] using
    (LaM22Normalization.raw_evi_sub_real_iff hbot (-M) hw (by simpa only [uIcc_of_le hst] using hu) hint)

/-- `[pointwise]` **Constant-shift equivalence of `IsBaseSolution`.** -/
theorem isBaseSolution_add_coe_iff {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {M C κ : ℝ} {u : ℝ → X} :
    IsBaseSolution (fun x ↦ φ x + (M : EReal)) C κ u ↔ IsBaseSolution φ (C - M) κ u := by
  have hsub (x : X) : x ∈ sublevel (fun y ↦ φ y + (M : EReal)) C ↔ x ∈ sublevel φ (C - M) :=
    add_coe_le_coe_iff
  have hint_of (hcont : ContinuousOn u (Ici 0)) (hmem : ∀ r : ℝ, 0 ≤ r → u r ∈ sublevel φ (C - M))
      (w : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
      IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2) volume s t := by
    have hc : ContinuousOn u (Icc s t) := hcont.mono fun r hr ↦ hs.trans hr.1
    exact intervalIntegrable_sublevel_evi hbot hlsc hst.le hc (fun r hr ↦ hmem r (hs.trans hr.1)) w
  constructor
  · intro h
    have hmem : ∀ t : ℝ, 0 ≤ t → u t ∈ sublevel φ (C - M) := fun t ht ↦ (hsub (u t)).mp (h.mem t ht)
    refine ⟨h.continuousOn, hmem, fun w hw s t hs hst ↦ ?_⟩
    exact (eviInequality_add_coe_iff hbot hst.le
      (fun r hr ↦ sublevel_subset_dom φ (C - M) (hmem r (hs.trans hr.1)))
      (sublevel_subset_dom φ (C - M) hw)
      (hint_of h.continuousOn hmem w hs hst)).mp (h.evi w ((hsub w).mpr hw) s t hs hst)
  · intro h
    refine ⟨h.continuousOn, fun t ht ↦ (hsub (u t)).mpr (h.mem t ht), fun w hw s t hs hst ↦ ?_⟩
    exact (eviInequality_add_coe_iff hbot hst.le
      (fun r hr ↦ sublevel_subset_dom φ (C - M) (h.mem r (hs.trans hr.1)))
      (sublevel_subset_dom φ (C - M) ((hsub w).mp hw))
      (hint_of h.continuousOn h.mem w hs hst)).mpr (h.evi w ((hsub w).mp hw) s t hs hst)

/-- `[pointwise]` **Constant-shift equivalence of `IsSublevelSolution`.** -/
theorem isSublevelSolution_add_coe_iff {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {M : ℝ} {lamc : ℝ → ℝ} {u : ℝ → X} :
    IsSublevelSolution (fun x ↦ φ x + (M : EReal)) (fun c ↦ lamc (c - M)) u ↔
      IsSublevelSolution φ lamc u := by
  have hsub (c : ℝ) (x : X) :
      x ∈ sublevel (fun y ↦ φ y + (M : EReal)) c ↔ x ∈ sublevel φ (c - M) := add_coe_le_coe_iff
  have hint_of (hcont : ContinuousOn u (Ici 0)) (hinit : u 0 ∈ dom φ)
      (hmono : ∀ t : ℝ, 0 ≤ t → φ (u t) ≤ φ (u 0)) (w : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
      ∀ (κ : ℝ), IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal + κ / 2 * dist (u r) w ^ 2) volume s t := by
    intro κ
    have hc : ContinuousOn u (Icc s t) := hcont.mono fun r hr ↦ hs.trans hr.1
    have hmem : ∀ r ∈ Icc s t, u r ∈ sublevel φ (φ (u 0)).toReal := fun r hr ↦ by
      change φ (u r) ≤ (((φ (u 0)).toReal : ℝ) : EReal)
      rw [coe_toReal_of_mem_dom hbot hinit]
      exact hmono r (hs.trans hr.1)
    exact intervalIntegrable_sublevel_evi hbot hlsc hst.le hc hmem w
  constructor
  · intro h
    have hinit : u 0 ∈ dom φ := add_coe_lt_top_iff.mp h.init_mem_dom
    have hmono : ∀ t : ℝ, 0 ≤ t → φ (u t) ≤ φ (u 0) := fun t ht ↦
      (EReal.addLECancellable_coe M).add_le_add_iff_right.mp (h.energy_le t ht)
    refine ⟨h.continuousOn, hinit, hmono, fun c hc w hw s t hs hst ↦ ?_⟩
    have hc' : φ (u 0) + (M : EReal) ≤ ((c + M : ℝ) : EReal) := by
      rw [add_coe_le_coe_iff]
      simpa only [add_sub_cancel_right] using hc
    have hw' : w ∈ sublevel (fun y ↦ φ y + (M : EReal)) (c + M) := by
      rw [hsub]
      simpa only [add_sub_cancel_right] using hw
    have hevi := h.evi (c + M) hc' w hw' s t hs hst
    simp only [add_sub_cancel_right] at hevi
    exact (eviInequality_add_coe_iff hbot hst.le
      (fun r hr ↦ lt_of_le_of_lt (hmono r (hs.trans hr.1)) hinit)
      (sublevel_subset_dom φ c hw)
      (hint_of h.continuousOn hinit hmono w hs hst (lamc c))).mp hevi
  · intro h
    refine ⟨h.continuousOn, add_coe_lt_top_iff.mpr h.init_mem_dom,
      fun t ht ↦ (EReal.addLECancellable_coe M).add_le_add_iff_right.mpr (h.energy_le t ht), fun c hc w hw s t hs hst ↦ ?_⟩
    have hc' : φ (u 0) ≤ ((c - M : ℝ) : EReal) := add_coe_le_coe_iff.mp hc
    have hw' : w ∈ sublevel φ (c - M) := (hsub c w).mp hw
    have hevi := h.evi (c - M) hc' w hw' s t hs hst
    exact (eviInequality_add_coe_iff hbot hst.le
      (fun r hr ↦ lt_of_le_of_lt (h.energy_le r (hs.trans hr.1)) h.init_mem_dom)
      (sublevel_subset_dom φ (c - M) hw')
      (hint_of h.continuousOn h.init_mem_dom h.energy_le w hs hst (lamc (c - M)))).mpr hevi

/-- `[pointwise]` **Constant-shift invariance of `EVIPaper.Sec8.SL`.** -/
theorem sl_add_coe {φ : X → EReal} (hbot : NeverBot φ) {lamc g : ℝ → ℝ}
    (hSL : SL φ lamc g) (M : ℝ) :
    SL (fun x ↦ φ x + (M : EReal)) (fun c ↦ lamc (c - M)) (fun c ↦ g (c - M) + M) := by
  have hsub (c : ℝ) (x : X) :
      x ∈ sublevel (fun y ↦ φ y + (M : EReal)) c ↔ x ∈ sublevel φ (c - M) := add_coe_le_coe_iff
  refine ⟨fun c ↦ hSL.lam_nonpos (c - M),
    fun a b hab ↦ hSL.lam_antitone (by linarith),
    fun a b hab ↦ add_le_add (hSL.g_mono (by linarith)) le_rfl,
    fun c ↦ by linarith [hSL.le_g (c - M)],
    fun c γ hγ h0 h1 s hs ↦ ?_,
    fun c γ hγ h0 h1 ↦ ?_⟩
  · rw [hsub, add_sub_cancel_right]
    exact hSL.energy_le (c - M) γ hγ ((hsub c _).mp h0) ((hsub c _).mp h1) s hs
  · have hconv := hSL.convex (c - M) γ hγ ((hsub c _).mp h0) ((hsub c _).mp h1)
    have h0' := (isLamConvexAlong_add_coe_iff (φ := φ) (lam := lamc (c - M)) (γ := γ)
      (g := fun _ ↦ M) (κ := 0) (fun t _ ↦ hbot _) (fun s _ t _ θ _ ↦ by ring)).mpr hconv
    simpa only [add_zero] using h0'

end ConstantShift

end EVIPaper.E6
