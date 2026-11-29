module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools

/-!
Author: codex. Upper-right-Dini comparison and continuous-minorant observer estimates.

The extended derivative is allowed to be negative infinity. Continuity only on the
closed integration interval suffices: the comparison uses right neighborhoods strictly
before its right endpoint. No local integrability of the energy is assumed.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

/-- A strict finite upper bound on the extended upper Dini derivative is an eventual
right-slope bound. This includes the derivative value `⊥`. -/
theorem eventually_slope_lt_of_upperRightDini_lt {f : ℝ → ℝ} {x r : ℝ}
    (h : upperRightDini f x < (r : EReal)) :
    ∀ᶠ z in 𝓝[>] x, slope f x z < r := by
  have hh := Filter.eventually_lt_of_limsup_lt h
  have hshift : Tendsto (fun z : ℝ ↦ z - x) (𝓝[>] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun z : ℝ ↦ z - x) := by fun_prop
      have hl : Tendsto (fun z : ℝ ↦ z - x) (𝓝 x) (𝓝 0) := by
        simpa only [sub_self] using hc.tendsto x
      exact hl.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < z - x
      exact sub_pos.mpr hz
  filter_upwards [hshift.eventually hh] with z hz
  have he : x + (z - x) = z := by ring
  simpa only [he, slope_def_field] using EReal.coe_lt_coe_iff.mp hz

/-- A continuous function bounded above by a continuous forcing term in upper-right
Dini derivative satisfies the integral comparison. Only `[a,b)` needs a derivative bound. -/
theorem le_add_integral_of_upperRightDini {f h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hdini : ∀ x ∈ Ico a b, upperRightDini f x ≤ (h x : EReal)) :
    f b ≤ f a + ∫ r in a..b, h r := by
  apply le_add_integral_of_dini hf hh.integrableOn_Icc ?_ ?_ b (right_mem_Icc.mpr hab)
  · intro x hx
    apply (hh x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
    exact ⟨hx.1.trans hz.1.le, hz.2.le⟩
  · intro x hx r hr
    exact (eventually_slope_lt_of_upperRightDini_lt
      ((hdini x hx).trans_lt (EReal.coe_lt_coe_iff.mpr hr))).frequently

/-- Solve the finite-coefficient EVI bound for an arbitrary extended derivative.
Negative infinity is retained; positive infinity contradicts the finite upper bound. -/
theorem dini_le_twice_sub_of_half_mul_add_le {d : EReal} {a b : ℝ}
    (h : ((1 / 2 : ℝ) : EReal) * d + (a : EReal) ≤ (b : EReal)) :
    d ≤ ((2 * (b - a) : ℝ) : EReal) := by
  by_cases hb : d = ⊥
  · simp [hb]
  have ht : d ≠ ⊤ := by
    intro ht
    rw [ht, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      EReal.top_add_coe] at h
    exact EReal.coe_ne_top b (top_le_iff.mp h)
  lift d to ℝ using ⟨ht, hb⟩
  rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [EReal.coe_le_coe_iff]
  linarith

namespace IsEVISolutionDini

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ} {u : ℝ → X}

/-- Every continuous minorant of the curve's real energy satisfies the doubled observer
inequality. Energy integrability is not an input; coincident integration times are allowed. -/
theorem continuous_minorant_integral (hu : IsEVISolutionDini φ lam u)
    {w : X} (hw : w ∈ dom φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc s t))
    (hminor : ∀ r ∈ Icc s t, η r ≤ (φ (u r)).toReal) :
    dist (u t) w ^ 2 - dist (u s) w ^ 2 +
      (∫ r in s..t, (2 * η r + lam * dist (u r) w ^ 2 - 2 * (φ w).toReal)) ≤ 0 := by
  let f (r : ℝ) := dist (u r) w ^ 2
  let g (r : ℝ) := 2 * η r + lam * f r - 2 * (φ w).toReal
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun r hr ↦ hs.trans_le hr.1
  have hdist : ContinuousOn (fun r ↦ dist (u r) w) (Icc s t) :=
    fun r hr ↦ Filter.Tendsto.dist ((hu.continuousOn.mono hsub) r hr) tendsto_const_nhds
  have hf : ContinuousOn f (Icc s t) := hdist.pow 2
  have hg : ContinuousOn g (Icc s t) :=
    ((hη.const_mul 2).add (hf.const_mul lam)).sub continuousOn_const
  have hd : ∀ x ∈ Ico s t, upperRightDini f x ≤ ((-g x : ℝ) : EReal) := by
    intro x hx
    have he := dini_le_twice_sub_of_half_mul_add_le (hu.evi w hw x (hs.trans_le hx.1))
    apply he.trans
    rw [EReal.coe_le_coe_iff]
    dsimp [g, f]
    have hm := hminor x ⟨hx.1, hx.2.le⟩
    linarith
  have hc := le_add_integral_of_upperRightDini hst hf hg.neg hd
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hc
  change f t - f s + (∫ r in s..t, g r) ≤ 0
  linarith

/-- The minorant's integral has a common bound independent of the chosen minorant.
This is the form used to prove energy integrability by monotone convergence. -/
theorem integral_minorant_le (hu : IsEVISolutionDini φ lam u)
    {w : X} (hw : w ∈ dom φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc s t))
    (hminor : ∀ r ∈ Icc s t, η r ≤ (φ (u r)).toReal) :
    (∫ r in s..t, η r) ≤ (t - s) * (φ w).toReal -
      (1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2) -
      ∫ r in s..t, lam / 2 * dist (u r) w ^ 2 := by
  have hiη : IntervalIntegrable η volume s t :=
    (by rwa [uIcc_of_le hst] : ContinuousOn η (uIcc s t)).intervalIntegrable
  have hsub : uIcc s t ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hst]
    exact fun r hr ↦ hs.trans_le hr.1
  have hdist : ContinuousOn (fun r ↦ dist (u r) w) (uIcc s t) :=
    fun r hr ↦ Filter.Tendsto.dist ((hu.continuousOn.mono hsub) r hr) tendsto_const_nhds
  have hid : IntervalIntegrable (fun r ↦ dist (u r) w ^ 2) volume s t :=
    (hdist.pow 2).intervalIntegrable
  have hc := hu.continuous_minorant_integral hw hs hst hη hminor
  rw [intervalIntegral.integral_sub ((hiη.const_mul 2).add (hid.const_mul lam))
      intervalIntegrable_const,
    intervalIntegral.integral_add (hiη.const_mul 2) (hid.const_mul lam),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hc
  rw [intervalIntegral.integral_const_mul]
  nlinarith

end IsEVISolutionDini

end EVIPaper.Sec2
