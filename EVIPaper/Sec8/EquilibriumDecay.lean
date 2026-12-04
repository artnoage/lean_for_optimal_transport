module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.SublevelSlopeSpeed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Exponential energy decay of sublevel EVI flows from a spatial slope inequality.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Sec2 Filter Set Topology

/-- The implicit one-step estimate on every positive-time interval yields the exact
exponential rate, without a differentiability assumption on `G`. -/
theorem exp_decay_of_implicit_step {G : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ s t : ℝ, 0 < s → s ≤ t → (1+a*(t-s))*G t ≤ G s)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : G t ≤ Real.exp (-(a*(t-s)))*G s := by
  have hlim := (Real.tendsto_one_add_div_pow_exp (a*(t-s))).mul_const (G t)
  have h : Real.exp (a*(t-s))*G t ≤ G s := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let δ := (t-s)/n
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hst) hn'.le
    let b := 1+a*δ
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hpart (j : ℕ) : b^j * G (s+j*δ) ≤ G s := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hsj : 0 < s+(j : ℝ)*δ := lt_of_lt_of_le hs (le_add_of_nonneg_right (by positivity))
        have hdiff : s+(j+1 : ℝ)*δ - (s+j*δ) = δ := by ring
        have h1 := hstep (s+j*δ) (s+(j+1 : ℝ)*δ) hsj (by linarith)
        rw [hdiff] at h1
        rw [Nat.cast_succ, pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hb j)).trans ih
    have hend : s+(n : ℝ)*δ = t := by dsimp [δ]; field_simp; ring
    have hb' : b = 1+a*(t-s)/n := by dsimp [b, δ]; ring
    simpa only [hend, hb'] using hpart n
  rw [Real.exp_neg]
  calc G t = (Real.exp (a*(t-s)))⁻¹*(Real.exp (a*(t-s))*G t) := by
         rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.exp_pos _).le)

/-- The temporal part of Theorem 8.17. The only analytic input is the spatial
inequality `a*(φ(x)-minimum) ≤ |∂φ|²` at finite-energy states, expressed using
finite upper bounds on their slope. The action and slope-speed estimates follow
from the sublevel EVI itself. -/
theorem IsBaseSolution.exp_decay_of_slope_gap {X : Type*} [MetricSpace X]
    {φ : X → EReal} {C κ a minimum : ℝ} {u : ℝ → X} (h : IsBaseSolution φ C κ u)
    (hb : NeverBot φ) (hlsc : LowerSemicontinuous φ) (ha : 0 ≤ a)
    (hgap : ∀ x ∈ dom φ, ∀ b : ℝ, metricSlope φ x ≤ (b : EReal) →
      a*((φ x).toReal-minimum) ≤ b^2) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (φ (u t)).toReal-minimum ≤ Real.exp (-(a*(t-s)))*((φ (u s)).toReal-minimum) := by
  apply exp_decay_of_implicit_step (G := fun t ↦ (φ (u t)).toReal-minimum) ha _ hs hst
  intro l r hl hlr
  obtain ⟨hmem, hact⟩ := h.sub_restrict_action hb hlsc hl.le hlr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2 hmem.integrable_sq
  have hpoint (y : ℝ) (hy : y ∈ Icc l r) :
      a*((φ (u r)).toReal-minimum) ≤ metricSpeed u y^2 := by
    have hy' := hl.trans_le hy.1
    have hanti := h.realEnergy_antitoneOn hb hlsc hy'.le (hl.le.trans hlr) hy.2
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hanti minimum) ha).trans
      (hgap _ (h.mem_dom hy'.le) _ (h.metricSlope_le_metricSpeed hb hlsc hy'))
  have htotal := intervalIntegral.integral_mono_on hlr intervalIntegrable_const hi hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at htotal
  linarith only [htotal.trans hact]

end EVIPaper.Sec8
