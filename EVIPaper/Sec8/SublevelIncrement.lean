module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec8.SublevelIncrementIntegral

/-!
# Time increments of a sublevel EVI solution

The real energy is antitone and right-continuous, including at the initial time.
Integrating the EVI against observers on its own trajectory gives the difference-quotient
estimate used in the regularity assertion of Lemma `sub:restrict`.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec8.IsBaseSolution

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {C κ : ℝ} {u : ℝ → X}

/-- The finite real energy decreases along a base solution, including from time zero. -/
theorem realEnergy_antitoneOn (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) :
    AntitoneOn (fun r ↦ (φ (u r)).toReal) (Ici (0 : ℝ)) := by
  intro s hs t _ hst
  exact EReal.toReal_le_toReal (h.energy_antitone hbot hlsc hs hst) (hbot _)
    (h.mem_dom hs).ne

/-- The finite real energy approaches its current value from the right at every time. -/
theorem realEnergy_continuousWithinAt_right (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun r ↦ (φ (u r)).toReal) (Ioi t) t := by
  have hu : ContinuousWithinAt u (Ioi t) t :=
    (h.continuousOn t ht).mono fun r hr ↦ ht.trans (le_of_lt hr)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hlt : (c : EReal) < φ (u t) := by
      rw [← coe_toReal_of_mem_dom hbot (h.mem_dom ht)]
      exact EReal.coe_lt_coe_iff.2 hc
    filter_upwards [hu.eventually (hlsc (u t) _ hlt), self_mem_nhdsWithin] with r hcr hr
    have hr0 : 0 ≤ r := ht.trans (le_of_lt hr)
    rw [← coe_toReal_of_mem_dom hbot (h.mem_dom hr0)] at hcr
    exact EReal.coe_lt_coe_iff.1 hcr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.realEnergy_antitoneOn hbot hlsc ht (ht.trans (le_of_lt hr)) (le_of_lt hr)).trans_lt hc

/-- The averaged squared difference quotient is bounded by the energy drop on the
enlarged interval, with curvature factor `1 + κ⁻ δ exp(κ⁻ δ) / 3`. -/
theorem integral_increment_dist_sq_le (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 < δ) :
    (∫ s in a..b, dist (u (s + δ)) (u s) ^ 2) / δ ^ 2 ≤
      (1 + max (-κ) 0 * δ * Real.exp (max (-κ) 0 * δ) / 3) *
        ((φ (u a)).toReal - (φ (u (b + δ))).toReal) := by
  let U (r : ℝ) := u (max r 0)
  have hU : Continuous U :=
    h.continuousOn.comp_continuous (continuous_id.max continuous_const) (fun r ↦ le_max_right r 0)
  have heq (r : ℝ) (hr : 0 ≤ r) : U r = u r := by simp only [U, max_eq_left hr]
  have hsol := h.congr heq
  let E (r : ℝ) := (φ (U r)).toReal
  have hE : Antitone E :=
    fun _ _ hst ↦ h.realEnergy_antitoneOn hbot hlsc (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right _ hst)
  let D (s z : ℝ) := dist (U (s + z)) (U s) ^ 2
  have hD : Continuous D.uncurry :=
    ((hU.comp (continuous_fst.add continuous_snd)).dist (hU.comp continuous_fst)).pow 2
  let k := max (-κ) 0
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      D s t ≤ ∫ z in (0 : ℝ)..t, (2 * (E s - E (s + z)) + k * D s z) := by
    have hs0 : 0 ≤ s := ha.trans hs.1
    rcases eq_or_lt_of_le ht.1 with he | htpos
    · simp [← he, D]
    have hdist : Continuous (fun z ↦ dist (U z) (U s) ^ 2) := (hU.dist continuous_const).pow 2
    have hbase := hsol.evi (U s) (hsol.mem s hs0) s (s + t) hs0 (by linarith)
    change 1 / 2 * D s t - 1 / 2 * dist (U s) (U s) ^ 2 +
        (∫ z in s..s + t, (E z + κ / 2 * dist (U z) (U s) ^ 2)) ≤ (s + t - s) * E s at hbase
    rw [intervalIntegral.integral_add hE.intervalIntegrable
      ((hdist.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul] at hbase
    simp only [dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      add_sub_cancel_left] at hbase
    have hshift : (∫ z in (0 : ℝ)..t, D s z) = ∫ z in s..s + t, dist (U z) (U s) ^ 2 := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left
        (fun z ↦ dist (U z) (U s) ^ 2) (a := 0) (b := t) s
    have hshiftE : (∫ z in (0 : ℝ)..t, E (s + z)) = ∫ z in s..s + t, E z := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left E (a := 0) (b := t) s
    have hiD : IntervalIntegrable (D s) volume 0 t := (hD.uncurry_left s).intervalIntegrable 0 t
    have hEs : Antitone (fun z ↦ E (s + z)) := fun _ _ hij ↦ hE (add_le_add_right hij s)
    have hiE : IntervalIntegrable (fun z ↦ E s - E (s + z)) volume 0 t :=
      intervalIntegrable_const.sub hEs.intervalIntegrable
    rw [intervalIntegral.integral_add (hiE.const_mul 2) (hiD.const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hEs.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hshiftE, hshift]
    have hnon : 0 ≤ ∫ z in s..s + t, dist (U z) (U s) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun z _ ↦ sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right (le_max_left (-κ) 0) hnon]
  have hbound := integral_increment_comparison hE hD hab hδ (le_max_right (-κ) 0) hpoint
  have hdist_eq : (∫ s in a..b, D s δ) = ∫ s in a..b, dist (u (s + δ)) (u s) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hs0 := ha.trans hs.1
    simp only [D, heq _ (add_nonneg hs0 hδ.le), heq _ hs0]
  simpa only [hdist_eq, E, heq a ha, heq _ (add_nonneg (ha.trans hab) hδ.le)] using hbound

end EVIPaper.Sec8.IsBaseSolution
