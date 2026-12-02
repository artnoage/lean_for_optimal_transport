module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.EVI

/-!
# AGS Chapter 1.2 (Definition 1.2.4): global slope and comparison with local slope

Reuses `EVIPaper.Sec2.dom`, `EVIPaper.Sec2.NeverBot`, `EVIPaper.Sec2.slopeQuotient`, and
`EVIPaper.Sec2.metricSlope` (the local slope `|∂φ|`).

* `globalSlope φ x` : the global slope `l_φ(x) = sup_{w ≠ x} (φ(x) - φ(w))⁺ / d(x, w)` for
  `x ∈ dom φ`, and `⊤` outside `dom φ` (AGS Definition 1.2.4, p. 27, (1.2.6)).
* `metricSlope_le_globalSlope` : `|∂φ|(x) ≤ l_φ(x)`.
* `lowerSemicontinuous_globalSlope` : if `φ : X → (-∞, +∞]` is lower semicontinuous on a metric
  space, then `l_φ` is lower semicontinuous (AGS Theorem 1.2.5, p. 28).
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

@[simp]
theorem slopeQuotient_self (φ : X → EReal) (x : X) : slopeQuotient φ x x = 0 := by
  simp [slopeQuotient]

theorem slopeQuotient_nonneg (φ : X → EReal) (x y : X) : 0 ≤ slopeQuotient φ x y := by
  unfold slopeQuotient
  split_ifs with h0 hlt
  · exact le_top
  · exact le_rfl
  · exact EReal.div_nonneg (le_max_right _ _) (EReal.coe_nonneg.2 dist_nonneg)

/-- **AGS Definition 1.2.4 (global slope, (1.2.6)).**
`l_φ(x) = sup_{w ≠ x} (φ(x) - φ(w))⁺ / d(x, w)` for `x ∈ dom φ`, and `⊤` outside `dom φ`.
Since `slopeQuotient φ x x = 0` and every `slopeQuotient φ x w ≥ 0`, taking the supremum over
all `w : X` agrees with `max 0 (sup_{w ≠ x} ...)` and remains nonnegative even on singletons. -/
noncomputable def globalSlope (φ : X → EReal) (x : X) : EReal := by
  classical
  exact if x ∈ dom φ then ⨆ w : X, slopeQuotient φ x w else ⊤

theorem globalSlope_of_mem_dom (φ : X → EReal) {x : X} (hx : x ∈ dom φ) :
    globalSlope φ x = ⨆ w : X, slopeQuotient φ x w := by
  simp [globalSlope, hx]

theorem globalSlope_of_not_mem_dom (φ : X → EReal) {x : X} (hx : x ∉ dom φ) :
    globalSlope φ x = ⊤ := by
  simp [globalSlope, hx]

theorem globalSlope_nonneg (φ : X → EReal) (x : X) : 0 ≤ globalSlope φ x := by
  unfold globalSlope
  split_ifs
  · exact le_iSup_of_le x (by simp)
  · exact le_top

theorem mem_dom_of_globalSlope_lt_top {φ : X → EReal} {x : X} (h : globalSlope φ x < ⊤) :
    x ∈ dom φ := by
  by_contra hx
  rw [globalSlope_of_not_mem_dom φ hx] at h
  exact lt_irrefl _ h

theorem slopeQuotient_le_globalSlope (φ : X → EReal) (x y : X) :
    slopeQuotient φ x y ≤ globalSlope φ x := by
  unfold globalSlope
  split_ifs
  · exact le_iSup (fun w => slopeQuotient φ x w) y
  · exact le_top

theorem globalSlope_le_iff {φ : X → EReal} {x : X} (hx : x ∈ dom φ) {c : EReal} :
    globalSlope φ x ≤ c ↔ ∀ y : X, slopeQuotient φ x y ≤ c := by
  rw [globalSlope_of_mem_dom φ hx, iSup_le_iff]

/-- The local slope is always bounded above by the global slope: `|∂φ|(x) ≤ l_φ(x)`. -/
theorem metricSlope_le_globalSlope (φ : X → EReal) (x : X) :
    metricSlope φ x ≤ globalSlope φ x := by
  by_cases hx : x ∈ dom φ
  · simp only [metricSlope, hx, ↓reduceIte, globalSlope_of_mem_dom φ hx]
    refine max_le (le_iSup_of_le x (by simp)) ?_
    exact Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun y => le_iSup (fun w => slopeQuotient φ x w) y)
  · rw [globalSlope_of_not_mem_dom φ hx]
    exact le_top

private theorem ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

/-- **AGS (1.4.20) in a pseudometric space:** if `l_φ(x) < ∞` and `φ` never takes `⊥`, then
`φ(x) - φ(y) ≤ l_φ(x) * d(x, y)` for all `y ∈ dom φ`, in real numbers. -/
theorem toReal_sub_le_globalSlope_mul_dist {φ : X → EReal} (hnb : NeverBot φ) {x y : X}
    (hx_fin : globalSlope φ x < ⊤) (hy : y ∈ dom φ) :
    (φ x).toReal - (φ y).toReal ≤ (globalSlope φ x).toReal * dist x y := by
  have hx : x ∈ dom φ := mem_dom_of_globalSlope_lt_top hx_fin
  have hx_eq : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx.ne (hnb x)).symm
  have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy.ne (hnb y)).symm
  have hgl_ne_bot : globalSlope φ x ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (globalSlope_nonneg φ x))
  have hgl_eq : globalSlope φ x = ((globalSlope φ x).toReal : EReal) :=
    (EReal.coe_toReal hx_fin.ne hgl_ne_bot).symm
  have hsq := slopeQuotient_le_globalSlope φ x y
  by_cases hd : dist x y = 0
  · rw [hd, mul_zero]
    unfold slopeQuotient at hsq
    simp only [hd, ↓reduceIte] at hsq
    by_contra hlt
    push Not at hlt
    have hltE : φ y < φ x := by
      rw [hx_eq, hy_eq, EReal.coe_lt_coe_iff]
      linarith
    simp only [hltE, ↓reduceIte] at hsq
    exact not_le.2 hx_fin hsq
  · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    unfold slopeQuotient at hsq
    simp only [hd, ↓reduceIte] at hsq
    rw [hx_eq, hy_eq, hgl_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max,
      ← EReal.coe_div, EReal.coe_le_coe_iff] at hsq
    have := (div_le_iff₀ hdpos).1 hsq
    exact (le_max_left _ _).trans this

/-- Extended-real version of AGS (1.4.20): if `l_φ(x) < ∞` and `φ` never takes `⊥`, then
`φ(x) - l_φ(x) * d(x, y) ≤ φ(y)` for every `y : X`. -/
theorem sub_globalSlope_mul_dist_le {φ : X → EReal} (hnb : NeverBot φ) {x : X}
    (hx_fin : globalSlope φ x < ⊤) (y : X) :
    (((φ x).toReal - (globalSlope φ x).toReal * dist x y : ℝ) : EReal) ≤ φ y := by
  by_cases hy : y ∈ dom φ
  · have hy_eq : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy.ne (hnb y)).symm
    rw [hy_eq, EReal.coe_le_coe_iff]
    linarith [toReal_sub_le_globalSlope_mul_dist hnb hx_fin hy]
  · have hy_top : φ y = ⊤ := by
      rw [mem_dom, not_lt, top_le_iff] at hy
      exact hy
    rw [hy_top]
    exact le_top

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

theorem slopeQuotient_eq_of_ne {φ : X → EReal} {x y : X} (hne : y ≠ x) :
    slopeQuotient φ x y = max (φ x - φ y) 0 / ((dist x y : ℝ) : EReal) := by
  simp [slopeQuotient, dist_ne_zero.2 hne.symm]

/-- **AGS Theorem 1.2.5 (part 2, p. 28):** if `φ : X → (-∞, +∞]` is lower semicontinuous on a
metric space, then its global slope `l_φ` is lower semicontinuous. -/
theorem lowerSemicontinuous_globalSlope {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) : LowerSemicontinuous (globalSlope φ) := by
  intro x a ha
  change a < globalSlope φ x at ha
  change ∀ᶠ v in 𝓝 x, a < globalSlope φ v
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun v => lt_of_lt_of_le ha0 (globalSlope_nonneg φ v)
  push Not at ha0
  have ha_ne_bot : a ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) ha0)
  have ha_ne_top : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le ha le_top)
  set r : ℝ := a.toReal with hr_def
  have ha_eq : a = (r : EReal) := (EReal.coe_toReal ha_ne_top ha_ne_bot).symm
  have hr0 : 0 ≤ r := by
    rw [ha_eq] at ha0
    exact EReal.coe_nonneg.1 ha0
  rw [ha_eq] at ha ⊢
  by_cases hx : x ∈ dom φ
  · rw [globalSlope_of_mem_dom φ hx, lt_iSup_iff] at ha
    obtain ⟨w, hw⟩ := ha
    have hwx : w ≠ x := by
      rintro rfl
      rw [slopeQuotient_self] at hw
      exact not_lt.2 (EReal.coe_nonneg.2 hr0) hw
    have hdpos : 0 < dist x w := dist_pos.2 hwx.symm
    rw [slopeQuotient_eq_of_ne hwx] at hw
    have hw_dom : w ∈ dom φ := by
      by_contra hwn
      have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwn
      have hsub : φ x - φ w = ⊥ := by
        rw [hwtop, ← EReal.coe_toReal hx.ne (hnb x)]
        rfl
      rw [hsub, max_eq_right bot_le, EReal.zero_div] at hw
      exact not_lt.2 (EReal.coe_nonneg.2 hr0) hw
    have hx_eq : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx.ne (hnb x)).symm
    have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw_dom.ne (hnb w)).symm
    rw [hx_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div,
      EReal.coe_lt_coe_iff] at hw
    have hlt_sub : r * dist x w < (φ x).toReal - (φ w).toReal := by
      have h1 : r * dist x w < max ((φ x).toReal - (φ w).toReal) 0 := (lt_div_iff₀ hdpos).1 hw
      rcases le_or_gt ((φ x).toReal - (φ w).toReal) 0 with hle | hgt
      · rw [max_eq_right hle] at h1
        linarith [mul_nonneg hr0 hdpos.le]
      · rwa [max_eq_left hgt.le] at h1
    set ε : ℝ := ((φ x).toReal - (φ w).toReal - r * dist x w) / 2 with hε_def
    have hε : 0 < ε := half_pos (sub_pos.2 hlt_sub)
    have hφ_ev : ∀ᶠ v in 𝓝 x, (((φ x).toReal - ε : ℝ) : EReal) < φ v := by
      refine hlsc x _ ?_
      show (((φ x).toReal - ε : ℝ) : EReal) < φ x
      conv_rhs => rw [hx_eq]
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hd_ev : ∀ᶠ v in 𝓝 x, 0 < dist v w ∧ r * dist v w < r * dist x w + ε := by
      have hcont : Continuous (fun v : X => dist v w) := continuous_id.dist continuous_const
      refine (hcont.tendsto x).eventually (Ioi_mem_nhds hdpos) |>.and ?_
      have hcont2 : Continuous (fun v : X => r * dist v w) := continuous_const.mul hcont
      exact (hcont2.tendsto x).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hφ_ev, hd_ev] with v hvφ ⟨hvdpos, hvdr⟩
    by_cases hv : v ∈ dom φ
    · refine lt_of_lt_of_le ?_ (slopeQuotient_le_globalSlope φ v w)
      have hvw : w ≠ v := (dist_pos.1 hvdpos).symm
      rw [slopeQuotient_eq_of_ne hvw]
      have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      rw [hv_eq, EReal.coe_lt_coe_iff] at hvφ
      rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div,
        EReal.coe_lt_coe_iff, lt_div_iff₀ hvdpos]
      exact lt_of_lt_of_le (by linarith [hε_def]) (le_max_left _ _)
    · rw [globalSlope_of_not_mem_dom φ hv]
      exact EReal.coe_lt_top r
  · by_cases hne : (dom φ).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hwx : w ≠ x := fun h => hx (h ▸ hw)
      have hdpos : 0 < dist x w := dist_pos.2 hwx.symm
      have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
      have hx_top : φ x = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hx
      have hφ_ev : ∀ᶠ v in 𝓝 x, (((φ w).toReal + 2 * r * dist x w : ℝ) : EReal) < φ v := by
        refine hlsc x _ ?_
        show (((φ w).toReal + 2 * r * dist x w : ℝ) : EReal) < φ x
        rw [hx_top]
        exact EReal.coe_lt_top _
      have hd_ev : ∀ᶠ v in 𝓝 x, 0 < dist v w ∧ dist v w < 2 * dist x w := by
        have hcont : Continuous (fun v : X => dist v w) := continuous_id.dist continuous_const
        exact ((hcont.tendsto x).eventually (Ioi_mem_nhds hdpos)).and
          ((hcont.tendsto x).eventually (Iio_mem_nhds (by linarith)))
      filter_upwards [hφ_ev, hd_ev] with v hvφ ⟨hvdpos, hvdlt⟩
      by_cases hv : v ∈ dom φ
      · refine lt_of_lt_of_le ?_ (slopeQuotient_le_globalSlope φ v w)
        have hvw : w ≠ v := (dist_pos.1 hvdpos).symm
        rw [slopeQuotient_eq_of_ne hvw]
        have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
        rw [hv_eq, EReal.coe_lt_coe_iff] at hvφ
        rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div,
          EReal.coe_lt_coe_iff, lt_div_iff₀ hvdpos]
        have hmul : r * dist v w ≤ r * (2 * dist x w) := mul_le_mul_of_nonneg_left hvdlt.le hr0
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · rw [globalSlope_of_not_mem_dom φ hv]
        exact EReal.coe_lt_top r
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine Eventually.of_forall fun v => ?_
      have hv : v ∉ dom φ := by simp [hne]
      rw [globalSlope_of_not_mem_dom φ hv]
      exact EReal.coe_lt_top r

end Metric

end GradientFlows
