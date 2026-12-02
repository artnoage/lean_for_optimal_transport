module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   EVI solutions on a bounded time interval, their restriction, shift and gluing.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import MetricFlows.DiscreteEVI

/-!
# EVI solutions on a bounded time interval

Tools for the locality theorem `evi_flow_of_local`.

* `IsEVISolutionUpTo φ lam T u`: `u` is an `EVI_λ` solution of `φ` on the closed interval
  `[0, T]`, started at `u 0`: values in `dom φ`, continuity on `[0, T]`, non-increasing energy,
  and the integrated EVI (`EVIInequality`) for every observer in `dom φ` and `0 ≤ s < t ≤ T`.
  Including `s = 0` and `t = T` makes gluing at a single time possible.
* `eviInequality_congr`, `eviInequality_congr_fun`, `eviInequality_shift`,
  `eviInequality_trans`, `eviInequality_of_tendsto`: the integrated inequality depends only on
  the curve on `[s, t]`; it can be shifted in time, added over adjacent intervals, and passed
  to the endpoints of an interval.
* `IsEVISolutionUpTo.mono`, `.congr`, `.shift`, `.glue`, `.restrict`: restriction to a shorter
  interval, change of the curve off `[0, T]`, time shift, concatenation of two solutions, and
  passage to `restrictTop φ K` for a curve with values in `K`.
* `IsEVISolutionUpTo.of_isEVISolution`: a solution on `(0, ∞)` starting at `y ∈ dom φ`, with the
  value `y` put at times `≤ 0`, is a solution on every `[0, T]`.
* `isEVISolution_of_upTo`: a curve that is a solution on every `[0, T]` is an `EVI_λ` solution
  (`IsEVISolution`) starting at `u 0`.
* `neverBot_restrictTop`, `lowerSemicontinuous_restrictTop`: `restrictTop φ K` inherits the
  standing assumptions when `K` is closed.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [PseudoMetricSpace X]

/-! ### The restricted functional -/

omit [PseudoMetricSpace X] in
theorem neverBot_restrictTop {φ : X → EReal} (hbot : NeverBot φ) (K : Set X) :
    NeverBot (restrictTop φ K) := by
  intro x
  by_cases hx : x ∈ K
  · rw [restrictTop_of_mem hx]
    exact hbot x
  · simp [restrictTop, hx]

theorem lowerSemicontinuous_restrictTop {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    {K : Set X} (hK : IsClosed K) : LowerSemicontinuous (restrictTop φ K) := by
  intro x c hc
  by_cases hx : x ∈ K
  · rw [restrictTop_of_mem hx] at hc
    filter_upwards [hlsc x c hc] with y hy
    by_cases hy' : y ∈ K
    · rw [restrictTop_of_mem hy']
      exact hy
    · simpa [restrictTop, hy'] using lt_of_lt_of_le hy le_top
  · have hc' : c < ⊤ := by simpa [restrictTop, hx] using hc
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ K := hy
    simpa [restrictTop, hy'] using hc'

/-! ### The integrated inequality -/

section EVIIneq

variable {φ : X → EReal} {lam : ℝ}

omit [PseudoMetricSpace X] in
/-- A non-increasing energy with values in `dom φ` is integrable. -/
theorem intervalIntegrable_energy_of_anti (hbot : NeverBot φ) {u : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, u t ∈ dom φ)
    (hanti : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → φ (u t) ≤ φ (u s)) :
    IntervalIntegrable (fun r => (φ (u r)).toReal) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro s hs t ht hst
  exact EReal.toReal_le_toReal (hanti s t hs.1 hst ht.2) (hbot _) (mem_dom.1 (hmem s hs)).ne

/-- The integrand of the EVI is integrable for a continuous curve with non-increasing energy. -/
theorem intervalIntegrable_integrand_of_anti (hbot : NeverBot φ) {u : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, u t ∈ dom φ) (hc : ContinuousOn u (Icc a b))
    (hanti : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → φ (u t) ≤ φ (u s)) (w : X) :
    IntervalIntegrable (fun r => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume a b :=
  (intervalIntegrable_energy_of_anti hbot hab hmem hanti).add
    ((((continuousOn_dist hc continuousOn_const).pow 2).intervalIntegrable_of_Icc hab).const_mul
      _)

/-- Only the values of the curve on `[s, t]` enter `EVIInequality φ lam u w s t`. -/
theorem eviInequality_congr {u u' : ℝ → X} {w : X} {s t : ℝ} (hst : s ≤ t)
    (heq : ∀ r ∈ Icc s t, u' r = u r) (h : EVIInequality φ lam u w s t) :
    EVIInequality φ lam u' w s t := by
  unfold EVIInequality at h ⊢
  have e : ∫ r in s..t, ((φ (u' r)).toReal + lam / 2 * dist (u' r) w ^ 2)
      = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hst] at hr
    simp only [heq r hr]
  rw [e, heq s ⟨le_rfl, hst⟩, heq t ⟨hst, le_rfl⟩]
  exact h

/-- Only the values of the functional along the curve on `[s, t]` and at the observer enter
`EVIInequality`. -/
theorem eviInequality_congr_fun {ψ : X → EReal} {u : ℝ → X} {w : X} {s t : ℝ} (hst : s ≤ t)
    (heq : ∀ r ∈ Icc s t, ψ (u r) = φ (u r)) (hw : ψ w = φ w)
    (h : EVIInequality φ lam u w s t) : EVIInequality ψ lam u w s t := by
  unfold EVIInequality at h ⊢
  have e : ∫ r in s..t, ((ψ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
      = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hst] at hr
    simp only [heq r hr]
  rw [e, hw]
  exact h

/-- Time shift of the integrated inequality. -/
theorem eviInequality_shift {u : ℝ → X} {w : X} {s t c : ℝ}
    (h : EVIInequality φ lam u w (s + c) (t + c)) :
    EVIInequality φ lam (fun r => u (r + c)) w s t := by
  unfold EVIInequality at h ⊢
  have e : ∫ r in s..t, ((φ (u (r + c))).toReal + lam / 2 * dist (u (r + c)) w ^ 2)
      = ∫ r in s + c..t + c, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) :=
    intervalIntegral.integral_comp_add_right
      (fun r : ℝ => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) c
  have e2 : t + c - (s + c) = t - s := by ring
  rw [e]
  rw [e2] at h
  exact h

/-- The integrated inequality adds over adjacent intervals. -/
theorem eviInequality_trans {u : ℝ → X} {w : X} {a b c : ℝ}
    (hi1 : IntervalIntegrable (fun r => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume a b)
    (hi2 : IntervalIntegrable (fun r => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume b c)
    (h1 : EVIInequality φ lam u w a b) (h2 : EVIInequality φ lam u w b c) :
    EVIInequality φ lam u w a c := by
  unfold EVIInequality at h1 h2 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith

/-- The integrated inequality on the open interval passes to the closed one, for a curve
continuous on `[a, b]` with integrable energy. -/
theorem eviInequality_of_tendsto {u : ℝ → X} {w : X} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn u (Icc a b))
    (hi : IntervalIntegrable (fun r => (φ (u r)).toReal) volume a b)
    (h : ∀ s t : ℝ, a < s → s < t → t < b → EVIInequality φ lam u w s t) :
    EVIInequality φ lam u w a b := by
  set g : ℝ → ℝ := fun r => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2 with hgdef
  have hd : ContinuousOn (fun r => dist (u r) w ^ 2) (Icc a b) :=
    (continuousOn_dist hc continuousOn_const).pow 2
  have hg : IntervalIntegrable g volume a b :=
    hi.add ((hd.intervalIntegrable_of_Icc hab.le).const_mul _)
  have hP : ContinuousOn (fun x => ∫ r in a..x, g r) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := a)
      (b := b) (by
        rw [uIcc_of_le hab.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hg)
    rwa [uIcc_of_le hab.le] at this
  set c : ℝ := (b - a) / 2 with hcdef
  have hc0 : 0 < c := by
    rw [hcdef]
    linarith
  set F : ℝ → ℝ := fun e => 1 / 2 * dist (u (b - e)) w ^ 2 - 1 / 2 * dist (u (a + e)) w ^ 2
      + ((∫ r in a..b - e, g r) - ∫ r in a..a + e, g r) - ((b - e) - (a + e)) * (φ w).toReal
    with hFdef
  have hm1 : MapsTo (fun e : ℝ => b - e) (Icc 0 c) (Icc a b) := fun e he =>
    ⟨by rw [hcdef] at he; linarith [he.2], by linarith [he.1]⟩
  have hm2 : MapsTo (fun e : ℝ => a + e) (Icc 0 c) (Icc a b) := fun e he =>
    ⟨by linarith [he.1], by rw [hcdef] at he; linarith [he.2]⟩
  have hc1 : ContinuousOn (fun e : ℝ => b - e) (Icc 0 c) := by fun_prop
  have hc2 : ContinuousOn (fun e : ℝ => a + e) (Icc 0 c) := by fun_prop
  have hFc : ContinuousOn F (Icc 0 c) := by
    have k1 : ContinuousOn (fun e => dist (u (b - e)) w ^ 2) (Icc 0 c) := hd.comp hc1 hm1
    have k2 : ContinuousOn (fun e => dist (u (a + e)) w ^ 2) (Icc 0 c) := hd.comp hc2 hm2
    have k3 : ContinuousOn (fun e => ∫ r in a..b - e, g r) (Icc 0 c) := hP.comp hc1 hm1
    have k4 : ContinuousOn (fun e => ∫ r in a..a + e, g r) (Icc 0 c) := hP.comp hc2 hm2
    have k5 : ContinuousOn (fun e : ℝ => ((b - e) - (a + e)) * (φ w).toReal) (Icc 0 c) := by
      fun_prop
    exact (((continuousOn_const.mul k1).sub (continuousOn_const.mul k2)).add (k3.sub k4)).sub k5
  have hFt : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    have h1 : ContinuousWithinAt F (Icc 0 c) 0 := hFc 0 ⟨le_rfl, hc0.le⟩
    have h2 : ContinuousWithinAt F (Ioo 0 c) 0 := h1.mono Ioo_subset_Icc_self
    exact (continuousWithinAt_Ioo_iff_Ioi hc0).1 h2
  have hle : ∀ᶠ e in 𝓝[>] (0 : ℝ), F e ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hc0] with e he
    have hs : a < a + e := by linarith [he.1]
    have hst : a + e < b - e := by rw [hcdef] at he; linarith [he.2]
    have ht : b - e < b := by linarith [he.1]
    have key := h (a + e) (b - e) hs hst ht
    unfold EVIInequality at key
    have hsub : (∫ r in a..b - e, g r) - ∫ r in a..a + e, g r = ∫ r in a + e..b - e, g r :=
      intervalIntegral.integral_interval_sub_left
        (hg.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                         exact Icc_subset_Icc le_rfl ht.le))
        (hg.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hs.le]
                         exact Icc_subset_Icc le_rfl (by linarith)))
    simp only [hFdef, hsub]
    rw [hgdef]
    linarith
  have h0 : F 0 ≤ 0 := le_of_tendsto hFt hle
  simp only [hFdef, sub_zero, add_zero, intervalIntegral.integral_same] at h0
  unfold EVIInequality
  rw [hgdef] at h0
  linarith

end EVIIneq

/-! ### Solutions on a bounded time interval -/

/-- `u` is an `EVI_λ` solution of `φ` on the closed time interval `[0, T]`, started at `u 0`. -/
structure IsEVISolutionUpTo (φ : X → EReal) (lam T : ℝ) (u : ℝ → X) : Prop where
  /-- The curve takes values in `dom φ` on `[0, T]`. -/
  mem_dom : ∀ t ∈ Icc 0 T, u t ∈ dom φ
  /-- The curve is continuous on `[0, T]`. -/
  continuousOn : ContinuousOn u (Icc 0 T)
  /-- The energy is non-increasing on `[0, T]`. -/
  energy_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → φ (u b) ≤ φ (u a)
  /-- The integrated EVI for every observer in `dom φ` and `0 ≤ s < t ≤ T`. -/
  evi : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → EVIInequality φ lam u w s t

namespace IsEVISolutionUpTo

variable {φ : X → EReal} {lam T : ℝ} {u : ℝ → X}

theorem intervalIntegrable_integrand (hbot : NeverBot φ) (h : IsEVISolutionUpTo φ lam T u)
    (w : X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun r => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume a b :=
  intervalIntegrable_integrand_of_anti hbot hab
    (fun t ht => h.mem_dom t ⟨ha.trans ht.1, ht.2.trans hb⟩)
    (h.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun s t hs hst ht => h.energy_anti s t (ha.trans hs) hst (ht.trans hb)) w

theorem intervalIntegrable_energy (hbot : NeverBot φ) (h : IsEVISolutionUpTo φ lam T u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun r => (φ (u r)).toReal) volume a b :=
  intervalIntegrable_energy_of_anti hbot hab
    (fun t ht => h.mem_dom t ⟨ha.trans ht.1, ht.2.trans hb⟩)
    (fun s t hs hst ht => h.energy_anti s t (ha.trans hs) hst (ht.trans hb))

theorem mono (h : IsEVISolutionUpTo φ lam T u) {T' : ℝ} (hT : T' ≤ T) :
    IsEVISolutionUpTo φ lam T' u :=
  ⟨fun t ht => h.mem_dom t ⟨ht.1, ht.2.trans hT⟩, h.continuousOn.mono (Icc_subset_Icc le_rfl hT),
    fun a b ha hab hb => h.energy_anti a b ha hab (hb.trans hT),
    fun w hw s t hs hst ht => h.evi w hw s t hs hst (ht.trans hT)⟩

theorem congr (h : IsEVISolutionUpTo φ lam T u) {u' : ℝ → X}
    (heq : ∀ t ∈ Icc 0 T, u' t = u t) : IsEVISolutionUpTo φ lam T u' := by
  refine ⟨fun t ht => by rw [heq t ht]; exact h.mem_dom t ht,
    h.continuousOn.congr fun t ht => heq t ht, fun a b ha hab hb => ?_,
    fun w hw s t hs hst ht => ?_⟩
  · rw [heq a ⟨ha, hab.trans hb⟩, heq b ⟨ha.trans hab, hb⟩]
    exact h.energy_anti a b ha hab hb
  · exact eviInequality_congr hst.le (fun r hr => heq r ⟨hs.trans hr.1, hr.2.trans ht⟩)
      (h.evi w hw s t hs hst ht)

theorem shift (h : IsEVISolutionUpTo φ lam T u) {a : ℝ} (ha : 0 ≤ a) :
    IsEVISolutionUpTo φ lam (T - a) (fun t => u (t + a)) := by
  refine ⟨fun t ht => h.mem_dom (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_,
    fun s t hs hst ht => h.energy_anti (s + a) (t + a) (by linarith) (by linarith)
      (by linarith), fun w hw s t hs hst ht => ?_⟩
  · exact h.continuousOn.comp (by fun_prop) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact eviInequality_shift (h.evi w hw (s + a) (t + a) (by linarith) (by linarith)
      (by linarith))

/-- **Gluing**: a solution on `[0, T₁]` followed by a solution on `[0, T₂]` starting at its end
point is a solution on `[0, T₁ + T₂]`. -/
theorem glue (hbot : NeverBot φ) {T₁ T₂ : ℝ} {v : ℝ → X} (hu : IsEVISolutionUpTo φ lam T₁ u)
    (hv : IsEVISolutionUpTo φ lam T₂ v) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (h0 : v 0 = u T₁) :
    IsEVISolutionUpTo φ lam (T₁ + T₂) (fun t => if t ≤ T₁ then u t else v (t - T₁)) := by
  set g : ℝ → X := fun t => if t ≤ T₁ then u t else v (t - T₁) with hgdef
  have hgu : ∀ t, t ≤ T₁ → g t = u t := fun t ht => by simp [hgdef, ht]
  have hgv : ∀ t, T₁ ≤ t → g t = v (t - T₁) := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hgu T₁ le_rfl, sub_self, h0]
    · simp [hgdef, not_le.2 h]
  have hmem : ∀ t ∈ Icc 0 (T₁ + T₂), g t ∈ dom φ := by
    intro t ht
    rcases le_total t T₁ with h | h
    · rw [hgu t h]
      exact hu.mem_dom t ⟨ht.1, h⟩
    · rw [hgv t h]
      exact hv.mem_dom (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  have hcont : ContinuousOn g (Icc 0 (T₁ + T₂)) := by
    rw [← Icc_union_Icc_eq_Icc hT₁ (by linarith : T₁ ≤ T₁ + T₂)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hu.continuousOn.congr fun t ht => hgu t ht.2
    · refine (hv.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => t - T₁).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hgv t ht.1
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T₁ + T₂ → φ (g b) ≤ φ (g a) := by
    intro a b ha hab hb
    rcases le_total b T₁ with hb1 | hb1
    · rw [hgu a (hab.trans hb1), hgu b hb1]
      exact hu.energy_anti a b ha hab hb1
    · rcases le_total T₁ a with ha1 | ha1
      · rw [hgv a ha1, hgv b (ha1.trans hab)]
        exact hv.energy_anti (a - T₁) (b - T₁) (by linarith) (by linarith) (by linarith)
      · rw [hgu a ha1, hgv b hb1]
        calc φ (v (b - T₁)) ≤ φ (v 0) :=
              hv.energy_anti 0 (b - T₁) le_rfl (by linarith) (by linarith)
          _ = φ (u T₁) := by rw [h0]
          _ ≤ φ (u a) := hu.energy_anti a T₁ ha ha1 le_rfl
  have hint : ∀ w : X, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T₁ + T₂ →
      IntervalIntegrable (fun r => (φ (g r)).toReal + lam / 2 * dist (g r) w ^ 2) volume a b :=
    fun w a b ha hab hb => intervalIntegrable_integrand_of_anti hbot hab
      (fun t ht => hmem t ⟨ha.trans ht.1, ht.2.trans hb⟩)
      (hcont.mono (Icc_subset_Icc ha hb))
      (fun s t hs hst ht => hanti s t (ha.trans hs) hst (ht.trans hb)) w
  -- the inequality on the second piece
  have hev2 : ∀ w ∈ dom φ, ∀ s t : ℝ, T₁ ≤ s → s < t → t ≤ T₁ + T₂ →
      EVIInequality φ lam g w s t := by
    intro w hw s t hs hst ht
    have h1 := hv.evi w hw (s - T₁) (t - T₁) (by linarith) (by linarith) (by linarith)
    have h2 : EVIInequality φ lam (fun r => v (r + -T₁)) w s t :=
      eviInequality_shift (by simpa only [sub_eq_add_neg] using h1)
    exact eviInequality_congr hst.le (fun r hr => by
      rw [hgv r (hs.trans hr.1), sub_eq_add_neg]) h2
  refine ⟨hmem, hcont, hanti, fun w hw s t hs hst ht => ?_⟩
  rcases le_or_gt t T₁ with ht1 | ht1
  · exact eviInequality_congr hst.le (fun r hr => hgu r (hr.2.trans ht1))
      (hu.evi w hw s t hs hst ht1)
  · rcases le_or_gt T₁ s with hs1 | hs1
    · exact hev2 w hw s t hs1 hst ht
    · exact eviInequality_trans (hint w s T₁ hs hs1.le (by linarith))
        (hint w T₁ t hT₁ ht1.le ht)
        (eviInequality_congr hs1.le (fun r hr => hgu r hr.2) (hu.evi w hw s T₁ hs hs1 le_rfl))
        (hev2 w hw T₁ t le_rfl ht1 ht)

/-- A solution of `φ` with values in `K` is a solution of `restrictTop φ K`. -/
theorem restrict (h : IsEVISolutionUpTo φ lam T u) {K : Set X}
    (hK : ∀ t ∈ Icc 0 T, u t ∈ K) : IsEVISolutionUpTo (restrictTop φ K) lam T u := by
  refine ⟨fun t ht => ?_, h.continuousOn, fun a b ha hab hb => ?_,
    fun w hw s t hs hst ht => ?_⟩
  · rw [dom_restrictTop]
    exact ⟨h.mem_dom t ht, hK t ht⟩
  · rw [restrictTop_of_mem (hK a ⟨ha, hab.trans hb⟩),
      restrictTop_of_mem (hK b ⟨ha.trans hab, hb⟩)]
    exact h.energy_anti a b ha hab hb
  · rw [dom_restrictTop] at hw
    exact eviInequality_congr_fun hst.le
      (fun r hr => restrictTop_of_mem (hK r ⟨hs.trans hr.1, hr.2.trans ht⟩))
      (restrictTop_of_mem hw.2) (h.evi w hw.1 s t hs hst ht)

/-- A solution on `(0, ∞)` starting at `y ∈ dom φ`, with the value `y` at times `≤ 0`, is a
solution on every `[0, T]`. -/
theorem of_isEVISolution (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {v : ℝ → X}
    (hv : IsEVISolution φ lam v) {y : X} (hy : y ∈ dom φ) (hst : StartsAt v y) (T : ℝ) :
    IsEVISolutionUpTo φ lam T (fun t => if t ≤ 0 then y else v t) := by
  set v' : ℝ → X := fun t => if t ≤ 0 then y else v t with hv'def
  have hv0 : ∀ t, t ≤ 0 → v' t = y := fun t ht => by simp [hv'def, ht]
  have hvp : ∀ t, 0 < t → v' t = v t := fun t ht => by simp [hv'def, not_le.2 ht]
  have hmem : ∀ t, 0 ≤ t → v' t ∈ dom φ := by
    intro t ht
    rcases eq_or_lt_of_le ht with e | e
    · rw [hv0 t e.ge]
      exact hy
    · rw [hvp t e]
      exact hv.mem_dom t e
  have hcont : ∀ T' : ℝ, ContinuousOn v' (Icc 0 T') := by
    intro T' t ht
    rcases eq_or_lt_of_le ht.1 with e | e
    · subst e
      have h1 : ContinuousWithinAt v' (Ioi 0) 0 := by
        show Tendsto v' (𝓝[>] 0) (𝓝 (v' 0))
        rw [hv0 0 le_rfl]
        refine hst.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hvp r hr).symm
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · have h1 : ContinuousAt v t := hv.continuousOn.continuousAt (Ioi_mem_nhds e)
      have h2 : v' =ᶠ[𝓝 t] v := by
        filter_upwards [Ioi_mem_nhds e] with r hr
        exact hvp r hr
      exact (h1.congr h2.symm).continuousWithinAt
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (v' b) ≤ φ (v' a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le ha with e | e
    · subst e
      rcases eq_or_lt_of_le hab with e' | e'
      · rw [← e']
      · rw [hv0 0 le_rfl, hvp b e']
        exact hv.energy_le_initial' hbot hlsc hst hy e'
    · rw [hvp a e, hvp b (e.trans_le hab)]
      exact hv.energy_antitone' hbot hlsc e hab
  have hpos : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 < s → s < t → EVIInequality φ lam v' w s t :=
    fun w hw s t hs hst => eviInequality_congr hst.le (fun r hr => hvp r (hs.trans_le hr.1))
      (hv.evi w hw s t hs hst)
  refine ⟨fun t ht => hmem t ht.1, hcont T, fun a b ha hab _ => hanti a b ha hab,
    fun w hw s t hs hst _ => ?_⟩
  rcases eq_or_lt_of_le hs with e | e
  · subst e
    exact eviInequality_of_tendsto hst (hcont t)
      (intervalIntegrable_energy_of_anti hbot hst.le (fun r hr => hmem r hr.1)
        (fun a b ha hab _ => hanti a b ha hab))
      (fun s' t' hs' hst' _ => hpos w hw s' t' hs' hst')
  · exact hpos w hw s t e hst

end IsEVISolutionUpTo

/-- A curve that is a solution on every `[0, T]` is an `EVI_λ` solution starting at `u 0`. -/
theorem isEVISolution_of_upTo {φ : X → EReal} {lam : ℝ} {u : ℝ → X} (hbot : NeverBot φ)
    (h : ∀ T : ℝ, 0 ≤ T → IsEVISolutionUpTo φ lam T u) :
    IsEVISolution φ lam u ∧ StartsAt u (u 0) := by
  refine ⟨⟨fun t ht => (h t ht.le).mem_dom t ⟨ht.le, le_rfl⟩, fun t ht => ?_,
    fun s t hs hst => (h t (hs.le.trans hst)).intervalIntegrable_energy hbot hs.le hst le_rfl,
    fun w hw s t hs hst => (h t (hs.le.trans hst.le)).evi w hw s t hs.le hst le_rfl,
    Subset.rfl⟩, ?_⟩
  · have ht' : (0 : ℝ) < t := ht
    have h1 := (h (t + 1) (by linarith)).continuousOn
    have h2 : Icc 0 (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht' (by linarith)
    exact (h1.continuousAt h2).continuousWithinAt
  · have h1 : ContinuousWithinAt u (Icc 0 1) 0 :=
      (h 1 zero_le_one).continuousOn 0 ⟨le_rfl, zero_le_one⟩
    exact (continuousWithinAt_Ioo_iff_Ioi zero_lt_one).1 (h1.mono Ioo_subset_Icc_self)

end MetricFlows
