module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.Scheme

/-!
# AGS Section 3.4: from the energy inequality to curves of maximal slope

The last step of the proof of Theorem 2.3.3 ((3.4.1)–(3.4.3)), stated on its own:

* `GradientFlows.isCurveOfMaximalSlope_of_energy_le` — let `g` be a strong upper gradient of a
  lower semicontinuous `φ`, and `u` locally absolutely continuous on `(0, ∞)`, with
  `u(t) → u₀ ∈ D(φ)`
  as `t ↓ 0`. If the energy inequality `φ(u(t)) + ∫_0^t (|u'|^p/p + g(u)^q/q) ≤ φ(u₀)` holds for
  every `t > 0`, then `u` is a `p`-curve of maximal slope for `φ` with respect to `g` on `(0, ∞)`,
  and the energy identity `φ(u(t)) + ∫_0^t (|u'|^p/p + g(u)^q/q) = φ(u₀)` holds.

The proof: the strong upper gradient and Young's inequality give the reverse inequality on
`[s, t]`; lower semicontinuity lets `s ↓ 0`; the Lebesgue differentiation theorem identifies the
derivative of `t ↦ φ(u(t))`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- **AGS (3.4.1)–(3.4.3)**: the energy inequality and a strong upper gradient give a curve of
maximal slope and the energy identity. -/
theorem isCurveOfMaximalSlope_of_energy_le {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {g : X → ℝ≥0∞} (hg : IsStrongUpperGradient φ g) {p : ℝ} (hp : 1 < p)
    {u : ℝ → X} {u₀ : X} (hu₀ : u₀ ∈ dom φ) (hlim : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (hAC : ∀ T, 0 < T → IsACp 1 u (Ioo 0 T))
    (hE : ∀ t, 0 < t → φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
      g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) ≤ φ u₀) :
    IsCurveOfMaximalSlope p φ g u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  set q := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  set e : ℝ → ℝ≥0∞ := fun r => metricDeriv u r ^ p / ENNReal.ofReal p +
    g (u r) ^ q / ENNReal.ofReal q with he
  set E : ℝ → ℝ≥0∞ := fun t => ∫⁻ r in Ioc 0 t, e r with hEdef
  set a₀ := (φ u₀).toReal
  have ha₀ : φ u₀ = (a₀ : EReal) := (EReal.coe_toReal (mem_dom.1 hu₀).ne (hnb u₀)).symm
  -- Young: `g(u)|u'| ≤ e`
  have hyoung : ∀ r, g (u r) * metricDeriv u r ≤ e r := fun r => by
    rw [mul_comm]; exact ENNReal.young_inequality _ _ hpq
  -- step 1: finiteness
  have hfin : ∀ t, 0 < t → u t ∈ dom φ ∧ E t < ⊤ ∧ (φ (u t)).toReal + (E t).toReal ≤ a₀ := by
    intro t ht
    have h := hE t ht
    have hdom : u t ∈ dom φ := by
      refine mem_dom.2 (lt_of_le_of_lt ?_ (mem_dom.1 hu₀))
      exact le_trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)) h
    have hφt : φ (u t) = ((φ (u t)).toReal : EReal) :=
      (EReal.coe_toReal (mem_dom.1 hdom).ne (hnb _)).symm
    have hEtop : E t < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      have : φ (u t) + ((E t : ℝ≥0∞) : EReal) = ⊤ := by
        rw [hc, EReal.coe_ennreal_top, hφt, EReal.coe_add_top]
      simp only [E, e] at this
      rw [this, ha₀] at h
      exact absurd h (by simp)
    refine ⟨hdom, hEtop, ?_⟩
    rw [hφt, ← EReal.coe_ennreal_toReal hEtop.ne, ← EReal.coe_add, ha₀,
      EReal.coe_le_coe_iff] at h
    exact h
  -- step 2: the reverse inequality on `[s, t]`
  have hrev : ∀ s t, 0 < s → s ≤ t →
      (φ (u s)).toReal - (φ (u t)).toReal ≤ (∫⁻ r in Ioc s t, e r).toReal := by
    intro s t hs hst
    have hT : 0 < t + 1 := by linarith
    have hI : s ∈ Ioo 0 (t + 1) := ⟨hs, by linarith⟩
    have hJ : t ∈ Ioo 0 (t + 1) := ⟨hs.trans_le hst, by linarith⟩
    have h := hg.sub_le_symm isOpen_Ioo ordConnected_Ioo (hAC _ hT) hI hJ hst
    have hle : ∫⁻ r in Ioc s t, g (u r) * metricDeriv u r ≤ ∫⁻ r in Ioc s t, e r :=
      lintegral_mono fun r => hyoung r
    have hfinst : ∫⁻ r in Ioc s t, e r < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_left hs.le)) (hfin t (hs.trans_le hst)).2.1
    have h2 := h.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle)
    rw [← EReal.coe_toReal (mem_dom.1 (hfin s hs).1).ne (hnb _),
      ← EReal.coe_toReal (mem_dom.1 (hfin t (hs.trans_le hst)).1).ne (hnb _), ← EReal.coe_sub,
      ← EReal.coe_ennreal_toReal hfinst.ne, EReal.coe_le_coe_iff] at h2
    exact h2
  -- step 3: `a₀ - φ(u t) ≤ E t`
  have h0 : ∀ t, 0 < t → a₀ - (φ (u t)).toReal ≤ (E t).toReal := by
    intro t ht
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    -- `c + φ(u t) < a₀`: find `s ∈ (0, t]` with `c + φ(u t) < φ(u s)`
    have hc' : ((c + (φ (u t)).toReal : ℝ) : EReal) < φ u₀ := by
      rw [ha₀, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨s, hs1, hs2⟩ := ((hlim.eventually (hlsc u₀ _ hc')).and (Ioc_mem_nhdsGT ht)).exists
    have hsd := (hfin s hs2.1).1
    have hs1' : ((c + (φ (u t)).toReal : ℝ) : EReal) < φ (u s) := hs1
    rw [← EReal.coe_toReal (mem_dom.1 hsd).ne (hnb _), EReal.coe_lt_coe_iff] at hs1'
    have h1 := hrev s t hs2.1 hs2.2
    have h2 : (∫⁻ r in Ioc s t, e r).toReal ≤ (E t).toReal :=
      ENNReal.toReal_mono (hfin t ht).2.1.ne (lintegral_mono_set (Ioc_subset_Ioc_left hs2.1.le))
    linarith
  -- step 4: the identity `φ(u t) = a₀ - E t`
  have hid : ∀ t, 0 < t → (φ (u t)).toReal = a₀ - (E t).toReal := fun t ht => by
    have := (hfin t ht).2.2; have := h0 t ht; linarith
  -- measurability of `e` on `(0, T)`
  have hem : ∀ T, 0 < T → AEMeasurable e (volume.restrict (Ioo 0 T)) := by
    intro T hT
    have hmd : AEMeasurable (metricDeriv u) (volume.restrict (Ioo 0 T)) := by
      obtain ⟨_, _, δ, hδm, _, hδae⟩ :=
        (hAC T hT).exists_measurable_ae_eq ordConnected_Ioo le_rfl
      refine hδm.aemeasurable.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hδae] with r hr hrI
      exact (hr hrI).1.symm
    have hgm : AEMeasurable (fun r => g (u r)) (volume.restrict (Ioo 0 T)) :=
      aemeasurable_of_measurable_restrict measurableSet_Ioo
        (hg isOpen_Ioo ordConnected_Ioo (hAC T hT)).1
    exact ((hmd.pow_const p).div_const _).add ((hgm.pow_const q).div_const _)
  have hemIoc : ∀ T, 0 < T → AEMeasurable e (volume.restrict (Ioc 0 T)) := fun T hT =>
    (hem (T + 1) (by linarith)).mono_set
      (show Ioc 0 T ⊆ Ioo 0 (T + 1) from fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
  -- the real density `f`
  set f : ℝ → ℝ := fun r => if 0 < r then (e r).toReal else 0 with hfdef
  have hfint : ∀ T, 0 < T → IntegrableOn f (Ioc 0 T) := by
    intro T hT
    have : Integrable (fun r => (e r).toReal) (volume.restrict (Ioc 0 T)) :=
      integrable_toReal_of_lintegral_ne_top (hemIoc T hT) (hfin T hT).2.1.ne
    exact IntegrableOn.congr_fun this (fun r hr => by simp [f, hr.1]) measurableSet_Ioc
  have hfIic : ∀ T, 0 < T → IntegrableOn f (Iic T) := by
    intro T hT
    rw [← Iic_union_Ioc_eq_Iic hT.le]
    refine IntegrableOn.union ?_ (hfint T hT)
    exact (integrableOn_zero).congr_fun (fun r hr => by simp [f, not_lt.2 (mem_Iic.1 hr)])
      measurableSet_Iic
  have hfloc : LocallyIntegrable f := by
    intro x
    exact ⟨Iic (|x| + 1), Iic_mem_nhds (by linarith [le_abs_self x]),
      hfIic _ (by positivity)⟩
  have hEint : ∀ t, 0 < t → (E t).toReal = ∫ r in (0 : ℝ)..t, f r := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.le, ← integral_toReal (hemIoc t ht)
      (ae_lt_top' (hemIoc t ht) (hfin t ht).2.1.ne)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => by simp [f, hr.1])
  -- the curve of maximal slope
  refine ⟨⟨fun s hs t ht => (hAC (t + 1) (by linarith [mem_Ioi.1 ht])).mono
      (fun r hr => ⟨(mem_Ioi.1 hs).trans_le hr.1, by linarith [hr.2]⟩),
    fun r => (φ (u r)).toReal, ?_, ?_, ?_⟩, ?_⟩
  · -- antitone
    intro s hs t ht hst
    simp only
    rw [hid s hs, hid t ht]
    have : (E s).toReal ≤ (E t).toReal :=
      ENNReal.toReal_mono (hfin t ht).2.1.ne (lintegral_mono_set (Ioc_subset_Ioc_right hst))
    linarith
  · exact Eventually.of_forall fun t ht =>
      (EReal.coe_toReal (mem_dom.1 (hfin t ht).1).ne (hnb _)).symm
  · -- the derivative
    have hD := LocallyIntegrable.ae_hasDerivAt_integral hfloc
    have hfin_ae : ∀ᵐ r, r ∈ Ioi (0 : ℝ) → e r < ⊤ := by
      have : ∀ n : ℕ, ∀ᵐ r, r ∈ Ioc (0 : ℝ) (n + 1) → e r < ⊤ := fun n =>
        (ae_restrict_iff' measurableSet_Ioc).1
          (ae_lt_top' (hemIoc _ (by positivity)) (hfin _ (by positivity)).2.1.ne)
      rw [← ae_all_iff] at this
      filter_upwards [this] with r hr hr0
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact hr n ⟨hr0, by linarith⟩
    filter_upwards [hD, hfin_ae] with t ht hte ht0
    replace ht := ht 0
    have ht0' : (0 : ℝ) < t := ht0
    have hderiv : HasDerivAt (fun r => (φ (u r)).toReal) (-f t) t := by
      have h1 := (ht.const_sub a₀)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht0'] with r hr
      rw [hid r hr, hEint r hr]
    rw [hderiv.deriv, neg_neg]
    simp only [f, ht0', ite_true]
    rw [ENNReal.ofReal_toReal (hte ht0).ne]
  · intro t ht
    refine ⟨(hfin t ht).1, ?_⟩
    rw [← EReal.coe_toReal (mem_dom.1 (hfin t ht).1).ne (hnb _),
      ← EReal.coe_ennreal_toReal (hfin t ht).2.1.ne, ← EReal.coe_add, ha₀, hid t ht]
    simp only [E, e]
    ring_nf

end GradientFlows
