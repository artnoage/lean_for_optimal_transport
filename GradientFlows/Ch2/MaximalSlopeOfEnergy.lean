module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.MaximalSlope

/-!
# AGS (3.4.4)–(3.4.6): curves of maximal slope from an integrated energy inequality

The last step of the proof of Theorem 2.3.1, stated on its own.

* `GradientFlows.ae_le_neg_deriv_of_lintegral_le` — if `ϕ` is non-increasing on an open interval
  `I` and `∫_s^t e ≤ ϕ(s) - ϕ(t)` for `s ≤ t` in `I`, then `e ≤ -ϕ'` a.e. on `I`.
* `GradientFlows.isCurveOfMaximalSlope_of_lintegral_le` — the inequality (3.4.4) with
  `e = |u'|^p/p + g(u)^q/q`, together with `φ ∘ u = ϕ` a.e. ((3.4.7)), makes `u` a `p`-curve of
  maximal slope for `φ` with respect to `g`. No property of `g` is needed beyond measurability
  along `u`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-- If `ϕ` is non-increasing on `[a, b]`-neighbourhoods and `∫_s^t e ≤ ϕ(s) - ϕ(t)`, then
`e ≤ -ϕ'` a.e. on `(a, b)`. -/
theorem ae_le_neg_deriv_of_lintegral_le_Ioo {ϕ : ℝ → ℝ} {e : ℝ → ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (hϕ : AntitoneOn ϕ (Icc a b)) (hem : AEMeasurable e (volume.restrict (Ioc a b)))
    (hE : ∀ ⦃s⦄, s ∈ Icc a b → ∀ ⦃t⦄, t ∈ Icc a b → s ≤ t →
      ∫⁻ r in Ioc s t, e r ≤ ENNReal.ofReal (ϕ s - ϕ t)) :
    ∀ᵐ t, t ∈ Ioo a b → e t ≤ ENNReal.ofReal (-deriv ϕ t) := by
  have hfin : ∫⁻ r in Ioc a b, e r < ⊤ :=
    lt_of_le_of_lt (hE ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le) ENNReal.ofReal_lt_top
  set f : ℝ → ℝ := (Ioc a b).indicator fun r => (e r).toReal with hfdef
  have hfi : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrable_toReal_of_lintegral_ne_top hem hfin.ne
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hfi.locallyIntegrable
  have hlt : ∀ᵐ t, t ∈ Ioc a b → e t < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).1 (ae_lt_top' hem hfin.ne)
  have hdiff : ∀ᵐ t, t ∈ Icc a b → DifferentiableWithinAt ℝ (fun x => -ϕ x) (Icc a b) t :=
    hϕ.neg.ae_differentiableWithinAt_of_mem
  filter_upwards [hD, hlt, hdiff] with t hDt hltt hdifft ht
  have htI : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hdϕ : DifferentiableAt ℝ ϕ t := by
    have := ((hdifft (Ioo_subset_Icc_self ht)).differentiableAt htI).neg
    simpa using this
  -- `ψ = ϕ + ∫_a^· f` is non-increasing on `(a, b)`
  set ψ : ℝ → ℝ := fun x => ϕ x + ∫ r in a..x, f r with hψ
  have hψa : AntitoneOn ψ (Ioo a b) := by
    intro s hs t' ht' hst
    have hsub : Ioc s t' ⊆ Ioc a b := Ioc_subset_Ioc hs.1.le ht'.2.le
    have hint : ∫ r in s..t', f r = (∫⁻ r in Ioc s t', e r).toReal := by
      rw [intervalIntegral.integral_of_le hst, ← integral_toReal (hem.mono_set hsub)
        (ae_lt_top' (hem.mono_set hsub) (lt_of_le_of_lt (lintegral_mono_set hsub) hfin).ne)]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
        simp [f, indicator_of_mem (hsub hr)]
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have htI' : t' ∈ Icc a b := Ioo_subset_Icc_self ht'
    have hle : (∫⁻ r in Ioc s t', e r).toReal ≤ ϕ s - ϕ t' :=
      ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (hϕ hsI htI' hst)) (hE hsI htI' hst)
    have hsplit : ∫ r in a..t', f r = (∫ r in a..s, f r) + ∫ r in s..t', f r :=
      (intervalIntegral.integral_add_adjacent_intervals (hfi.intervalIntegrable)
        (hfi.intervalIntegrable)).symm
    simp only [ψ]
    rw [hsplit, hint]
    linarith
  have hψd : HasDerivAt ψ (deriv ϕ t + f t) t := hdϕ.hasDerivAt.add (hDt a)
  have hneg := hψa.deriv_nonpos (by rw [interior_Ioo]; exact ht)
  rw [hψd.deriv] at hneg
  have hft : f t = (e t).toReal := by simp [f, indicator_of_mem (Ioo_subset_Ioc_self ht)]
  rw [← ENNReal.ofReal_toReal (hltt (Ioo_subset_Ioc_self ht)).ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If `ϕ` is non-increasing on an open interval `I` and `∫_s^t e ≤ ϕ(s) - ϕ(t)` for `s ≤ t` in
`I`, then `e ≤ -ϕ'` a.e. on `I`. -/
theorem ae_le_neg_deriv_of_lintegral_le {ϕ : ℝ → ℝ} {e : ℝ → ℝ≥0∞} {I : Set ℝ} (hIo : IsOpen I)
    (hI : I.OrdConnected) (hϕ : AntitoneOn ϕ I)
    (hem : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → AEMeasurable e (volume.restrict (Ioc s t)))
    (hE : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      ∫⁻ r in Ioc s t, e r ≤ ENNReal.ofReal (ϕ s - ϕ t)) :
    ∀ᵐ t, t ∈ I → e t ≤ ENNReal.ofReal (-deriv ϕ t) := by
  have h : ∀ q : ℚ × ℚ, ∀ᵐ t, (q.1 : ℝ) ∈ I → (q.2 : ℝ) ∈ I → (q.1 : ℝ) < q.2 →
      t ∈ Ioo (q.1 : ℝ) q.2 → e t ≤ ENNReal.ofReal (-deriv ϕ t) := by
    intro q
    by_cases hq : (q.1 : ℝ) ∈ I ∧ (q.2 : ℝ) ∈ I ∧ (q.1 : ℝ) < q.2
    · obtain ⟨h1, h2, h3⟩ := hq
      have hsub : Icc (q.1 : ℝ) q.2 ⊆ I := hI.out h1 h2
      filter_upwards [ae_le_neg_deriv_of_lintegral_le_Ioo h3 (hϕ.mono hsub) (hem h1 h2)
        (fun s hs t ht hst => hE (hsub hs) (hsub ht) hst)] with t ht _ _ _ ht'
      exact ht ht'
    · exact Eventually.of_forall fun t a b c => absurd ⟨a, b, c⟩ hq
  filter_upwards [ae_all_iff.2 h] with t ht htI
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo t htI
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hmem : ∀ x : ℝ, t - ε < x → x < t + ε → x ∈ I := fun x h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  exact ht (a, b) (hmem _ ha1 (by linarith)) (hmem _ (by linarith) hb2) (by linarith) ⟨ha2, hb1⟩

variable {X : Type*} [PseudoMetricSpace X]

/-- **AGS (3.4.4)–(3.4.7)**: an integrated energy inequality along a non-increasing `ϕ` that
agrees a.e. with `φ ∘ u` makes `u` a `p`-curve of maximal slope for `φ` with respect to `g`. -/
theorem isCurveOfMaximalSlope_of_lintegral_le {φ : X → EReal} {g : X → ℝ≥0∞} {p : ℝ}
    {u : ℝ → X} {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    (hAC : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → IsACp 1 u (Icc s t))
    (hgm : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I →
      AEMeasurable (fun r => g (u r)) (volume.restrict (Ioc s t)))
    {ϕ : ℝ → ℝ} (hϕ : AntitoneOn ϕ I) (hϕu : ∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal))
    (hE : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      ∫⁻ r in Ioc s t, (metricDeriv u r ^ p / ENNReal.ofReal p +
        g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) ≤
          ENNReal.ofReal (ϕ s - ϕ t)) :
    IsCurveOfMaximalSlope p φ g u I := by
  refine ⟨hAC, ϕ, hϕ, hϕu, ae_le_neg_deriv_of_lintegral_le hIo hI hϕ (fun s hs t ht => ?_) hE⟩
  have hmd : AEMeasurable (metricDeriv u) (volume.restrict (Ioc s t)) := by
    obtain ⟨_, _, δ, hδm, _, hδae⟩ := (hAC hs ht).exists_measurable_ae_eq ordConnected_Icc le_rfl
    refine (hδm.aemeasurable.congr ?_).mono_set (Ioc_subset_Icc_self)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hδae] with r hr hrI
    exact (hr hrI).1.symm
  exact ((hmd.pow_const p).div_const _).add (((hgm hs ht).pow_const _).div_const _)

end GradientFlows
