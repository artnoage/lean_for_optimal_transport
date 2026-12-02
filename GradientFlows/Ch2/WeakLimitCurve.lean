module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.LimitEnergy

/-!
# AGS Theorem 2.3.1 (proof in Section 3.4, (3.4.4)–(3.4.7))

* `GradientFlows.IsContinuousOnSlopeBounded` — the continuity condition (2.3.3).
* `GradientFlows.DiscreteSolutionLimit.energy_eq` — (3.4.7): `e(t) = φ(u(t))` at every `t > 0`
  that is not a node, where `liminf G_n(t) < ∞` and the interpolants stay bounded. The proof:
  `φ(U_n(t)) ≤ φ(Ũ_n(t))` between nodes, and (2.3.3) along a subsequence with bounded `G_n(t)`.
* `GradientFlows.isCurveOfMaximalSlope_of_lintegral_le_majorant` — (3.4.4)–(3.4.6) with a measurable
  majorant `L ≥ g(u)^q`, so that `g ∘ u` need not be measurable.
* `GradientFlows.DiscreteSolutionLimit.isCurveOfMaximalSlope_of_continuity` — **Theorem 2.3.1** for
  the limit of Corollary 3.3.4.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- **AGS (2.3.3)**: along `σ`-convergent sequences with bounded slope, distance and energy, `φ`
is continuous. -/
def IsContinuousOnSlopeBounded (σ : TopologicalSpace X) (φ : X → EReal) : Prop :=
  ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
    (∃ C : ℝ, ∀ n, metricSlope φ (v n) ≤ C ∧ dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
    Tendsto (fun n => φ (v n)) atTop (𝓝 (φ x))

theorem rpow_sub_one_le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ^ (p - 1) ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h (by linarith : 0 ≤ p - 1), Real.rpow_nonneg hx p]
  · linarith [Real.rpow_le_rpow_of_exponent_le h (by linarith : p - 1 ≤ p)]

/-- Between nodes, the variational interpolant has energy at least that of the next node:
`φ(U^{n+1}) ≤ φ(Ũ(t))` for `t ∈ (t_n, t_{n+1})`. -/
theorem interp_energy_le_deGiorgi {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) (hD : (dom φ).Nonempty) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ p P U) {V : ℝ → X} (hV : IsDeGiorgiInterp φ p P U V)
    {t : ℝ} (ht : 0 < t) (hnode : ∀ k, t ≠ P.t k) : φ (P.interp U t) ≤ φ (V t) := by
  have hne : P.index t ≠ 0 := fun h0 => by have := P.index_eq_zero_iff.1 h0; linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmem := (P.index_eq_iff (Nat.succ_pos i)).1 hi
  simp only [Nat.succ_sub_one] at hmem
  have hVt := hV t ht
  rw [hi, Nat.succ_sub_one] at hVt
  have hlt : t < P.t (i + 1) := lt_of_le_of_ne hmem.2 (hnode (i + 1))
  have hδ : 0 < t - P.t i := sub_pos.2 hmem.1
  have hδs : t - P.t i < P.step i := by rw [P.t_succ] at hlt; linarith
  have := (dist_le_dist_of_mem_resolvent h.nb hD h.one_lt hδ hδs hVt (hU i)).2
  simpa [Partition.interp, hi] using this

/-- **AGS (3.4.7)**: at `t > 0` that is not a node of any partition, where
`liminf_n G_n(t) < ∞` and the interpolants `Ũ_n(t)` stay bounded, the continuity condition (2.3.3)
gives `φ(u(t)) = e(t)`. -/
theorem DiscreteSolutionLimit.energy_eq {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hV : ∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n))
    (h0 : ∀ n, U n 0 ∈ dom φ) (hcont : IsContinuousOnSlopeBounded σ φ) {t : ℝ} (ht : 0 < t)
    (hbd : ∃ R : ℝ, ∀ n, dist (V n t) u₀ ≤ R) (hnode : ∀ n k, t ≠ (P n).t k)
    (hfin : limGp φ p P U t < ⊤) : φ (u t) = (e t : EReal) := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  refine le_antisymm (hL.energy_ge t ht.le) ?_
  obtain ⟨R, hR⟩ := hbd
  have hint0 : ∀ n, (P n).interp (U n) 0 = U n 0 := fun n => by
    simp [Partition.interp, (P n).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  -- eventually: small mesh and bounded initial energy
  have hev : ∀ᶠ n in atTop, (P n).mesh < τs ∧ φ (U n 0) < ((e 0 + 1 : ℝ) : EReal) := by
    refine (hmesh.eventually_lt_const h.pos).and ?_
    have := (hL.energy_tendsto 0 le_rfl).eventually
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one (e 0))))
    exact this.mono fun n hn => by rwa [hint0] at hn
  have hfreq : ∃ᶠ n in atTop,
      ENNReal.ofReal (deGiorgiG φ p (P n) (U n) t ^ p) < limGp φ p P U t + 1 :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hfin.ne one_ne_zero)
  obtain ⟨k, hk, hkP⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hev)
  set C := (limGp φ p P U t + 1).toReal
  have hCtop : limGp φ p P U t + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.one_ne_top⟩
  -- the bounds along `k`
  have hG : ∀ j, deGiorgiG φ p (P (k j)) (U (k j)) t ^ p < C := fun j =>
    (ENNReal.ofReal_lt_iff_lt_toReal (Real.rpow_nonneg (deGiorgiG_nonneg _ _ _ _ _) _) hCtop).1
      (hkP j).1
  set K := max (1 + C) (max (R + dist u₀ (u t)) (e 0 + 1))
  have hbound : ∀ j, metricSlope φ (V (k j) t) ≤ (K : EReal) ∧ dist (V (k j) t) (u t) ≤ K ∧
      φ (V (k j) t) ≤ (K : EReal) := by
    intro j
    have hmj := (hkP j).2.1
    refine ⟨?_, ?_, ?_⟩
    · refine (metricSlope_le_deGiorgiG h hD hmj (hV (k j)) ht).trans (EReal.coe_le_coe_iff.2 ?_)
      exact (rpow_sub_one_le_one_add_rpow (deGiorgiG_nonneg _ _ _ _ _) hp.le).trans
        ((by linarith [hG j] : 1 + deGiorgiG φ p (P (k j)) (U (k j)) t ^ p ≤ 1 + C).trans
          (le_max_left _ _))
    · have : R + dist u₀ (u t) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      linarith [dist_triangle (V (k j) t) u₀ (u t), hR (k j)]
    · -- `φ(Ũ(t)) ≤ φ(U^{i}) ≤ φ(U^0) < e 0 + 1`
      have hne : (P (k j)).index t ≠ 0 := fun h0' => by
        have := (P (k j)).index_eq_zero_iff.1 h0'; linarith
      have hVt := hV (k j) t ht
      have hδ : 0 < t - (P (k j)).t ((P (k j)).index t - 1) := by
        have := ((P (k j)).index_eq_iff (Nat.pos_of_ne_zero hne)).1 rfl
        linarith [this.1]
      have h1 := le_of_mem_resolvent hp0 hδ hVt
      have h2 := (hU (k j)).antitone_energy hp0 (Nat.zero_le ((P (k j)).index t - 1))
      exact h1.trans (h2.trans ((hkP j).2.2.le.trans (EReal.coe_le_coe_iff.2
        ((le_max_right _ _).trans (le_max_right _ _)))))
  have hconv := hcont ((hL.variational_tendsto t ht.le).comp hk.tendsto_atTop)
    ⟨K, fun j => hbound j⟩
  have hlow := (hL.energy_tendsto t ht.le).comp hk.tendsto_atTop
  exact le_of_tendsto_of_tendsto' hlow hconv fun j =>
    interp_energy_le_deGiorgi h hD (hU (k j)) (hV (k j)) ht (hnode (k j))

/-- `L = liminf G_n^p` is Borel once the meshes are eventually `< τs`. -/
theorem measurable_limGp {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) (hD : (dom φ).Nonempty) {P : ℕ → Partition}
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0)) (U : ℕ → ℕ → X) :
    Measurable (limGp φ p P U) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually_lt_const h.pos)
  have : limGp φ p P U = fun r =>
      liminf (fun n => ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p)) atTop :=
    funext fun r => (liminf_nat_add (fun n => ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p))
      N).symm
  rw [this]
  exact Measurable.liminf fun n => ENNReal.measurable_ofReal.comp
    ((measurable_deGiorgiG h.nb hD h.one_lt h.bot_lt h.nonempty
      (fun k => ((P (n + N)).step_le_mesh k).trans_lt (hN (n + N) (by omega))) _).pow_const p)

/-- `liminf G_n(t) < ∞` for a.e. `t > 0`. -/
theorem DiscreteSolutionLimit.ae_limGp_lt_top {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ) :
    ∀ᵐ t, 0 < t → limGp φ p P U t < ⊤ := by
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  have hLm := measurable_limGp h hD hmesh U
  set kq := ENNReal.ofReal p.conjExponent
  have kqt : kq ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioc (0 : ℝ) (n + 1) → limGp φ p P U t < ⊤ := by
    intro n
    have hb := hL.lintegral_Ioc_le h hmesh hU h0 le_rfl (by positivity : (0 : ℝ) ≤ n + 1)
    have hb' : ∫⁻ r in Ioc (0 : ℝ) (n + 1), limGp φ p P U r / kq < ⊤ :=
      lt_of_le_of_lt ((lintegral_mono fun r => le_add_self).trans hb) ENNReal.ofReal_lt_top
    have := (ae_restrict_iff' measurableSet_Ioc).1
      (ae_lt_top' (hLm.div_const kq).aemeasurable hb'.ne)
    filter_upwards [this] with t ht hmem
    have h1 := ht hmem
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_div_of_ne_top kqt] at h1
    exact lt_irrefl _ h1
  filter_upwards [ae_all_iff.2 hn] with t ht ht0
  obtain ⟨n, hn'⟩ := exists_nat_ge t
  exact ht n ⟨ht0, by linarith⟩

/-- Almost every time is not a node of any of countably many partitions. -/
theorem ae_not_node (P : ℕ → Partition) : ∀ᵐ t : ℝ, ∀ n k, t ≠ (P n).t k := by
  have hc : (⋃ n, range (P n).t).Countable := countable_iUnion fun n => countable_range _
  filter_upwards [hc.ae_notMem volume] with t ht n k hk
  exact ht (mem_iUnion.2 ⟨n, k, hk.symm⟩)

/-- **AGS (3.4.4)–(3.4.7) with a measurable majorant**: if `g(u)^q ≤ L` on `I` with `L`
measurable, `φ ∘ u = ϕ` a.e. with `ϕ` non-increasing, and `∫_s^t (|u'|^p/p + L/q) ≤ ϕ(s) - ϕ(t)`,
then `u` is a `p`-curve of maximal slope for `φ` with respect to `g` on `I`. No measurability of
`g ∘ u` is needed. -/
theorem isCurveOfMaximalSlope_of_lintegral_le_majorant {φ : X → EReal} {g : X → ℝ≥0∞} {p : ℝ}
    {u : ℝ → X} {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    (hAC : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → IsACp 1 u (Icc s t)) {L : ℝ → ℝ≥0∞}
    (hLm : Measurable L) (hgL : ∀ r ∈ I, g (u r) ^ p.conjExponent ≤ L r)
    {ϕ : ℝ → ℝ} (hϕ : AntitoneOn ϕ I) (hϕu : ∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal))
    (hE : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      ∫⁻ r in Ioc s t, (metricDeriv u r ^ p / ENNReal.ofReal p +
        L r / ENNReal.ofReal p.conjExponent) ≤ ENNReal.ofReal (ϕ s - ϕ t)) :
    IsCurveOfMaximalSlope p φ g u I := by
  refine ⟨hAC, ϕ, hϕ, hϕu, ?_⟩
  have hae := ae_le_neg_deriv_of_lintegral_le hIo hI hϕ (fun s hs t ht => ?_) hE
  · filter_upwards [hae] with t ht htI
    exact (add_le_add le_rfl (ENNReal.div_le_div_right (hgL t htI) _)).trans (ht htI)
  · have hmd : AEMeasurable (metricDeriv u) (volume.restrict (Ioc s t)) := by
      obtain ⟨_, _, δ, hδm, _, hδae⟩ :=
        (hAC hs ht).exists_measurable_ae_eq ordConnected_Icc le_rfl
      refine (hδm.aemeasurable.congr ?_).mono_set Ioc_subset_Icc_self
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hδae] with r hr hrI
      exact (hr hrI).1.symm
    exact ((hmd.pow_const p).div_const _).add (hLm.aemeasurable.div_const _)

/-- **AGS Theorem 2.3.1 (proof in Section 3.4)**, for the limit of Corollary 3.3.4, every real
`p > 1`: under the continuity condition (2.3.3), the limit `u` is a `p`-curve of maximal slope for `φ` with respect to `|∂⁻φ|` on `(0, ∞)`, and
`φ(U_n(t)) → φ(u(t))` for a.e. `t > 0`. The hypothesis (2.3.2) that `|∂⁻φ|` is a weak upper
gradient is not needed for this conclusion. -/
theorem DiscreteSolutionLimit.isCurveOfMaximalSlope_of_continuity {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X}
    {V : ℕ → ℝ → X} {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ}
    (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hV : ∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n))
    (h0 : ∀ n, U n 0 ∈ dom φ) (hcont : IsContinuousOnSlopeBounded σ φ) :
    IsCurveOfMaximalSlope p φ (fun x => (relaxedSlope σ φ x).toENNReal) u (Ioi 0) ∧
      ∀ᵐ t, 0 < t → φ (u t) = (e t : EReal) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  have hae : ∀ᵐ t, 0 < t → φ (u t) = (e t : EReal) := by
    filter_upwards [hL.ae_limGp_lt_top h hmesh hU h0, ae_not_node P] with t hfin hnode ht
    obtain ⟨R, hR⟩ := hL.bounded t ht.le
    exact hL.energy_eq h hmesh hU hV h0 hcont ht ⟨R, fun n => (hR n t ⟨ht.le, le_rfl⟩).2⟩ hnode
      (hfin ht)
  refine ⟨isCurveOfMaximalSlope_of_lintegral_le_majorant isOpen_Ioi ordConnected_Ioi
    (fun s hs t _ => ((hL.ac t).one_of_Icc hp1).mono (Icc_subset_Icc (le_of_lt hs) le_rfl))
    (measurable_limGp h hD hmesh U) (fun r hr => hL.relaxedSlope_rpow_le_limGp h.one_lt hr)
    (hL.energy_antitone.mono Ioi_subset_Ici_self) hae
    (fun s hs t _ hst => hL.lintegral_Ioc_le h hmesh hU h0 (le_of_lt hs) hst), hae⟩

end GradientFlows
