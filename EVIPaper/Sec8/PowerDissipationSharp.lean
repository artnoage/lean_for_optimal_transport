module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PowerDissipation
public import EVIPaper.Sec8.SublevelSlopeSpeed
import EVIPaper.Sec8.RegularityApplications
import Mathlib.Tactic

/-! The continuous-time dissipation estimate (4.7). The action bound and local
Lipschitz control on each positive-time interval yield the prefactor by summing
increments of the inverse energy power. Proof by antigravity, integrated by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

private theorem rpow_neg_sub_ge_linear {x y k : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hk : 0 < k) :
    k * x ^ (-(k + 1)) * (x - y) ≤ y ^ (-k) - x ^ (-k) := by
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-k)) (Icc y x) :=
    continuousOn_id.rpow_const fun z hz ↦ Or.inl (lt_of_lt_of_le hy hz.1).ne'
  have hdiff : ∀ z ∈ Ioo y x, HasDerivAt (fun w : ℝ ↦ w ^ (-k)) (-k * z ^ (-(k + 1))) z := by
    intro z hz
    have hz0 : 0 < z := hy.trans hz.1
    have hd := (hasDerivAt_id' z).rpow_const (p := -k) (Or.inl hz0.ne')
    convert hd using 1
    have hexp : -k - 1 = -(k + 1) := by ring
    rw [hexp, one_mul]
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ (-k))
    (fun z ↦ -k * z ^ (-(k + 1))) hlt hcont hdiff
  have hξ0 : 0 < ξ := hy.trans hξ.1
  have hxy : 0 < x - y := sub_pos.mpr hlt
  have hpow : x ^ (-(k + 1)) ≤ ξ ^ (-(k + 1)) :=
    Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (by linarith)
  have heq : y ^ (-k) - x ^ (-k) = k * ξ ^ (-(k + 1)) * (x - y) := by
    have hmul := (eq_div_iff hxy.ne').mp hmv
    linarith only [hmul]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk.le) hxy.le

/-- **Continuous-time sharp universal energy smoothing for a base EVI solution:**
from `HasPowerDissipation φ A C k` (`A ≥ 0`, `C > 0`, `k > 0`), every `IsBaseSolution φ c₀ κ u`
satisfies the exact sharp continuous-time ODI envelope
`u t ∈ sublevel φ (max A ((k * C) ^ (-(1 / k)) * t ^ (-(1 / k))))` for every `t > 0`, without
requiring `GeodesicSpace`, `SL`, or minimizing-movement scheme existence. -/
theorem IsBaseSolution.smoothing_of_power_dissipation_sharp
    {X : Type*} [MetricSpace X] {φ : X → EReal} {c₀ κ : ℝ} {u : ℝ → X}
    (hb : IsBaseSolution φ c₀ κ u) (hlsc : LowerSemicontinuous φ) (hn : ∀ x, 0 ≤ φ x)
    {A C k : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 0 < k)
    (hd : HasPowerDissipation φ A C k) {t : ℝ} (ht : 0 < t) :
    u t ∈ sublevel φ (max A ((k * C) ^ (-(1 / k)) * t ^ (-(1 / k)))) := by
  have hbot : NeverBot φ := fun y ↦ (EReal.bot_lt_zero.trans_le (hn y)).ne'
  let e : ℝ → ℝ := fun r ↦ (φ (u r)).toReal
  have ht_dom : u t ∈ dom φ := hb.mem_dom ht.le
  show φ (u t) ≤ _
  rw [← coe_toReal_of_mem_dom hbot ht_dom, EReal.coe_le_coe_iff]
  change e t ≤ max A ((k * C) ^ (-(1 / k)) * t ^ (-(1 / k)))
  by_cases hlow : e t ≤ A
  · exact hlow.trans (le_max_left _ _)
  have het : A < e t := lt_of_not_ge hlow
  have het_pos : 0 < e t := hA.trans_lt het
  apply le_trans _ (le_max_right _ _)
  have hanti : AntitoneOn e (Ici 0) := hb.realEnergy_antitoneOn hbot hlsc
  -- Step 1: Show `k * C * t ≤ (e t) ^ (-k)` by passing from `[s, t]` to `s ↓ 0`.
  have hpow_ge : k * C * t ≤ (e t) ^ (-k) := by
    have hs_bound : ∀ s ∈ Ioo 0 t, k * C * (t - s) ≤ (e t) ^ (-k) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hst : s < t := hs.2
      have hLip := hb.sub_restrict_lipschitzOn hbot hlsc (a := s) (b := t + 1) hs0
      let K : ℝ≥0 := (sublevelLipschitzBound (fun r ↦ (φ (u r)).toReal) (max (-κ) 0) s (t + 1)).toNNReal
      let L_e : ℝ := (K : ℝ) ^ 2 + (|κ| / 2) * (K : ℝ) ^ 2 * (t - s)
      have hLe : 0 ≤ L_e := by dsimp [L_e]; positivity
      -- Uniform Lipschitz upper bound on energy drops on `[s, t]`.
      have hE_lip : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Icc s t → r₂ ∈ Icc s t → r₁ ≤ r₂ →
          e r₁ - e r₂ ≤ L_e * (r₂ - r₁) := by
        intro r₁ r₂ hr₁ hr₂ h12
        have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hs0 hr₁.1
        have hr₂_nn : 0 ≤ r₂ := hs0.le.trans hr₂.1
        have h1 : e r₁ - e r₂ ≤ metricSpeed u r₁ * dist (u r₁) (u r₂) - κ / 2 * dist (u r₁) (u r₂) ^ 2 :=
          hb.energy_sub_le_metricSpeed hbot hlsc hr₁_pos (hb.mem r₂ hr₂_nn)
        have hsp : metricSpeed u r₁ ≤ (K : ℝ) :=
          metricSpeed_le_of_lipschitzOnWith hLip ⟨hr₁.1, hr₁.2.trans_lt (lt_add_one t)⟩
        have hdist : dist (u r₁) (u r₂) ≤ (K : ℝ) * (r₂ - r₁) := by
          have hd' := hLip.dist_le_mul r₁ ⟨hr₁.1, hr₁.2.trans (by linarith)⟩
            r₂ ⟨hr₂.1, hr₂.2.trans (by linarith)⟩
          rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub] at hd'
        have hterm1 : metricSpeed u r₁ * dist (u r₁) (u r₂) ≤ (K : ℝ) ^ 2 * (r₂ - r₁) := by
          calc metricSpeed u r₁ * dist (u r₁) (u r₂)
              ≤ (K : ℝ) * ((K : ℝ) * (r₂ - r₁)) :=
                mul_le_mul hsp hdist dist_nonneg (NNReal.coe_nonneg K)
            _ = (K : ℝ) ^ 2 * (r₂ - r₁) := by ring
        have hterm2 : -(κ / 2 * dist (u r₁) (u r₂) ^ 2) ≤
            (|κ| / 2) * (K : ℝ) ^ 2 * (t - s) * (r₂ - r₁) := by
          have hneg : -κ / 2 ≤ |κ| / 2 := div_le_div_of_nonneg_right (neg_le_abs κ) zero_le_two
          have hd_sq : dist (u r₁) (u r₂) ^ 2 ≤ ((K : ℝ) * (r₂ - r₁)) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hdist 2
          have hts_le : r₂ - r₁ ≤ t - s := by linarith [hr₁.1, hr₂.2]
          calc -(κ / 2 * dist (u r₁) (u r₂) ^ 2)
              = (-κ / 2) * dist (u r₁) (u r₂) ^ 2 := by ring
            _ ≤ (|κ| / 2) * dist (u r₁) (u r₂) ^ 2 :=
                mul_le_mul_of_nonneg_right hneg (sq_nonneg _)
            _ ≤ (|κ| / 2) * ((K : ℝ) * (r₂ - r₁)) ^ 2 :=
                mul_le_mul_of_nonneg_left hd_sq (by positivity)
            _ = ((|κ| / 2) * (K : ℝ) ^ 2 * (r₂ - r₁)) * (r₂ - r₁) := by ring
            _ ≤ ((|κ| / 2) * (K : ℝ) ^ 2 * (t - s)) * (r₂ - r₁) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hts_le (by positivity)) (sub_nonneg.mpr h12)
            _ = (|κ| / 2) * (K : ℝ) ^ 2 * (t - s) * (r₂ - r₁) := by ring
        dsimp only [L_e]
        linarith only [h1, hterm1, hterm2]
      -- Lower bound on energy drops on `[a, b] ⊆ [s, t]` from action + slope-speed + dissipation.
      have hE_drop : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ t →
          C * (e b) ^ (k + 1) * (b - a) ≤ e a - e b := by
        intro a b hsa hab hbt
        have ha0 : 0 ≤ a := hs0.le.trans hsa
        have hb0 : 0 ≤ b := ha0.trans hab
        obtain ⟨hmem, hact⟩ := hb.sub_restrict_action hbot hlsc ha0 hab
        have hint_sq : IntervalIntegrable (fun r ↦ metricSpeed u r ^ 2) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hmem.integrable_sq
        have hpt : ∀ r ∈ Icc a b, C * (e b) ^ (k + 1) ≤ metricSpeed u r ^ 2 := by
          intro r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hs0 (hsa.trans hr.1)
          have hanti_rt : e t ≤ e r := hanti hr_pos.le ht.le (hr.2.trans hbt)
          have hanti_br : e b ≤ e r := hanti hr_pos.le hb0 hr.2
          have heb_nn : 0 ≤ e b := het_pos.le.trans (hanti hb0 ht.le hbt)
          have hdiss := hd (u r) (hb.mem_dom hr_pos.le) (het.le.trans hanti_rt)
            (metricSpeed u r) (hb.metricSlope_le_metricSpeed hbot hlsc hr_pos)
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow heb_nn hanti_br (by linarith)) hC.le).trans hdiss
        have hint_le := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_sq hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
        exact hint_le.trans hact
      -- Uniform partition of `[s, t]` into `N + 1` equal intervals.
      have hN_bound : ∀ N : ℕ,
          k * C * (t - s) * (1 + L_e * ((t - s) / ((N : ℝ) + 1)) / e t) ^ (-(k + 1)) ≤ (e t) ^ (-k) := by
        intro N
        let δ : ℝ := (t - s) / ((N : ℝ) + 1)
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hδ : 0 < δ := div_pos (sub_pos.mpr hst) hNpos
        let αN : ℝ := 1 + L_e * δ / e t
        have hαN_pos : 0 < αN := by dsimp [αN]; positivity
        have hstep : ∀ j ∈ Finset.range (N + 1),
            k * C * δ * αN ^ (-(k + 1)) ≤
              (e (s + ((j + 1 : ℕ) : ℝ) * δ)) ^ (-k) - (e (s + (j : ℝ) * δ)) ^ (-k) := by
          intro j hj
          have hj_le : j + 1 ≤ N + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          let r₁ : ℝ := s + (j : ℝ) * δ
          let r₂ : ℝ := s + ((j + 1 : ℕ) : ℝ) * δ
          have hr1_ge : s ≤ r₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hδ.le)
          have hr12 : r₁ ≤ r₂ := by
            dsimp [r₁, r₂]; push_cast; linarith
          have hr2_le : r₂ ≤ t := by
            dsimp [r₂]
            have hcast : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hj_le
            have hmul := mul_le_mul_of_nonneg_right hcast hδ.le
            have hcancel : ((N : ℝ) + 1) * δ = t - s := mul_div_cancel₀ _ hNpos.ne'
            linarith only [hmul, hcancel]
          have hdiff_r : r₂ - r₁ = δ := by dsimp [r₁, r₂]; push_cast; ring
          let x : ℝ := e r₁
          let y : ℝ := e r₂
          have hr1_nn : 0 ≤ r₁ := hs0.le.trans hr1_ge
          have hr2_nn : 0 ≤ r₂ := hr1_nn.trans hr12
          have hy_ge : e t ≤ y := hanti hr2_nn ht.le hr2_le
          have hy_pos : 0 < y := het_pos.trans_le hy_ge
          have hyx : y ≤ x := hanti hr1_nn hr2_nn hr12
          have hx_pos : 0 < x := hy_pos.trans_le hyx
          have hdrop_j : C * y ^ (k + 1) * δ ≤ x - y := by
            simpa only [hdiff_r] using hE_drop hr1_ge hr12 hr2_le
          have hlip_j : x - y ≤ L_e * δ := by
            simpa only [hdiff_r] using hE_lip ⟨hr1_ge, hr12.trans hr2_le⟩ ⟨hr1_ge.trans hr12, hr2_le⟩ hr12
          have hx_le : x ≤ y * αN := by
            have hdiv : L_e * δ = (L_e * δ / e t) * e t := (div_mul_cancel₀ _ het_pos.ne').symm
            have hmul_y : (L_e * δ / e t) * e t ≤ (L_e * δ / e t) * y :=
              mul_le_mul_of_nonneg_left hy_ge (by positivity)
            dsimp only [αN]
            linarith only [hlip_j, hdiv, hmul_y]
          have hx_pow_ge : y ^ (-(k + 1)) * αN ^ (-(k + 1)) ≤ x ^ (-(k + 1)) := by
            rw [← Real.mul_rpow hy_pos.le hαN_pos.le]
            exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
          have hcancel : y ^ (-(k + 1)) * y ^ (k + 1) = 1 := by
            rw [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero]
          calc k * C * δ * αN ^ (-(k + 1))
              = k * C * δ * αN ^ (-(k + 1)) * (y ^ (-(k + 1)) * y ^ (k + 1)) := by
                  rw [hcancel, mul_one]
            _ = k * (y ^ (-(k + 1)) * αN ^ (-(k + 1))) * (C * y ^ (k + 1) * δ) := by ring
            _ ≤ k * x ^ (-(k + 1)) * (C * y ^ (k + 1) * δ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_pow_ge hk.le) (by positivity)
            _ ≤ k * x ^ (-(k + 1)) * (x - y) :=
                  mul_le_mul_of_nonneg_left hdrop_j (by positivity)
            _ ≤ y ^ (-k) - x ^ (-k) := rpow_neg_sub_ge_linear hy_pos hyx hk
        have hsum := Finset.sum_le_sum hstep
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub (fun j : ℕ ↦ (e (s + (j : ℝ) * δ)) ^ (-k))] at hsum
        have hlast : s + ((N + 1 : ℕ) : ℝ) * δ = t := by
          push_cast; dsimp only [δ]; rw [mul_div_cancel₀ _ hNpos.ne']; ring
        have hLHS : ((N + 1 : ℕ) : ℝ) * (k * C * δ * αN ^ (-(k + 1))) =
            k * C * (t - s) * αN ^ (-(k + 1)) := by
          push_cast; dsimp only [δ]
          field_simp [hNpos.ne']
        have hes_nn : 0 ≤ (e s) ^ (-k) := Real.rpow_nonneg (het_pos.trans_le (hanti hs0.le ht.le hst.le)).le _
        rw [hLHS, hlast, Nat.cast_zero, zero_mul, add_zero] at hsum
        linarith only [hsum, hes_nn]
      have hlimN : Tendsto (fun N : ℕ ↦
          k * C * (t - s) * (1 + L_e * ((t - s) / ((N : ℝ) + 1)) / e t) ^ (-(k + 1)))
          atTop (𝓝 (k * C * (t - s))) := by
        have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have h0 : Tendsto (fun N : ℕ ↦ (t - s) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
        have harg : Tendsto (fun N : ℕ ↦ 1 + L_e * ((t - s) / ((N : ℝ) + 1)) / e t) atTop (𝓝 1) := by
          have h := (h0.const_mul L_e).div_const (e t)
          simpa only [mul_zero, zero_div, add_zero] using tendsto_const_nhds.add h
        have hpow_lim := harg.rpow_const (p := -(k + 1)) (Or.inl one_ne_zero)
        rw [Real.one_rpow] at hpow_lim
        simpa only [mul_one] using hpow_lim.const_mul (k * C * (t - s))
      exact le_of_tendsto hlimN (Eventually.of_forall hN_bound)
    have hlim_s : Tendsto (fun s : ℝ ↦ k * C * (t - s)) (𝓝[>] 0) (𝓝 (k * C * t)) := by
      have h1 : Tendsto (fun s : ℝ ↦ k * C * (t - s)) (𝓝 0) (𝓝 (k * C * (t - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
      simpa only [sub_zero] using h1.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hlim_s
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs0 hst
    exact hs_bound s ⟨hs0, hst⟩
  -- Step 2: Raise both sides to the nonpositive power `-(1 / k)`.
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hpow_ge
    (neg_nonpos.mpr (one_div_pos.mpr hk).le)
  have h2 : ((e t) ^ (-k)) ^ (-(1 / k)) = e t := by
    rw [← Real.rpow_mul het_pos.le]
    have : -k * -(1 / k) = 1 := by field_simp [hk.ne']
    rw [this, Real.rpow_one]
  have h3 : (k * C * t) ^ (-(1 / k)) = (k * C) ^ (-(1 / k)) * t ^ (-(1 / k)) :=
    Real.mul_rpow (mul_pos hk hC).le ht.le
  rwa [h2, h3] at h1

/-- **Continuous-time sharp universal energy smoothing for any sublevel EVI solution (`D2-D3.md`
Lemma 4.2(2), equation `(4.7)`):** yields the exact sharp prefactor `(k * C) ^ (-(1 / k))`. -/
theorem sublevel_smoothing_of_power_dissipation_sharp
    {X : Type*} [MetricSpace X] {φ : X → EReal} {lamc : ℝ → ℝ} {u : ℝ → X}
    (hlsc : LowerSemicontinuous φ) (hn : ∀ x, 0 ≤ φ x)
    {A C k : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 0 < k)
    (hd : HasPowerDissipation φ A C k)
    (hu : IsSublevelSolution φ lamc u) {t : ℝ} (ht : 0 < t) :
    u t ∈ sublevel φ (max A ((k * C) ^ (-(1 / k)) * t ^ (-(1 / k)))) :=
  (hu.isBaseSolution_initial fun y ↦ (EReal.bot_lt_zero.trans_le (hn y)).ne').smoothing_of_power_dissipation_sharp
    hlsc hn hA hC hk hd ht

/-- **Sharp continuous-time regularizing extension theorem (`D2-D3.md` Theorem 4.1(2), eq. `(4.9)`):**
replaces the discrete MM prefactor `(4 / C) ^ (1 / k)` in `sublevel_extension_of_power_dissipation`
with the exact sharp continuous-time prefactor `(k * C) ^ (-(1 / k))`, and requires neither
`GeodesicSpace X`, `SL φ lamc g`, nor minimizing-movement scheme existence. -/
theorem sublevel_extension_of_power_dissipation_sharp
    {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {lamc : ℝ → ℝ} {S : ℝ → X → X}
    (hlsc : LowerSemicontinuous φ) (hn : ∀ x, 0 ≤ φ x)
    (hdense : Dense (dom φ)) {A C k L : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 1 < k)
    (hL : 0 ≤ L) (hd : HasPowerDissipation φ A C k)
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    (hcon : ∀ a ≥ 0, ∀ x ∈ sublevel φ a, ∀ y ∈ sublevel φ a, ∀ t ≥ 0,
      dist (S t x) (S t y) ≤ Real.exp (L * a * t) * dist x y) :
    ∃ F, IsRegularizingExtension φ S F
      (fun t ↦ max A ((k * C) ^ (-(1 / k)) * t ^ (-(1 / k))))
      (PowerExtension.contractionFactor L A ((k * C) ^ (-(1 / k))) (1 / k)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  let α := 1 / k
  let C_E := (k * C) ^ (-α)
  have hα : 0 < α := one_div_pos.mpr hk0
  have hα1 : α < 1 := (div_lt_one hk0).mpr hk
  have hCE : 0 ≤ C_E := Real.rpow_nonneg (mul_pos hk0 hC).le _
  have hsm (x : X) (hx : x ∈ dom φ) (t : ℝ) (ht : 0 < t) :
      S t x ∈ sublevel φ (max A (C_E * t ^ (-α))) :=
    sublevel_smoothing_of_power_dissipation_sharp hlsc hn hA hC hk0 hd (hS x hx).2 ht
  exact sublevel_extension_of_energy_bound hlsc hdense hA hCE hα hα1 hL hS hsemi hsm hcon

end EVIPaper.Sec8
