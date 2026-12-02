module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.MS.Apriori
public import GradientFlows.Ch1.GlobalSlopeUpperGradient
public import GradientFlows.Ch1.VectorDerivative
public import GradientFlows.Ch2.ConvexFunctional

/-!
# AGS Section 2.4: Slope representation, strong upper gradient, PL inequality, exponential convergence

Formalises:
* `AGS-2.4.9` (Theorem 2.4.9, pp. 53–54, (2.4.14)–(2.4.17)): global representation of `|∂φ|` under
  Assumption 2.4.5, equality `|∂φ| = l_φ` for `λ ≥ 0`, and global-vs-local comparison on bounded sets.
* `AGS-2.4.10` (Corollary 2.4.10, p. 54): under Assumption 2.4.5 and `d`-lower semicontinuity,
  `|∂φ|` is `d`-lower semicontinuous and a strong upper gradient of `φ`.
* `AGS-2.4.13` (Lemma 2.4.13, p. 55, (2.4.18)–(2.4.20)): energy-slope (Polyak–Łojasiewicz) and
  quadratic growth bounds for `λ > 0`.
* `AGS-2.4.14` (Theorem 2.4.14, p. 56, (2.4.21)): exponential convergence of 2-curves of maximal
  slope for `λ > 0`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-! ### `AGS-2.4.9`: Theorem 2.4.9 (Global representation of the local slope) -/

section Theorem249

/-- The `λ`-adjusted slope quotient
`((φ(v) - φ(w)) / d(v, w) + (λ / 2) d(v, w))⁺` appearing in AGS (2.4.14), set to `0` at `w = v`. -/
noncomputable def lamSlopeQuotient (φ : X → EReal) (lam : ℝ) (v w : X) : EReal := by
  classical
  exact if w = v then 0
    else max ((φ v - φ w) / ((dist v w : ℝ) : EReal) + ((lam / 2 * dist v w : ℝ) : EReal)) 0

theorem lamSlopeQuotient_self (φ : X → EReal) (lam : ℝ) (v : X) :
    lamSlopeQuotient φ lam v v = 0 := by
  simp [lamSlopeQuotient]

theorem lamSlopeQuotient_nonneg (φ : X → EReal) (lam : ℝ) (v w : X) :
    0 ≤ lamSlopeQuotient φ lam v w := by
  unfold lamSlopeQuotient
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

theorem lamSlopeQuotient_eq_of_mem_dom {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    {v w : X} (hv : v ∈ dom φ) (hw : w ∈ dom φ) (hne : w ≠ v) :
    lamSlopeQuotient φ lam v w =
      ((max (((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w) 0 : ℝ) : EReal) := by
  unfold lamSlopeQuotient
  rw [ite_eq_right hne]
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
  conv_lhs => rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add]
  rcases le_total (((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w) 0 with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_nonpos.2 h), EReal.coe_zero]
  · rw [max_eq_left h, max_eq_left (EReal.coe_nonneg.2 h)]

theorem lamSlopeQuotient_of_not_mem_dom {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    {v w : X} (hv : v ∈ dom φ) (hw : w ∉ dom φ) :
    lamSlopeQuotient φ lam v w = 0 := by
  unfold lamSlopeQuotient
  by_cases hne : w = v
  · rw [ite_eq_left hne]
  · rw [ite_eq_right hne]
    have htop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    have hsub : φ v - φ w = ⊥ := by rw [hv_eq, htop]; rfl
    have hpos : (0 : EReal) < ((dist v w : ℝ) : EReal) :=
      EReal.coe_pos.2 (dist_pos.2 (Ne.symm hne))
    rw [hsub, EReal.bot_div_of_pos_ne_top hpos (EReal.coe_ne_top _), EReal.bot_add,
      max_eq_right bot_le]

/-- **AGS Theorem 2.4.9, (2.4.14):** under Assumption 2.4.5, for every `v ∈ dom φ`,
`|∂φ|(v) = sup_{w ≠ v} ((φ(v) - φ(w)) / d(v, w) + (λ / 2) d(v, w))⁺`. -/
theorem metricSlope_eq_iSup_lamSlopeQuotient {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {v : X} (hv : v ∈ dom φ) :
    metricSlope φ v = ⨆ w : X, lamSlopeQuotient φ lam v w := by
  refine le_antisymm ?_ ?_
  · -- `≤` direction: `|∂φ|(v) ≤ sup_w lamSlopeQuotient φ lam v w`
    set S : EReal := ⨆ w : X, lamSlopeQuotient φ lam v w
    have hS0 : 0 ≤ S := (lamSlopeQuotient_self φ lam v).symm.le.trans (le_iSup _ v)
    rcases eq_or_ne S ⊤ with hStop | hStop
    · rw [hStop]; exact le_top
    have hS_ne_bot : S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hS0)
    set r : ℝ := S.toReal
    have hr_eq : S = (r : EReal) := (EReal.coe_toReal hStop hS_ne_bot).symm
    have hr0 : 0 ≤ r := EReal.coe_nonneg.1 (hr_eq ▸ hS0)
    have hle_eps : ∀ ε : ℝ, 0 < ε → metricSlope φ v ≤ ((r + ε : ℝ) : EReal) := by
      intro ε hε
      refine EVIPaper.Sec2.metricSlope_le_of_eventually_le hnb hv (show 0 ≤ r + ε by linarith) ?_
      intro δ hδ
      set η : ℝ := 2 * ε / (|lam| + 1)
      have hη0 : 0 < η := div_pos (by linarith) (by positivity)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds v hη0)] with w hwne hwball hwdom
      have hdist_pos : 0 < dist v w := dist_pos.2 (Ne.symm hwne)
      have hdist_lt : dist v w < η := by rwa [Metric.mem_ball, dist_comm] at hwball
      have hle_S : lamSlopeQuotient φ lam v w ≤ (r : EReal) := hr_eq ▸ le_iSup _ w
      rw [lamSlopeQuotient_eq_of_mem_dom hnb hv hwdom hwne, EReal.coe_le_coe_iff] at hle_S
      have h1 : ((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w ≤ r :=
        (le_max_left _ _).trans hle_S
      have h2 : -lam / 2 * dist v w ≤ |lam| / 2 * dist v w := by
        have := neg_le_abs lam
        nlinarith [hdist_pos]
      have h3 : |lam| / 2 * dist v w ≤ ε := by
        have hlt1 : |lam| / 2 * dist v w ≤ (|lam| + 1) / 2 * η := by
          have : |lam| / 2 ≤ (|lam| + 1) / 2 := by linarith
          nlinarith [hdist_pos, hdist_lt, abs_nonneg lam]
        have hmul : (|lam| + 1) / 2 * η = ε := by
          dsimp only [η]; field_simp [show (|lam| + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have h4 : ((φ v).toReal - (φ w).toReal) / dist v w ≤ r + ε + δ := by linarith
      exact (div_le_iff₀ hdist_pos).1 h4
    rw [hr_eq]
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hgt
    rw [EReal.coe_lt_coe_iff] at hM1
    have hle := hle_eps (M - r) (sub_pos.2 hM1)
    have hMr : r + (M - r) = M := by ring
    rw [hMr] at hle
    exact not_lt.2 hle hM2
  · -- `≥` direction: for every `w`, `lamSlopeQuotient φ lam v w ≤ metricSlope φ v`
    refine iSup_le fun w => ?_
    by_cases hwv : w = v
    · rw [hwv, lamSlopeQuotient_self]; exact metricSlope_nonneg φ v
    by_cases hw : w ∈ dom φ
    swap
    · rw [lamSlopeQuotient_of_not_mem_dom hnb hv hw]; exact metricSlope_nonneg φ v
    rw [lamSlopeQuotient_eq_of_mem_dom hnb hv hw hwv]
    set q : ℝ := ((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w
    rcases le_or_gt q 0 with hq | hq
    · rw [max_eq_right hq, EReal.coe_zero]; exact metricSlope_nonneg φ v
    rw [max_eq_left hq.le]
    -- `0 < q`: use the curve `γ` from `v` to `w` given by Assumption 2.4.5
    obtain ⟨γ, hγ0, hγ1, hΦ⟩ := hconv v hv w hw
    have hd_pos : 0 < dist v w := dist_pos.2 (Ne.symm hwv)
    -- Pick one admissible `τ > 0`
    have hτex : ∃ τ : ℝ, 0 < τ ∧ 0 < 1 + lam * τ := by
      by_cases hlam : 0 ≤ lam
      · exact ⟨1, zero_lt_one, by nlinarith⟩
      · have hne : lam ≠ 0 := by linarith
        refine ⟨1 / (2 * (-lam)), div_pos zero_lt_one (by linarith), ?_⟩
        have : lam * (1 / (2 * (-lam))) = -(1 / 2) := by field_simp [hne]
        linarith
    obtain ⟨τ, hτ, hτadm⟩ := hτex
    -- Show `(q - ε : EReal) ≤ metricSlope φ v` for every `0 < ε < q`
    have hge_eps : ∀ ε : ℝ, 0 < ε → ε < q → ((q - ε : ℝ) : EReal) ≤ metricSlope φ v := by
      intro ε hε hεq
      set C : ℝ := (1 / (2 * τ) + |lam| / 2) * dist v w + 1
      have hC0 : 0 < C := by positivity
      set t₀ : ℝ := min 1 (ε / C)
      have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hε hC0)
      have hquot : ∀ t ∈ Ioc (0 : ℝ) t₀,
          γ t ≠ v ∧
          ((q - ε : ℝ) : EReal) ≤ slopeQuotient φ v (γ t) := by
        intro t ht
        have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
        obtain ⟨hdom_t, h247c⟩ := ineq_247c_of_endpointInequality hnb hv hw hγ0 hγ1 hτ
          (hΦ τ hτ hτadm) ht1
        have hrem : (1 / (2 * τ) * t + lam / 2 * t) * dist v w ≤ ε := by
          have h1 : (1 / (2 * τ) + lam / 2) * dist v w ≤ C := by
            have : lam ≤ |lam| := le_abs_self lam
            dsimp only [C]; nlinarith
          have h2 : t ≤ ε / C := ht.2.trans (min_le_right _ _)
          have h3 : t * C ≤ ε := (le_div_iff₀ hC0).1 h2
          have h4 : (1 / (2 * τ) * t + lam / 2 * t) * dist v w =
              t * ((1 / (2 * τ) + lam / 2) * dist v w) := by ring
          rw [h4]
          exact (mul_le_mul_of_nonneg_left h1 ht.1.le).trans h3
        -- Lower bound on `(φ v - φ (γ t)) / (t * dist v w)`
        have hdrop : (q - ε) * (t * dist v w) ≤ (φ v).toReal - (φ (γ t)).toReal := by
          have h1 : (φ v).toReal - (φ (γ t)).toReal ≥
              t * ((φ v).toReal - (φ w).toReal + lam / 2 * (1 - t) * dist v w ^ 2 -
                t / (2 * τ) * dist v w ^ 2) := by
            have h2 := (div_le_iff₀ ht.1).1 h247c
            have halg : 1 / (2 * τ) * (t - lam * τ * (1 - t)) * dist v w ^ 2 =
                t / (2 * τ) * dist v w ^ 2 - lam / 2 * (1 - t) * dist v w ^ 2 := by
              field_simp [hτ.ne']
            rw [halg] at h2
            nlinarith
          have hq_mul : q * dist v w = (φ v).toReal - (φ w).toReal + lam / 2 * dist v w ^ 2 := by
            dsimp only [q]; field_simp [hd_pos.ne']
          have h2 : (φ v).toReal - (φ w).toReal + lam / 2 * (1 - t) * dist v w ^ 2 -
              t / (2 * τ) * dist v w ^ 2 =
              (q - (1 / (2 * τ) * t + lam / 2 * t) * dist v w) * dist v w := by
            rw [sub_mul, hq_mul]; ring
          rw [h2] at h1
          have h3 : (q - ε) * dist v w ≤
              (q - (1 / (2 * τ) * t + lam / 2 * t) * dist v w) * dist v w :=
            mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
          nlinarith [ht.1]
        have hdrop_pos : 0 < (φ v).toReal - (φ (γ t)).toReal :=
          lt_of_lt_of_le (mul_pos (sub_pos.2 hεq) (mul_pos ht.1 hd_pos)) hdrop
        have hne_t : γ t ≠ v := by
          intro heq; rw [heq, sub_self] at hdrop_pos; exact lt_irrefl 0 hdrop_pos
        refine ⟨hne_t, ?_⟩
        have hdt_pos : 0 < dist v (γ t) := dist_pos.2 (Ne.symm hne_t)
        have hdt_le : dist v (γ t) ≤ t * dist v w :=
          dist_le_mul_of_endpointInequality hnb hv hw hγ0 hγ1 hΦ ⟨ht1.1.le, ht1.2⟩
        have hdiv : q - ε ≤ ((φ v).toReal - (φ (γ t)).toReal) / dist v (γ t) := by
          rw [le_div_iff₀ hdt_pos]
          exact (mul_le_mul_of_nonneg_left hdt_le (sub_nonneg.2 hεq.le)).trans hdrop
        rw [slopeQuotient, ite_eq_right hdt_pos.ne']
        have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
        have ht_eq : φ (γ t) = ((φ (γ t)).toReal : EReal) := (EReal.coe_toReal hdom_t.ne (hnb _)).symm
        rw [hv_eq, ht_eq, ← EReal.coe_sub, ← EReal.coe_zero,
          max_eq_left (EReal.coe_le_coe_iff.2 hdrop_pos.le), ← EReal.coe_div, EReal.coe_le_coe_iff]
        exact hdiv
      -- `γ t → v` along `𝓝[≠] v` as `t ↓ 0`
      have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] v) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · rw [Metric.tendsto_nhds]
          intro δ hδ
          filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (div_pos (half_pos hδ) hd_pos))] with t ht
          have h1 := dist_le_mul_of_endpointInequality hnb hv hw hγ0 hγ1 hΦ
            ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
          have h2 : t * dist v w ≤ δ / 2 := (le_div_iff₀ hd_pos).1 (ht.2.trans (min_le_right _ _))
          rw [dist_comm]
          linarith
        · filter_upwards [Ioc_mem_nhdsGT ht₀_pos] with t ht
          exact (hquot t ht).1
      rw [metricSlope, ite_eq_left hv]
      refine le_max_of_le_right (Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault))
      refine htend.frequently (Filter.Eventually.frequently ?_)
      filter_upwards [Ioc_mem_nhdsGT ht₀_pos] with t ht
      exact (hquot t ht).2
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne (metricSlope φ v) ⊥ with hbot | hnb_ms
    · exact absurd hbot (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ v)))
    have hms_lt_top : metricSlope φ v < ⊤ := hlt.trans (EReal.coe_lt_top q)
    set s : ℝ := (metricSlope φ v).toReal
    have hs_eq : metricSlope φ v = (s : EReal) := (EReal.coe_toReal hms_lt_top.ne hnb_ms).symm
    have hs0 : 0 ≤ s := EReal.coe_nonneg.1 (hs_eq ▸ metricSlope_nonneg φ v)
    rw [hs_eq, EReal.coe_lt_coe_iff] at hlt
    have hle := hge_eps ((q - s) / 2) (by linarith) (by linarith)
    rw [hs_eq, EReal.coe_le_coe_iff] at hle
    linarith

/-- **AGS Theorem 2.4.9, (2.4.15):** when `λ ≥ 0`, the local and global slopes coincide everywhere:
`|∂φ|(v) = l_φ(v)`. -/
theorem metricSlope_eq_globalSlope_of_hasConvexMMFunctional_nonneg {φ : X → EReal}
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 ≤ lam) (v : X) :
    metricSlope φ v = globalSlope φ v := by
  refine le_antisymm (metricSlope_le_globalSlope φ v) ?_
  by_cases hv : v ∈ dom φ
  swap
  · rw [metricSlope_of_not_mem_dom φ hv]; exact le_top
  rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hv, globalSlope_le_iff hv]
  intro w
  refine le_trans ?_ (le_iSup (lamSlopeQuotient φ lam v) w)
  by_cases hwv : w = v
  · rw [hwv, slopeQuotient_self, lamSlopeQuotient_self]
  by_cases hw : w ∈ dom φ
  swap
  · have htop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    have hsub : φ v - φ w = ⊥ := by rw [hv_eq, htop]; rfl
    rw [slopeQuotient_eq_of_ne hwv, hsub, max_eq_right bot_le, EReal.zero_div]
    exact lamSlopeQuotient_nonneg φ lam v w
  rw [slopeQuotient_eq_of_ne hwv, lamSlopeQuotient_eq_of_mem_dom hnb hv hw hwv]
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
  have hd_pos : 0 < dist v w := dist_pos.2 (Ne.symm hwv)
  conv_lhs => rw [hv_eq, hw_eq, ← EReal.coe_sub]
  rcases le_total ((φ v).toReal - (φ w).toReal) 0 with h | h
  · rw [max_eq_right (EReal.coe_nonpos.2 h), EReal.zero_div, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact le_max_right _ _
  · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_le_coe_iff]
    exact le_trans (by nlinarith [dist_nonneg (x := v) (y := w)]) (le_max_left _ _)

/-- **Localized AGS (2.4.17):** on any bounded subset `S ⊆ X`, the global slope of the restriction
`φ|_S` is controlled by `|∂φ| + (λ⁻ / 2) * diam S`. -/
theorem globalSlope_restrict_le_metricSlope_add_diam {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {S : Set X} (hS : Bornology.IsBounded S)
    {v : X} (hvS : v ∈ S) :
    globalSlope (fun x : S => φ x.1) ⟨v, hvS⟩ ≤
      metricSlope φ v + ((max (-lam) 0 / 2 * Metric.diam S : ℝ) : EReal) := by
  by_cases hv : v ∈ dom φ
  swap
  · rw [metricSlope_of_not_mem_dom φ hv, EReal.top_add_coe]; exact le_top
  have hv' : (⟨v, hvS⟩ : S) ∈ dom (fun x : S => φ x.1) := hv
  rw [globalSlope_le_iff hv']
  intro ⟨w, hwS⟩
  by_cases hwv : w = v
  · have : (⟨w, hwS⟩ : S) = ⟨v, hvS⟩ := Subtype.ext hwv
    rw [this, slopeQuotient_self]
    have hnn1 : (0 : EReal) ≤ metricSlope φ v := metricSlope_nonneg φ v
    have hnn2 : (0 : EReal) ≤ ((max (-lam) 0 / 2 * Metric.diam S : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg (by linarith [le_max_right (-lam) 0]) Metric.diam_nonneg)
    exact add_nonneg hnn1 hnn2
  have hwv' : (⟨w, hwS⟩ : S) ≠ ⟨v, hvS⟩ := fun h => hwv (congrArg Subtype.val h)
  by_cases hw : w ∈ dom φ
  swap
  · have htop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    have hsub : φ v - φ w = ⊥ := by rw [hv_eq, htop]; rfl
    rw [slopeQuotient_eq_of_ne hwv']
    change max (φ v - φ w) 0 / ((dist v w : ℝ) : EReal) ≤ _
    rw [hsub, max_eq_right bot_le, EReal.zero_div]
    exact add_nonneg (metricSlope_nonneg φ v)
      (EReal.coe_nonneg.2 (mul_nonneg (by linarith [le_max_right (-lam) 0]) Metric.diam_nonneg))
  rw [slopeQuotient_eq_of_ne hwv']
  change max (φ v - φ w) 0 / ((dist v w : ℝ) : EReal) ≤ _
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
  have hd_pos : 0 < dist v w := dist_pos.2 (Ne.symm hwv)
  have hd_diam : dist v w ≤ Metric.diam S := Metric.dist_le_diam_of_mem hS hvS hwS
  have hle_ms : lamSlopeQuotient φ lam v w ≤ metricSlope φ v := by
    rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hv]
    exact le_iSup _ w
  rw [lamSlopeQuotient_eq_of_mem_dom hnb hv hw hwv] at hle_ms
  refine le_trans ?_ (add_le_add hle_ms le_rfl)
  conv_lhs => rw [hv_eq, hw_eq, ← EReal.coe_sub]
  rw [← EReal.coe_add]
  rcases le_total ((φ v).toReal - (φ w).toReal) 0 with h | h
  · rw [max_eq_right (EReal.coe_nonpos.2 h), EReal.zero_div, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact add_nonneg (le_max_right _ _)
      (mul_nonneg (by linarith [le_max_right (-lam) 0]) Metric.diam_nonneg)
  · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_le_coe_iff]
    have h1 : ((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w ≤
        max (((φ v).toReal - (φ w).toReal) / dist v w + lam / 2 * dist v w) 0 := le_max_left _ _
    have h2 : (-lam) / 2 * dist v w ≤ max (-lam) 0 / 2 * Metric.diam S :=
      mul_le_mul (by linarith [le_max_left (-lam) 0]) hd_diam dist_nonneg
        (by linarith [le_max_right (-lam) 0])
    linarith

/-- **AGS (2.4.17):** on a bounded metric space,
`|∂φ|(v) ≤ l_φ(v) ≤ |∂φ|(v) + (λ⁻ / 2) * diam X`. -/
theorem globalSlope_le_metricSlope_add_diam {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hbdd : Bornology.IsBounded (Set.univ : Set X))
    (v : X) :
    globalSlope φ v ≤
      metricSlope φ v + ((max (-lam) 0 / 2 * Metric.diam (Set.univ : Set X) : ℝ) : EReal) := by
  have h := globalSlope_restrict_le_metricSlope_add_diam hnb hconv hbdd (mem_univ v)
  refine le_trans ?_ h
  by_cases hv : v ∈ dom φ
  · rw [globalSlope_le_iff hv]
    intro w
    have hle := le_iSup (slopeQuotient (fun x : (Set.univ : Set X) => φ x.1) ⟨v, mem_univ v⟩)
      ⟨w, mem_univ w⟩
    have hv' : (⟨v, mem_univ v⟩ : (Set.univ : Set X)) ∈ dom (fun x : (Set.univ : Set X) => φ x.1) := hv
    rw [globalSlope, ite_eq_left hv']
    exact hle
  · rw [globalSlope_of_not_mem_dom φ hv]
    have hv' : (⟨v, mem_univ v⟩ : (Set.univ : Set X)) ∉ dom (fun x : (Set.univ : Set X) => φ x.1) := hv
    rw [globalSlope_of_not_mem_dom _ hv']

end Theorem249

/-! ### `AGS-2.4.10`: Corollary 2.4.10 (`|∂φ|` is `d`-lsc and a strong upper gradient) -/

section Corollary2410

/-- **AGS Corollary 2.4.10 (lower semicontinuity of `|∂φ|`):**
under Assumption 2.4.5 and `d`-lower semicontinuity of `φ`, `|∂φ|` is `d`-lower semicontinuous. -/
theorem lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) :
    LowerSemicontinuous (metricSlope φ) := by
  intro x₀ c hc
  induction c with
  | bot =>
    exact Eventually.of_forall fun x =>
      lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ x)
  | top => exact absurd hc (not_lt.2 le_top)
  | coe r =>
    change (r : EReal) < metricSlope φ x₀ at hc
    by_cases hdom : (dom φ).Nonempty
    swap
    · -- `dom φ = ∅`, so `metricSlope φ ≡ ⊤`
      refine Eventually.of_forall fun x => ?_
      change (r : EReal) < metricSlope φ x
      have hx : x ∉ dom φ := fun h => hdom ⟨x, h⟩
      rw [metricSlope_of_not_mem_dom φ hx]
      exact EReal.coe_lt_top r
    by_cases hx₀ : x₀ ∈ dom φ
    · -- `x₀ ∈ dom φ`: use (2.4.14) to pick a witness `w ≠ x₀`
      rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hx₀, lt_iSup_iff] at hc
      obtain ⟨w, hw⟩ := hc
      rcases lt_or_ge r 0 with hrneg | hr0
      · exact Eventually.of_forall fun x =>
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hrneg) (metricSlope_nonneg φ x)
      have hwne : w ≠ x₀ := by
        intro heq
        rw [heq, lamSlopeQuotient_self, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hw
        linarith
      have hwdom : w ∈ dom φ := by
        by_contra hnt
        rw [lamSlopeQuotient_of_not_mem_dom hnb hx₀ hnt, ← EReal.coe_zero,
          EReal.coe_lt_coe_iff] at hw
        linarith
      rw [lamSlopeQuotient_eq_of_mem_dom hnb hx₀ hwdom hwne, EReal.coe_lt_coe_iff] at hw
      have hq : r < ((φ x₀).toReal - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w := by
        rcases le_total (((φ x₀).toReal - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w) 0 with h | h
        · rw [max_eq_right h] at hw; linarith
        · rwa [max_eq_left h] at hw
      have hd0 : 0 < dist x₀ w := dist_pos.2 (Ne.symm hwne)
      -- Choose `a < (φ x₀).toReal` such that `(a - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w > r`
      set δ : ℝ := (((φ x₀).toReal - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w - r) * dist x₀ w / 2
      have hδ0 : 0 < δ := by positivity
      set a : ℝ := (φ x₀).toReal - δ
      have ha_lt : (a : EReal) < φ x₀ := by
        rw [← EReal.coe_toReal hx₀.ne (hnb x₀), EReal.coe_lt_coe_iff]; dsimp only [a]; linarith
      have ha_gt : r < (a - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w := by
        have : (a - (φ w).toReal) / dist x₀ w = ((φ x₀).toReal - (φ w).toReal) / dist x₀ w - δ / dist x₀ w := by
          dsimp only [a]; ring
        have hδdiv : δ / dist x₀ w = (((φ x₀).toReal - (φ w).toReal) / dist x₀ w + lam / 2 * dist x₀ w - r) / 2 := by
          dsimp only [δ]; field_simp [hd0.ne']
        linarith
      have hcont_f : ContinuousAt (fun x : X => (a - (φ w).toReal) / dist x w + lam / 2 * dist x w) x₀ := by
        have hd_cont : ContinuousAt (fun x : X => dist x w) x₀ :=
          (continuous_id.dist continuous_const).continuousAt
        exact (continuousAt_const.div hd_cont hd0.ne').add (continuousAt_const.mul hd_cont)
      filter_upwards [hlsc x₀ (a : EReal) ha_lt,
        hcont_f.eventually (lt_mem_nhds ha_gt),
        (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hd0)] with
        x hx_lsc hx_f hx_dpos
      dsimp only [id_eq] at hx_dpos
      change (r : EReal) < metricSlope φ x
      by_cases hxdom : x ∈ dom φ
      swap
      · rw [metricSlope_of_not_mem_dom φ hxdom]; exact EReal.coe_lt_top r
      have hxne : w ≠ x := fun h => by rw [h, dist_self] at hx_dpos; exact lt_irrefl 0 hx_dpos
      rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hxdom]
      refine lt_of_lt_of_le ?_ (le_iSup (lamSlopeQuotient φ lam x) w)
      rw [lamSlopeQuotient_eq_of_mem_dom hnb hxdom hwdom hxne, EReal.coe_lt_coe_iff]
      have hx_a : a < (φ x).toReal := by
        change (a : EReal) < φ x at hx_lsc
        rwa [← EReal.coe_toReal hxdom.ne (hnb x), EReal.coe_lt_coe_iff] at hx_lsc
      have hstep : (a - (φ w).toReal) / dist x w ≤ ((φ x).toReal - (φ w).toReal) / dist x w :=
        div_le_div_of_nonneg_right (by linarith) hx_dpos.le
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · -- `x₀ ∉ dom φ`: pick any `w ∈ dom φ`; then `φ x → ⊤` while `dist x w → dist x₀ w > 0`
      obtain ⟨w, hwdom⟩ := hdom
      have hwne : w ≠ x₀ := fun h => hx₀ (h ▸ hwdom)
      have hd0 : 0 < dist x₀ w := dist_pos.2 (Ne.symm hwne)
      set D : ℝ := 2 * dist x₀ w
      have hD0 : 0 < D := by linarith
      set M : ℝ := (φ w).toReal + (max r 0 + |lam| / 2 * D + 1) * D
      have hM_lt : (M : EReal) < φ x₀ := by
        have htop : φ x₀ = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hx₀
        rw [htop]; exact EReal.coe_lt_top M
      filter_upwards [hlsc x₀ (M : EReal) hM_lt,
        (continuous_id.dist continuous_const).continuousAt.eventually
          (Ioo_mem_nhds (show 0 < dist x₀ w from hd0) (show dist x₀ w < D by dsimp only [D]; linarith))]
        with x hx_lsc hx_dist
      dsimp only [id_eq] at hx_dist
      change (r : EReal) < metricSlope φ x
      by_cases hxdom : x ∈ dom φ
      swap
      · rw [metricSlope_of_not_mem_dom φ hxdom]; exact EReal.coe_lt_top r
      have hxne : w ≠ x := fun h => by rw [h, dist_self] at hx_dist; exact lt_irrefl 0 hx_dist.1
      rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hxdom]
      refine lt_of_lt_of_le ?_ (le_iSup (lamSlopeQuotient φ lam x) w)
      rw [lamSlopeQuotient_eq_of_mem_dom hnb hxdom hwdom hxne, EReal.coe_lt_coe_iff]
      have hx_M : M < (φ x).toReal := by
        change (M : EReal) < φ x at hx_lsc
        rwa [← EReal.coe_toReal hxdom.ne (hnb x), EReal.coe_lt_coe_iff] at hx_lsc
      have h1 : (max r 0 + |lam| / 2 * D + 1) * D < (φ x).toReal - (φ w).toReal := by
        dsimp only [M] at hx_M; linarith
      have h2 : max r 0 + |lam| / 2 * D + 1 < ((φ x).toReal - (φ w).toReal) / dist x w := by
        rw [lt_div_iff₀ hx_dist.1]
        have hpos : 0 < max r 0 + |lam| / 2 * D + 1 := by positivity
        nlinarith [hx_dist.2]
      have h3 : -(|lam| / 2 * D) ≤ lam / 2 * dist x w := by
        have hneg : -|lam| ≤ lam := neg_abs_le lam
        have h4 : -|lam| / 2 * dist x w ≤ lam / 2 * dist x w :=
          mul_le_mul_of_nonneg_right (by linarith) hx_dist.1.le
        have h5 : -(|lam| / 2 * D) ≤ -|lam| / 2 * dist x w := by
          nlinarith [hx_dist.2, abs_nonneg lam]
        linarith
      have h4 : r < ((φ x).toReal - (φ w).toReal) / dist x w + lam / 2 * dist x w := by
        linarith [le_max_left r 0]
      exact lt_of_lt_of_le h4 (le_max_left _ _)

/-- **AGS Corollary 2.4.10 (strong upper gradient):**
under Assumption 2.4.5 and `d`-lower semicontinuity of `φ`, `|∂φ|` is a strong upper gradient
of `φ` on `X`. -/
theorem isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) :
    IsStrongUpperGradient φ (fun x => (metricSlope φ x).toENNReal) := by
  set g : X → ℝ≥0∞ := fun x => (metricSlope φ x).toENNReal
  have hglsc : LowerSemicontinuous g :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous
      (lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv)
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  intro I hIo hI v hv
  have hvc : ContinuousOn v I := hv.continuousOn hI le_rfl
  refine ⟨(hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable, ?_⟩
  intro s hs t ht hst
  set E : ℝ≥0∞ := ∫⁻ r in Ioc s t, g (v r) * metricDeriv v r
  rcases eq_or_ne E ⊤ with hEtop | hEtop
  · rw [hEtop]; exact le_top
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact EReal.sub_self_le_zero.trans (EReal.coe_ennreal_nonneg _)
  rcases eq_or_ne (φ (v s)) ⊤ with hφs_top | hφs_top
  · rw [hφs_top, EReal.sub_top]; exact bot_le
  have hvs_dom : v s ∈ dom φ := lt_top_iff_ne_top.2 hφs_top
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hsub_oo : Ioo s t ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hvcont_st : ContinuousOn v (Icc s t) := hvc.mono hsub
  -- Compact image `S = v '' [s, t]` and clamped curve `vS : ℝ → S`
  set S : Set X := v '' Icc s t
  have hScomp : IsCompact S := isCompact_Icc.image_of_continuousOn hvcont_st
  have hSbdd : Bornology.IsBounded S := hScomp.isBounded
  set C : ℝ := max (-lam) 0 / 2 * Metric.diam S
  have hC0 : 0 ≤ C := mul_nonneg (by linarith [le_max_right (-lam) 0]) Metric.diam_nonneg
  set φS : S → EReal := fun x => φ x.1
  have hlscS : LowerSemicontinuous φS := hlsc.comp continuous_subtype_val
  have hnbS : NeverBot φS := fun x => hnb x.1
  set clamp : ℝ → ℝ := fun r => max s (min t r)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc s t := fun r =>
    ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩
  have hclamp_id : ∀ r ∈ Icc s t, clamp r = r := fun r hr => by
    dsimp only [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1]
  have hclamp_mono : Monotone clamp := fun a b hab =>
    max_le_max_left s (min_le_min_left t hab)
  set vS : ℝ → S := fun r => ⟨v (clamp r), mem_image_of_mem v (hclamp_mem r)⟩
  -- `vS` is `AC` on `J := Ioo (s - 1) (t + 1)` with speed `Icc s t |>.indicator |v'|`
  set J : Set ℝ := Ioo (s - 1) (t + 1)
  have hmi : IntervalIntegrable (fun r => (metricDeriv v r).toReal) volume s t :=
    hv.intervalIntegrable_metricDeriv hI le_rfl hs ht
  have hvS_ac : IsACp 1 vS J := by
    let m : ℝ → ℝ := (Icc s t).indicator (fun r => (metricDeriv v r).toReal)
    have hm_int : Integrable m volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).1 hmi)
    refine ⟨m, (memLp_one_iff_integrable.2 hm_int).restrict J, fun a _ b _ hab => ?_⟩
    show dist (v (clamp a)) (v (clamp b)) ≤ ∫ r in a..b, m r
    have hca := hclamp_mem a
    have hcb := hclamp_mem b
    have h1 := hv.dist_le_integral_metricDeriv hI le_rfl (hsub hca) (hsub hcb) (hclamp_mono hab)
    have h2 : ∫ r in clamp a..clamp b, (metricDeriv v r).toReal =
        ∫ r in clamp a..clamp b, m r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (hclamp_mono hab)] at hr
      have hrst : r ∈ Icc s t := ⟨hca.1.trans hr.1, hr.2.trans hcb.2⟩
      exact (indicator_of_mem hrst (fun x => (metricDeriv v x).toReal)).symm
    have h3 : ∫ r in clamp a..clamp b, m r ≤ ∫ r in a..b, m r := by
      have hm_nn : ∀ r, 0 ≤ m r := fun r =>
        indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) r
      rw [intervalIntegral.integral_of_le (hclamp_mono hab), intervalIntegral.integral_of_le hab]
      refine setIntegral_mono_set hm_int.integrableOn (Eventually.of_forall hm_nn) ?_
      refine Eventually.of_forall fun r hr => ?_
      dsimp only [clamp] at hr
      have hrb : r ≤ b := by
        by_contra hgt; push Not at hgt
        have hmin_le : min t b ≤ b := min_le_right t b
        have hs_lt : s < r := (le_max_left s (min t a)).trans_lt hr.1
        have hmax_le : max s (min t b) ≤ max s b := max_le_max_left s hmin_le
        have : max s (min t b) < r := lt_of_le_of_lt hmax_le (max_lt hs_lt hgt)
        linarith [hr.2]
      have har : a < r := by
        by_contra hle; push Not at hle
        have hrt : r ≤ t := hr.2.trans (max_le hst (min_le_left t b))
        rcases le_total a t with hat | hta
        · have hmin_eq : min t a = a := min_eq_right hat
          have hle_max : a ≤ max s (min t a) := by rw [hmin_eq]; exact le_max_right s a
          linarith [hr.1]
        · have hmin_eq : min t a = t := min_eq_left hta
          have hmax_eq : max s (min t a) = t := by rw [hmin_eq, max_eq_right hst]
          linarith [hr.1]
      exact ⟨har, hrb⟩
    linarith
  -- Pointwise equality of metric derivatives on `Ioo s t`, and zero outside `[s, t]`
  have hmd_eq_oo : ∀ r ∈ Ioo s t, metricDeriv vS r = metricDeriv v r := by
    intro r hr
    unfold metricDeriv
    refine Filter.limsup_congr ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hr.1 hr.2)] with x hx
    change edist (v (clamp x)) (v (clamp r)) / ENNReal.ofReal |x - r| =
      edist (v x) (v r) / ENNReal.ofReal |x - r|
    rw [hclamp_id x (Ioo_subset_Icc_self hx), hclamp_id r (Ioo_subset_Icc_self hr)]
  have hmd_zero_lt : ∀ r < s, metricDeriv vS r = 0 := by
    intro r hr
    unfold metricDeriv
    have hev : (fun x => edist (vS x) (vS r) / ENNReal.ofReal |x - r|) =ᶠ[𝓝[≠] r]
        (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with x hx
      have hcx : clamp x = s := by
        dsimp only [clamp]; rw [min_eq_right (le_trans hx.le hst), max_eq_left hx.le]
      have hcr : clamp r = s := by
        dsimp only [clamp]; rw [min_eq_right (le_trans hr.le hst), max_eq_left hr.le]
      change edist (v (clamp x)) (v (clamp r)) / ENNReal.ofReal |x - r| = 0
      rw [hcx, hcr, edist_self, ENNReal.zero_div]
    rw [Filter.limsup_congr hev, limsup_const]
  have hmd_zero_gt : ∀ r > t, metricDeriv vS r = 0 := by
    intro r hr
    unfold metricDeriv
    have hev : (fun x => edist (vS x) (vS r) / ENNReal.ofReal |x - r|) =ᶠ[𝓝[≠] r]
        (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr)] with x hx
      have hcx : clamp x = t := by
        dsimp only [clamp]; rw [min_eq_left hx.le, max_eq_right hst]
      have hcr : clamp r = t := by
        dsimp only [clamp]; rw [min_eq_left hr.le, max_eq_right hst]
      change edist (v (clamp x)) (v (clamp r)) / ENNReal.ofReal |x - r| = 0
      rw [hcx, hcr, edist_self, ENNReal.zero_div]
    rw [Filter.limsup_congr hev, limsup_const]
  -- `∫⁻ r in J, l_{φS}(vS r) * |vS'|(r) < ⊤`
  set gS : S → ℝ≥0∞ := fun x => (globalSlope φS x).toENNReal
  have hgS_le : ∀ x : S, gS x ≤ g x.1 + ENNReal.ofReal C := by
    intro ⟨x, hxS⟩
    have h1 := globalSlope_restrict_le_metricSlope_add_diam hnb hconv hSbdd hxS
    refine (EReal.toENNReal_le_toENNReal h1).trans ?_
    rw [EReal.toENNReal_add (metricSlope_nonneg φ x) (EReal.coe_nonneg.2 hC0)]
    simp [g]
  have hmd_aem : AEMeasurable (metricDeriv v) (volume.restrict I) := by
    have h1 := (hv.memLp_metricDeriv hI le_rfl).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine h1.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hI.measurableSet]
    filter_upwards [hv.ae_tendsto_metricDeriv hI le_rfl] with r hr hrI
    exact ENNReal.ofReal_toReal (hr hrI).1.ne
  have hmd_lint : ∫⁻ r in Ioc s t, metricDeriv v r < ⊤ := by
    have hmi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hmi
    have hae : (fun r => metricDeriv v r) =ᵐ[volume.restrict (Ioc s t)]
        (fun r => ‖(metricDeriv v r).toReal‖ₑ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hv.ae_tendsto_metricDeriv hI le_rfl] with r hr hrIoc
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hr (hsub (Ioc_subset_Icc_self hrIoc))).1.ne]
    rw [lintegral_congr_ae hae]
    exact hmi'.hasFiniteIntegral
  have hintS : ∫⁻ r in J, gS (vS r) * metricDeriv vS r < ⊤ := by
    -- Equals the integral over `Ioo s t`, which is `≤ E + C * ∫ |v'| < ⊤`
    have hsplit : ∫⁻ r in J, gS (vS r) * metricDeriv vS r =
        ∫⁻ r in Ioo s t, gS (vS r) * metricDeriv vS r := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have hs' : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
      have ht' : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hs', ht'] with r hne_s hne_t
      by_cases hr : r ∈ Ioo s t
      · have hrJ : r ∈ J := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [indicator_of_mem hrJ, indicator_of_mem hr]
      · rw [indicator_of_notMem hr]
        by_cases hrJ : r ∈ J
        · rw [indicator_of_mem hrJ]
          rcases lt_or_gt_of_ne hne_s with hlt_s | hgt_s
          · rw [hmd_zero_lt r hlt_s, mul_zero]
          · have hgt_t : t < r := lt_of_le_of_ne (not_lt.1 fun h => hr ⟨hgt_s, h⟩) (Ne.symm hne_t)
            rw [hmd_zero_gt r hgt_t, mul_zero]
        · rw [indicator_of_notMem hrJ]
    rw [hsplit]
    have hmeas_g : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) := by
      have h1 : Measurable (I.domRestrict (g ∘ v)) :=
        (hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
      exact ((aemeasurable_of_measurable_restrict hIo.measurableSet h1).mul hmd_aem).mono_measure
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
    calc ∫⁻ r in Ioo s t, gS (vS r) * metricDeriv vS r
        ≤ ∫⁻ r in Ioo s t, (g (v r) * metricDeriv v r + ENNReal.ofReal C * metricDeriv v r) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards with r hr
          rw [hmd_eq_oo r hr]
          have hvSr : (vS r).1 = v r := by simp [vS, hclamp_id r (Ioo_subset_Icc_self hr)]
          calc gS (vS r) * metricDeriv v r
              ≤ (g (vS r).1 + ENNReal.ofReal C) * metricDeriv v r := mul_le_mul' (hgS_le (vS r)) le_rfl
            _ = g (v r) * metricDeriv v r + ENNReal.ofReal C * metricDeriv v r := by
                rw [hvSr, add_mul]
      _ ≤ ∫⁻ r in Ioc s t, (g (v r) * metricDeriv v r + ENNReal.ofReal C * metricDeriv v r) :=
          lintegral_mono_set Ioo_subset_Ioc_self
      _ = E + ∫⁻ r in Ioc s t, ENNReal.ofReal C * metricDeriv v r := lintegral_add_left' hmeas_g _
      _ = E + ENNReal.ofReal C * ∫⁻ r in Ioc s t, metricDeriv v r := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hEtop,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmd_lint⟩
  -- Apply `isStrongUpperGradient_globalSlope` to `(S, φS)` on `J`
  have hstrongS : IsStrongUpperGradient φS gS := isStrongUpperGradient_globalSlope hlscS hnbS
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have htJ : t ∈ J := ⟨by linarith, by linarith⟩
  have hvsS_dom : vS s ∈ dom φS := by
    show φ (v (clamp s)) < ⊤; rw [hclamp_id s (left_mem_Icc.2 hst)]; exact hvs_dom
  have hdomS_all : ∀ r ∈ Icc s t, v r ∈ dom φ := fun r hr => by
    have hrJ : r ∈ J := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 := hstrongS.mem_dom_of_lintegral_lt_top hnbS isOpen_Ioo ordConnected_Ioo hvS_ac hintS
      hsJ hvsS_dom hrJ
    simpa [φS, vS, hclamp_id r hr, mem_dom] using h1
  set ϕ : ℝ → ℝ := fun r => (φ (v r)).toReal
  set ϕS : ℝ → ℝ := fun r => (φS (vS r)).toReal
  have hϕ_eq_S : ∀ r ∈ Icc s t, ϕS r = ϕ r := fun r hr => by
    simp [ϕS, ϕ, φS, vS, hclamp_id r hr]
  have hϕS_ac_J := (hstrongS.isACp_comp hnbS isOpen_Ioo ordConnected_Ioo hvS_ac hintS hsJ hvsS_dom).1
  have hϕ_ac : AbsolutelyContinuousOnInterval ϕ s t :=
    (hϕS_ac_J.absolutelyContinuousOnInterval ordConnected_Ioo le_rfl hsJ htJ).congr
      fun r hr => hϕ_eq_S r (uIcc_of_le hst ▸ hr)
  have hderivS_ae := hstrongS.ae_abs_deriv_le hnbS isOpen_Ioo ordConnected_Ioo hvS_ac hintS
    hsJ hvsS_dom
  -- Apply `isWeakUpperGradient_metricSlope φ` on `Ioo s t`
  have hv_oo : IsACp 1 v (Ioo s t) := by
    obtain ⟨m, hm, hdist⟩ := hv
    exact ⟨m, hm.mono_measure (Measure.restrict_mono hsub_oo le_rfl),
      fun a ha b hb hab => hdist (hsub_oo ha) (hsub_oo hb) hab⟩
  have hint_oo : ∫⁻ r in Ioo s t, g (v r) * metricDeriv v r < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioc_self) (lt_top_iff_ne_top.2 hEtop)
  have hϕ_bv : BoundedVariationOn ϕ (Ioo s t) := by
    have h1 := hϕ_ac.boundedVariationOn
    rw [uIcc_of_le hst] at h1
    exact h1.mono Ioo_subset_Icc_self
  have hϕ_eq_φ : ∀ r ∈ Icc s t, φ (v r) = (ϕ r : EReal) := fun r hr =>
    (EReal.coe_toReal (hdomS_all r hr).ne (hnb _)).symm
  have hweak := isWeakUpperGradient_metricSlope φ isOpen_Ioo ordConnected_Ioo hv_oo hint_oo hϕ_bv
    (Eventually.of_forall fun r hr => hϕ_eq_φ r (Ioo_subset_Icc_self hr))
  -- Combine weak upper gradient (for `|v'| > 0`) and `hderivS_ae` (for `|v'| = 0`)
  have hprod_meas : AEMeasurable (fun r => g (v r) * metricDeriv v r) (volume.restrict (Ioc s t)) := by
    have h1 : Measurable (I.domRestrict (g ∘ v)) :=
      (hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
    exact ((aemeasurable_of_measurable_restrict hIo.measurableSet h1).mul hmd_aem).mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hprod_fin : ∀ᵐ r, r ∈ Ioc s t → g (v r) * metricDeriv v r < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).1 (ae_lt_top' hprod_meas hEtop)
  have hderiv_le : ∀ᵐ r, r ∈ Icc s t → deriv ϕ r ≤ (g (v r) * metricDeriv v r).toReal := by
    have hrs : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
    have hrt : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hweak, hprod_fin, hderivS_ae, hrs, hrt] with r hw hpf hdS hnes hnet hrIcc
    have hroo : r ∈ Ioo s t := ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm hnes), lt_of_le_of_ne hrIcc.2 hnet⟩
    have hrJ : r ∈ J := ⟨by linarith [hroo.1], by linarith [hroo.2]⟩
    have hfin_r := hpf (Ioo_subset_Ioc_self hroo)
    have hofReal : ENNReal.ofReal |deriv ϕ r| ≤ g (v r) * metricDeriv v r := by
      by_cases hmd0 : metricDeriv v r = 0
      · have hd_eq : deriv ϕ r = deriv ϕS r := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [Ioo_mem_nhds hroo.1 hroo.2] with x hx
          exact (hϕ_eq_S x (Ioo_subset_Icc_self hx)).symm
        have h1 := hdS hrJ
        rw [hmd_eq_oo r hroo, hmd0, mul_zero] at h1
        rw [hd_eq]
        exact h1.trans zero_le
      · have hg_lt : g (v r) < ⊤ := by
          by_contra hgtop
          rw [not_lt, top_le_iff] at hgtop
          rw [hgtop, ENNReal.top_mul hmd0] at hfin_r
          exact lt_irrefl _ hfin_r
        exact hw hroo hg_lt
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hfin_r.ne).1 hofReal)
  -- Integrate `deriv ϕ` over `[s, t]` via FTC
  have hprod_int : IntervalIntegrable (fun r => (g (v r) * metricDeriv v r).toReal) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact integrable_toReal_of_lintegral_ne_top hprod_meas hEtop
  have hE_eq : ∫ r in s..t, (g (v r) * metricDeriv v r).toReal = E.toReal := by
    rw [intervalIntegral.integral_of_le hst]
    exact integral_toReal hprod_meas (ae_lt_top' hprod_meas hEtop)
  have hsub_real : ϕ t - ϕ s ≤ E.toReal := by
    calc ϕ t - ϕ s = ∫ r in s..t, deriv ϕ r := hϕ_ac.integral_deriv_eq_sub.symm
      _ ≤ ∫ r in s..t, (g (v r) * metricDeriv v r).toReal :=
          intervalIntegral.integral_mono_ae_restrict hst hϕ_ac.intervalIntegrable_deriv hprod_int
            (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]; exact hderiv_le)
      _ = E.toReal := hE_eq
  rw [hϕ_eq_φ t (right_mem_Icc.2 hst), hϕ_eq_φ s (left_mem_Icc.2 hst), ← EReal.coe_sub,
    ← EReal.coe_ennreal_toReal hEtop, EReal.coe_le_coe_iff]
  exact hsub_real

end Corollary2410

/-! ### `AGS-2.4.13`: Lemma 2.4.13 (Polyak–Łojasiewicz and quadratic growth bounds for `λ > 0`) -/

section Lemma2413

/- Extended-real distance bound in (2.4.20), codex. -/
/-- The distance-dependent inequality in AGS (2.4.20), valid for every convexity parameter. -/
theorem sub_le_metricSlope_mul_dist_sub {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) {u : X} (hu : u ∈ dom φ) (v : X) :
    φ u - φ v ≤ metricSlope φ u * (dist u v : EReal) - ((lam / 2 * dist u v ^ 2 : ℝ) : EReal) := by
  by_cases hvu : v = u
  · subst v
    simpa using EReal.sub_self_le_zero (x := φ u)
  have hd : 0 < dist u v := dist_pos.mpr (Ne.symm hvu)
  by_cases hv : v ∈ dom φ
  · rcases eq_or_ne (metricSlope φ u) ⊤ with hms | hms
    · rw [hms, EReal.top_mul_coe_of_pos hd, EReal.top_sub_coe]
      exact le_top
    have hm := EReal.coe_toReal hms
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (metricSlope_nonneg φ u)))
    have hle : lamSlopeQuotient φ lam u v ≤ metricSlope φ u := by
      rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hu]
      exact le_iSup _ v
    rw [lamSlopeQuotient_eq_of_mem_dom hnb hu hv hvu, ← hm, EReal.coe_le_coe_iff] at hle
    have h := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hle) hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h
    have hreal : (φ u).toReal - (φ v).toReal ≤
        (metricSlope φ u).toReal * dist u v - lam / 2 * dist u v ^ 2 := by nlinarith
    simpa only [EReal.coe_sub, EReal.coe_mul, EReal.coe_toReal hu.ne (hnb _),
      EReal.coe_toReal hv.ne (hnb _), hm] using (EReal.coe_le_coe_iff.mpr hreal)
  · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
    simp [htop]

/-- **AGS Lemma 2.4.13, (2.4.20) (real-valued form):** under Assumption 2.4.5 with `λ > 0`, for
any `u, v ∈ dom φ` with `|∂φ|(u) < ∞`,
`φ(u) - φ(v) ≤ |∂φ|(u) d(u, v) - (λ / 2) d²(u, v) ≤ |∂φ|²(u) / (2 λ)`. -/
theorem sub_le_metricSlope_sq_div {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {u v : X} (hu : u ∈ dom φ) (hv : v ∈ dom φ) (hfin : metricSlope φ u < ⊤) :
    (φ u).toReal - (φ v).toReal ≤ (metricSlope φ u).toReal ^ 2 / (2 * lam) := by
  by_cases huv : v = u
  · rw [huv, sub_self]; positivity
  have hms_eq : metricSlope φ u = ((metricSlope φ u).toReal : EReal) :=
    (EReal.coe_toReal hfin.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (metricSlope_nonneg φ u)))).symm
  have hle : lamSlopeQuotient φ lam u v ≤ metricSlope φ u := by
    rw [metricSlope_eq_iSup_lamSlopeQuotient hnb hconv hu]; exact le_iSup _ v
  rw [lamSlopeQuotient_eq_of_mem_dom hnb hu hv huv, hms_eq, EReal.coe_le_coe_iff] at hle
  have h1 := (le_max_left _ _).trans hle
  have hd_pos : 0 < dist u v := dist_pos.2 (Ne.symm huv)
  have h2 : (φ u).toReal - (φ v).toReal ≤
      (metricSlope φ u).toReal * dist u v - lam / 2 * dist u v ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hd_pos.le
    rw [add_mul, div_mul_cancel₀ _ hd_pos.ne'] at hmul
    nlinarith
  have hsq : 0 ≤ (Real.sqrt (lam / 2) * dist u v -
      (metricSlope φ u).toReal / (2 * Real.sqrt (lam / 2))) ^ 2 := sq_nonneg _
  have hsqrt_pos : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by linarith)
  have hsq' : (Real.sqrt (lam / 2) * dist u v -
      (metricSlope φ u).toReal / (2 * Real.sqrt (lam / 2))) ^ 2 =
      lam / 2 * dist u v ^ 2 - (metricSlope φ u).toReal * dist u v +
        (metricSlope φ u).toReal ^ 2 / (2 * lam) := by
    rw [sub_sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ lam / 2)]
    field_simp [hsqrt_pos.ne', hlam.ne']
  linarith

/-- **AGS Lemma 2.4.13, (2.4.18) (extended-real form):** for every `u ∈ dom φ`,
`φ(u) - inf φ ≤ |∂φ|²(u) / (2 λ)`. -/
theorem sub_iInf_le_metricSlope_sq_div {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {u : X} (hu : u ∈ dom φ) :
    φ u - (⨅ v : X, φ v) ≤
      (((metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal (2 * lam) : ℝ≥0∞) : EReal) := by
  by_cases hfin : metricSlope φ u < ⊤
  swap
  · have htop : metricSlope φ u = ⊤ := top_le_iff.1 (not_lt.1 hfin)
    rw [htop, EReal.toENNReal_top, ENNReal.top_pow (by norm_num),
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top]
    exact le_top
  have hms_nn : 0 ≤ (metricSlope φ u).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ u)
  have hms_eq : (metricSlope φ u).toENNReal = ENNReal.ofReal (metricSlope φ u).toReal := by
    rw [EReal.toENNReal_of_ne_top hfin.ne]
  have hrhs_eq : (((metricSlope φ u).toENNReal ^ 2 / ENNReal.ofReal (2 * lam) : ℝ≥0∞) : EReal) =
      (((metricSlope φ u).toReal ^ 2 / (2 * lam) : ℝ) : EReal) := by
    rw [hms_eq, ← ENNReal.ofReal_pow hms_nn, ← ENNReal.ofReal_div_of_pos (by linarith),
      EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [hrhs_eq]
  -- Show `φ u - (metricSlope φ u).toReal ^ 2 / (2 * lam) ≤ ⨅ v, φ v`
  have hlow : ∀ v : X,
      (((φ u).toReal - (metricSlope φ u).toReal ^ 2 / (2 * lam) : ℝ) : EReal) ≤ φ v := by
    intro v
    by_cases hv : v ∈ dom φ
    · have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      rw [hv_eq, EReal.coe_le_coe_iff]
      linarith [sub_le_metricSlope_sq_div hnb hconv hlam hu hv hfin]
    · have htop : φ v = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hv
      rw [htop]; exact le_top
  have hinf_ge : (((φ u).toReal - (metricSlope φ u).toReal ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      ⨅ v : X, φ v := le_iInf hlow
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u).trans_lt hu
  have hinf_ne_bot : (⨅ v : X, φ v) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hinf_ge)
  have hinf_eq : (⨅ v : X, φ v) = (((⨅ v : X, φ v).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hinf_lt.ne hinf_ne_bot).symm
  have hu_eq : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal hu.ne (hnb u)).symm
  rw [hinf_eq, EReal.coe_le_coe_iff] at hinf_ge
  rw [hu_eq, hinf_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- **AGS Lemma 2.4.13, (2.4.19) (left inequality / quadratic growth):**
if `uBar ∈ dom φ` minimizes `φ`, then for every `u ∈ dom φ`,
`(λ / 2) d²(u, uBar) ≤ φ(u) - φ(uBar)`. -/
theorem dist_sq_le_sub_minimizer {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ v : X, φ uBar ≤ φ v)
    {u : X} (hu : u ∈ dom φ) :
    lam / 2 * dist u uBar ^ 2 ≤ (φ u).toReal - (φ uBar).toReal := by
  obtain ⟨γ, hγ0, hγ1, hΦ⟩ := hconv uBar huBar u hu
  have hstep : ∀ t ∈ Ioc (0 : ℝ) 1,
      lam / 2 * (1 - t) * dist u uBar ^ 2 ≤ (φ u).toReal - (φ uBar).toReal := by
    intro t ht
    have h249 := ineq_249_of_nonneg hnb huBar hu hγ0 hγ1 hlam.le hΦ ht
    have hc := endpointInequality_of_hasConvexMMFunctional_nonneg hnb huBar hu hγ0 hγ1 hlam.le hΦ
    have hdom_t := mem_dom_of_endpointInequality hc (hγ0.symm ▸ huBar) (hγ1.symm ▸ hu) ⟨ht.1.le, ht.2⟩
    have hge : (φ uBar).toReal ≤ (φ (γ t)).toReal := by
      have h1 := hmin (γ t)
      rw [← EReal.coe_toReal huBar.ne (hnb _), ← EReal.coe_toReal hdom_t.ne (hnb _),
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hnn : 0 ≤ ((φ (γ t)).toReal - (φ uBar).toReal) / t :=
      div_nonneg (by linarith) ht.1.le
    rw [dist_comm u uBar]
    linarith
  have hT : Tendsto (fun t : ℝ => lam / 2 * (1 - t) * dist u uBar ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (lam / 2 * dist u uBar ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => lam / 2 * (1 - t) * dist u uBar ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hT (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hstep)

/-- **AGS Lemma 2.4.13, (2.4.19):** combined quadratic growth and PL inequality around a minimiser. -/
theorem energy_dist_bounds_of_pos {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ v : X, φ uBar ≤ φ v)
    {u : X} (hu : u ∈ dom φ) :
    lam / 2 * dist u uBar ^ 2 ≤ (φ u).toReal - (φ uBar).toReal ∧
      (metricSlope φ u < ⊤ →
        (φ u).toReal - (φ uBar).toReal ≤ (metricSlope φ u).toReal ^ 2 / (2 * lam)) :=
  ⟨dist_sq_le_sub_minimizer hnb hconv hlam huBar hmin hu,
    fun hfin => sub_le_metricSlope_sq_div hnb hconv hlam hu huBar hfin⟩

end Lemma2413

/-! ### `AGS-2.4.14`: Theorem 2.4.14 (Exponential convergence for `λ > 0`) -/

section Theorem2414

/-- **AGS Theorem 2.4.14, (2.4.21) (Exponential convergence for `λ > 0`):**
if `φ` is `d`-lower semicontinuous, `NeverBot`, satisfies Assumption 2.4.5 with `λ > 0`, and has
a minimiser `uBar ∈ dom φ`, then every 2-curve of maximal slope `u` for `φ` with respect to `|∂φ|`
on an open interval `I` satisfies, for all `t₀ ≤ t` in `I`,
`(λ / 2) d²(u(t), uBar) ≤ φ(u(t)) - φ(uBar) ≤ (φ(u(t₀)) - φ(uBar)) exp(-2 λ (t - t₀))`. -/
theorem IsCurveOfMaximalSlope.exponential_convergence {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ v : X, φ uBar ≤ φ v)
    {u : ℝ → X} {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    (hu : IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (ht₀t : t₀ ≤ t) :
    u t₀ ∈ dom φ ∧ u t ∈ dom φ ∧
      lam / 2 * dist (u t) uBar ^ 2 ≤ (φ (u t)).toReal - (φ uBar).toReal ∧
      (φ (u t)).toReal - (φ uBar).toReal ≤
        ((φ (u t₀)).toReal - (φ uBar).toReal) * Real.exp (-2 * lam * (t - t₀)) := by
  set g : X → ℝ≥0∞ := fun x => (metricSlope φ x).toENNReal
  have hstrong : IsStrongUpperGradient φ g :=
    isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have h2conj : (2 : ℝ).conjExponent = 2 := by rw [Real.conjExponent]; norm_num
  have hsub : Icc t₀ t ⊆ I := hI.out ht₀ ht
  obtain ⟨hut₀, hut, hf_ac_Icc, hE_tot⟩ :=
    hu.energy_identity hIo hI h2gt1 hnb hstrong ht₀ ht ht₀t
  have hdom_all : ∀ r ∈ Icc t₀ t, u r ∈ dom φ := fun r hr =>
    (hu.energy_identity hIo hI h2gt1 hnb hstrong ht₀ (hsub hr) hr.1).2.1
  refine ⟨hut₀, hut, dist_sq_le_sub_minimizer hnb hconv hlam huBar hmin hut, ?_⟩
  rcases eq_or_lt_of_le ht₀t with rfl | hlt
  · simp
  -- `f r := (φ (u r)).toReal` satisfies `f a - f b = ∫_a^b (g(u r)^2).toReal` on `[t₀, t]`
  set f : ℝ → ℝ := fun r => (φ (u r)).toReal
  have hf_ac : AbsolutelyContinuousOnInterval f t₀ t :=
    hf_ac_Icc.absolutelyContinuousOnInterval ordConnected_Icc le_rfl
      (left_mem_Icc.2 ht₀t) (right_mem_Icc.2 ht₀t)
  obtain ⟨ϕ, hϕ_anti, hϕu, hae_eq⟩ := hu.ae_eq hIo hI h2gt1 (isWeakUpperGradient_metricSlope φ)
  have hint_eq : ∀ a ∈ Icc t₀ t, ∀ b ∈ Icc t₀ t, a ≤ b →
      ENNReal.ofReal (f a - f b) = ∫⁻ r in Ioc a b, g (u r) ^ (2 : ℝ) := by
    intro a ha b hb hab
    have hEab := (hu.energy_identity hIo hI h2gt1 hnb hstrong (hsub ha) (hsub hb) hab).2.2.2
    rw [← hEab, h2conj]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hae_eq] with r hr hrIoc
    have hrI : r ∈ I := hsub (Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self hrIoc))
    have h1 := (hr hrI).1
    rw [h2conj] at h1
    rw [h1, ENNReal.div_eq_inv_mul, ← add_mul, ← two_mul]
    have h2eq : (2 : ℝ≥0∞) * (ENNReal.ofReal 2)⁻¹ = 1 := by
      rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [h2eq, one_mul]
  -- `r ↦ (g (u r) ^ (2 : ℝ)).toReal` is integrable on `Ioc t₀ t` and its integral equals `f a - f b`
  have hE_g2 : ∫⁻ r in Ioc t₀ t, g (u r) ^ (2 : ℝ) = ENNReal.ofReal (f t₀ - f t) :=
    (hint_eq t₀ (left_mem_Icc.2 ht₀t) t (right_mem_Icc.2 ht₀t) ht₀t).symm
  have hE_g2_ne_top : ∫⁻ r in Ioc t₀ t, g (u r) ^ (2 : ℝ) ≠ ⊤ := by
    rw [hE_g2]; exact ENNReal.ofReal_ne_top
  have hglsc : LowerSemicontinuous g :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous
      (lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv)
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  have hg_aem : AEMeasurable (fun r => g (u r) ^ (2 : ℝ)) (volume.restrict (Ioc t₀ t)) := by
    have hvc : ContinuousOn u (Icc t₀ t) := (hu.1 ht₀ ht).continuousOn ordConnected_Icc le_rfl
    have hm1 : Measurable ((Icc t₀ t).domRestrict (g ∘ u)) :=
      (hglsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
    have hm2 : AEMeasurable (g ∘ u) (volume.restrict (Icc t₀ t)) :=
      aemeasurable_of_measurable_restrict measurableSet_Icc hm1
    exact (hm2.pow_const (2 : ℝ)).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hg2_fin : ∀ᵐ r, r ∈ Ioc t₀ t → g (u r) ^ (2 : ℝ) < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).1 (ae_lt_top' hg_aem hE_g2_ne_top)
  have hg2_int : IntervalIntegrable (fun r => (g (u r) ^ (2 : ℝ)).toReal) volume t₀ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀t]
    exact integrable_toReal_of_lintegral_ne_top hg_aem hE_g2_ne_top
  have hf_repr : ∀ r ∈ Icc t₀ t, f r = f t₀ - ∫ x in t₀..r, (g (u x) ^ (2 : ℝ)).toReal := by
    intro r hr
    have h1 := hint_eq t₀ (left_mem_Icc.2 ht₀t) r hr hr.1
    have hIoc : Ioc t₀ r ⊆ Ioc t₀ t := Ioc_subset_Ioc_right hr.2
    have hfin_r : ∫⁻ x in Ioc t₀ r, g (u x) ^ (2 : ℝ) ≠ ⊤ :=
      (lt_of_le_of_lt (lintegral_mono_set hIoc) (lt_top_iff_ne_top.2 hE_g2_ne_top)).ne
    have h2 : ∫ x in t₀..r, (g (u x) ^ (2 : ℝ)).toReal =
        (∫⁻ x in Ioc t₀ r, g (u x) ^ (2 : ℝ)).toReal := by
      rw [intervalIntegral.integral_of_le hr.1]
      have hae_sub := hg_aem.mono_measure (Measure.restrict_mono hIoc le_rfl)
      exact integral_toReal hae_sub (ae_lt_top' hae_sub hfin_r)
    have h3 : 0 ≤ f t₀ - f r := by
      rcases eq_or_lt_of_le hr.1 with rfl | htr
      · simp
      have hf_cont : ContinuousOn f (Icc t₀ t) := hf_ac_Icc.continuousOn ordConnected_Icc le_rfl
      have hf_eq_ϕ : ∀ᵐ x, x ∈ I → f x = ϕ x := by
        filter_upwards [hϕu] with x hx hxI
        simp [f, hx hxI]
      have hmid_lt1 : t₀ < (t₀ + r) / 2 := by linarith
      have hmid_lt2 : (t₀ + r) / 2 < r := by linarith
      suffices hle : f r ≤ f t₀ by linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hfreq0 : ∃ᶠ x in 𝓝[>] t₀, x ∈ Ioo t₀ ((t₀ + r) / 2) ∧ f x = ϕ x ∧ |f x - f t₀| < ε / 2 := by
        have hcont0 : Tendsto f (𝓝[Ioo t₀ ((t₀ + r) / 2)] t₀) (𝓝 (f t₀)) :=
          (hf_cont t₀ (left_mem_Icc.2 ht₀t)).mono_left
            (nhdsWithin_mono t₀ fun x hx => ⟨hx.1.le, hx.2.le.trans (by linarith [hr.2])⟩)
        have hev_ball : ∀ᶠ x in 𝓝[>] t₀, x ∈ Ioo t₀ ((t₀ + r) / 2) → |f x - f t₀| < ε / 2 := by
          have h1 := hcont0.eventually (Metric.ball_mem_nhds (f t₀) (half_pos hε))
          rw [eventually_nhdsWithin_iff] at h1
          filter_upwards [nhdsWithin_le_nhds h1] with x hx hxIoo
          simpa [Metric.mem_ball, Real.dist_eq] using hx hxIoo
        refine ((frequently_nhdsGT_of_ae hf_eq_ϕ t₀).and_eventually
          (Filter.inter_mem (Ioo_mem_nhdsGT hmid_lt1) hev_ball)).mono ?_
        rintro x ⟨hfx, hxIoo, hball⟩
        have hxI : x ∈ I := hsub ⟨hxIoo.1.le, hxIoo.2.le.trans (by linarith [hr.2])⟩
        exact ⟨hxIoo, hfx hxI, hball hxIoo⟩
      have hfreq1 : ∃ᶠ y in 𝓝[<] r, y ∈ Ioo ((t₀ + r) / 2) r ∧ f y = ϕ y ∧ |f y - f r| < ε / 2 := by
        have hcont1 : Tendsto f (𝓝[Ioo ((t₀ + r) / 2) r] r) (𝓝 (f r)) :=
          (hf_cont r hr).mono_left
            (nhdsWithin_mono r fun y hy => ⟨(by linarith [hy.1]), hy.2.le.trans hr.2⟩)
        have hev_ball : ∀ᶠ y in 𝓝[<] r, y ∈ Ioo ((t₀ + r) / 2) r → |f y - f r| < ε / 2 := by
          have h1 := hcont1.eventually (Metric.ball_mem_nhds (f r) (half_pos hε))
          rw [eventually_nhdsWithin_iff] at h1
          filter_upwards [nhdsWithin_le_nhds h1] with y hy hyIoo
          simpa [Metric.mem_ball, Real.dist_eq] using hy hyIoo
        refine ((frequently_nhdsLT_of_ae hf_eq_ϕ r).and_eventually
          (Filter.inter_mem (Ioo_mem_nhdsLT hmid_lt2) hev_ball)).mono ?_
        rintro y ⟨hfy, hyIoo, hball⟩
        have hyI : y ∈ I := hsub ⟨by linarith [hyIoo.1], hyIoo.2.le.trans hr.2⟩
        exact ⟨hyIoo, hfy hyI, hball hyIoo⟩
      obtain ⟨x, hxIoo, hfx, hbx⟩ := hfreq0.exists
      obtain ⟨y, hyIoo, hfy, hby⟩ := hfreq1.exists
      have hxI : x ∈ I := hsub ⟨hxIoo.1.le, hxIoo.2.le.trans (by linarith [hr.2])⟩
      have hyI : y ∈ I := hsub ⟨by linarith [hyIoo.1], hyIoo.2.le.trans hr.2⟩
      have hxy : x ≤ y := le_of_lt (hxIoo.2.trans hyIoo.1)
      have hle_ϕ : ϕ y ≤ ϕ x := hϕ_anti hxI hyI hxy
      rw [← hfx, ← hfy] at hle_ϕ
      have hbx' := (abs_lt.1 hbx).2
      have hby' := (abs_lt.1 hby).1
      linarith
    rw [h2, ← h1, ENNReal.toReal_ofReal h3]
    ring
  -- Differentiate `Ψ(r) = exp(2 λ r) * (f r - (φ uBar).toReal)` on `[t₀, t]`
  set Δ : ℝ → ℝ := fun r => f r - (φ uBar).toReal
  set e : ℝ → ℝ := fun r => Real.exp (2 * lam * r)
  set Ψ : ℝ → ℝ := fun r => e r * Δ r
  have hΔ_ac : AbsolutelyContinuousOnInterval Δ t₀ t :=
    hf_ac.sub ((LipschitzWith.const (φ uBar).toReal).lipschitzOnWith.absolutelyContinuousOnInterval)
  have he_Lip : ∃ K : ℝ≥0, LipschitzOnWith K e (uIcc t₀ t) := by
    rw [uIcc_of_le ht₀t]
    set C : ℝ := 2 * lam * Real.exp (2 * lam * t)
    have hC0 : 0 ≤ C := by positivity
    refine ⟨⟨C, hC0⟩, Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun r _ => ?_) (fun r hr => ?_)
      (convex_Icc t₀ t)⟩
    · exact (differentiableAt_id.const_mul (2 * lam)).exp
    · have hd : deriv e r = 2 * lam * Real.exp (2 * lam * r) := by
        simp [e, mul_comm]
      rw [hd, Real.nnnorm_of_nonneg (by positivity)]
      exact NNReal.coe_le_coe.1 (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 (by linarith))) (by linarith))
  obtain ⟨K, hK⟩ := he_Lip
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ t₀ t :=
    hK.absolutelyContinuousOnInterval.mul hΔ_ac
  have hΨ_deriv_nonpos : ∀ᵐ r, r ∈ Icc t₀ t → deriv Ψ r ≤ 0 := by
    have hrs : ∀ᵐ r : ℝ, r ≠ t₀ := by simp [ae_iff, measure_singleton]
    have hrt : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hg2_int.ae_hasDerivAt_integral, hg2_fin, hrs, hrt] with
      r hrD hfin_r hnes hnet hrIcc
    have hroo : r ∈ Ioo t₀ t := ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm hnes), lt_of_le_of_ne hrIcc.2 hnet⟩
    have hrD_int : HasDerivAt (fun x => ∫ y in t₀..x, (g (u y) ^ (2 : ℝ)).toReal)
        ((g (u r) ^ (2 : ℝ)).toReal) r :=
      hrD (uIcc_of_le ht₀t ▸ hrIcc) t₀ left_mem_uIcc
    have hf_hd : HasDerivAt f (-((g (u r) ^ (2 : ℝ)).toReal)) r := by
      have h1 : HasDerivAt (fun x => f t₀ - ∫ y in t₀..x, (g (u y) ^ (2 : ℝ)).toReal)
          (0 - (g (u r) ^ (2 : ℝ)).toReal) r := (hasDerivAt_const r (f t₀)).sub hrD_int
      rw [zero_sub] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hroo.1 hroo.2] with x hx
      exact hf_repr x (Ioo_subset_Icc_self hx)
    have hΔ_hd : HasDerivAt Δ (-((g (u r) ^ (2 : ℝ)).toReal)) r :=
      hf_hd.sub_const (φ uBar).toReal
    have he_hd : HasDerivAt e (2 * lam * e r) r := by
      have h1 : HasDerivAt (fun x => 2 * lam * x) (2 * lam) r := by
        simpa using (hasDerivAt_id r).const_mul (2 * lam)
      simpa [e, mul_comm] using h1.exp
    have hΨ_hd : HasDerivAt Ψ (2 * lam * e r * Δ r + e r * (-((g (u r) ^ (2 : ℝ)).toReal))) r :=
      he_hd.mul hΔ_hd
    rw [hΨ_hd.deriv]
    -- Show `2 * lam * Δ r ≤ (g (u r) ^ (2 : ℝ)).toReal` via Lemma 2.4.13
    have hms_lt : metricSlope φ (u r) < ⊤ := by
      have hlt_g2 := hfin_r (Ioo_subset_Ioc_self hroo)
      by_contra hnt
      have htop : metricSlope φ (u r) = ⊤ := top_le_iff.1 (not_lt.1 hnt)
      have : g (u r) ^ (2 : ℝ) = ⊤ := by
        simp [g, htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [this] at hlt_g2
      exact lt_irrefl _ hlt_g2
    have hPL := sub_le_metricSlope_sq_div hnb hconv hlam (hdom_all r hrIcc) huBar hms_lt
    have hg2_eq : (g (u r) ^ (2 : ℝ)).toReal = (metricSlope φ (u r)).toReal ^ 2 := by
      have hnn := EReal.toReal_nonneg (metricSlope_nonneg φ (u r))
      have h1 : g (u r) = ENNReal.ofReal (metricSlope φ (u r)).toReal :=
        EReal.toENNReal_of_ne_top hms_lt.ne
      rw [h1, ENNReal.rpow_two, ← ENNReal.ofReal_pow hnn, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [hg2_eq]
    have h2lam : 2 * lam * Δ r ≤ (metricSlope φ (u r)).toReal ^ 2 := by
      have h1 := (le_div_iff₀ (by linarith : 0 < 2 * lam)).1 hPL
      dsimp only [Δ, f]
      linarith
    have he_pos : 0 < e r := Real.exp_pos _
    nlinarith
  -- Integrate `deriv Ψ ≤ 0` over `[t₀, t]`
  have hΨ_le : Ψ t ≤ Ψ t₀ := by
    have h1 : Ψ t - Ψ t₀ = ∫ r in t₀..t, deriv Ψ r := hΨ_ac.integral_deriv_eq_sub.symm
    have h2 : ∫ r in t₀..t, deriv Ψ r ≤ ∫ _ in t₀..t, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict ht₀t hΨ_ac.intervalIntegrable_deriv
        intervalIntegrable_const
        (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]; exact hΨ_deriv_nonpos)
    rw [intervalIntegral.integral_zero] at h2
    linarith
  have hexp_pos : 0 < Real.exp (2 * lam * t) := Real.exp_pos _
  have hmul : Real.exp (2 * lam * t) * Δ t ≤ Real.exp (2 * lam * t₀) * Δ t₀ := hΨ_le
  have h3 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-(2 * lam * t))).le
  have hL : Real.exp (-(2 * lam * t)) * (Real.exp (2 * lam * t) * Δ t) = Δ t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hR : Real.exp (-(2 * lam * t)) * (Real.exp (2 * lam * t₀) * Δ t₀) =
      Δ t₀ * Real.exp (-2 * lam * (t - t₀)) := by
    rw [← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    ring
  rw [hL, hR] at h3
  exact h3

end Theorem2414

end GradientFlows
