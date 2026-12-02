module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.MoreauYosida

/-!
# AGS Lemma 3.1.2: joint continuity of the Moreau–Yosida approximation

* `GradientFlows.continuousOn_moreauYosidaP_prod` — for proper `φ` (no lower semicontinuity
  needed) with `m ≤ φ_{τs}(u*)`, the map `(τ, u) ↦ φ_τ(u)` is real-valued and continuous on
  `(0, τs) × X`, for every `p > 1`.

Upper semicontinuity: `φ_τ(u)` is an infimum of functions continuous in `(τ, u)`. Lower
semicontinuity: near-minimisers stay in a bounded set (Lemma 2.2.1 with a constant uniform for `τ`
in a compact subinterval), on which `(τ, u) ↦ c(τ) d(u, v)^p` is equicontinuous.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- `|x^p - y^p| ≤ p R^{p-1} |x - y|` for `0 ≤ x, y ≤ R`, `p ≥ 1`. -/
theorem abs_rpow_sub_rpow_le {x y R p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxR : x ≤ R) (hyR : y ≤ R)
    (hp : 1 ≤ p) : |x ^ p - y ^ p| ≤ p * R ^ (p - 1) * |x - y| := by
  have hR : 0 ≤ R := hx.trans hxR
  have key : ∀ a b, 0 ≤ b → b ≤ a → a ≤ R → a ^ p - b ^ p ≤ p * R ^ (p - 1) * (a - b) :=
    fun a b hb hba haR => (rpow_sub_rpow_le hb hba hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb.trans hba) haR (by linarith))
        (by linarith)) (by linarith))
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy h (by linarith))),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key x y hy h hxR
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2
      (Real.rpow_le_rpow hx h (by linarith))), abs_of_nonneg (sub_nonneg.2 h)]
    exact key y x hx h hyR

/-- `φ_τ(u)` is a real number for `0 < τ < τs`. -/
theorem moreauYosidaP_ne_top_ne_bot {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ τs m : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hττs : τ < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (u : X) :
    moreauYosidaP φ p τ u ≠ ⊤ ∧ moreauYosidaP φ p τ u ≠ ⊥ := by
  obtain ⟨w, hw⟩ := hD
  obtain ⟨A, hA, B, -, h⟩ := exists_le_mmFunctionalP hp hτ hττs hm
  refine ⟨ne_top_of_le_ne_top ?_ (iInf_le _ w), ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (le_moreauYosidaP hA h u)⟩
  rw [mmFunctionalP_eq_coe hnb hτ hw]; exact EReal.coe_ne_top _

/-- `φ_τ(u) ≤ Φ(τ, u; w)` in real numbers, for `w ∈ D(φ)` and `0 < τ < τs`. -/
theorem toReal_moreauYosidaP_le {φ : X → EReal} (hnb : NeverBot φ) {p τ τs m : ℝ} (hp : 1 < p)
    (hτ : 0 < τ) (hττs : τ < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {u w : X}
    (hw : w ∈ dom φ) :
    (moreauYosidaP φ p τ u).toReal ≤ (φ w).toReal + coeffP p τ * dist u w ^ p := by
  have h : moreauYosidaP φ p τ u ≤ mmFunctionalP φ p τ u w := iInf_le _ w
  rw [mmFunctionalP_eq_coe hnb hτ hw] at h
  have := EReal.toReal_le_toReal h
    (moreauYosidaP_ne_top_ne_bot hnb ⟨w, hw⟩ hp hτ hττs hm u).2 (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at this

/-- A near-minimiser of `Φ(τ, u; ·)` within `η > 0`, in real numbers. -/
theorem exists_near_minimiser {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ τs m : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hττs : τ < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (u : X) {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ dom φ, (φ v).toReal + coeffP p τ * dist u v ^ p <
      (moreauYosidaP φ p τ u).toReal + η := by
  obtain ⟨h1, h2⟩ := moreauYosidaP_ne_top_ne_bot hnb hD hp hτ hττs hm u
  have hlt : moreauYosidaP φ p τ u < (((moreauYosidaP φ p τ u).toReal + η : ℝ) : EReal) := by
    rw [← EReal.coe_toReal h1 h2]
    simp only [EReal.toReal_coe]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨v, hv⟩ := iInf_lt_iff.1 hlt
  have hvd : v ∈ dom φ := by
    refine mem_dom.2 (lt_top_iff_ne_top.2 fun hv' => ?_)
    rw [mmFunctionalP_eq hτ, hv', EReal.top_add_coe] at hv
    exact (not_top_lt hv)
  refine ⟨v, hvd, ?_⟩
  rw [mmFunctionalP_eq_coe hnb hτ hvd] at hv
  exact EReal.coe_lt_coe_iff.1 hv

/-- **Lemma 2.2.1, uniform in `τ`**: the constants of `exists_le_mmFunctionalP` can be chosen
for all `τ ∈ (0, b]` at once, when `b < τs`. -/
theorem exists_le_mmFunctionalP_uniform {φ : X → EReal} {p b τs m : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hbτs : b < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) :
    ∃ A > 0, ∃ B ≥ 0, ∀ τ ∈ Ioc 0 b, ∀ u v : X,
      ((A * dist v u ^ p + m - B * dist u us ^ p : ℝ) : EReal) ≤ mmFunctionalP φ p τ u v := by
  obtain ⟨A, hA, B, hB, -⟩ := exists_le_mmFunctionalP (φ := φ) hp hb hbτs hm
  have hτs : 0 < τs := hb.trans hbτs
  set s := (1 + b / τs) / 2 with hs
  have hq : b / τs < 1 := (div_lt_one hτs).2 hbτs
  have hs0 : 0 < s := by have := div_pos hb hτs; rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbs : b < s * τs := by
    rw [hs]; have : b / τs * τs = b := div_mul_cancel₀ b hτs.ne'; nlinarith
  refine ⟨(b ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p, ?_,
    (1 - s) ^ (1 - p) * τs ^ (1 - p) / p,
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hτs.le _)) hp0.le,
    fun τ hτ u v => le_trans ?_ (le_mmFunctionalP hp.le hτ.1 hτs hs0 hs1 hm u v)⟩
  · refine div_pos (sub_pos.2 ?_) hp0
    rw [← Real.mul_rpow hs0.le hτs.le]
    exact Real.rpow_lt_rpow_of_neg hb hbs (by linarith)
  · refine EReal.coe_le_coe_iff.2 ?_
    have : b ^ (1 - p) ≤ τ ^ (1 - p) := Real.rpow_le_rpow_of_nonpos hτ.1 hτ.2 (by linarith)
    have hd : 0 ≤ dist v u ^ p := Real.rpow_nonneg dist_nonneg _
    have : (b ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p * dist v u ^ p ≤
        (τ ^ (1 - p) - s ^ (1 - p) * τs ^ (1 - p)) / p * dist v u ^ p :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hp0.le) hd
    linarith

theorem continuousAt_coeffP {p τ : ℝ} (hτ : 0 < τ) : ContinuousAt (coeffP p) τ :=
  (hasDerivAt_coeffP hτ).continuousAt

/-- **AGS Lemma 3.1.2, joint continuity**: for proper `φ` with `m ≤ φ_{τs}(u*)` and `p > 1`, the
real-valued map `(τ, u) ↦ φ_τ(u)` is continuous on `(0, τs) × X`. Lower semicontinuity of `φ` is
not needed. -/
theorem continuousOn_moreauYosidaP_prod {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs m : ℝ} (hp : 1 < p) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) :
    ContinuousOn (fun x : ℝ × X => (moreauYosidaP φ p x.1 x.2).toReal) (Ioo 0 τs ×ˢ univ) := by
  set F : ℝ × X → ℝ := fun x => (moreauYosidaP φ p x.1 x.2).toReal with hF
  intro x₀ hx₀
  obtain ⟨τ₀, u₀⟩ := x₀
  obtain ⟨⟨hτ₀, hτ₀s⟩, -⟩ := hx₀
  refine (ContinuousAt.continuousWithinAt ?_)
  set a := τ₀ / 2 with ha
  set b := (τ₀ + τs) / 2 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have haτ : a < τ₀ := by rw [ha]; linarith
  have hτb : τ₀ < b := by rw [hb]; linarith
  have hbτs : b < τs := by rw [hb]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  -- the neighbourhood `N`
  have hN : ∀ᶠ x : ℝ × X in 𝓝 (τ₀, u₀), x.1 ∈ Ioo a b ∧ dist x.2 u₀ < 1 := by
    have h1 : ∀ᶠ x : ℝ × X in 𝓝 (τ₀, u₀), x.1 ∈ Ioo a b :=
      continuousAt_fst.eventually (Ioo_mem_nhds haτ hτb)
    have h2 : ∀ᶠ x : ℝ × X in 𝓝 (τ₀, u₀), dist x.2 u₀ < 1 :=
      (continuousAt_snd (p := ((τ₀, u₀) : ℝ × X))).eventually
        (p := fun y => dist y u₀ < 1) (Metric.ball_mem_nhds u₀ one_pos)
    exact h1.and h2
  have hc_le : ∀ τ ∈ Ioo a b, coeffP p τ ≤ coeffP p a := fun τ hτ =>
    (coeffP_strictAntiOn hp).antitoneOn ha0 (ha0.trans hτ.1) hτ.1.le
  have hca : 0 ≤ coeffP p a := div_nonneg (Real.rpow_nonneg ha0.le _) hp0.le
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- upper bound
  obtain ⟨w, hw, hwlt⟩ := exists_near_minimiser hnb hD hp hτ₀ hτ₀s hm u₀ (half_pos hε)
  have hgc : ContinuousAt (fun x : ℝ × X => (φ w).toReal + coeffP p x.1 * dist x.2 w ^ p)
      (τ₀, u₀) :=
    continuousAt_const.add (((continuousAt_coeffP hτ₀).comp continuousAt_fst).mul
      ((continuous_snd.dist continuous_const).continuousAt.rpow_const (Or.inr hp0.le)))
  have hU : ∀ᶠ x : ℝ × X in 𝓝 (τ₀, u₀), F x < F (τ₀, u₀) + ε := by
    have := hgc.eventually (Iio_mem_nhds (show _ < F (τ₀, u₀) + ε by
      simp only [F]; linarith))
    filter_upwards [this, hN] with x hx hxN
    exact lt_of_le_of_lt (toReal_moreauYosidaP_le hnb hp (ha0.trans hxN.1.1)
      (hxN.1.2.trans hbτs) hm hw) hx
  -- lower bound: uniform bound on near-minimisers
  obtain ⟨w₀, hw₀⟩ := hD
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_le_mmFunctionalP_uniform (φ := φ) hp (ha0.trans
    (haτ.trans hτb)) hbτs hm
  set C := (φ w₀).toReal + coeffP p a * (dist u₀ w₀ + 1) ^ p + 1 with hC
  set K := max ((C - m + B * (dist u₀ us + 1) ^ p) / A) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set R := K ^ p⁻¹ + 1 with hR
  have hR0 : 0 ≤ R := by have := Real.rpow_nonneg hK0 p⁻¹; rw [hR]; linarith
  set h : ℝ × X → ℝ := fun x => |coeffP p τ₀ - coeffP p x.1| * R ^ p +
    coeffP p a * (p * R ^ (p - 1)) * dist x.2 u₀ with hh
  have hhc : ContinuousAt h (τ₀, u₀) :=
    ((continuousAt_const.sub ((continuousAt_coeffP hτ₀).comp continuousAt_fst)).abs.mul
      continuousAt_const).add (continuousAt_const.mul
        (continuous_snd.dist continuous_const).continuousAt)
  have hh0 : h (τ₀, u₀) = 0 := by simp [h]
  have hsmall : ∀ᶠ x in 𝓝 (τ₀, u₀), h x < ε / 2 :=
    hhc.eventually (Iio_mem_nhds (by rw [hh0]; exact half_pos hε))
  have hL : ∀ᶠ x : ℝ × X in 𝓝 (τ₀, u₀), F (τ₀, u₀) < F x + ε := by
    filter_upwards [hN, hsmall] with x hxN hxh
    obtain ⟨τ, u⟩ := x
    simp only at hxN hxh
    obtain ⟨⟨haτ', hτb'⟩, hu1⟩ := hxN
    have hτ : 0 < τ := ha0.trans haτ'
    have hττs : τ < τs := hτb'.trans hbτs
    set η := min (ε / 2) 1 with hη
    have hη0 : 0 < η := lt_min (half_pos hε) one_pos
    obtain ⟨v, hv, hvlt⟩ := exists_near_minimiser hnb ⟨w₀, hw₀⟩ hp hτ hττs hm u hη0
    -- `F x ≤ C - 1`
    have hFx : F (τ, u) ≤ C - 1 := by
      have h1 := toReal_moreauYosidaP_le (u := u) hnb hp hτ hττs hm hw₀
      have h2 : dist u w₀ ≤ dist u₀ w₀ + 1 := by
        linarith [dist_triangle u u₀ w₀]
      have h3 : coeffP p τ * dist u w₀ ^ p ≤ coeffP p a * (dist u₀ w₀ + 1) ^ p :=
        mul_le_mul (hc_le τ ⟨haτ', hτb'⟩) (Real.rpow_le_rpow dist_nonneg h2 hp0.le)
          (Real.rpow_nonneg dist_nonneg _) hca
      simp only [F, hC]; linarith
    have hvC : (φ v).toReal + coeffP p τ * dist u v ^ p < C := by
      have : η ≤ 1 := min_le_right _ _
      linarith
    -- the uniform bound `d(v, u) ≤ K^{1/p}`
    have hlow := hAB τ ⟨hτ, hτb'.le⟩ u v
    rw [mmFunctionalP_eq_coe hnb hτ hv, EReal.coe_le_coe_iff] at hlow
    have hus : dist u us ^ p ≤ (dist u₀ us + 1) ^ p :=
      Real.rpow_le_rpow dist_nonneg (by linarith [dist_triangle u u₀ us]) hp0.le
    have hdK : dist v u ^ p ≤ K := by
      refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hA]
      nlinarith [mul_le_mul_of_nonneg_left hus hB]
    have hd : dist u v ≤ K ^ p⁻¹ := by
      rw [dist_comm]; exact (Real.le_rpow_inv_iff_of_pos dist_nonneg hK0 hp0).2 hdK
    have hd0 : dist u₀ v ≤ R := by
      rw [hR]; linarith [dist_triangle u₀ u v, dist_comm u₀ u]
    have hdR : dist u v ≤ R := by rw [hR]; linarith
    -- compare `Φ(τ₀, u₀; v)` and `Φ(τ, u; v)`
    have hF0 := toReal_moreauYosidaP_le (u := u₀) hnb hp hτ₀ hτ₀s hm hv
    have e1 : (coeffP p τ₀ - coeffP p τ) * dist u₀ v ^ p ≤
        |coeffP p τ₀ - coeffP p τ| * R ^ p :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg dist_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd0 hp0.le) (abs_nonneg _))
    have e2 : dist u₀ v ^ p - dist u v ^ p ≤ p * R ^ (p - 1) * dist u u₀ := by
      refine (le_abs_self _).trans ((abs_rpow_sub_rpow_le dist_nonneg dist_nonneg hd0 hdR
        hp.le).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0.le
          (Real.rpow_nonneg hR0 _))))
      have := abs_dist_sub_le u₀ u v
      rwa [dist_comm u₀ u] at this
    have hcτ : 0 ≤ coeffP p τ := div_nonneg (Real.rpow_nonneg hτ.le _) hp0.le
    have e3 : coeffP p τ * (dist u₀ v ^ p - dist u v ^ p) ≤
        coeffP p a * (p * R ^ (p - 1)) * dist u u₀ := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left e2 hcτ).trans (mul_le_mul_of_nonneg_right
        (hc_le τ ⟨haτ', hτb'⟩) (mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hR0 _))
          dist_nonneg))
    have hη2 : η ≤ ε / 2 := min_le_left _ _
    simp only [F, h] at hF0 hvlt hxh ⊢
    nlinarith
  filter_upwards [hU, hL] with x hxU hxL
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end GradientFlows
