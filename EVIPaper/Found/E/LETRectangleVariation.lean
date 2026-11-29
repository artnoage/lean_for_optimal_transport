module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! codex. First variations of the logarithmic entropy–transport objective on
positive-mass Borel rectangles, including rectangles where a density vanishes. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem klFun_increment_le {s p h : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hh : 0 < h) :
    klFun (s + h) ≤ klFun s + h * Real.log (p + h) := by
  have hd : DifferentiableOn ℝ klFun (Ioo s (s + h)) := fun x hx ↦
    (hasDerivAt_klFun (hs.trans_lt hx.1).ne').differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope klFun (by linarith : s < s + h)
    continuous_klFun.continuousOn hd
  rw [deriv_klFun, add_sub_cancel_left, eq_div_iff hh.ne'] at he
  have hl := Real.log_le_log (hs.trans_lt hx.1) (hx.2.le.trans (by linarith : s + h ≤ p + h))
  nlinarith [mul_le_mul_of_nonneg_left hl hh.le]

variable {X : Type*} [MeasurableSpace X]

/-- Adding a constant density on a Borel set preserves finite entropy. The
one-sided bound remains valid when the original marginal density is zero. -/
theorem klDiv_add_restrict_increment {m μ : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {p : ℝ}
    (hbound : ∀ x ∈ S, (m.rnDeriv μ x).toReal ≤ p) (hfin : klDiv m μ ≠ ⊤)
    (h : ℝ≥0) (hh : 0 < h) :
    klDiv (m + h • μ.restrict S) μ ≠ ⊤ ∧
    (klDiv (m + h • μ.restrict S) μ).toReal ≤
      (klDiv m μ).toReal + μ.real S * (h * Real.log (p + h)) := by
  classical
  let n := m + h • μ.restrict S
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hfin
  have hn : n ≪ μ := hac.add_left ((Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self : μ.restrict S ≤ μ)).smul_left h)
  let k := fun (a : Measure X) (x : X) ↦ klFun (a.rnDeriv μ x).toReal
  let delta := S.indicator (fun _ : X ↦ (h : ℝ) * Real.log (p + h))
  have hi₀ : Integrable (k m) μ := (integrable_klFun_rnDeriv_iff hac).2 hi
  have hiΔ : Integrable delta μ := (integrable_const _).indicator hS
  have hle : ∀ᵐ x ∂μ, k n x ≤ k m x + delta x := by
    filter_upwards [Measure.rnDeriv_add m (h • μ.restrict S) μ,
      Measure.rnDeriv_smul_left (μ.restrict S) μ h, Measure.rnDeriv_restrict_self μ hS,
      Measure.rnDeriv_lt_top m μ] with x hx hs hr ht
    change klFun ((m + h • μ.restrict S).rnDeriv μ x).toReal ≤ _
    rw [hx, Pi.add_apply, hs, Pi.smul_apply, hr, ENNReal.smul_def]
    by_cases hxS : x ∈ S
    · simpa [k, delta, hxS, ENNReal.toReal_add ht.ne ENNReal.coe_ne_top] using
        klFun_increment_le ENNReal.toReal_nonneg (hbound x hxS) (show 0 < (h : ℝ) from hh)
    · simp [k, delta, hxS]
  have hi₁ : Integrable (k n) μ := (hi₀.add hiΔ).mono'
    ((measurable_klFun.comp (Measure.measurable_rnDeriv n μ).ennreal_toReal).aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), Pi.add_apply, k]
          using hle)
  refine ⟨klDiv_ne_top hn ((integrable_klFun_rnDeriv_iff hn).1 hi₁), ?_⟩
  have hb := integral_mono_ae hi₁ (hi₀.add hiΔ) hle
  simp only [Pi.add_apply, integral_add hi₀ hiΔ, delta, integral_indicator hS,
    setIntegral_const, smul_eq_mul] at hb
  simpa only [toReal_klDiv_eq_integral_klFun hn, toReal_klDiv_eq_integral_klFun hac, n, k]
    using hb

variable [PseudoMetricSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [SecondCountableTopology X] in
private theorem cost_le_of_dist_le {z : X × X} {r : ℝ}
    (hr : r < Real.pi / 2) (hz : dist z.1 z.2 ≤ r) :
    cost z ≤ ENNReal.ofReal (-2 * Real.log (Real.cos r)) := by
  rw [cost, ite_eq_left (hz.trans_lt hr)]
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [dist_nonneg (x := z.1) (y := z.2), Real.pi_pos], hr⟩
  apply ENNReal.ofReal_le_ofReal
  have hl := Real.log_le_log hc (Real.cos_le_cos_of_nonneg_of_le_pi
    (dist_nonneg : 0 ≤ dist z.1 z.2) (by linarith [Real.pi_pos]) hz)
  linarith

private theorem rectangle_firstVariation {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμ : 0 < (μ : Measure X) S) (hν : 0 < (ν : Measure X) T)
    {p q r : ℝ} (hr : r < Real.pi / 2)
    (hp : ∀ x ∈ S, ((γ.1 : Measure (X × X)).fst.rnDeriv μ x).toReal ≤ p)
    (hq : ∀ y ∈ T, ((γ.1 : Measure (X × X)).snd.rnDeriv ν y).toReal ≤ q)
    (hd : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r) (ε : ℝ≥0) (hε : 0 < ε) :
    0 ≤ Real.log (p + ε * (ν : Measure X).real T) +
      Real.log (q + ε * (μ : Measure X).real S) - 2 * Real.log (Real.cos r) := by
  let m := ((μ : Measure X) S).toNNReal
  let n := ((ν : Measure X) T).toNNReal
  have em : (m : ℝ≥0∞) = (μ : Measure X) S := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have en : (n : ℝ≥0∞) = (ν : Measure X) T := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hm : 0 < m := ENNReal.toNNReal_pos hμ.ne' (measure_ne_top _ _)
  have hn : 0 < n := ENNReal.toNNReal_pos hν.ne' (measure_ne_top _ _)
  let β := ((μ : Measure X).restrict S).prod ((ν : Measure X).restrict T)
  let π : FiniteMeasure (X × X) := ⟨(γ.1 : Measure (X × X)) + ε • β, inferInstance⟩
  have m₀ : (π : Measure (X × X)).fst =
      (γ.1 : Measure (X × X)).fst + (ε * n) • (μ : Measure X).restrict S := by
    change ((γ.1 : Measure (X × X)) + ε • β).fst = _
    rw [Measure.fst_add]
    congr 1
    ext U hU
    rw [Measure.fst_apply hU, Measure.smul_apply, ← prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.smul_apply]
    simp only [ENNReal.smul_def, ENNReal.coe_mul, en]
    ring
  have m₁ : (π : Measure (X × X)).snd =
      (γ.1 : Measure (X × X)).snd + (ε * m) • (ν : Measure X).restrict T := by
    change ((γ.1 : Measure (X × X)) + ε • β).snd = _
    rw [Measure.snd_add]
    congr 1
    ext U hU
    rw [Measure.snd_apply hU, Measure.smul_apply, ← univ_prod, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.smul_apply]
    simp only [ENNReal.smul_def, ENNReal.coe_mul, em]
    ring
  have hmass : β univ = (m : ℝ≥0∞) * n := by
    change (((μ : Measure X).restrict S).prod ((ν : Measure X).restrict T)) _ = _
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, em, en]
  let c := -2 * Real.log (Real.cos r)
  have hc : 0 ≤ c := mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos (Real.cos_nonneg_of_mem_Icc ⟨by
      obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hμ.ne'
      obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hν.ne'
      linarith [dist_nonneg (x := x) (y := y), hd x hx y hy, Real.pi_pos], hr.le⟩)
      (Real.cos_le_one _))
  have hβ : (∫⁻ z, cost z ∂β) ≤ ENNReal.ofReal c * ((m : ℝ≥0∞) * n) := by
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal c ∂β := by
        apply lintegral_mono_ae
        dsimp only [β]
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hS.prod hT)] with z hz
        exact cost_le_of_dist_le hr (hd z.1 hz.1 z.2 hz.2)
      _ = _ := by rw [lintegral_const, hmass]
  have hβf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)) hβ
  have hβr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)) hβ
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.coe_toReal] at hβr
  have hall := (minimizes_on_ordinaryPlans_iff γ).1 hmin
  have hg := objective_ne_top_of_minimizes hall
  obtain ⟨⟨hk₀, hk₁⟩, hcost⟩ := ENNReal.add_ne_top.mp hg |>.imp_left ENNReal.add_ne_top.mp
  obtain ⟨hf₀, h₀⟩ := klDiv_add_restrict_increment hS hp hk₀ (ε * n) (mul_pos hε hn)
  obtain ⟨hf₁, h₁⟩ := klDiv_add_restrict_increment hT hq hk₁ (ε * m) (mul_pos hε hm)
  have cmp := hall π
  change (_ + _ + _) ≤ (_ + _ + ∫⁻ z, cost z ∂((γ.1 : Measure (X × X)) + ε • β)) at cmp
  rw [m₀, m₁, lintegral_add_measure, lintegral_smul_measure, ENNReal.smul_def] at cmp
  have hεβ := ENNReal.mul_ne_top (a := (ε : ℝ≥0∞)) ENNReal.coe_ne_top hβf
  have cr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hf₀, hf₁⟩, ENNReal.add_ne_top.mpr ⟨hcost,hεβ⟩⟩) cmp
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hk₀,hk₁⟩) hcost, ENNReal.toReal_add hk₀ hk₁,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf₀,hf₁⟩) (ENNReal.add_ne_top.mpr ⟨hcost,hεβ⟩),
    ENNReal.toReal_add hf₀ hf₁, ENNReal.toReal_add hcost hεβ, ENNReal.toReal_mul,
    ENNReal.coe_toReal] at cr
  change (klDiv _ _).toReal ≤ _ + (m : ℝ) * _ at h₀
  change (klDiv _ _).toReal ≤ _ + (n : ℝ) * _ at h₁
  rw [sub_eq_add_neg, ← neg_mul]
  change 0 ≤ Real.log (p + (ε : ℝ) * n) + Real.log (q + (ε : ℝ) * m) + c
  simp only [NNReal.coe_mul] at h₀ h₁
  apply nonneg_of_mul_nonneg_right (a := (ε : ℝ) * m * n) _ (by exact_mod_cast mul_pos (mul_pos hε hm) hn)
  nlinarith only [cr, h₀, h₁, mul_le_mul_of_nonneg_left hβr (show 0 ≤ (ε : ℝ) from ε.2)]

/-- Any positive-mass rectangle on which the marginal densities of a minimizer
are bounded by `p,q` and all distances by `r < π/2` satisfies the dual product
bound. No lower bound on either density is required. -/
theorem cos_sq_le_mul_of_minimizes_on_rectangle {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμ : 0 < (μ : Measure X) S) (hν : 0 < (ν : Measure X) T)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r) (hr : r < Real.pi / 2)
    (hb₀ : ∀ x ∈ S, ((γ.1 : Measure (X × X)).fst.rnDeriv μ x).toReal ≤ p)
    (hb₁ : ∀ y ∈ T, ((γ.1 : Measure (X × X)).snd.rnDeriv ν y).toReal ≤ q)
    (hd : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r) :
    Real.cos r ^ 2 ≤ p * q := by
  let m := (μ : Measure X).real S
  let n := (ν : Measure X).real T
  let f := fun t : ℝ ↦ Real.log (p + t * n) + Real.log (q + t * m) - 2 * Real.log (Real.cos r)
  have h₀ : ContinuousAt f 0 := by
    dsimp only [f]
    fun_prop (disch := first | simpa using hp.ne' | simpa using hq.ne')
  have hz : 0 ≤ f 0 := by
    apply ge_of_tendsto (h₀.continuousWithinAt (s := Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact rectangle_firstVariation γ hmin hS hT hμ hν hr hb₀ hb₁ hd ⟨t, ht.le⟩ ht
  simp only [f, zero_mul, add_zero] at hz
  have hc := Real.cos_pos_of_mem_Ioo (by exact ⟨by linarith [Real.pi_pos], hr⟩ :
    r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
  apply (Real.log_le_log_iff (sq_pos_of_pos hc) (mul_pos hp hq)).mp
  rw [Real.log_pow, Real.log_mul hp.ne' hq.ne']
  norm_num
  linarith

end EVIPaper.LogEntropyTransport
