module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKGeodesicEnergy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# One-dimensional weighted HK characteristics

For 1/3 < q ≤ 1/2, the scalar curvature condition on a positive C²
weight yields convexity of its energy along a one-dimensional characteristic.
The explicit exponential threshold includes the upper endpoint.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal ContDiff

section Weighted1DScalar

/-- `[scalar]` **1D exponential weight threshold `a_*(q) = √((4 - 6 q)(3 q - 1)) / (1 - q)`**
for `q ∈ (1/3, 1/2]` (`E6.md` eq. `(2.1)`). -/
def weighted1DSharpRate (q : ℝ) : ℝ :=
  Real.sqrt ((4 - 6 * q) * (3 * q - 1)) / (1 - q)

/-- `[scalar]` For every `q ∈ (1/3, 1/2]`, `0 < weighted1DSharpRate q` and
`(1 - q)² * weighted1DSharpRate q ^ 2 = (4 - 6 q) * (3 q - 1)`. -/
theorem weighted1DSharpRate_pos_and_sq {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) :
    0 < weighted1DSharpRate q ∧
      (1 - q) ^ 2 * weighted1DSharpRate q ^ 2 = (4 - 6 * q) * (3 * q - 1) := by
  have h1q : 0 < 1 - q := by linarith
  have hprod : 0 < (4 - 6 * q) * (3 * q - 1) := mul_pos (by linarith) (by linarith)
  refine ⟨div_pos (Real.sqrt_pos.mpr hprod) h1q, ?_⟩
  unfold weighted1DSharpRate
  rw [div_pow, Real.sq_sqrt hprod.le]
  field_simp [h1q.ne']

/-- `[scalar]` At the endpoint `q = 1/2`, `weighted1DSharpRate (1 / 2) = √2`. -/
theorem weighted1DSharpRate_half : weighted1DSharpRate (1 / 2) = Real.sqrt 2 := by
  unfold weighted1DSharpRate
  have h1 : (4 - 6 * (1 / 2 : ℝ)) * (3 * (1 / 2 : ℝ) - 1) = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, div_div_eq_mul_div, div_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  field_simp [h2pos.ne']
  exact (Real.sq_sqrt zero_le_two).symm

/-- `[pointwise]` **Admissible `C²` 1D weight for `negPow q`** (`E6.md` Theorem 2.1):
`w ∈ C²(ℝ)` is strictly positive and integrable on `ℝ`, and its power `h = w ^ β`
(`β = (1 - q)/(3 q - 1)`) satisfies `h'' ≤ κ * h` with `κ = (4 - 6 q)/(3 q - 1)`. -/
structure AdmissibleWeight1D (q : ℝ) (w : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 w
  pos : ∀ x : ℝ, 0 < w x
  integrable : Integrable w volume
  secondDeriv_le : ∀ x : ℝ,
    deriv (deriv (fun y : ℝ ↦ w y ^ ((1 - q) / (3 * q - 1)))) x ≤
      ((4 - 6 * q) / (3 * q - 1)) * w x ^ ((1 - q) / (3 * q - 1))

/-- `[pointwise]` **Log-potential form of `AdmissibleWeight1D` (`E6.md` eq. `(2.2)`).**
For `q > 1/3` and `W ∈ C²(ℝ)` with `exp (-W) ∈ L¹(ℝ)`, the pointwise inequality
`(1 - q)² (W')² ≤ (4 - 6 q + (1 - q) W'')(3 q - 1)` implies `AdmissibleWeight1D q (exp ∘ (-W))`. -/
theorem admissibleWeight1D_of_potential {q : ℝ} (hqlo : 1 / 3 < q) {W : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hint : Integrable (fun x : ℝ ↦ Real.exp (-W x)) volume)
    (hineq : ∀ x : ℝ,
      (1 - q) ^ 2 * deriv W x ^ 2 ≤
        (4 - 6 * q + (1 - q) * deriv (deriv W) x) * (3 * q - 1)) :
    AdmissibleWeight1D q (fun x : ℝ ↦ Real.exp (-W x)) := by
  have h3q : 0 < 3 * q - 1 := by linarith
  let β : ℝ := (1 - q) / (3 * q - 1)
  have hcd_w : ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (-W x)) :=
    Real.contDiff_exp.comp hW.neg
  have hpow_eq : (fun y : ℝ ↦ Real.exp (-W y) ^ β) = fun y : ℝ ↦ Real.exp (-(β * W y)) := by
    ext y
    rw [← Real.exp_mul]
    congr 1
    ring
  have hW1 : ∀ x : ℝ, HasDerivAt W (deriv W x) x :=
    fun x ↦ (hW.differentiable (by decide) x).hasDerivAt
  have hW2 : ∀ x : ℝ, HasDerivAt (deriv W) (deriv (deriv W) x) x :=
    fun x ↦ ((hW.contDiffAt.derivWithin (m := 1) (by decide)).differentiableAt
      one_ne_zero).hasDerivAt
  have hh1 : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-(β * W y)))
        (-(β * deriv W x) * Real.exp (-(β * W x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -(β * W y)) (-(β * deriv W x)) x :=
      ((hW1 x).const_mul β).neg
    simpa [mul_comm] using h1.exp
  have hderiv_h : deriv (fun y : ℝ ↦ Real.exp (-(β * W y))) =
      fun y : ℝ ↦ -(β * deriv W y) * Real.exp (-(β * W y)) := by
    ext x
    exact (hh1 x).deriv
  refine ⟨hcd_w, fun _ ↦ Real.exp_pos _, hint, fun x ↦ ?_⟩
  rw [hpow_eq, hderiv_h]
  have h2 : HasDerivAt (fun y : ℝ ↦ -(β * deriv W y) * Real.exp (-(β * W y)))
      ((β ^ 2 * deriv W x ^ 2 - β * deriv (deriv W) x) * Real.exp (-(β * W x))) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ -(β * deriv W y)) (-(β * deriv (deriv W) x)) x :=
      ((hW2 x).const_mul β).neg
    exact (ha.mul (hh1 x)).congr_deriv (by ring)
  rw [h2.deriv, show Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) = Real.exp (-(β * W x)) from
    congrFun hpow_eq x]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hmul : (β ^ 2 * deriv W x ^ 2 - β * deriv (deriv W) x) * (3 * q - 1) ^ 2 ≤
      ((4 - 6 * q) / (3 * q - 1)) * (3 * q - 1) ^ 2 := by
    have hL : (β ^ 2 * deriv W x ^ 2 - β * deriv (deriv W) x) * (3 * q - 1) ^ 2 =
        (1 - q) ^ 2 * deriv W x ^ 2 - (1 - q) * deriv (deriv W) x * (3 * q - 1) := by
      have h1 : β * (3 * q - 1) = 1 - q := div_mul_cancel₀ _ h3q.ne'
      calc
        (β ^ 2 * deriv W x ^ 2 - β * deriv (deriv W) x) * (3 * q - 1) ^ 2
            = (β * (3 * q - 1)) ^ 2 * deriv W x ^ 2 -
                (β * (3 * q - 1)) * deriv (deriv W) x * (3 * q - 1) := by ring
        _ = (1 - q) ^ 2 * deriv W x ^ 2 - (1 - q) * deriv (deriv W) x * (3 * q - 1) := by rw [h1]
    have hR : ((4 - 6 * q) / (3 * q - 1)) * (3 * q - 1) ^ 2 = (4 - 6 * q) * (3 * q - 1) := by
      field_simp [h3q.ne']
    rw [hL, hR]
    linarith [hineq x]
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos h3q)

/-- `[pointwise]` Integrability of `x ↦ exp (-a * |x|)` on `ℝ` for every `a > 0`. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Iic 0) volume := by
    have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Iio 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (s := Ioi 0) (f := fun x : ℝ ↦ Real.exp (-a * |x|))).mpr hpos
      rw [hpre] at hcomp
      simpa [Function.comp_def, abs_neg] using hcomp
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion : (Iic (0 : ℝ)) ∪ Ioi 0 = Set.univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

/-- `[pointwise]` **Smooth hyperbolic weight `w_ε(x) = exp (-a √(ε² + x²))` is admissible**
for every `q ∈ (1/3, 1/2]`, `0 < a ≤ weighted1DSharpRate q`, and `ε > 0`. In particular `ε = 1`
recovers the canonical `expWeightMeasure a` of Theorem 1.3. -/
theorem admissibleWeight1D_smoothSqrt {q a ε : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (ha0 : 0 < a) (ha : a ≤ weighted1DSharpRate q) (hε : 0 < ε) :
    AdmissibleWeight1D q (fun x : ℝ ↦ Real.exp (-a * Real.sqrt (ε ^ 2 + x ^ 2))) := by
  let W : ℝ → ℝ := fun x ↦ a * Real.sqrt (ε ^ 2 + x ^ 2)
  have hpos_rad (x : ℝ) : 0 < ε ^ 2 + x ^ 2 := by positivity
  have hsq_pos (x : ℝ) : 0 < Real.sqrt (ε ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (hpos_rad x)
  have hW_cd : ContDiff ℝ 2 W := by
    have hrad : ContDiff ℝ 2 (fun x : ℝ ↦ ε ^ 2 + x ^ 2) :=
      contDiff_const.add (contDiff_id.pow 2)
    refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
    exact (Real.contDiffAt_sqrt (hpos_rad x).ne').comp x (hrad.contDiffAt)
  have hW1 : ∀ x : ℝ, HasDerivAt W (a * x / Real.sqrt (ε ^ 2 + x ^ 2)) x := by
    intro x
    have hr : HasDerivAt (fun y : ℝ ↦ ε ^ 2 + y ^ 2) (2 * x) x :=
      (((hasDerivAt_id' x).pow 2).const_add (ε ^ 2)).congr_deriv (by simp)
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (ε ^ 2 + y ^ 2))
        (2 * x / (2 * Real.sqrt (ε ^ 2 + x ^ 2))) x := hr.sqrt (hpos_rad x).ne'
    exact (hs.const_mul a).congr_deriv (by
      have hne := (hsq_pos x).ne'
      field_simp [hne])
  have hW_deriv : deriv W = fun x : ℝ ↦ a * x / Real.sqrt (ε ^ 2 + x ^ 2) :=
    funext fun x ↦ (hW1 x).deriv
  have hW2 : ∀ x : ℝ, HasDerivAt (deriv W) (a * ε ^ 2 / Real.sqrt (ε ^ 2 + x ^ 2) ^ 3) x := by
    intro x
    rw [hW_deriv]
    have hnum : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hr : HasDerivAt (fun y : ℝ ↦ ε ^ 2 + y ^ 2) (2 * x) x :=
      (((hasDerivAt_id' x).pow 2).const_add (ε ^ 2)).congr_deriv (by simp)
    have hden : HasDerivAt (fun y : ℝ ↦ Real.sqrt (ε ^ 2 + y ^ 2))
        (x / Real.sqrt (ε ^ 2 + x ^ 2)) x := by
      refine (hr.sqrt (hpos_rad x).ne').congr_deriv ?_
      have hne := (hsq_pos x).ne'
      field_simp [hne]
    refine (hnum.div hden (hsq_pos x).ne').congr_deriv ?_
    have hne := (hsq_pos x).ne'
    have hsq := Real.sq_sqrt (hpos_rad x).le
    field_simp [hne]
    nlinarith [hsq]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-W x)) volume := by
    refine (integrable_exp_neg_mul_abs ha0).mono'
      (Real.continuous_exp.comp hW_cd.continuous.neg).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have habs : |x| ≤ Real.sqrt (ε ^ 2 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    dsimp only [W]
    nlinarith
  have hstar := (weighted1DSharpRate_pos_and_sq hqlo hqhi).2
  have hres := admissibleWeight1D_of_potential hqlo hW_cd hint fun x ↦ ?_
  · simpa only [W, neg_mul] using hres
  · rw [(hW1 x).deriv, (hW2 x).deriv]
    have h3q : 0 < 3 * q - 1 := by linarith
    have h1q : 0 < 1 - q := by linarith
    have hWpp_nn : 0 ≤ a * ε ^ 2 / Real.sqrt (ε ^ 2 + x ^ 2) ^ 3 := by positivity
    have hsq : Real.sqrt (ε ^ 2 + x ^ 2) ^ 2 = ε ^ 2 + x ^ 2 := Real.sq_sqrt (hpos_rad x).le
    have hWp_le : (a * x / Real.sqrt (ε ^ 2 + x ^ 2)) ^ 2 ≤ a ^ 2 := by
      rw [div_pow, hsq, div_le_iff₀ (hpos_rad x)]
      nlinarith [sq_nonneg a, sq_nonneg ε]
    have ha_sq : a ^ 2 ≤ weighted1DSharpRate q ^ 2 :=
      pow_le_pow_left₀ ha0.le ha 2
    have h1 : (1 - q) ^ 2 * (a * x / Real.sqrt (ε ^ 2 + x ^ 2)) ^ 2 ≤ (4 - 6 * q) * (3 * q - 1) := by
      calc
        (1 - q) ^ 2 * (a * x / Real.sqrt (ε ^ 2 + x ^ 2)) ^ 2
            ≤ (1 - q) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hWp_le (sq_nonneg _)
        _ ≤ (1 - q) ^ 2 * weighted1DSharpRate q ^ 2 :=
            mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
        _ = (4 - 6 * q) * (3 * q - 1) := hstar
    nlinarith [mul_nonneg (mul_nonneg h1q.le hWpp_nn) h3q.le]

/-- Convexity on an open convex interval from explicit first and second `HasDerivAt` functions. -/
private theorem convexOn_of_hasDerivAt_second_nonneg {I : Set ℝ} (hIo : IsOpen I)
    (hIc : Convex ℝ I) {f f' f'' : ℝ → ℝ}
    (hf' : ∀ r ∈ I, HasDerivAt f (f' r) r)
    (hf'' : ∀ r ∈ I, HasDerivAt f' (f'' r) r)
    (hnn : ∀ r ∈ I, 0 ≤ f'' r) : ConvexOn ℝ I f := by
  have hdiff : DifferentiableOn ℝ f I := fun r hr ↦ (hf' r hr).differentiableAt.differentiableWithinAt
  have heq : EqOn (deriv f) f' I := fun r hr ↦ (hf' r hr).deriv
  have hderiv2 : ∀ r ∈ I, HasDerivAt (deriv f) (f'' r) r := fun r hr ↦
    (hf'' r hr).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hIo.mem_nhds hr))
  refine convexOn_of_deriv2_nonneg hIc hdiff.continuousOn ?_ ?_ ?_
  · rwa [hIo.interior_eq]
  · rw [hIo.interior_eq]
    exact fun r hr ↦ (hderiv2 r hr).differentiableAt.differentiableWithinAt
  · rw [hIo.interior_eq]
    intro r hr
    change 0 ≤ deriv (deriv f) r
    rw [(hderiv2 r hr).deriv]
    exact hnn r hr

/-- On `E = ℝ`, `radialArctan y = Real.arctan y`. -/
private theorem radialArctan_real (y : ℝ) : radialArctan y = Real.arctan y := by
  have h := radialArctan_real_smul (1 : ℝ) y
  simp only [one_mul, Real.norm_eq_abs, smul_eq_mul] at h
  rw [h]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy, Real.arctan_neg]
    have hne : y ≠ 0 := hy.ne
    field_simp [hne]
  · simp
  · rw [abs_of_pos hy]
    have hne : y ≠ 0 := hy.ne'
    field_simp [hne]

/-- `[pointwise]` **Exact 1D Hopf–Lax characteristic ODEs.**
Whenever `hopfLaxCharFactor (r - s) a > 0` on `Ioo 0 1`, the 1D characteristic
`X r = hopfLaxCharTarget (r - s) a p x` and growth `g r = hopfLaxCharGrowth (r - s) a p` satisfy
`g'(r) = (2 a F(r) + (r - s) p²) / g(r)`, `g''(r) = p² / g(r)³`, `X'(r) = p / g(r)²`, and
`X''(r) = -2 (g'(r) / g(r)) X'(r)` throughout `Ioo 0 1`. -/
theorem hopfLaxChar1D_ode {s a p x : ℝ}
    (hFpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < hopfLaxCharFactor (r - s) a) :
    let X : ℝ → ℝ := fun r ↦ hopfLaxCharTarget (r - s) a p x
    let g : ℝ → ℝ := fun r ↦ hopfLaxCharGrowth (r - s) a p
    let g' : ℝ → ℝ := fun r ↦ (2 * a * hopfLaxCharFactor (r - s) a + (r - s) * p ^ 2) / g r
    ∀ r ∈ Ioo (0 : ℝ) 1,
      0 < g r ∧
      HasDerivAt g (g' r) r ∧
      HasDerivAt g' (p ^ 2 / g r ^ 3) r ∧
      HasDerivAt X (p / g r ^ 2) r ∧
      HasDerivAt (fun t ↦ p / g t ^ 2) (-2 * (g' r / g r) * (p / g r ^ 2)) r := by
  intro X g g' r hr
  have hFr : 0 < hopfLaxCharFactor (r - s) a := hFpos r hr
  have hgr : 0 < g r := hopfLaxCharGrowth_pos p hFr
  have hgsq : g r ^ 2 = hopfLaxCharFactor (r - s) a ^ 2 + (r - s) ^ 2 * p ^ 2 := by
    have h := hopfLaxCharGrowth_sq (r - s) a p
    simpa [g, Real.norm_eq_abs, sq_abs] using h
  have hrad_pos : 0 < hopfLaxCharFactor (r - s) a ^ 2 + (r - s) ^ 2 * p ^ 2 := by positivity
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ hopfLaxCharFactor (t - s) a) (2 * a) r := by
    unfold hopfLaxCharFactor
    have h1 := ((hasDerivAt_id' r).sub_const s).const_mul (2 : ℝ) |>.mul_const a |>.const_add (1 : ℝ)
    exact h1.congr_deriv (by ring)
  have hrad_deriv :
      HasDerivAt (fun t : ℝ ↦ hopfLaxCharFactor (t - s) a ^ 2 + (t - s) ^ 2 * p ^ 2)
        (4 * a * hopfLaxCharFactor (r - s) a + 2 * (r - s) * p ^ 2) r := by
    have h1 := hF_deriv.pow 2
    have h2 := (((hasDerivAt_id' r).sub_const s).pow 2).mul_const (p ^ 2)
    refine (h1.add h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hg_eq : g = fun t : ℝ ↦ Real.sqrt (hopfLaxCharFactor (t - s) a ^ 2 + (t - s) ^ 2 * p ^ 2) := by
    ext t
    simp [g, hopfLaxCharGrowth, Real.norm_eq_abs, sq_abs]
  have hg_deriv : HasDerivAt g (g' r) r := by
    rw [hg_eq]
    refine (hrad_deriv.sqrt hrad_pos.ne').congr_deriv ?_
    have hgr' : Real.sqrt (hopfLaxCharFactor (r - s) a ^ 2 + (r - s) ^ 2 * p ^ 2) = g r := by
      rw [hg_eq]
    rw [hgr']
    dsimp only [g']
    field_simp [hgr.ne']
    ring
  have hg'_deriv : HasDerivAt g' (p ^ 2 / g r ^ 3) r := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * a * hopfLaxCharFactor (t - s) a + (t - s) * p ^ 2)
        (4 * a ^ 2 + p ^ 2) r := by
      have h1 := hF_deriv.const_mul (2 * a)
      have h2 := ((hasDerivAt_id' r).sub_const s).mul_const (p ^ 2)
      exact (h1.add h2).congr_deriv (by ring)
    refine (hnum.div hg_deriv hgr.ne').congr_deriv ?_
    dsimp only [g']
    have hFdef : hopfLaxCharFactor (r - s) a = 1 + 2 * (r - s) * a := rfl
    field_simp [hgr.ne']
    rw [hgsq, hFdef]
    ring
  have hX_eq : X = fun t : ℝ ↦ x + Real.arctan ((t - s) * p / hopfLaxCharFactor (t - s) a) := by
    ext t
    simp only [X, hopfLaxCharTarget, smul_eq_mul, radialArctan_real, div_mul_eq_mul_div]
  have hX_deriv : HasDerivAt X (p / g r ^ 2) r := by
    rw [hX_eq]
    have hθ : HasDerivAt (fun t : ℝ ↦ (t - s) * p / hopfLaxCharFactor (t - s) a)
        (p / hopfLaxCharFactor (r - s) a ^ 2) r := by
      have hnum := ((hasDerivAt_id' r).sub_const s).mul_const p
      refine (hnum.div hF_deriv hFr.ne').congr_deriv ?_
      have hFdef : hopfLaxCharFactor (r - s) a = 1 + 2 * (r - s) * a := rfl
      field_simp [hFr.ne']
      rw [hFdef]
      ring
    have hatan := (Real.hasDerivAt_arctan _).comp r hθ
    refine (hatan.const_add x).congr_deriv ?_
    field_simp [hFr.ne', hgr.ne']
    rw [hgsq]
  have hX'_deriv : HasDerivAt (fun t ↦ p / g t ^ 2) (-2 * (g' r / g r) * (p / g r ^ 2)) r := by
    have hden : HasDerivAt (fun t ↦ g t ^ 2) (2 * g r * g' r) r := by
      refine (hg_deriv.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    refine ((hasDerivAt_const r p).div hden (pow_ne_zero 2 hgr.ne')).congr_deriv ?_
    field_simp [hgr.ne']
    ring
  exact ⟨hgr, hg_deriv, hg'_deriv, hX_deriv, hX'_deriv⟩

/-- `[pointwise]` **Weighted 1D Hopf–Lax characteristic integrand convexity.**
For `q ∈ (1/3, 1/2]`, `AdmissibleWeight1D q w`, `c > 0`, and any starting point
`x ∈ hopfLaxRationalDifferentiabilitySet volume s u v`, the weighted characteristic integrand
`r ↦ -(w (X r) * δ r) ^ (1 - q) * (c * g r ^ 2) ^ q` is convex on `Ioo 0 1`. -/
theorem convexOn_hopfLaxCharacteristic_weightedNegPow
    {q s c : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (hs : 0 < s) (hs' : s < 1) (hc : 0 < c)
    {w : ℝ → ℝ} (hw : AdmissibleWeight1D q w)
    {u v : ℝ → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : ℝ} (hx : x ∈ hopfLaxRationalDifferentiabilitySet volume s u v) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r ↦
      -((w (hopfLaxCharacteristicMap s r u x) * hopfLaxCharacteristicJacobian s r u v x) ^ (1 - q) *
        (c * hopfLaxCharacteristicGrowth s r u x ^ 2) ^ q)) := by
  have h1q : 0 < 1 - q := by linarith
  have h3q : 0 < 3 * q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  let β : ℝ := (1 - q) / (3 * q - 1)
  let κ : ℝ := (4 - 6 * q) / (3 * q - 1)
  let h : ℝ → ℝ := fun y ↦ w y ^ β
  let X : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicMap s r u x
  let g : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
  let δ : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
  let A : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicRho s r u v x
  let B : ℝ → ℝ := fun r ↦ h (X r) * g r
  let Φ : ℝ → ℝ := fun r ↦ A r ^ (1 - q) * B r ^ (3 * q - 1)
  have hFpos : ∀ r ∈ Ioo (0 : ℝ) 1,
      0 < hopfLaxCharFactor (r - s) (forwardHopfLax s u x).toReal :=
    fun r hr ↦ hopfLaxCharFactor_forward_pos hs hs' hr.1 hr.2 hu x
  have hode := hopfLaxChar1D_ode (p := hopfLaxContactGradient s u x) (x := x) hFpos
  set p : ℝ := hopfLaxContactGradient s u x
  set a : ℝ := (forwardHopfLax s u x).toReal
  let g' : ℝ → ℝ := fun r ↦ (2 * a * hopfLaxCharFactor (r - s) a + (r - s) * p ^ 2) / g r
  have hh_cd : ContDiff ℝ 2 h := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    exact (Real.contDiffAt_rpow_const (Or.inl (hw.pos y).ne')).comp y (hw.contDiff.contDiffAt)
  have hh1 : ∀ y : ℝ, HasDerivAt h (deriv h y) y :=
    fun y ↦ (hh_cd.differentiable (by decide) y).hasDerivAt
  have hh2 : ∀ y : ℝ, HasDerivAt (deriv h) (deriv (deriv h) y) y :=
    fun y ↦ ((hh_cd.contDiffAt.derivWithin (m := 1) (by decide)).differentiableAt
      one_ne_zero).hasDerivAt
  have hA_cd : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 A r := fun r hr ↦
    (contDiffAt_hopfLaxCharacteristicRho hs hs' hr.1 hr.2 hu huv hx.1).of_le (by simp)
  have hA_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < A r := fun r hr ↦
    hopfLaxCharacteristicRho_pos hs hs' hr.1 hr.2 hu huv hx.1
  have hB_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < B r := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos (hw.pos (X r)) β) (hode r hr).1
  have hA1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt A (deriv A r) r := fun r hr ↦
    ((hA_cd r hr).differentiableAt (by decide)).hasDerivAt
  have hA2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv A) (deriv (deriv A) r) r := fun r hr ↦
    (((hA_cd r hr).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  let B' : ℝ → ℝ := fun r ↦ deriv h (X r) * (p / g r ^ 2) * g r + h (X r) * g' r
  let B'' : ℝ → ℝ := fun r ↦ (deriv (deriv h) (X r) + h (X r)) * (p / g r ^ 2) ^ 2 * g r
  have hB1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt B (B' r) r := by
    intro r hr
    obtain ⟨_, hg1, _, hX1, _⟩ := hode r hr
    have hcomp : HasDerivAt (fun t ↦ h (X t)) (deriv h (X r) * (p / g r ^ 2)) r :=
      (hh1 (X r)).comp r hX1
    exact (hcomp.mul hg1).congr_deriv (by
      dsimp only [B', g', g, hopfLaxCharacteristicGrowth])
  have hB2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt B' (B'' r) r := by
    intro r hr
    obtain ⟨hgr, hg1, hg2, hX1, hX2⟩ := hode r hr
    have h1 : HasDerivAt (fun t ↦ deriv h (X t)) (deriv (deriv h) (X r) * (p / g r ^ 2)) r :=
      (hh2 (X r)).comp r hX1
    have h2 : HasDerivAt (fun t ↦ h (X t)) (deriv h (X r) * (p / g r ^ 2)) r :=
      (hh1 (X r)).comp r hX1
    have ht1 : HasDerivAt (fun t ↦ deriv h (X t) * (p / g t ^ 2) * g t)
        ((deriv (deriv h) (X r) * (p / g r ^ 2) * (p / g r ^ 2)
          + deriv h (X r) * (-2 * (g' r / g r) * (p / g r ^ 2))) * g r
          + deriv h (X r) * (p / g r ^ 2) * g' r) r :=
      (h1.mul hX2).mul hg1
    have ht2 : HasDerivAt (fun t ↦ h (X t) * g' t)
        (deriv h (X r) * (p / g r ^ 2) * g' r + h (X r) * (p ^ 2 / g r ^ 3)) r :=
      h2.mul hg2
    refine (ht1.add ht2).congr_deriv ?_
    dsimp only [B'']
    field_simp [hgr.ne']
    ring
  let L : ℝ → ℝ := fun r ↦ (1 - q) * (deriv A r / A r) + (3 * q - 1) * (B' r / B r)
  let L' : ℝ → ℝ := fun r ↦
    (1 - q) * (deriv (deriv A) r / A r - (deriv A r / A r) ^ 2) +
    (3 * q - 1) * (B'' r / B r - (B' r / B r) ^ 2)
  have hΦ1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ r * L r) r := by
    intro r hr
    have hAp := hA_pos r hr
    have hBp := hB_pos r hr
    have h1 : HasDerivAt (fun t ↦ A t ^ (1 - q)) ((1 - q) * A r ^ (1 - q - 1) * deriv A r) r :=
      ((hA1 r hr).rpow_const (Or.inl hAp.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ B t ^ (3 * q - 1)) ((3 * q - 1) * B r ^ (3 * q - 1 - 1) * B' r) r :=
      ((hB1 r hr).rpow_const (Or.inl hBp.ne')).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Φ, L]
    have hA_sub : A r ^ (1 - q - 1) = A r ^ (1 - q) / A r := Real.rpow_sub_one hAp.ne' (1 - q)
    have hB_sub : B r ^ (3 * q - 1 - 1) = B r ^ (3 * q - 1) / B r := Real.rpow_sub_one hBp.ne' (3 * q - 1)
    rw [hA_sub, hB_sub]
    field_simp [hAp.ne', hBp.ne']
  have hL1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt L (L' r) r := by
    intro r hr
    have hAp := hA_pos r hr
    have hBp := hB_pos r hr
    have h1 := ((hA2 r hr).div (hA1 r hr) hAp.ne').const_mul (1 - q)
    have h2 := ((hB2 r hr).div (hB1 r hr) hBp.ne').const_mul (3 * q - 1)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [L']
    field_simp [hAp.ne', hBp.ne']
  have hΦ2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ Φ t * L t) (Φ r * (L r ^ 2 + L' r)) r := by
    intro r hr
    exact ((hΦ1 r hr).mul (hL1 r hr)).congr_deriv (by ring)
  have hconv_Φ : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun r ↦ -(c ^ q * Φ r)) := by
    refine convexOn_of_hasDerivAt_second_nonneg isOpen_Ioo (convex_Ioo 0 1)
      (f' := fun r ↦ -(c ^ q * (Φ r * L r)))
      (f'' := fun r ↦ -(c ^ q * (Φ r * (L r ^ 2 + L' r))))
      (fun r hr ↦ ((hΦ1 r hr).const_mul (c ^ q)).neg)
      (fun r hr ↦ ((hΦ2 r hr).const_mul (c ^ q)).neg) ?_
    intro r hr
    have hΦp : 0 < Φ r := mul_pos (Real.rpow_pos_of_pos (hA_pos r hr) _)
      (Real.rpow_pos_of_pos (hB_pos r hr) _)
    have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
    refine neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hcq.le
      (mul_nonpos_of_nonneg_of_nonpos hΦp.le ?_))
    obtain ⟨hgr, hg1, hg2, _, _⟩ := hode r hr
    have hG_eq : deriv (deriv g) r / g r = p ^ 2 / g r ^ 4 := by
      have hg'_eq : EqOn (deriv g) g' (Ioo (0 : ℝ) 1) := fun t ht ↦ (hode t ht).2.1.deriv
      have hg2' : HasDerivAt (deriv g) (p ^ 2 / g r ^ 3) r :=
        hg2.congr_of_eventuallyEq (hg'_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr))
      rw [hg2'.deriv]
      field_simp [hgr.ne']
    have hcurv := hopfLaxCharacteristic_curvature (μ := volume) hs hs' hu huv
      (by simp) hx hr.1 hr.2
    have hA_curv : deriv (deriv A) r / A r = -3 * (p ^ 2 / g r ^ 4) := by
      have h1 := hcurv.2.2 (Module.finrank_self ℝ)
      simpa only [A, g, hG_eq] using h1
    have hB_curv : B'' r / B r ≤ (κ + 1) * (p ^ 2 / g r ^ 4) := by
      have hhp : 0 < h (X r) := Real.rpow_pos_of_pos (hw.pos (X r)) β
      have hBp := hB_pos r hr
      have h1 : B'' r / B r = (deriv (deriv h) (X r) + h (X r)) / h (X r) * (p ^ 2 / g r ^ 4) := by
        dsimp only [B'', B]
        field_simp [hgr.ne', hhp.ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hhp]
      have hle := hw.secondDeriv_le (X r)
      dsimp only [h, β, κ] at hle ⊢
      linarith
    have hquad :
        L r ^ 2 - (1 - q) * (deriv A r / A r) ^ 2 - (3 * q - 1) * (B' r / B r) ^ 2 ≤ 0 := by
      set α : ℝ := deriv A r / A r
      set β' : ℝ := B' r / B r
      have hid :
          ((1 - q) * α + (3 * q - 1) * β') ^ 2 - (1 - q) * α ^ 2 - (3 * q - 1) * β' ^ 2 =
            (2 * q - 1) * ((1 - q) * α ^ 2 + (3 * q - 1) * β' ^ 2) -
              (1 - q) * (3 * q - 1) * (α - β') ^ 2 := by ring
      dsimp only [L]
      rw [hid]
      have ht1 : (2 * q - 1) * ((1 - q) * α ^ 2 + (3 * q - 1) * β' ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have ht2 : 0 ≤ (1 - q) * (3 * q - 1) * (α - β') ^ 2 := by positivity
      linarith
    have hcurv_sum : (1 - q) * (deriv (deriv A) r / A r) + (3 * q - 1) * (B'' r / B r) ≤ 0 := by
      have hκ1 : (3 * q - 1) * (κ + 1) = 3 * (1 - q) := by
        dsimp only [κ]
        field_simp [h3q.ne']
        ring
      have h2 := mul_le_mul_of_nonneg_left hB_curv h3q.le
      rw [← mul_assoc, hκ1] at h2
      rw [hA_curv]
      linarith
    have hsplit : L r ^ 2 + L' r =
        (L r ^ 2 - (1 - q) * (deriv A r / A r) ^ 2 - (3 * q - 1) * (B' r / B r) ^ 2) +
          ((1 - q) * (deriv (deriv A) r / A r) + (3 * q - 1) * (B'' r / B r)) := by
      dsimp only [L']
      ring
    linarith
  refine hconv_Φ.congr fun r hr ↦ ?_
  have hgr : 0 < g r := (hode r hr).1
  have hδr : 0 < δ r := hopfLaxCharacteristicJacobian_pos hs hs' hr.1 hr.2 hu huv hx.1
  have hwr : 0 < w (X r) := hw.pos (X r)
  have hAr_eq : A r = g r * δ r := by
    simp only [A, g, δ, hopfLaxCharacteristicRho, Module.finrank_self, Nat.cast_one,
      div_one, Real.rpow_one]
  dsimp only [Φ, B, h]
  rw [hAr_eq, Real.mul_rpow hgr.le hδr.le,
    Real.mul_rpow (Real.rpow_nonneg hwr.le β) hgr.le,
    ← Real.rpow_mul hwr.le,
    show β * (3 * q - 1) = 1 - q by dsimp only [β]; exact div_mul_cancel₀ _ h3q.ne',
    Real.mul_rpow hwr.le hδr.le,
    Real.mul_rpow hc.le (sq_nonneg (g r)),
    ← Real.rpow_natCast_mul hgr.le]
  have hgr_pow : g r ^ (1 - q) * g r ^ (3 * q - 1) = g r ^ ((2 : ℕ) * q) := by
    rw [← Real.rpow_add hgr]
    congr 1
    push_cast
    ring
  calc
    -(c ^ q * (g r ^ (1 - q) * δ r ^ (1 - q) * (w (X r) ^ (1 - q) * g r ^ (3 * q - 1))))
        = -(w (X r) ^ (1 - q) * δ r ^ (1 - q) * (c ^ q * (g r ^ (1 - q) * g r ^ (3 * q - 1)))) := by
          ring
    _ = -(w (X r) ^ (1 - q) * δ r ^ (1 - q) * (c ^ q * g r ^ ((2 : ℕ) * q))) := by
          rw [hgr_pow]

end Weighted1DScalar

end EVIPaper.E6
