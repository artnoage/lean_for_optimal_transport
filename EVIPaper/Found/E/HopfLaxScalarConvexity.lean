module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicCurvature
public import EVIPaper.Found.R.LMSCurvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Scalar energy convexity along interior Hopf–Lax characteristics

codex. The normalized bounds (5.12) imply the scalar hypothesis (7.3)
in LMS23 Proposition 7.1. Both normalized accelerations are invariant under
the common positive scaling used in the characteristic energy integrand.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

private theorem sufficientCurvature_of_characteristicCurvature {d : ℕ} (hd : 1 ≤ d)
    {G R : ℝ} (h : 0 ≤ G ∧ R ≤ (1 - 4 / (d : ℝ)) * G ∧ (d = 1 → R = -3 * G)) :
    0 ≤ G ∧ (if d = 1 then R = (1 - 4 / (d : ℝ) ^ 2) * G
      else R ≤ (1 - 4 / (d : ℝ) ^ 2) * G) := by
  refine ⟨h.1, ?_⟩
  split_ifs with hdim
  · rw [h.2.2 hdim, hdim]
    norm_num
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos : 0 < (d : ℝ) := zero_lt_one.trans_le hd'
    apply h.2.1.trans
    apply mul_le_mul_of_nonneg_right _ h.1
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by norm_num) hdpos
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd') hdpos.le])

/-- The stronger curvature inequality in (5.12) implies convexity of the real-valued scalar
energy along a positive pair of twice continuously differentiable curves. The result also
applies after multiplying both curves by any fixed positive scalar. -/
theorem convexOn_scaled_curve_of_characteristicCurvature {d : ℕ} {lam : ℝ} {F : ℝ → ℝ}
    (hd : 1 ≤ d) (hLMS : Sec2.LMSCondition d lam F) {I : Set ℝ}
    (ho : IsOpen I) (hc : Convex ℝ I) {ρ γ : ℝ → ℝ}
    (hρ : ∀ t ∈ I, ContDiffAt ℝ 2 ρ t) (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 γ t)
    (hpos : ∀ t ∈ I, 0 < ρ t ∧ 0 < γ t)
    (hcurv : ∀ t ∈ I, 0 ≤ deriv (deriv γ) t / γ t ∧
      deriv (deriv ρ) t / ρ t ≤ (1 - 4 / (d : ℝ)) * (deriv (deriv γ) t / γ t) ∧
      (d = 1 → deriv (deriv ρ) t / ρ t = -3 * (deriv (deriv γ) t / γ t)))
    {c : ℝ} (hscale : 0 < c) :
    ConvexOn ℝ I (fun t ↦ Sec2.Nfun d lam F (c * ρ t, c * γ t)) := by
  apply Sec2.LMSCurvature.convexOn_curve hd hLMS ho hc
    (v := fun t ↦ c * deriv ρ t) (w := fun t ↦ c * deriv γ t)
    (A := fun t ↦ c * deriv (deriv ρ) t) (B := fun t ↦ c * deriv (deriv γ) t)
  · exact fun t ht ↦ ⟨mul_pos hscale (hpos t ht).1, mul_pos hscale (hpos t ht).2⟩
  · exact fun t ht ↦ ((hρ t ht).differentiableAt (by decide)).hasDerivAt.const_mul c
  · exact fun t ht ↦ ((hγ t ht).differentiableAt (by decide)).hasDerivAt.const_mul c
  · exact fun t ht ↦ (((hρ t ht).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      ).hasDerivAt.const_mul c
  · exact fun t ht ↦ (((hγ t ht).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      ).hasDerivAt.const_mul c
  · intro t ht
    apply mul_nonneg hscale.le
    simpa only [div_mul_cancel₀ _ (hpos t ht).2.ne'] using
      mul_nonneg (hcurv t ht).1 (hpos t ht).2.le
  · intro t ht
    simpa only [mul_div_mul_left _ _ hscale.ne'] using
      (sufficientCurvature_of_characteristicCurvature hd (hcurv t ht)).2

/-- In Jacobian coordinates the scalar energy is the Jacobian times the energy of the
transported density, corrected by the quadratic potential for the LMS parameter. -/
theorem Nfun_scaled_growth_jacobian {d : ℕ} (hd : 0 < d) (lam : ℝ) (F : ℝ → ℝ)
    {c g J : ℝ} (hc : 0 < c) (hg : 0 < g) (hJ : 0 < J) :
    Sec2.Nfun d lam F (c * (g * J ^ (1 / (d : ℝ))), c * g) =
      J * F ((c * g) ^ 2 / J) - lam / 2 * (c * g) ^ 2 := by
  let a := J ^ (1 / (d : ℝ))
  have ha : a ^ d = J := by
    rw [show a ^ d = J ^ ((1 / (d : ℝ)) * d) from (Real.rpow_mul_natCast hJ.le _ _).symm,
      one_div_mul_cancel (Nat.cast_pos.mpr hd).ne', Real.rpow_one]
  have hcg := (mul_pos hc hg).ne'
  have harg : (c * g) ^ (d + 2) / (c * g * a) ^ d = (c * g) ^ 2 / J := by
    rw [mul_pow (c * g) a, ha, pow_add]
    field_simp [hcg, hJ.ne']
  change Sec2.Nfun d lam F (c * (g * a), c * g) = _
  rw [← mul_assoc c g a]
  simp only [Sec2.Nfun, mul_div_cancel_left₀ _ hcg, ha, harg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- LMS23 (7.3) for the actual characteristic. Its normalized radius acceleration is
nonnegative. The second bound is an equality in dimension one. -/
theorem hopfLaxCharacteristic_sufficientCurvature {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let d : ℝ := Module.finrank ℝ E
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
    let ρ := fun r ↦ hopfLaxCharacteristicRho s r u v x
    0 ≤ deriv (deriv γ) t / γ t ∧
      (if Module.finrank ℝ E = 1 then
        deriv (deriv ρ) t / ρ t = (1 - 4 / d ^ 2) * (deriv (deriv γ) t / γ t)
      else deriv (deriv ρ) t / ρ t ≤ (1 - 4 / d ^ 2) * (deriv (deriv γ) t / γ t)) :=
  sufficientCurvature_of_characteristicCurvature hd
    (hopfLaxCharacteristic_curvature hs hs' hu huv hd hx ht ht')

/-- On the full-measure rational-time differentiability domain, the LMS energy of the actual
radius and density scale is convex at all interior times, with any positive common multiplier. -/
theorem convexOn_hopfLaxCharacteristic_energy {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {lam : ℝ} {F : ℝ → ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ E) lam F)
    {c : ℝ} (hc : 0 < c) : ConvexOn ℝ (Ioo 0 1) (fun t ↦ Sec2.Nfun (Module.finrank ℝ E) lam F
      (c * hopfLaxCharacteristicRho s t u v x, c * hopfLaxCharacteristicGrowth s t u x)) := by
  apply convexOn_scaled_curve_of_characteristicCurvature hd hLMS isOpen_Ioo (convex_Ioo 0 1)
    (hscale := hc)
  · exact fun t ht ↦ (contDiffAt_hopfLaxCharacteristicRho hs hs' ht.1 ht.2 hu huv hx.1).of_le
      (by simp)
  · exact fun t ht ↦ (analyticAt_hopfLaxCharacteristic hs hs' ht.1 ht.2 hu x).2.contDiffAt
  · exact fun t ht ↦ ⟨hopfLaxCharacteristicRho_pos hs hs' ht.1 ht.2 hu huv hx.1,
      hopfLaxCharacteristicGrowth_pos hs hs' ht.1 ht.2 hu x⟩
  · exact fun t ht ↦ hopfLaxCharacteristic_curvature hs hs' hu huv hd hx ht.1 ht.2

/-- The scalar energy along the normalized characteristic of (5.11). -/
theorem convexOn_hopfLaxCharacteristic_energy_unscaled {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {lam : ℝ} {F : ℝ → ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ E) lam F) :
    ConvexOn ℝ (Ioo 0 1) (fun t ↦ Sec2.Nfun (Module.finrank ℝ E) lam F
      (hopfLaxCharacteristicRho s t u v x, hopfLaxCharacteristicGrowth s t u x)) := by
  simpa only [one_mul] using convexOn_hopfLaxCharacteristic_energy hs hs' hu huv hd hx hLMS
    (c := 1) zero_lt_one

/-- For a positive source density `m`, the Jacobian times the energy at the density
`m γ² / δ`, with the quadratic LMS correction, is convex on the physical open interval. -/
theorem convexOn_hopfLaxCharacteristic_densityIntegrand {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {lam : ℝ} {F : ℝ → ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ E) lam F)
    {m : ℝ} (hm : 0 < m) : ConvexOn ℝ (Ioo 0 1) (fun t ↦
      let γ := hopfLaxCharacteristicGrowth s t u x
      let δ := hopfLaxCharacteristicJacobian s t u v x
      δ * F (m * γ ^ 2 / δ) - lam / 2 * (m * γ ^ 2)) := by
  apply (convexOn_hopfLaxCharacteristic_energy hs hs' hu huv hd hx hLMS (Real.sqrt_pos.mpr hm)).congr
  intro t ht
  change Sec2.Nfun _ lam F (Real.sqrt m * hopfLaxCharacteristicRho s t u v x,
    Real.sqrt m * hopfLaxCharacteristicGrowth s t u x) = _
  rw [hopfLaxCharacteristicRho, Nfun_scaled_growth_jacobian hd lam F (Real.sqrt_pos.mpr hm)
    (hopfLaxCharacteristicGrowth_pos hs hs' ht.1 ht.2 hu x)
    (hopfLaxCharacteristicJacobian_pos hs hs' ht.1 ht.2 hu huv hx.1), mul_pow,
    Real.sq_sqrt hm.le]

end EVIPaper
