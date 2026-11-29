module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureGradient
public import EVIPaper.Sec8.PowerDissipation
import Mathlib.Tactic

/-! The bounded-domain Sobolev input and its consequence for pressure dissipation.
Testing Sobolev duality with the density to the power `1/d` treats dimension one and
higher dimensions in the same proof. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2
open scoped ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]

/-- The exponent conjugate to the dimension. It equals infinity in dimension one and
`d / (d - 1)` in higher dimensions. -/
noncomputable def domainSobolevExponent (d : ℕ) : ℝ≥0∞ := (1 - (d : ℝ≥0∞)⁻¹)⁻¹

/-- The ordinary inhomogeneous domain Sobolev inequality (4.5). The distributional
identity tests the weak gradient on the interior. The input involves only the domain
and scalar functions, including the essential supremum endpoint in dimension one. -/
def HasDomainSobolev (m : Measure K) (d : ℕ) (CS κ : ℝ) : Prop :=
  ∀ (w : K → ℝ), Integrable w m → (∀ x, 0 ≤ w x) → ∀ g : K → V, Integrable g m →
    (∀ ξ : V → V, IsInteriorPressureTest K ξ →
      -pressurePairing m w ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂m) →
    eLpNorm w (domainSobolevExponent d) m ≤ ENNReal.ofReal (CS * ((∫ x, ‖g x‖ ∂m) + κ * ∫ x, w x ∂m))

/-- Any normalized nonnegative density supplies a unit Lᵈ test for the usual Sobolev
norm. Hölder's inequality includes L∞–L¹ when the domain is one-dimensional. -/
theorem sobolev_density_test {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {d : ℕ}
    (hd : 1 ≤ d) {ρ w : Y → ℝ} (hr : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ m)
    (hone : (∫ x, ρ x ∂m) = 1) (hw : ∀ x, 0 ≤ w x) {b : ℝ} (hb : 0 ≤ b)
    (hnorm : eLpNorm w (domainSobolevExponent d) m ≤ ENNReal.ofReal b) :
    Integrable (fun x ↦ w x * ρ x ^ (1 / (d : ℝ))) m ∧
      (∫ x, w x * ρ x ^ (1 / (d : ℝ)) ∂m) ≤ b := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdE : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  let : ENNReal.HolderConjugate (domainSobolevExponent d) d :=
    ⟨by simp only [domainSobolevExponent, inv_inv, inv_one,
          tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr hdE)]⟩
  have hρ1 : eLpNorm ρ 1 m = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hr _), hone, ENNReal.ofReal_one]
  let v := fun x ↦ ρ x ^ (1 / (d : ℝ))
  have hv : eLpNorm v d m = 1 := by
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by positivity
    have hh := eLpNorm_norm_rpow (p := (d : ℝ≥0∞)) ρ hi.aestronglyMeasurable (one_div_pos.mpr hdR)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hr _), one_div,
      ENNReal.ofReal_inv_of_pos hdR, ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel hd0 (by finiteness),
      hρ1, ENNReal.one_rpow, v] using hh
  have hwlp : MemLp w (domainSobolevExponent d) m := hnorm.trans_lt ENNReal.ofReal_lt_top
  have hvlp : MemLp v d m := hv.trans_lt (by simp)
  have hip : Integrable (fun x ↦ w x * v x) m := memLp_one_iff_integrable.mp (hwlp.mul hvlp)
  refine ⟨hip, ?_⟩
  have hle := eLpNorm_smul_le_mul_eLpNorm (r := (1 : ℝ≥0∞)) hwlp.aestronglyMeasurable hvlp.aestronglyMeasurable
    (p := domainSobolevExponent d) (q := (d : ℝ≥0∞))
  rw [hv, mul_one] at hle
  change eLpNorm (fun x ↦ w x * v x) 1 m ≤ _ at hle
  rw [eLpNorm_one_eq_lintegral_enorm hip.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hip] at hle
  have hx (x : Y) : 0 ≤ w x * v x := mul_nonneg (hw x) (Real.rpow_nonneg (hr x) _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hx _)] using
    (ENNReal.ofReal_le_ofReal_iff hb).mp (hle.trans hnorm)

/-- The moment interpolation used in Lemma 4.2. Its proof is the supporting-line
inequality for a power integrated with weight `ρ`. In particular it needs no boundary
trace for the pressure. -/
theorem moment_le_dual_pressure {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {ρ w : Y → ℝ} {a P d : ℝ} (ha : 0 < a) (hp : 1 < P) (hd : 0 < d)
    (hρ : ∀ x, 0 ≤ ρ x) (hiρ : Integrable ρ m) (hmass : ∫ x, ρ x ∂m = 1)
    (hiP : Integrable (fun x ↦ ρ x ^ P) m) (hJ : 0 < ∫ x, ρ x ^ P ∂m)
    (hlower : ∀ x, a * ρ x ^ P ≤ w x)
    (hiw : Integrable (fun x ↦ w x * ρ x ^ (1 / d)) m) :
    a * (∫ x, ρ x ^ P ∂m) ^ (1 + 1 / (d * (P - 1))) ≤ ∫ x, w x * ρ x ^ (1 / d) ∂m := by
  let J := ∫ x, ρ x ^ P ∂m
  let b := 1 + 1 / (d * (P - 1))
  have hq : 0 < P - 1 := by linarith
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  have hpoint (x : Y) :
      a * (J ^ b * ρ x + (b * J ^ (b - 1)) * (ρ x ^ P - J * ρ x)) ≤
        w x * ρ x ^ (1 / d) := by
    have hr := hρ x
    have htan := mul_le_mul_of_nonneg_right
      (rpow_tangent (a := ρ x ^ (P - 1)) (b := J) hb (Real.rpow_nonneg hr _) hJ.le) hr
    have h₁ : ρ x ^ (P - 1) * ρ x = ρ x ^ P := by
      rw [← Real.rpow_add_one' hr (by linarith : P - 1 + 1 ≠ 0), sub_add_cancel]
    have h₂ : (ρ x ^ (P - 1)) ^ b * ρ x = ρ x ^ P * ρ x ^ (1 / d) := by
      by_cases hz : ρ x = 0
      · simp [hz, Real.zero_rpow (by linarith : P ≠ 0)]
      have hx := lt_of_le_of_ne hr (Ne.symm hz)
      rw [← Real.rpow_mul hr, ← Real.rpow_add_one hz, ← Real.rpow_add hx]
      congr 1
      dsimp [b]
      field_simp [hq.ne', hd.ne']
      ring
    have hlin : J ^ b * ρ x + b * J ^ (b - 1) * (ρ x ^ P - J * ρ x) ≤
        (ρ x ^ (P - 1)) ^ b * ρ x := by
      rw [← h₁]
      linarith only [htan]
    rw [h₂] at hlin
    exact (mul_le_mul_of_nonneg_left hlin ha.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlower x) (Real.rpow_nonneg hr _))
  have hsub := hiP.sub (hiρ.const_mul J)
  have hmain := integral_mono (((hiρ.const_mul (J ^ b)).add
    (hsub.const_mul (b * J ^ (b - 1)))).const_mul a) hiw hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hmain
  have hterm : Integrable (fun x ↦ b * J ^ (b - 1) * (ρ x ^ P - J * ρ x)) m :=
    hsub.const_mul _
  rw [integral_const_mul, integral_add (hiρ.const_mul (J ^ b)) hterm,
    integral_const_mul, integral_const_mul, integral_sub hiP (hiρ.const_mul _),
    integral_const_mul, hmass] at hmain
  simpa only [show (∫ x, ρ x ^ P ∂m) = J from rfl, mul_one, sub_self, mul_zero, add_zero]
    using hmain

variable {ι : Type*} [Fintype ι]

/-- Lemma 4.2 from the dual BV inequality and the spatial first variation. The remaining
hypotheses identify the measure, its density and the finite energy. The geometry input is the usual domain Sobolev inequality. -/
theorem power_dissipation_of_pressure {m : Measure K} {d : ℕ} (hd : 1 ≤ d)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ}
    (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P)
    {φ : SHKMeasure K → EReal} (hbot : NeverBot φ) (ρ : SHKMeasure K → K → ℝ)
    (hdata : ∀ μ ∈ dom φ, Measurable (ρ μ) ∧ (∀ x, 0 ≤ ρ μ x) ∧ Integrable (ρ μ) m ∧
      (∫ x, ρ μ x ∂m) = 1 ∧ (∀ i, Integrable (fun x ↦ ρ μ x ^ p i) m) ∧
      (φ μ).toReal = ∫ x, powerE α p (ρ μ x) ∂m)
    (hρ : ∀ μ ∈ dom φ, μ.toProbabilityMeasure.toMeasure = m.withDensity (fun x ↦ ENNReal.ofReal (ρ μ x)))
    (hvar : HasPressureFirstVariation m φ (fun μ x ↦ powerPressure α p (ρ μ x)))
    {CS κ : ℝ} (hCS : 0 < CS) (hκ : 0 ≤ κ) (hsob : HasDomainSobolev m d CS κ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      HasPowerDissipation φ A C (1 + 2 / ((d : ℝ) * (P - 1))) := by
  classical
  let a := α j
  let M := ∑ i, α i
  have hM : 0 < M := hj.trans_le (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j))
  let η := (2 * M)⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  have hP : 1 < P := hjP ▸ hp j
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let b := 1 + 1 / ((d : ℝ) * (P - 1))
  let A := max (2 * M) (η⁻¹ * (2 * CS * κ / (a * η)) ^ ((d : ℝ) * (P - 1)))
  let c := a * (P - 1) * η ^ b / (2 * CS)
  have hc : 0 < c := by dsimp [c, a]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ 2 * M).trans (le_max_left _ _)
  refine ⟨A, c ^ 2, hA, sq_pos_of_pos hc, ?_⟩
  intro μ hμ hhigh s hs
  have hfin := hs.trans_lt (EReal.coe_lt_top s)
  let E := (φ μ).toReal
  have hE : 0 < E := (by positivity : 0 < 2 * M).trans_le ((le_max_left _ _).trans hhigh)
  let r := ρ μ
  let w := fun x ↦ powerPressure α p (r x)
  obtain ⟨hm, hr, hi, hmass, hpow, he⟩ := hdata μ hμ
  have hw0 (x) : 0 ≤ w x :=
    powerE_nonneg (fun i ↦ mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) (hr x)
  have hwi : Integrable w m := integrable_finsetSum _ fun i _ ↦
    (hpow i).const_mul (α i * (p i - 1))
  have hei : Integrable (fun x ↦ powerE α p (r x)) m :=
    integrable_finsetSum _ fun i _ ↦ (hpow i).const_mul (α i)
  have htop : Integrable (fun x ↦ r x ^ P) m := hjP ▸ hpow j
  let J := ∫ x, r x ^ P ∂m
  have hsum (x : K) : powerE α p (r x) ≤ M * (r x + r x ^ P) := by
    rw [show M * (r x + r x ^ P) = ∑ i, α i * (r x + r x ^ P) from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (rpow_le_add (hr x) (hp i).le (hmax i)) (hα i)
  have hEJ : E ≤ M * (1 + J) := by
    have h := integral_mono hei ((hi.add htop).const_mul M) hsum
    change (∫ x, powerE α p (r x) ∂m) ≤ (∫ x, M * (r x + r x ^ P) ∂m) at h
    rw [integral_const_mul, integral_add hi htop, hmass] at h
    exact he.le.trans h
  have hJ : η * E ≤ J := by
    have htwo : 2 * M ≤ E := (le_max_left _ _).trans hhigh
    dsimp [η]
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith only [hEJ, htwo]
  have hJpos := (mul_pos hη hE).trans_le hJ
  have hwlow (x : K) : a * (P - 1) * r x ^ P ≤ w x := by
    rw [← hjP]
    exact Finset.single_le_sum (fun i _ ↦
      mul_nonneg (mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) (Real.rpow_nonneg (hr x) _))
      (Finset.mem_univ j)
  have hw1 : (∫ x, w x ∂m) ≤ (P - 1) * E := by
    rw [show E = ∫ x, powerE α p (r x) ∂m from he, ← integral_const_mul]
    apply integral_mono hwi (hei.const_mul (P - 1))
    intro x
    change (∑ i, α i * (p i - 1) * r x ^ p i) ≤ (P - 1) * ∑ i, α i * r x ^ p i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right (hmax i) 1)
        (mul_nonneg (hα i) (Real.rpow_nonneg (hr x) (p i)))
      linarith only [h]
  let R := (metricSlope φ μ).toReal
  have hR0 : 0 ≤ R := EReal.toReal_nonneg (metricSlope_nonneg φ μ)
  have hR : R ≤ s := EReal.coe_le_coe_iff.mp (by
    rwa [EReal.coe_toReal hfin.ne (EReal.bot_lt_zero.trans_le (metricSlope_nonneg φ μ)).ne'])
  obtain ⟨v, _, hg, hgn, hweak⟩ := pressure_weak_gradient_le_shk_slope hvar hbot hμ hfin hwi hm hr (hρ μ hμ)
  have hSob := hsob w hwi hw0 _ hg hweak
  have hb0 : 0 ≤ CS * (R + κ * ∫ x, w x ∂m) :=
    mul_nonneg hCS.le (add_nonneg hR0 (mul_nonneg hκ (integral_nonneg hw0)))
  obtain ⟨hint, htest⟩ := sobolev_density_test hd hr hi hmass hw0 hb0
    (hSob.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_left hgn _) hCS.le)))
  have hw := moment_le_dual_pressure (mul_pos hj (sub_pos.mpr hP)) hP hd' hr hi hmass
    htop hJpos hwlow hint
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hJb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hη hE).le hJ hb)
    (mul_pos hj (sub_pos.mpr hP)).le
  have hbase : a * (P - 1) * (η * E) ^ b ≤ CS * (R + κ * ((P - 1) * E)) :=
    hJb.trans (hw.trans (htest.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hw1 hκ) R) hCS.le)))
  have habsorb := (PowerExtension.dissipation_threshold_algebra hd hP hj hη hCS hκ hhigh hE).2.2.2.2.1
  change CS * κ * (P - 1) * E ≤ 1 / 2 * (a * (P - 1) * (η * E) ^ b) at habsorb
  have hlinear : c * E ^ b ≤ s := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [Real.mul_rpow hη.le hE.le] at habsorb hbase
    linarith only [habsorb, hbase, mul_le_mul_of_nonneg_left hR hCS.le]
  have hpowers : E ^ (1 + 2 / ((d : ℝ) * (P - 1)) + 1) = (E ^ b) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hE.le]
    congr 1
    dsimp [b]
    ring
  change c ^ 2 * E ^ _ ≤ s ^ 2
  rw [hpowers, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc.le (Real.rpow_nonneg hE.le b)) hlinear 2

end EVIPaper.Sec8
