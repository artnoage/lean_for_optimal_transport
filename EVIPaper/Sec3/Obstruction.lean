module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Sections 3.5–3.7: obstructions — scalar cores

Paper: `sec-transfer.tex`, Lemma `tr:geo-unique` (far-apart supports), Theorem
`tr:rigidity` (rigidity for negative powers).

This file contains only real-variable statements, ported unchanged (apart from the
namespace) from `FarSupport.lean` of an earlier development by codex and `DilutionLimit.lean` of an earlier development by codex.
They do not involve any definition of Section 2: measures, `HK`, optimal cone plans and the
uniqueness of geodesics are not formalised, and nothing here asserts them.

* namespace `tr_geo_unique` — scalar steps in the proof of Lemma `tr:geo-unique`:
  `forced_coordinates` (the two squared-distance bounds force the coordinates of an
  intermediate point and leave no extra mass, cf. `tr:eq-forced`),
  `cos_sq_add_cos_sq_lt_one` (two distances `< π/2` with sum `> π/2` have
  `cos² a + cos² b < 1`, the strict inequality of `tr:rem-strict`),
  `no_joint_short_distances`.
* namespace `tr_rigidity` — the dilution limit in the proof of Theorem `tr:rigidity`
  (`tr:eq-res-second`, `tr:eq-res-conclusion`): after division by `ε^q` the curvature
  numerator tends to the second-derivative coefficient and the angular speed term to zero,
  so an eventual curvature bound forces that coefficient to be nonnegative
  (`second_coefficient_nonneg_of_curvature_bound`).  The coefficients are arbitrary real
  numbers; their identification with derivatives of the energy along a test geodesic is not
  formalised.

Not ported: `NegativePowerCriterion.lean` of an earlier development by codex (the classification
`tr:eq-qrange` of the negative powers), because it is built on the LMS matrix criterion
(`MatrixCriterion`, `VerifiedCriterion`), which the blueprint places in Section 4.
-/

@[expose] public section

namespace EVIPaper.Sec3

namespace tr_geo_unique

/-- The two squared-distance bounds leave no mass outside the two projected
coordinates and force the Euclidean segment coordinates. -/
theorem forced_coordinates {A B u v m p r s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : u ^ 2 = p) (hr : v ^ 2 = r)
    (hm : p + r ≤ m)
    (h₀ : A ^ 2 + m - 2 * A * u ≤ s ^ 2 * (A ^ 2 + B ^ 2))
    (h₁ : B ^ 2 + m - 2 * B * v ≤ (1 - s) ^ 2 * (A ^ 2 + B ^ 2)) :
    u = (1 - s) * A ∧ v = s * B ∧ m = p + r := by
  have hleft := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h₀)
  have hright := mul_nonneg hs0 (sub_nonneg.mpr h₁)
  have hsum : (u - (1 - s) * A) ^ 2 + (v - s * B) ^ 2 + (m - p - r) ≤ 0 := by
    nlinarith
  have hu : (u - (1 - s) * A) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u - (1 - s) * A), sq_nonneg (v - s * B)]
  have hv : (v - s * B) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u - (1 - s) * A), sq_nonneg (v - s * B)]
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hu), sub_eq_zero.mp (sq_eq_zero_iff.mp hv), ?_⟩
  nlinarith

/-- The trigonometric identity giving strictness when both cutoff cosines are positive. -/
theorem cos_sq_add_cos_sq (a b : ℝ) :
    Real.cos a ^ 2 + Real.cos b ^ 2 = 1 + Real.cos (a + b) * Real.cos (a - b) := by
  have h := Real.cos_add_cos (2 * a) (2 * b)
  rw [show (2 * a + 2 * b) / 2 = a + b by ring,
    show (2 * a - 2 * b) / 2 = a - b by ring] at h
  rw [Real.cos_sq, Real.cos_sq]
  linarith

/-- Two distances below `π/2` whose sum exceeds `π/2` have strictly subunit
sum of squared cosines. No upper bound on the support separation is assumed. -/
theorem cos_sq_add_cos_sq_lt_one {a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a < Real.pi / 2) (hb0 : 0 ≤ b) (hb : b < Real.pi / 2)
    (hsum : Real.pi / 2 < a + b) : Real.cos a ^ 2 + Real.cos b ^ 2 < 1 := by
  have hplus : Real.cos (a + b) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hsum (by linarith [Real.pi_pos])
  have hminus : 0 < Real.cos (a - b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [ha0, hb], by linarith only [hb0, ha]⟩
  rw [cos_sq_add_cos_sq]
  have hprod := mul_neg_of_neg_of_pos hplus hminus
  linarith

/-- If the support separation is at least `π`, both distances cannot lie below `π/2`. -/
theorem no_joint_short_distances {L a b : ℝ} (hL : Real.pi ≤ L) (hab : L ≤ a + b)
    (ha : a < Real.pi / 2) (hb : b < Real.pi / 2) : False := by
  linarith

end tr_geo_unique

namespace tr_rigidity

open Filter Set
open scoped Topology

/-- The total mass at the selected time, as a function of the dilution parameter. -/
def mass (m ε : ℝ) : ℝ := 1 + ε * m

/-- The exact curvature numerator from A5, expressed in arbitrary real coefficients. -/
noncomputable def curvatureNumerator (q A A1 A2 B m m1 m2 ε : ℝ) : ℝ :=
  mass m ε ^ (-q) *
    (ε ^ q * A2 + (1 - 2 * q) * (ε * m1 / mass m ε) * ε ^ q * A1 +
      (q ^ 2 * (ε * m1 / mass m ε) ^ 2 - q * ε * m2 / mass m ε) * (ε ^ q * A + B))

/-- The angular speed squared from the cone calculation, without a positivity assumption. -/
noncomputable def angularSpeedSq (v m m1 ε : ℝ) : ℝ :=
  ε * v ^ 2 / mass m ε - ε ^ 2 * m1 ^ 2 / (4 * mass m ε ^ 2)

/-- The mass tends to one for every real mass coefficient. -/
theorem tendsto_mass (m : ℝ) : Tendsto (mass m) (𝓝[>] 0) (𝓝 1) := by
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold mass
  simpa using tendsto_const_nhds.add (hε.mul_const m)

/-- The mass is positive for all sufficiently small positive dilution parameters. -/
theorem eventually_mass_pos (m : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < mass m ε :=
  (tendsto_mass m).eventually_const_lt (by norm_num)

/-- The exact normalized numerator, with all potentially singular powers cancelled. -/
theorem curvatureNumerator_div_rpow {q A A1 A2 B m m1 m2 ε : ℝ}
    (hε : 0 < ε) (hM : mass m ε ≠ 0) :
    curvatureNumerator q A A1 A2 B m m1 m2 ε / ε ^ q =
      mass m ε ^ (-q) *
        (A2 + (1 - 2 * q) * (ε * m1 / mass m ε) * A1 +
          (q ^ 2 * (ε * m1 / mass m ε) ^ 2 - q * ε * m2 / mass m ε) * A +
          (q ^ 2 * m1 ^ 2 / mass m ε ^ 2 * ε ^ (2 - q) -
            q * m2 / mass m ε * ε ^ (1 - q)) * B) := by
  have hp : ε ^ q ≠ 0 := (Real.rpow_pos_of_pos hε q).ne'
  rw [Real.rpow_sub hε 2 q, Real.rpow_sub hε 1 q]
  norm_num only [Real.rpow_two, Real.rpow_one]
  unfold curvatureNumerator
  field_simp
  ring

/-- The exact normalized angular speed, with the small positive powers made explicit. -/
theorem angularSpeedSq_div_rpow {q v m m1 ε : ℝ} (hε : 0 < ε) :
    angularSpeedSq v m m1 ε / ε ^ q =
      v ^ 2 / mass m ε * ε ^ (1 - q) -
        m1 ^ 2 / (4 * mass m ε ^ 2) * ε ^ (2 - q) := by
  rw [Real.rpow_sub hε 1 q, Real.rpow_sub hε 2 q]
  norm_num only [Real.rpow_two, Real.rpow_one]
  unfold angularSpeedSq
  ring

/-- After rescaling by the small component's homogeneity, its second derivative survives.
The proof only needs `q < 1`, so in particular it covers the required range `0 < q < 1`. -/
theorem tendsto_curvatureNumerator_div_rpow
    {q : ℝ} (hq : q < 1) (A A1 A2 B m m1 m2 : ℝ) :
    Tendsto (fun ε ↦ curvatureNumerator q A A1 A2 B m m1 m2 ε / ε ^ q)
      (𝓝[>] 0) (𝓝 A2) := by
  let f : ℝ → ℝ := fun ε ↦ mass m ε ^ (-q) *
    (A2 + (1 - 2 * q) * (ε * m1 / mass m ε) * A1 +
      (q ^ 2 * (ε * m1 / mass m ε) ^ 2 - q * ε * m2 / mass m ε) * A +
      (q ^ 2 * m1 ^ 2 / mass m ε ^ 2 * ε ^ (2 - q) -
        q * m2 / mass m ε * ε ^ (1 - q)) * B)
  have hc : ContinuousAt f 0 := by
    dsimp [f, mass]
    fun_prop (disch := norm_num <;> linarith)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 A2) := by
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp [f, mass, Real.zero_rpow (by linarith : 2 - q ≠ 0),
      Real.zero_rpow (by linarith : 1 - q ≠ 0)]
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin, eventually_mass_pos m] with ε hε hM
  exact (curvatureNumerator_div_rpow (q := q) (A := A) (A1 := A1) (A2 := A2)
    (B := B) (m1 := m1) (m2 := m2) hε hM.ne').symm

/-- The squared angular speed disappears under the same rescaling. -/
theorem tendsto_angularSpeedSq_div_rpow {q : ℝ} (hq : q < 1) (v m m1 : ℝ) :
    Tendsto (fun ε ↦ angularSpeedSq v m m1 ε / ε ^ q) (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun ε ↦ v ^ 2 / mass m ε * ε ^ (1 - q) -
    m1 ^ 2 / (4 * mass m ε ^ 2) * ε ^ (2 - q)
  have hc : ContinuousAt f 0 := by
    dsimp [f, mass]
    fun_prop (disch := norm_num <;> linarith)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp [f, mass, Real.zero_rpow (by linarith : 1 - q ≠ 0),
      Real.zero_rpow (by linarith : 2 - q ≠ 0)]
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact (angularSpeedSq_div_rpow (q := q) (v := v) (m := m) (m1 := m1) hε).symm

/-- Every fixed finite curvature constant disappears under dilution. -/
theorem tendsto_scaled_angularSpeedSq_div_rpow {q : ℝ} (hq : q < 1) (L v m m1 : ℝ) :
    Tendsto (fun ε ↦ L * angularSpeedSq v m m1 ε / ε ^ q) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero, mul_div_assoc] using
    (tendsto_angularSpeedSq_div_rpow hq v m m1).const_mul L

/-- An eventual spherical curvature inequality forces the local second-derivative
coefficient to be nonnegative. All coefficients and the curvature constant are arbitrary reals. -/
theorem second_coefficient_nonneg_of_eventual_curvature_bound
    {q A A1 A2 B m m1 m2 L v : ℝ} (hq : q < 1)
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      L * angularSpeedSq v m m1 ε ≤ curvatureNumerator q A A1 A2 B m m1 m2 ε) :
    0 ≤ A2 := by
  apply le_of_tendsto_of_tendsto (tendsto_scaled_angularSpeedSq_div_rpow hq L v m m1)
    (tendsto_curvatureNumerator_div_rpow hq A A1 A2 B m m1 m2)
  filter_upwards [hbound, eventually_mem_nhdsWithin] with ε hεbound hε
  exact div_le_div_of_nonneg_right hεbound (Real.rpow_pos_of_pos hε q).le

/-- Explicit small-parameter form of the rigidity implication. -/
theorem second_coefficient_nonneg_of_curvature_bound
    {q A A1 A2 B m m1 m2 L v δ : ℝ} (hq : q < 1) (hδ : 0 < δ)
    (hbound : ∀ ε, 0 < ε → ε < δ →
      L * angularSpeedSq v m m1 ε ≤ curvatureNumerator q A A1 A2 B m m1 m2 ε) :
    0 ≤ A2 := by
  apply second_coefficient_nonneg_of_eventual_curvature_bound hq
    (A := A) (A1 := A1) (B := B) (m := m) (m1 := m1) (m2 := m2) (L := L) (v := v)
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hε.eventually_lt_const hδ] with ε hpos hsmall
  exact hbound ε hpos hsmall

end tr_rigidity

end EVIPaper.Sec3
