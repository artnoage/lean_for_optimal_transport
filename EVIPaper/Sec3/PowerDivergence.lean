module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Power-divergence calculations for the comparison with Mielke–Zhu. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec3.PowerDivergence

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

/-- The two inequalities from the endpoint version of Mielke–Mittnenzweig A.1 after
substitution of `γ = 2p - 1`, `α = p`. The first lower bound binds in dimensions ≥ 3. -/
theorem threshold_high_dim {d : ℕ} (hd : 3 ≤ d) (p : ℝ) :
    (1 - 2 / (d : ℝ) ≤ 2*p - 1 ∧ p ≤ (2*p-1) + 2/(d : ℝ)) ↔ 1 - 1/(d : ℝ) ≤ p := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  simp only [div_eq_mul_inv] at *
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith [inv_pos.mpr hd']

/-- Low-dimensional hypotheses of A.1 under the same substitution. -/
theorem threshold_low_dim (p : ℝ) :
    (0 < 2*p-1 ∧ p < 1+(2*p-1)) ↔ 1/2 < p := by constructor <;> intro h <;> grind

/-- The SHK entry in Table 3 has negative sign below `-1/2`, whereas the constant
from Theorems 4.1 and 4.4 is positive for positive reaction coefficient. -/
theorem table_constant_sign {p b : ℝ} (hp : p < -1/2) (hb : 0 < b) :
    (1+2*p)/(1-p) < 0 ∧ 0 < b/(1-p) := by
  have h : 0 < 1-p := by linarith
  exact ⟨div_neg_of_neg_of_pos (by linarith) h, div_pos hb h⟩

/-- Integrand of the finite branch of the power divergence (`p ≠ 0,1`). For negative
`p`, densities in this branch are positive almost everywhere. -/
noncomputable def phi (p r : ℝ) : ℝ := (r^p - p*r + (p-1))/(p*(p-1))

/-- For a probability density relative to any probability reference, the affine
terms in the divergence vanish after integration. -/
theorem integral_phi_probability {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {p : ℝ} {r : X → ℝ} (hr : Integrable r π)
    (hprob : ∫ x, r x ∂π = 1) (hm : Integrable (fun x ↦ r x ^ p) π) :
    ∫ x, phi p (r x) ∂π = ((∫ x, r x ^ p ∂π) - 1)/(p*(p-1)) := by
  simp only [phi]
  have hsub : Integrable (fun x ↦ r x ^ p - p*r x) π := hm.sub (hr.const_mul p)
  rw [integral_div, integral_add hsub (integrable_const (p-1)),
    integral_sub hm (hr.const_mul p), integral_const_mul, hprob, integral_const]
  simp

/-- On a finite reference `m` of mass `V`, the probability reference is `m/V`.
The density relative to it is `V*ρ`, and integrating its divergence gives the
volume factor `V^(p-1)`. All integrals are genuine finite integrals in this lemma. -/
theorem integral_phi_uniform {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {V p : ℝ} (hV : 0 < V) (hvol : m.real univ = V)
    {ρ : X → ℝ} (hn : ∀ᵐ x ∂m, 0 ≤ ρ x) (hi : Integrable ρ m) (hmass : ∫ x, ρ x ∂m = 1)
    (hp : Integrable (fun x ↦ ρ x ^ p) m) :
    ∫ x, phi p (V*ρ x) ∂(ENNReal.ofReal V⁻¹ • m) =
      (V ^ (p-1) * (∫ x, ρ x ^ p ∂m) - 1)/(p*(p-1)) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hV.le), smul_eq_mul]
  have heq : (fun x ↦ phi p (V*ρ x)) =ᵐ[m]
      fun x ↦ (V^p*(ρ x)^p - (p*V)*ρ x + (p-1))/(p*(p-1)) := by
    filter_upwards [hn] with x hx
    simp only [phi, Real.mul_rpow hV.le hx]
    ring
  have hsub : Integrable (fun x ↦ V^p * ρ x ^ p - p*V*ρ x) m :=
    (hp.const_mul _).sub (hi.const_mul _)
  rw [integral_congr_ae heq, integral_div,
    integral_add hsub (integrable_const (p-1)),
    integral_sub (hp.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    hmass, integral_const, smul_eq_mul, hvol, Real.rpow_sub hV, Real.rpow_one]
  field_simp [hV.ne']
  ring

/-- Normalizing the underlying reference rescales the actual Radon–Nikodym density. -/
theorem density_uniform {X : Type*} [MeasurableSpace X] (m ν : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure ν] {V : ℝ} (hV : 0 < V) :
    (fun x ↦ (ν.rnDeriv (ENNReal.ofReal V⁻¹ • m) x).toReal) =ᵐ[m]
      (fun x ↦ V * (ν.rnDeriv m x).toReal) := by
  have h := Measure.rnDeriv_smul_right_of_ne_top ν m
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hV)) ENNReal.ofReal_ne_top
  filter_upwards [h] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (inv_pos.mpr hV).le, inv_inv]

/-- Extended-real integral of the divergence of a density. A divergent power moment
and a vacuum of positive measure for a negative exponent both have infinite cost. -/
noncomputable def densityDivergence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ) (r : X → ℝ) : EReal := by
  classical
  exact if Integrable (fun x ↦ r x ^ p) μ ∧ (p < 0 → ∀ᵐ x ∂μ, 0 < r x) then
    ((∫ x, phi p (r x) ∂μ : ℝ) : EReal) else ⊤

/-- Uniform-reference identity for arbitrary absolutely continuous probabilities, including
infinite-energy densities. The values at exponents zero and one are defined separately
in Mielke–Zhu. -/
theorem divergence_uniform {X : Type*} [MeasurableSpace X] (m ν : Measure X)
    [IsFiniteMeasure m] [IsProbabilityMeasure ν] {V p : ℝ} (hV : 0 < V) (hvol : m.real univ = V)
    (hac : ν ≪ m) :
    let ρ := fun x ↦ (ν.rnDeriv m x).toReal
    let ref := ENNReal.ofReal V⁻¹ • m
    densityDivergence ref p (fun x ↦ (ν.rnDeriv ref x).toReal) =
      if Integrable (fun x ↦ ρ x ^ p) m ∧ (p < 0 → ∀ᵐ x ∂m, 0 < ρ x) then
        (((V^(p-1)*(∫ x, ρ x^p ∂m)-1)/(p*(p-1)) : ℝ) : EReal) else ⊤ := by
  classical
  intro ρ ref
  let r (x : X) := (ν.rnDeriv ref x).toReal
  have hsc := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hV)
  have he : r =ᵐ[m] (fun x ↦ V*ρ x) := density_uniform m ν hV
  have hn (x : X) : 0 ≤ ρ x := ENNReal.toReal_nonneg
  have hpow : (fun x ↦ r x^p) =ᵐ[m] (fun x ↦ V^p*ρ x^p) := by
    filter_upwards [he] with x hx
    rw [hx, Real.mul_rpow hV.le (hn x)]
  have hint : Integrable (fun x ↦ r x^p) ref ↔ Integrable (fun x ↦ ρ x^p) m :=
    (integrable_smul_measure hsc ENNReal.ofReal_ne_top).trans <|
      (integrable_congr hpow).trans (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hV p).ne') _)
  have hae : ae ref = ae m := le_antisymm Measure.smul_absolutelyContinuous.ae_le (Measure.absolutelyContinuous_smul hsc).ae_le
  have hpos : (∀ᵐ x ∂ref, 0 < r x) ↔ ∀ᵐ x ∂m, 0 < ρ x := by
    rw [hae]
    apply eventually_congr
    filter_upwards [he] with x hx
    rw [hx, mul_pos_iff_of_pos_left hV]
  have hiff := and_congr hint (imp_congr_right (fun _ ↦ hpos) : (p<0 → _) ↔ _)
  change densityDivergence ref p r = _
  unfold densityDivergence
  by_cases h : Integrable (fun x ↦ ρ x^p) m ∧ (p < 0 → ∀ᵐ x ∂m, 0 < ρ x)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    congr 1
    have he' : r =ᵐ[ref] (fun x ↦ V*ρ x) := he.filter_mono Measure.smul_absolutelyContinuous.ae_le
    have hphi : (fun x ↦ phi p (r x)) =ᵐ[ref] (fun x ↦ phi p (V*ρ x)) := he'.mono fun _ hx ↦ congrArg _ hx
    rw [integral_congr_ae hphi]
    have hmass : ∫ x, ρ x ∂m = 1 := by
      change ∫ x, (ν.rnDeriv m x).toReal ∂m = 1
      rw [Measure.integral_toReal_rnDeriv hac]; simp
    exact integral_phi_uniform m hV hvol (Filter.Eventually.of_forall hn) Measure.integrable_toReal_rnDeriv hmass h.1
  · rw [ite_eq_right (h ∘ hiff.mp), ite_eq_right h]

end EVIPaper.Sec3.PowerDivergence
