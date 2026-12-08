module

public import CurvatureSign.Transport.CAT0Chords
public import GradientFlows.Ch4.Assumption

/-!
# A common squared cost for the energy and the anchor penalty

The two bounds must be added while they still have the same model cost.
Positivity of the combined modulus permits comparison with the squared
endpoint distance, even for an energy of negative convexity modulus.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 GradientFlows

variable {X : Type*} [MetricSpace X]

/-- On a CAT(0) base weak endpoint convexity supplies the same inequality
on any chosen particle chord between finite-energy endpoints. -/
theorem cat0_energy_on_chord (H : CAT0On (univ : Set X))
    {φ : X → EReal} {lam : ℝ} (hc : MSConvex φ lam) {x y : X}
    (hx : x ∈ dom φ) (hy : y ∈ dom φ) {γ : ℝ → X} (hγ : IsGeodesicBetween γ x y)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    φ (γ t) ≤ (((1-t)*(φ x).toReal+t*(φ y).toReal-lam/2*t*(1-t)*dist x y^2 : ℝ) : EReal) := by
  obtain ⟨η,hη,he⟩ := hc x hx y hy
  have E := he (hη.2.1.symm ▸ hx) (hη.2.2.symm ▸ hy) t ht
  rw [hη.2.1,hη.2.2] at E
  rwa [cat0_chord_unique H hγ hη ht]

/-- If the energy and the squared distance to the anchor share a model
cost Q, the same joining curve satisfies the AGS endpoint comparison for
all positive step sizes with positive combined modulus. -/
theorem endpoint_mm_of_common_cost {φ : X → EReal} (hbot : NeverBot φ) {lam Q : ℝ}
    (a : X) (γ : ℝ → X) (h₀ : γ 0 ∈ dom φ) (h₁ : γ 1 ∈ dom φ)
    (hQ : dist (γ 0) (γ 1)^2 ≤ Q)
    (hφ : ∀ t ∈ Icc (0:ℝ) 1, φ (γ t) ≤
      (((1-t)*(φ (γ 0)).toReal+t*(φ (γ 1)).toReal-lam/2*t*(1-t)*Q : ℝ) : EReal))
    (hF : ∀ t ∈ Icc (0:ℝ) 1, dist a (γ t)^2 ≤
      (1-t)*dist a (γ 0)^2+t*dist a (γ 1)^2-t*(1-t)*Q)
    {τ : ℝ} (hτ : 0 < τ) (hpos : 0 < 1+lam*τ) :
    EndpointInequality (mmFunctional φ τ a) (1/τ+lam) γ := by
  intro _ _ t ht
  have hτ' : 0 < 2*τ := by positivity
  have hp : 0 < 1/τ+lam := by
    rw [show 1/τ+lam = (1+lam*τ)/τ by field_simp]
    exact div_pos hpos hτ
  have fac : 0 ≤ (1/τ+lam)/2*t*(1-t) :=
    mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2)
  have pay := mul_le_mul_of_nonneg_left hQ fac
  have hb : ((dist a (γ t)^2/(2*τ) : ℝ) : EReal) ≤
      ((((1-t)*dist a (γ 0)^2+t*dist a (γ 1)^2-t*(1-t)*Q)/(2*τ) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (hF t ht) hτ'.le)
  have E := add_le_add (hφ t ht) hb
  rw [← EReal.coe_add] at E
  have e₀ := toReal_add_coe h₀.ne (hbot (γ 0)) (dist a (γ 0)^2/(2*τ))
  have e₁ := toReal_add_coe h₁.ne (hbot (γ 1)) (dist a (γ 1)^2/(2*τ))
  simp only [mmFunctional,e₀,e₁]
  apply E.trans (EReal.coe_le_coe_iff.mpr ?_)
  simp only [div_eq_mul_inv,mul_inv_rev] at pay ⊢
  linarith only [pay]

end CurvatureSign.Transport

