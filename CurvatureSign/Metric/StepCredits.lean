module

public import CurvatureSign.Curve.Comparison
public import MetricFlows.Endpoint

/-!
# Oriented-edge tests and the three exact-step credits

An observer and an oriented edge determine an increment of the squared distance.
The static test assigns some of this increment to departure. Its credit can come
from an ordinary angle, a finite initial drop, or an AGS comparison curve shared
by the specified step sizes.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

noncomputable def observedIncrement (a x w : X) : ℝ := Fsq w x - Fsq w a

noncomputable def assignedIncrement (S : X → X → X → ℝ) (a x b w : X) : ℝ :=
  observedIncrement a x w - S a x w + S x b w

theorem arrival_increment (a x b w : X) :
    assignedIncrement (fun _ _ _ ↦ 0) a x b w = Fsq w x - Fsq w a := by
  simp [assignedIncrement, observedIncrement]

theorem departure_increment (a x b w : X) :
    assignedIncrement observedIncrement a x b w = Fsq w b - Fsq w x := by
  simp [assignedIncrement, observedIncrement]

/-- At the node `x` the prescribed arms `ξ,ζ` point to `a,b`. The amount
`S i j w` belongs to the oriented edge `i → j` with observer `w`. -/
structure StaticTestAt (K : Set X) (S : X → X → X → ℝ) (L C B : ℝ)
    (a x b w : X) (ξ ζ : ℝ → X) : Prop where
  edge_bound : ∀ i ∈ K, ∀ j ∈ K, ∀ v ∈ K, |S i j v| ≤ L * dist i j
  node : assignedIncrement S a x b w ≤ B + C * (Real.sqrt (DeltaSq ξ ζ) + dist a x ^ 2 + dist x b ^ 2)

/-- A comparison curve for the given triple, chosen before the step size.
Taking `I` to be the permitted interval gives the joint test in the paper. -/
def JointComparisonOn (φ : X → EReal) (ν : ℝ) (I : Set ℝ) (a x w : X) : Prop :=
  ∃ σ : ℝ → X, σ 0 = x ∧ σ 1 = w ∧
    ∀ τ ∈ I, EndpointInequality (mmFunctional φ τ a) (1 / τ + ν) σ

noncomputable def jointCreditValue (a x w : X) : ℝ :=
  (dist a x ^ 2 + dist x w ^ 2 - dist a w ^ 2) / 2

/-- The ordinary observer is endpoint-admissible at `lam`. For the two other
credits the permitted weaker modulus is `-ℓ`, where `ℓ = max 0 (-lam)`. -/
inductive ExactStepCredit (φ : X → EReal) (lam : ℝ) (I : Set ℝ) (a x w : X)
    (ξ η : ℝ → X) : ℝ → Prop where
  | angle (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w)
      (hc : EndpointInequality φ lam η) : ExactStepCredit φ lam I a x w ξ η (upProd ξ η)
  | initialDrop {B : ℝ} (σ : ℝ → X) (hσ : ContinuousOn σ (Icc 0 1)) (h₀ : σ 0 = x)
      (h₁ : σ 1 = w) (hc : EndpointInequality φ (-max 0 (-lam)) σ)
      (hB : metricInitialDescent a σ = (B : EReal)) : ExactStepCredit φ lam I a x w ξ η B
  | joint (hc : JointComparisonOn φ (-max 0 (-lam)) I a x w) :
      ExactStepCredit φ lam I a x w ξ η (jointCreditValue a x w)

theorem jointCreditValue_eq (a x w : X) :
    jointCreditValue a x w = observedIncrement a x w + dist a x ^ 2 / 2 := by
  unfold jointCreditValue observedIncrement Fsq
  ring

private theorem initialDrop_cap {φ : X → EReal} {ν τ : ℝ} {a x w : X}
    (hbot : NeverBot φ) (hτ : 0 < τ) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (hstep : IsMMStep φ τ a x) {σ : ℝ → X} (h₀ : σ 0 = x) (h₁ : σ 1 = w)
    (hc : EndpointInequality φ ν σ) :
    metricInitialDescent a σ ≤ ((τ * ((φ w).toReal - (φ x).toReal - ν / 2 * dist x w ^ 2) : ℝ) : EReal) := by
  apply l_descent hbot hτ hx h₀ (S := univ) (fun _ _ ↦ mem_univ _) (fun y _ ↦ hstep y)
  intro t ht
  simpa only [h₀, h₁] using hc (h₀ ▸ hx) (h₁ ▸ hw) t ht

/-- Growth at the endpoint of a joint comparison curve follows by testing
minimality at each positive parameter and then letting the parameter decrease to zero. -/
private theorem joint_endpoint_growth {ψ : X → EReal} {ν : ℝ} {σ : ℝ → X} {x w : X}
    (h₀ : σ 0 = x) (h₁ : σ 1 = w) (hx : x ∈ dom ψ) (hw : w ∈ dom ψ) (hnb : ψ x ≠ ⊥)
    (hmin : ∀ y, ψ x ≤ ψ y) (hc : EndpointInequality ψ ν σ) :
    ν / 2 * dist x w ^ 2 ≤ (ψ w).toReal - (ψ x).toReal := by
  have hlim : Tendsto (fun t : ℝ ↦ ν / 2 * (1 - t) * dist x w ^ 2) (𝓝[>] 0)
      (𝓝 (ν / 2 * dist x w ^ 2)) := by
    have h : ContinuousAt (fun t : ℝ ↦ ν / 2 * (1 - t) * dist x w ^ 2) 0 := by fun_prop
    simpa only [sub_zero, mul_one] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply le_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hi := hc (h₀ ▸ hx) (h₁ ▸ hw) t ⟨ht.1.le, ht.2⟩
  rw [h₀, h₁] at hi
  have hm := (hmin (σ t)).trans hi
  rw [← EReal.coe_toReal hx.ne hnb, EReal.coe_le_coe_iff, EReal.toReal_coe] at hm
  apply le_of_mul_le_mul_left (a := t) _ ht.1
  linarith only [hm]

private theorem objective_eq_coe {φ : X → EReal} (hbot : NeverBot φ) {a y : X} {τ : ℝ} (hy : y ∈ dom φ) :
    mmFunctional φ τ a y = (((φ y).toReal + dist a y ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rw [mmFunctional, EReal.coe_add, EReal.coe_toReal hy.ne (hbot y)]

private theorem finite_objective {φ : X → EReal} {a y : X} {τ : ℝ} (hy : y ∈ dom φ) :
    y ∈ dom (mmFunctional φ τ a) := by
  simpa only [mem_dom, mmFunctional, add_coe_lt_top_iff] using hy

theorem JointComparisonOn.credit_le {φ : X → EReal} {ν τ : ℝ} {I : Set ℝ} {a x w : X}
    (H : JointComparisonOn φ ν I a x w) (hbot : NeverBot φ) (hτ : 0 < τ) (ht : τ ∈ I)
    (hx : x ∈ dom φ) (hw : w ∈ dom φ) (hstep : IsMMStep φ τ a x) :
    jointCreditValue a x w ≤ τ * ((φ w).toReal - (φ x).toReal - ν * Fsq w x) := by
  obtain ⟨σ, h₀, h₁, hcv⟩ := H
  have hnb : mmFunctional φ τ a x ≠ ⊥ := by rw [objective_eq_coe hbot hx]; exact EReal.coe_ne_bot _
  have h := joint_endpoint_growth h₀ h₁ (finite_objective hx) (finite_objective hw) hnb hstep (hcv τ ht)
  rw [objective_eq_coe hbot hw, objective_eq_coe hbot hx, EReal.toReal_coe, EReal.toReal_coe] at h
  unfold jointCreditValue Fsq
  field_simp [hτ.ne'] at h
  linarith only [h]

/-- Two distinct finite-energy minimizers of the same step rule out even the
triple-specific joint comparison when its objective modulus is positive. -/
theorem not_jointComparisonOn_of_two_minimizers {φ : X → EReal} {ν τ : ℝ} {I : Set ℝ} {a x w : X}
    (hbot : NeverBot φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ) (ht : τ ∈ I)
    (hpos : 0 < 1 / τ + ν) (hne : x ≠ w)
    (hmx : IsMMStep φ τ a x) (hmw : IsMMStep φ τ a w) : ¬JointComparisonOn φ ν I a x w := by
  rintro ⟨σ, h₀, h₁, hcv⟩
  have hnb : mmFunctional φ τ a x ≠ ⊥ := by rw [objective_eq_coe hbot hx]; exact EReal.coe_ne_bot _
  have h := joint_endpoint_growth h₀ h₁ (finite_objective hx) (finite_objective hw) hnb hmx (hcv τ ht)
  rw [le_antisymm (hmw x) (hmx w), sub_self] at h
  exact (not_lt_of_ge h) (mul_pos (half_pos hpos) (sq_pos_of_pos (dist_pos.mpr hne)))

/-- All three available credits have the exact-step upper bound (e:cap). -/
theorem ExactStepCredit.le_cap {φ : X → EReal} {lam τ B : ℝ} {I : Set ℝ} {a x w : X}
    {ξ η : ℝ → X} (H : ExactStepCredit φ lam I a x w ξ η B) (hbot : NeverBot φ)
    (hτ : 0 < τ) (ht : τ ∈ I) (hx : x ∈ dom φ) (hw : w ∈ dom φ) (hstep : IsMMStep φ τ a x) :
    B ≤ τ * ((φ w).toReal - (φ x).toReal + max 0 (-lam) * Fsq w x) := by
  cases H with
  | angle hξ hη hc =>
    have hν : -max 0 (-lam) ≤ lam := by linarith only [le_max_right 0 (-lam)]
    have h := (upProd_le_metricInitialDescent hξ hη).trans (initialDrop_cap hbot hτ hx hw hstep
      hη.2.1 hη.2.2 (endpointInequality_mono hc hν))
    have h' := EReal.coe_le_coe_iff.mp h
    unfold Fsq
    linarith only [h']
  | initialDrop σ _ h₀ h₁ hc hB =>
    have h := initialDrop_cap hbot hτ hx hw hstep h₀ h₁ hc
    rw [hB, EReal.coe_le_coe_iff] at h
    unfold Fsq
    linarith only [h]
  | joint hc =>
    simpa only [neg_mul, sub_neg_eq_add] using hc.credit_le hbot hτ ht hx hw hstep

theorem not_staticTestAt_of_cap_lt {φ : X → EReal} {lam τ L C : ℝ} {I : Set ℝ}
    {K : Set X} {S : X → X → X → ℝ} {a x b w : X} {ξ ζ η : ℝ → X}
    (hbot : NeverBot φ) (hτ : 0 < τ) (ht : τ ∈ I) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (hstep : IsMMStep φ τ a x)
    (hexcess : τ * ((φ w).toReal - (φ x).toReal + max 0 (-lam) * Fsq w x) +
      C * (Real.sqrt (DeltaSq ξ ζ) + dist a x ^ 2 + dist x b ^ 2) < assignedIncrement S a x b w)
    {B : ℝ} (H : ExactStepCredit φ lam I a x w ξ η B) : ¬StaticTestAt K S L C B a x b w ξ ζ := by
  intro h
  exact (not_lt_of_ge (h.node.trans (add_le_add (H.le_cap hbot hτ ht hx hw hstep) le_rfl))) hexcess

end CurvatureSign
