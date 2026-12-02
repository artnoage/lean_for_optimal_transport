module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.C1Perturbation
public import GradientFlows.Ch1.DoublyNonlinear
public import GradientFlows.Ch1.VectorDerivative

/-!
# AGS Remark 1.4.6: the upper chain rule in Banach spaces

For `φ` convex and lower semicontinuous (or a `C¹` perturbation of such), and `v ∈ AC(I; B)` with
`‖∂°φ(v)‖_* |v'| ∈ L¹(I)`:

* `upperChainRule_convex`, `upperChainRule_add_c1` : `φ ∘ v` is absolutely continuous and
  `|(φ ∘ v)'| ≤ ‖∂°φ(v)‖_* |v'|` a.e. — (1.4.21), in every real normed space;
* `chainRule_convex`, `chainRule_add_c1` : where `v` is differentiable a.e. (the book: when `B` has
  the Radon–Nikodým property), `(φ ∘ v)'(t) = ⟨ξ, v'(t)⟩` for every `ξ ∈ ∂φ(v(t))`, a.e.;
* `chainRule_convex_finDim` : in finite dimension the differentiability is automatic.

## Representation

`φ ∘ v` is the real function `t ↦ (φ (v t)).toReal`; the hypothesis that `v` meets `dom φ` at one
time `t₀` makes it finite on all of `I` (`IsStrongUpperGradient.mem_dom_of_lintegral_lt_top`). The
book's "Radon–Nikodým property" is replaced by the explicit hypothesis that `v` is differentiable
a.e. on `I`, which is what the property is used for.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The chain rule along a curve, for a functional with a strong upper gradient `g` along which the
curve has finite energy: where `v` is differentiable, `(φ ∘ v)'(t) = ⟨ξ, v'(t)⟩` for every Fréchet
subgradient `ξ ∈ ∂φ(v t)`, for a.e. `t ∈ I`. -/
theorem chainRule_of_isStrongUpperGradient {φ : B → EReal} (hnb : NeverBot φ) {g : B → ℝ≥0∞}
    (hg : IsStrongUpperGradient φ g) {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → B} (hv : IsACp 1 v I) (hint : ∫⁻ r in I, g (v r) * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) :
    ∀ᵐ t, t ∈ I → DifferentiableAt ℝ v t →
      ∀ ξ ∈ frechetSubdiff φ (v t), deriv (fun r => (φ (v r)).toReal) t = ξ (deriv v t) := by
  set ϕ : ℝ → ℝ := fun r => (φ (v r)).toReal with hϕ
  have hdom : ∀ t ∈ I, v t ∈ dom φ := fun t ht =>
    hg.mem_dom_of_lintegral_lt_top hnb hIo hI hv hint ht₀ hv₀ ht
  have hϕu : ∀ᵐ t, t ∈ I → φ (v t) = (ϕ t : EReal) := Eventually.of_forall fun t ht =>
    (EReal.coe_toReal (hdom t ht).ne (hnb _)).symm
  have hϕAC := (hg.isACp_comp hnb hIo hI hv hint ht₀ hv₀).1
  have hϕdiff : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ ϕ t :=
    (ae_restrict_iff' hIo.measurableSet).1 (hϕAC.ae_differentiableAt hI le_rfl)
  filter_upwards [ae_chain_rule_frechetSubdiff hnb hIo hϕu, hϕdiff] with t h1 h2 ht hvt ξ hξ
  exact h1 ht hvt (h2 ht) ξ hξ

/-! ### Convex functionals -/

section Convex

variable {φ : B → EReal} (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
  (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal))
include hlsc hnb hconv

/-- **AGS Remark 1.4.6, (1.4.21)**, convex case: `φ ∘ v` is absolutely continuous and
`|(φ ∘ v)'| ≤ ‖∂°φ(v)‖_* |v'|` a.e., in every real normed space. -/
theorem upperChainRule_convex {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → B} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, (subdiffNorm φ (v r)).toENNReal * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) :
    IsACp 1 (fun t => (φ (v t)).toReal) I ∧
      ∀ᵐ t, t ∈ I → ENNReal.ofReal |deriv (fun r => (φ (v r)).toReal) t| ≤
        (subdiffNorm φ (v t)).toENNReal * metricDeriv v t := by
  have hg := isStrongUpperGradient_subdiffNorm_of_convex hlsc hnb hconv
  exact ⟨(hg.isACp_comp hnb hIo hI hv hint ht₀ hv₀).1,
    hg.ae_abs_deriv_le hnb hIo hI hv hint ht₀ hv₀⟩

/-- **AGS Remark 1.4.6**, chain rule, convex case: if `v` is differentiable a.e. on `I`, then
`(φ ∘ v)'(t) = ⟨ξ, v'(t)⟩` for every `ξ ∈ ∂φ(v(t))`, for a.e. `t ∈ I`. -/
theorem chainRule_convex {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → B} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, (subdiffNorm φ (v r)).toENNReal * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) (hdiff : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ v t) :
    ∀ᵐ t, t ∈ I →
      ∀ ξ ∈ frechetSubdiff φ (v t), deriv (fun r => (φ (v r)).toReal) t = ξ (deriv v t) := by
  filter_upwards [chainRule_of_isStrongUpperGradient hnb
    (isStrongUpperGradient_subdiffNorm_of_convex hlsc hnb hconv) hIo hI hv hint ht₀ hv₀,
    hdiff] with t h1 h2 ht using h1 ht (h2 ht)

/-- **AGS Remark 1.4.6**, chain rule, convex case in finite dimension (no extra hypothesis). -/
theorem chainRule_convex_finDim [FiniteDimensional ℝ B] {I : Set ℝ} (hIo : IsOpen I)
    (hI : I.OrdConnected) {v : ℝ → B} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, (subdiffNorm φ (v r)).toENNReal * metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom φ) :
    ∀ᵐ t, t ∈ I →
      ∀ ξ ∈ frechetSubdiff φ (v t), deriv (fun r => (φ (v r)).toReal) t = ξ (deriv v t) :=
  chainRule_convex hlsc hnb hconv hIo hI hv hint ht₀ hv₀
    ((ae_restrict_iff' hIo.measurableSet).1 (hv.ae_differentiableAt hI le_rfl))

end Convex

/-! ### `C¹` perturbations of convex functionals -/

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- Adding a real-valued function keeps a functional `> -∞`. -/
theorem neverBot_add_real {φ₁ : B → EReal} (hnb : NeverBot φ₁) (φ₂ : B → ℝ) :
    NeverBot (fun x => φ₁ x + (φ₂ x : EReal)) := fun x h => by
  rcases EReal.add_eq_bot_iff.1 h with h | h
  · exact hnb x h
  · exact EReal.coe_ne_bot _ h

section C1

variable {φ₁ : B → EReal} (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
  (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal)) {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
include hlsc hnb hconv hφ₂

/-- **AGS Remark 1.4.6, (1.4.21)**, for `φ = φ₁ + φ₂` with `φ₁` convex lsc and `φ₂ ∈ C¹`. -/
theorem upperChainRule_add_c1 {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → B} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, (subdiffNorm (fun y => φ₁ y + (φ₂ y : EReal)) (v r)).toENNReal *
      metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom (fun y => φ₁ y + (φ₂ y : EReal))) :
    IsACp 1 (fun t => (φ₁ (v t) + (φ₂ (v t) : EReal)).toReal) I ∧
      ∀ᵐ t, t ∈ I → ENNReal.ofReal |deriv (fun r => (φ₁ (v r) + (φ₂ (v r) : EReal)).toReal) t| ≤
        (subdiffNorm (fun y => φ₁ y + (φ₂ y : EReal)) (v t)).toENNReal * metricDeriv v t := by
  have hnb' := neverBot_add_real hnb φ₂
  have hg := isStrongUpperGradient_subdiffNorm_add_c1 hlsc hnb hconv hφ₂
  exact ⟨(hg.isACp_comp hnb' hIo hI hv hint ht₀ hv₀).1,
    hg.ae_abs_deriv_le hnb' hIo hI hv hint ht₀ hv₀⟩

/-- **AGS Remark 1.4.6**, chain rule for `φ₁ + φ₂`, where `v` is differentiable a.e. -/
theorem chainRule_add_c1 {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    {v : ℝ → B} (hv : IsACp 1 v I)
    (hint : ∫⁻ r in I, (subdiffNorm (fun y => φ₁ y + (φ₂ y : EReal)) (v r)).toENNReal *
      metricDeriv v r < ⊤)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : v t₀ ∈ dom (fun y => φ₁ y + (φ₂ y : EReal)))
    (hdiff : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ v t) :
    ∀ᵐ t, t ∈ I → ∀ ξ ∈ frechetSubdiff (fun y => φ₁ y + (φ₂ y : EReal)) (v t),
      deriv (fun r => (φ₁ (v r) + (φ₂ (v r) : EReal)).toReal) t = ξ (deriv v t) := by
  filter_upwards [chainRule_of_isStrongUpperGradient (neverBot_add_real hnb φ₂)
    (isStrongUpperGradient_subdiffNorm_add_c1 hlsc hnb hconv hφ₂) hIo hI hv hint ht₀ hv₀,
    hdiff] with t h1 h2 ht using h1 ht (h2 ht)

end C1

end GradientFlows
