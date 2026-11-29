module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.LETLogContact
public import EVIPaper.Found.E.LETTightFactors
public import EVIPaper.Found.E.LETDensitySufficiency
import Mathlib.Tactic

/-! codex. The contact and marginal characterization of minimizing LET plans,
LMS23 Theorem 3.3(2). Every statement applies to finite measures and includes both
poles of the extended logarithmic potentials. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Along a finite logarithmic contact the exponential factors multiply to the clipped cosine squared. -/
theorem dualFactor_product_of_logFiniteContact (hτ : 0 < τ) {z : X × X}
    (hz : z ∈ logFiniteContact τ f g) :
    dualSourceFactor τ (f z.1) * dualTargetFactor τ (g z.2) =
      ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) := by
  obtain ⟨hd, a, b, ha, hb, he⟩ := hz
  have hs := exp_eq_hopfLaxCos_of_log_contact hτ dist_nonneg hd he
  rw [ha, hb, dualSourceFactor, dualTargetFactor, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.exp_coe, EReal.exp_coe, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    show (2 * τ) * a + -(2 * τ) * b = τ * (a - b) + τ * (a - b) by ring,
    Real.exp_add, hs, pow_two]

/-- Any finite optimizer has precisely the stated marginal measures and is carried by finite contact. -/
theorem IsBorelOptimalDualPair.marginals_and_finite_contact (h : IsBorelOptimalDualPair μ ν τ f g)
    (hτ : 0 < τ) (η : FiniteMeasure (X × X))
    (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π) :
    μ.toMeasure.withDensity (fun x ↦ dualSourceFactor τ (f x)) = η.toMeasure.fst ∧
      ν.toMeasure.withDensity (fun y ↦ dualTargetFactor τ (g y)) = η.toMeasure.snd ∧
      ∀ᵐ z ∂η.toMeasure, z ∈ logFiniteContact τ f g := by
  obtain ⟨hm, hn⟩ := marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)
  let γ : OrdinaryPlan μ ν := ⟨η, hm, hn⟩
  have hγ : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1 := fun π ↦ hmin π.1
  obtain ⟨h₀, h₁⟩ := h.factors_ae_eq_rnDeriv hτ γ hγ
  exact ⟨(withDensity_congr_ae h₀).trans (Measure.withDensity_rnDeriv_eq _ _ hm),
    (withDensity_congr_ae h₁).trans (Measure.withDensity_rnDeriv_eq _ _ hn),
    h.ae_real_contact hτ γ hγ⟩

/-- The transport support of every optimizer lies in the closed, extended contact set. -/
theorem IsBorelOptimalDualPair.support_subset_logContactSet (h : IsBorelOptimalDualPair μ ν τ f g)
    (hτ : 0 < τ) (hf : LowerSemicontinuous f) (hg : UpperSemicontinuous g)
    (η : FiniteMeasure (X × X))
    (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π) :
    η.toMeasure.support ⊆ logContactSet τ f g := by
  have hfin := (h.marginals_and_finite_contact hτ η hmin).2.2
  exact Measure.support_subset_of_isClosed (isClosed_logContactSet_of_admissible hτ hf hg h.admissible)
    (hfin.mono fun _ hz ↦ Or.inl hz)

/-- The two marginals of an optimizer are carried by the open one-sided domains of the potentials. -/
theorem IsBorelOptimalDualPair.marginals_concentrated_on_open_domains
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hf : LowerSemicontinuous f) (hg : UpperSemicontinuous g) (η : FiniteMeasure (X × X))
    (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π) :
    IsOpen {x | ⊥ < f x} ∧ IsOpen {y | g y < ⊤} ∧
      (∀ᵐ x ∂η.toMeasure.fst, ⊥ < f x) ∧ ∀ᵐ y ∂η.toMeasure.snd, g y < ⊤ := by
  have h₀ := hf.isOpen_preimage ⊥
  have h₁ := hg.isOpen_preimage ⊤
  have hfin := (h.marginals_and_finite_contact hτ η hmin).2.2
  refine ⟨h₀, h₁, (ae_map_iff measurable_fst.aemeasurable h₀.measurableSet).mpr ?_,
    (ae_map_iff measurable_snd.aemeasurable h₁.measurableSet).mpr ?_⟩
  · filter_upwards [hfin] with z hz
    obtain ⟨_, a, _, ha, _, _⟩ := hz
    exact (lt_of_lt_of_eq (EReal.bot_lt_coe a) ha.symm)
  · filter_upwards [hfin] with z hz
    obtain ⟨_, _, b, _, hb, _⟩ := hz
    exact hb.trans_lt (EReal.coe_lt_top b)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- A plan with the prescribed exponential marginals cannot charge either distant pole in the contact
set. This only requires measurable potentials and concentration on extended contact. -/
theorem ae_logFiniteContact_of_marginals (hτ : 0 < τ) (mf : Measurable f) (mg : Measurable g)
    {η : FiniteMeasure (X × X)}
    (hfst : μ.toMeasure.withDensity (fun x ↦ dualSourceFactor τ (f x)) = η.toMeasure.fst)
    (hsnd : ν.toMeasure.withDensity (fun y ↦ dualTargetFactor τ (g y)) = η.toMeasure.snd)
    (hc : ∀ᵐ z ∂η.toMeasure, z ∈ logContactSet τ f g) :
    ∀ᵐ z ∂η.toMeasure, z ∈ logFiniteContact τ f g := by
  have hA : ∀ᵐ x ∂η.toMeasure.fst, dualSourceFactor τ (f x) ≠ 0 := by
    rw [← hfst]
    apply (ae_withDensity_iff (show Measurable (fun x ↦ dualSourceFactor τ (f x)) from
      (measurable_dualSourceFactor τ).comp mf)).mpr
    exact Eventually.of_forall fun _ ↦ id
  have hB : ∀ᵐ y ∂η.toMeasure.snd, dualTargetFactor τ (g y) ≠ 0 := by
    rw [← hsnd]
    apply (ae_withDensity_iff (show Measurable (fun x ↦ dualTargetFactor τ (g x)) from
      (measurable_dualTargetFactor τ).comp mg)).mpr
    exact Eventually.of_forall fun _ ↦ id
  have hτ₂ : 0 < 2 * τ := by positivity
  filter_upwards [hc, ae_of_ae_map measurable_fst.aemeasurable hA,
    ae_of_ae_map measurable_snd.aemeasurable hB] with z hz ha hb
  rcases hz with hfin | ⟨_, hbot | htop⟩
  · exact hfin
  · exact (ha (by rw [hbot, dualSourceFactor, EReal.coe_mul_bot_of_pos hτ₂, EReal.exp_bot])).elim
  · exact (hb (by rw [htop, dualTargetFactor, EReal.coe_mul_top_of_neg (neg_lt_zero.mpr hτ₂),
      EReal.exp_bot])).elim

/-- Converse of LMS23 Theorem 3.3(2), even for a merely Borel admissible pair of potentials. -/
theorem minimizes_of_marginals_and_support_logContactSet (hτ : 0 < τ)
    (mf : Measurable f) (mg : Measurable g)
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      g y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal))
    (η : FiniteMeasure (X × X))
    (hfst : μ.toMeasure.withDensity (fun x ↦ dualSourceFactor τ (f x)) = η.toMeasure.fst)
    (hsnd : ν.toMeasure.withDensity (fun y ↦ dualTargetFactor τ (g y)) = η.toMeasure.snd)
    (hsupp : η.toMeasure.support ⊆ logContactSet τ f g) :
    ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π := by
  let A (x : X) := dualSourceFactor τ (f x)
  let B (y : X) := dualTargetFactor τ (g y)
  have mA : Measurable A := (measurable_dualSourceFactor τ).comp mf
  have mB : Measurable B := (measurable_dualTargetFactor τ).comp mg
  have hA : η.toMeasure.fst.rnDeriv μ =ᵐ[μ.toMeasure] A := by
    rw [← hfst]
    exact Measure.rnDeriv_withDensity _ mA
  have hB : η.toMeasure.snd.rnDeriv ν =ᵐ[ν.toMeasure] B := by
    rw [← hsnd]
    exact Measure.rnDeriv_withDensity _ mB
  have cA : ∀ᵐ x ∂μ.toMeasure, A x < ⊤ := by
    filter_upwards [hA, Measure.rnDeriv_lt_top η.toMeasure.fst μ.toMeasure] with x h ht
    exact h ▸ ht
  have cB : ∀ᵐ y ∂ν.toMeasure, B y < ⊤ := by
    filter_upwards [hB, Measure.rnDeriv_lt_top η.toMeasure.snd ν.toMeasure] with y h ht
    exact h ▸ ht
  have hc := ae_logFiniteContact_of_marginals hτ mf mg hfst hsnd
    ((show ∀ᵐ z ∂η.toMeasure, z ∈ η.toMeasure.support from Measure.support_mem_ae).mono
      fun _ hz ↦ hsupp hz)
  apply minimizes_of_density_contact η mA mB hfst hsnd (measurableSet_lt mA measurable_const)
    (measurableSet_lt mB measurable_const) cA cB
  · exact fun x hx y hy ↦ ofReal_cos_sq_le_dualFactor_product hτ dist_nonneg (LT.lt.ne hx)
      (LT.lt.ne hy) (hadm x y)
  · exact hc.mono fun _ hz ↦ dualFactor_product_of_logFiniteContact hτ hz

/-- For an optimal semicontinuous pair the support and its two marginal identities characterize all
optimal LET plans, with the full finite-plan objective. -/
theorem IsBorelOptimalDualPair.minimizes_iff_marginals_and_support
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hf : LowerSemicontinuous f) (hg : UpperSemicontinuous g) (η : FiniteMeasure (X × X)) :
    (∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π) ↔
      μ.toMeasure.withDensity (fun x ↦ dualSourceFactor τ (f x)) = η.toMeasure.fst ∧
      ν.toMeasure.withDensity (fun y ↦ dualTargetFactor τ (g y)) = η.toMeasure.snd ∧
      η.toMeasure.support ⊆ logContactSet τ f g := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hfst, hsnd, hsupp⟩ ↦
    minimizes_of_marginals_and_support_logContactSet hτ h.measurable_source h.measurable_target
      h.admissible η hfst hsnd hsupp⟩
  obtain ⟨hs, ht, _⟩ := h.marginals_and_finite_contact hτ η hmin
  exact ⟨hs, ht, h.support_subset_logContactSet hτ hf hg η hmin⟩

end EVIPaper.LogEntropyTransport
