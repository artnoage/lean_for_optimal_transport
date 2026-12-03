module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch5.WeakHilbertConvergence
public import GradientFlows.Ch5.StrongHilbertConvergence
public import GradientFlows.Ch5.InnerProductLimits
public import GradientFlows.Ch5.PlanTightness
public import GradientFlows.Ch5.PlanIntegrability
public import GradientFlows.Ch5.Disintegration
public import GradientFlows.Ch5.MetricLp
public import GradientFlows.Ch5.Tightness

/-!
# Barycentric projections and convergence of vector fields

Formalises `AGS-5.4.2` (Definitions 5.4.2–5.4.3, pp. 126–127) and `AGS-5.4.4` (Theorem 5.4.4,
pp. 127–128) of Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008).

## Main definitions
* `GradientFlows.barycentricProjection` — Definition 5.4.2, `(5.4.9)`: the barycentric projection
  `γ̄(x₁) = ∫ x₂ dγ_{x₁}(x₂)` of a plan `γ ∈ P(X × X)`.
* `GradientFlows.WeaklyConvergesVec` — Definition 5.4.3, `(5.4.10)`: weak convergence of vector
  fields `v_n ∈ L¹(μ_n; X)` to `v ∈ L¹(μ; X)` tested against cylindrical functions and basis
  vectors.
* `GradientFlows.StronglyConvergesVecLp` — Definition 5.4.3, `(5.4.11)`: strong convergence in `L^p`.
* `GradientFlows.WeakNormData.toWeakNormProd`, `GradientFlows.WeakNormData.toWeakNormLeftProb` —
  Borel bijections identifying `P(X × X)` with `P(X_ϖ × X_ϖ)` and `P(X_ϖ × X)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Section 1: Barycentric projection (Definition 5.4.2, p. 126, `(5.4.9)`) -/

section BarycentricProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Definition 5.4.2 (`(5.4.9)`)**: the barycentric projection `γ̄(x₁) = ∫ x₂ dγ_{x₁}(x₂)` of a
probability plan `γ ∈ P(X × X)` with respect to its canonical conditional kernel. -/
noncomputable def barycentricProjection (γ : ProbabilityMeasure (X × X)) (x : X) : X :=
  ∫ y, y ∂(γ : Measure (X × X)).condKernel x

/-- `barycentricProjection γ` agrees a.e. with the fibrewise Bochner integral of any disintegration
kernel `κ` of `γ`. -/
theorem barycentricProjection_ae_eq_of_disintegration (γ : ProbabilityMeasure (X × X))
    (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : (γ : Measure (X × X)).fst ⊗ₘ κ = (γ : Measure (X × X))) :
    barycentricProjection γ =ᵐ[(γ : Measure (X × X)).fst] fun x => ∫ y, y ∂κ x := by
  have hae : κ =ᵐ[(γ : Measure (X × X)).fst] (γ : Measure (X × X)).condKernel :=
    ae_eq_disintegration_prod (γ : Measure (X × X)) hκ ((γ : Measure (X × X)).disintegrate _)
  filter_upwards [hae] with x hx
  simp only [barycentricProjection, hx]

/-- The barycentric projection is strongly measurable. -/
theorem stronglyMeasurable_barycentricProjection (γ : ProbabilityMeasure (X × X)) :
    StronglyMeasurable (barycentricProjection γ) :=
  (measurable_snd.stronglyMeasurable : StronglyMeasurable (Prod.snd : X × X → X)).integral_kernel_prod_right'
    (κ := (γ : Measure (X × X)).condKernel)

/-- The barycentric projection is Borel measurable. -/
theorem measurable_barycentricProjection (γ : ProbabilityMeasure (X × X)) :
    Measurable (barycentricProjection γ) :=
  (stronglyMeasurable_barycentricProjection γ).measurable

omit [InnerProductSpace ℝ X] in
/-- If the second coordinate is `γ`-integrable, then `γ_{x₁}` has finite first moment for
`γ.fst`-a.e. `x₁`. -/
theorem ae_integrable_condKernel_of_integrable_snd {γ : ProbabilityMeasure (X × X)}
    (h : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X))) :
    ∀ᵐ x ∂(γ : Measure (X × X)).fst, Integrable id ((γ : Measure (X × X)).condKernel x) := by
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  rw [← hdis] at h
  exact ((Measure.integrable_compProd_iff (f := (Prod.snd : X × X → X))
    h.aestronglyMeasurable).mp h).1

/-- If `x₂ ∈ L¹(γ; X)`, then the barycentric projection `γ̄` is integrable with respect to the
first marginal `γ.fst`, with `∫ ‖γ̄(x₁)‖ dγ.fst ≤ ∫ ‖x₂‖ dγ`. -/
theorem integrable_barycentricProjection {γ : ProbabilityMeasure (X × X)}
    (h : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X))) :
    Integrable (barycentricProjection γ) (γ : Measure (X × X)).fst ∧
      ∫ x, ‖barycentricProjection γ x‖ ∂(γ : Measure (X × X)).fst ≤
        ∫ z, ‖z.2‖ ∂(γ : Measure (X × X)) := by
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  have hcomp : Integrable (Prod.snd : X × X → X)
      ((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) := by
    rwa [hdis]
  have hnorm_int : Integrable (fun x => ∫ y, ‖y‖ ∂(γ : Measure (X × X)).condKernel x)
      (γ : Measure (X × X)).fst :=
    ((Measure.integrable_compProd_iff hcomp.aestronglyMeasurable).mp hcomp).2
  have hbound : ∀ x, ‖barycentricProjection γ x‖ ≤
      ∫ y, ‖y‖ ∂(γ : Measure (X × X)).condKernel x := fun x =>
    norm_integral_le_integral_norm _
  have hint : Integrable (barycentricProjection γ) (γ : Measure (X × X)).fst :=
    hnorm_int.mono' (stronglyMeasurable_barycentricProjection γ).aestronglyMeasurable
      (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc ∫ x, ‖barycentricProjection γ x‖ ∂(γ : Measure (X × X)).fst
      ≤ ∫ x, ∫ y, ‖y‖ ∂(γ : Measure (X × X)).condKernel x ∂(γ : Measure (X × X)).fst :=
        integral_mono hint.norm hnorm_int hbound
    _ = ∫ z, ‖z.2‖ ∂((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) :=
        (Measure.integral_compProd hcomp.norm).symm
    _ = ∫ z, ‖z.2‖ ∂(γ : Measure (X × X)) := by rw [hdis]

/-- Key integral identity of the barycentric projection: for every bounded measurable `φ : X → ℝ`
and every `y ∈ X`, `∫ φ(x₁) ⟨y, γ̄(x₁)⟩ dγ.fst = ∫ φ(x₁) ⟨y, x₂⟩ dγ`. -/
theorem integral_mul_inner_barycentricProjection {γ : ProbabilityMeasure (X × X)}
    (h : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)))
    {φ : X → ℝ} (hφm : Measurable φ) {C : ℝ} (hφC : ∀ x, |φ x| ≤ C) (y : X) :
    ∫ x, φ x * ⟪y, barycentricProjection γ x⟫ ∂(γ : Measure (X × X)).fst =
      ∫ z, φ z.1 * ⟪y, z.2⟫ ∂(γ : Measure (X × X)) := by
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  have hae := ae_integrable_condKernel_of_integrable_snd h
  have hint_prod : Integrable (fun z : X × X => φ z.1 * ⟪y, z.2⟫) (γ : Measure (X × X)) := by
    have hsm : AEStronglyMeasurable (fun z : X × X => φ z.1 * ⟪y, z.2⟫) (γ : Measure (X × X)) :=
      ((hφm.comp measurable_fst).mul (continuous_inner.measurable.comp
        (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    refine ((h.norm.const_mul (max C 0 * ‖y‖)).mono' hsm (Eventually.of_forall fun z => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ z.1| * |⟪y, z.2⟫|
        ≤ max C 0 * (‖y‖ * ‖z.2‖) :=
          mul_le_mul ((hφC z.1).trans (le_max_left _ _)) (abs_real_inner_le_norm y z.2)
            (abs_nonneg _) (le_max_right _ _)
      _ = max C 0 * ‖y‖ * ‖z.2‖ := by ring
  have hint_comp : Integrable (fun z : X × X => φ z.1 * ⟪y, z.2⟫)
      ((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) := by
    rwa [hdis]
  have hcp := Measure.integral_compProd (μ := (γ : Measure (X × X)).fst)
    (κ := (γ : Measure (X × X)).condKernel) (E := ℝ)
    (f := fun z : X × X => φ z.1 * ⟪y, z.2⟫) hint_comp
  conv_rhs => rw [← hdis, hcp]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  have h1 : ∫ b : X, φ x * ⟪y, b⟫ ∂(γ : Measure (X × X)).condKernel x =
      φ x * ∫ b : X, ⟪y, b⟫ ∂(γ : Measure (X × X)).condKernel x :=
    integral_const_mul (φ x) (fun b : X => ⟪y, b⟫)
  rw [h1, barycentricProjection, ← integral_inner (f := fun b : X => b) hx y]

/-- The barycentric projection of a graph plan `(i × v)#μ` is `μ`-a.e. equal to `v`. -/
theorem barycentricProjection_graphPlan (μ : ProbabilityMeasure X) {v : X → X}
    (hv : Integrable v (μ : Measure X)) :
    barycentricProjection (graphPlan μ v) =ᵐ[(μ : Measure X)] v := by
  have hfst : ((graphPlan μ v : ProbabilityMeasure (X × X)) : Measure (X × X)).fst =
      (μ : Measure X) :=
    (graphPlan_mem_transportPlans μ hv.aemeasurable).1
  let v' : X → X := hv.aemeasurable.mk v
  have hv'_meas : Measurable v' := hv.aemeasurable.measurable_mk
  have hv'_ae : v =ᵐ[(μ : Measure X)] v' := hv.aemeasurable.ae_eq_mk
  let κ : Kernel X X := Kernel.deterministic v' hv'_meas
  have hdis : ((graphPlan μ v : ProbabilityMeasure (X × X)) : Measure (X × X)).fst ⊗ₘ κ =
      ((graphPlan μ v : ProbabilityMeasure (X × X)) : Measure (X × X)) := by
    rw [hfst, Measure.compProd_deterministic]
    change (μ : Measure X).map (fun x => (x, v' x)) = (μ : Measure X).map (fun x => (x, v x))
    refine Measure.map_congr ?_
    filter_upwards [hv'_ae] with x hx
    exact Prod.ext rfl hx.symm
  have hbar := barycentricProjection_ae_eq_of_disintegration (graphPlan μ v) κ hdis
  rw [hfst] at hbar
  filter_upwards [hbar, hv'_ae] with x hbx hvx
  rw [hbx, hvx]
  simp [κ, Kernel.deterministic_apply]

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A lower semicontinuous convex function `g : X → EReal` is weakly lower semicontinuous
(Mazur's lemma via Hahn–Banach). -/
theorem lowerSemicontinuous_weakSpace_of_convex {g : X → EReal}
    (hc : Convex ℝ {z : X × ℝ | g z.1 ≤ (z.2 : EReal)})
    (hls : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm x)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have hpre : (fun x : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm x)) ⁻¹' Iic y =
      (toWeakSpace ℝ X).symm ⁻¹' {x : X | g x ≤ y} := rfl
  rw [hpre]
  rcases eq_or_ne y ⊤ with rfl | hyt
  · simp
  have hS_closed : IsClosed {x : X | g x ≤ y} := hls.isClosed_preimage y
  have hS_conv : Convex ℝ {x : X | g x ≤ y} := by
    intro x hx z hz a b ha hb hab
    change g x ≤ y at hx
    change g z ≤ y at hz
    change g (a • x + b • z) ≤ y
    rcases eq_or_ne y ⊥ with rfl | hyb
    · by_contra hne
      have hgt : ⊥ < g (a • x + b • z) := bot_lt_iff_ne_bot.mpr (fun h => hne h.le)
      have hle_all : ∀ r : ℝ, g (a • x + b • z) ≤ (r : EReal) := fun r => by
        have hcomb := hc (show (x, r) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} from hx.trans bot_le)
          (show (z, r) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} from hz.trans bot_le) ha hb hab
        have h2 : (a • (x, r) + b • (z, r)).2 = r := by
          change a * r + b * r = r; rw [← add_mul, hab, one_mul]
        have h1 : (a • (x, r) + b • (z, r)).1 = a • x + b • z := rfl
        change g (a • (x, r) + b • (z, r)).1 ≤ ((a • (x, r) + b • (z, r)).2 : EReal) at hcomb
        rwa [h1, h2] at hcomb
      rcases eq_or_ne (g (a • x + b • z)) ⊤ with ht | ht
      · have := hle_all 0; rw [ht] at this; exact absurd this (by simp)
      · have h1 := hle_all ((g (a • x + b • z)).toReal - 1)
        rw [← EReal.coe_toReal ht hgt.ne', EReal.coe_le_coe_iff] at h1
        have h2 : (g (a • x + b • z)).toReal ≤ (g (a • x + b • z)).toReal - 1 := by simpa using h1
        linarith
    · let r : ℝ := y.toReal
      have hy : (r : EReal) = y := EReal.coe_toReal hyt hyb
      have hcomb := hc (show (x, r) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} by
          change g x ≤ (r : EReal); rwa [hy])
        (show (z, r) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} by
          change g z ≤ (r : EReal); rwa [hy]) ha hb hab
      have h2 : (a • (x, r) + b • (z, r)).2 = r := by
        change a * r + b * r = r; rw [← add_mul, hab, one_mul]
      have h1 : (a • (x, r) + b • (z, r)).1 = a • x + b • z := rfl
      change g (a • (x, r) + b • (z, r)).1 ≤ ((a • (x, r) + b • (z, r)).2 : EReal) at hcomb
      rwa [h1, h2, hy] at hcomb
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hx₀S : (toWeakSpace ℝ X).symm x₀ ∉ {x : X | g x ≤ y} := hx₀
  obtain ⟨L, b, hb, hsep⟩ := geometric_hahn_banach_point_closed hS_conv hS_closed hx₀S
  have hLcont : Continuous (fun z : WeakSpace ℝ X => L ((toWeakSpace ℝ X).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip L
  refine Filter.mem_of_superset ((isOpen_lt hLcont continuous_const).mem_nhds hb) ?_
  intro z hz hmem
  exact not_lt.mpr (le_of_lt (hsep _ hmem)) hz

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Continuous affine lower bound for a proper convex l.s.c. function `g : X → (-∞, +∞]`. -/
theorem exists_affine_le_of_convex_lsc {g : X → EReal}
    (hnb : ∀ x, g x ≠ ⊥) (hproper : ∃ x, g x ≠ ⊤)
    (hc : Convex ℝ {z : X × ℝ | g z.1 ≤ (z.2 : EReal)}) (hls : LowerSemicontinuous g) :
    ∃ (L : X →L[ℝ] ℝ) (c : ℝ), ∀ x, ((L x + c : ℝ) : EReal) ≤ g x := by
  obtain ⟨x₀, hx₀⟩ := hproper
  let a := (g x₀).toReal
  have ha : (a : EReal) = g x₀ := EReal.coe_toReal hx₀ (hnb x₀)
  have hclosed : IsClosed {z : X × ℝ | g z.1 ≤ (z.2 : EReal)} :=
    hls.isClosed_epigraph.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  have hnot : (x₀, a - 1) ∉ {z : X × ℝ | g z.1 ≤ (z.2 : EReal)} := by
    change ¬ g x₀ ≤ ((a - 1 : ℝ) : EReal)
    rw [← ha, EReal.coe_le_coe_iff]; linarith
  obtain ⟨Λ, b, hb, hsep⟩ := geometric_hahn_banach_point_closed hc hclosed hnot
  let d := Λ (0, 1)
  have hsplit (x : X) (t : ℝ) : Λ (x, t) = Λ (x, 0) + t * d := by
    have heq : (x, t) = (x, 0) + t • ((0, 1) : X × ℝ) := by ext <;> simp
    rw [heq, map_add, map_smul]; rfl
  have hpos : 0 < d := by
    have hs := hsep (x₀, a) (show g x₀ ≤ (a : EReal) from ha.ge)
    rw [hsplit] at hb hs
    nlinarith
  let L : X →L[ℝ] ℝ := (-(d⁻¹)) • (Λ.comp (ContinuousLinearMap.inl ℝ X ℝ))
  refine ⟨L, b / d, fun x => ?_⟩
  rcases eq_or_ne (g x) ⊤ with ht | ht
  · rw [ht]; exact le_top
  · have hh := EReal.coe_toReal ht (hnb x)
    have hs := hsep (x, (g x).toReal) (show g x ≤ ((g x).toReal : EReal) from hh.ge)
    rw [hsplit] at hs
    rw [← hh, EReal.coe_le_coe_iff]
    change -(d⁻¹) * Λ (x, 0) + b / d ≤ (g x).toReal
    have hmul : b - Λ (x, 0) ≤ (g x).toReal * d := by linarith
    have hdiv := (div_le_iff₀ hpos).mpr hmul
    linarith [show -(d⁻¹) * Λ (x, 0) + b / d = (b - Λ (x, 0)) / d by ring]

/-- Helper: `EReal` decomposition into positive and negative `ENNReal` parts when `z ≠ ⊥`. -/
private theorem ereal_eq_toENNReal_sub {z : EReal} (hz : z ≠ ⊥) :
    z = (z.toENNReal : EReal) - ((-z).toENNReal : EReal) := by
  induction z using EReal.rec with
  | bot => exact absurd rfl hz
  | top => simp
  | coe r =>
    have hpos : ((r : EReal).toENNReal : EReal) = (max r 0 : ℝ) := by
      simp [EReal.toENNReal, EReal.coe_ennreal_ofReal]
    have hneg : ((-(r : EReal)).toENNReal : EReal) = (max (-r) 0 : ℝ) := by
      rw [← EReal.coe_neg]
      simp [EReal.toENNReal, EReal.coe_ennreal_ofReal]
    rw [hpos, hneg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rcases le_total 0 r with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]

/-- Helper: `a - b ≤ c - d` in `EReal` with `b, d ≠ ∞` implies `a + d ≤ c + b` in `ℝ≥0∞`. -/
private theorem ennreal_add_le_of_ereal_sub_le {a b c d : ℝ≥0∞} (hb : b ≠ ∞) (hd : d ≠ ∞)
    (h : (a : EReal) - (b : EReal) ≤ (c : EReal) - (d : EReal)) :
    a + d ≤ c + b := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  rcases eq_or_ne a ∞ with rfl | ha
  · exfalso
    have hL : ((∞ : ℝ≥0∞) : EReal) - (b : EReal) = ⊤ := by
      rw [EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hb)]
    have hR : (c : EReal) - (d : EReal) = ((c.toReal - d.toReal : ℝ) : EReal) := by
      have hc' : (c : EReal) = ((c.toReal : ℝ) : EReal) := by
        rw [← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hc) (EReal.coe_ennreal_ne_bot c),
          EReal.toReal_coe_ennreal]
      have hd' : (d : EReal) = ((d.toReal : ℝ) : EReal) := by
        rw [← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hd) (EReal.coe_ennreal_ne_bot d),
          EReal.toReal_coe_ennreal]
      rw [hc', hd', ← EReal.coe_sub]
    rw [hL, hR] at h
    exact EReal.coe_ne_top (c.toReal - d.toReal) (top_le_iff.mp h)
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hc,
    ← ENNReal.ofReal_toReal hd] at h ⊢
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Helper: `a + d ≤ c + b` in `ℝ≥0∞` with `b, d ≠ ∞` implies `a - b ≤ c - d` in `EReal`. -/
private theorem ereal_sub_le_of_ennreal_add_le {a b c d : ℝ≥0∞} (hb : b ≠ ∞) (hd : d ≠ ∞)
    (h : a + d ≤ c + b) :
    (a : EReal) - (b : EReal) ≤ (c : EReal) - (d : EReal) := by
  rcases eq_or_ne c ∞ with rfl | hc
  · rw [EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hd)]
    exact le_top
  have ha : a ≠ ∞ := by
    intro ha'
    rw [ha', top_add] at h
    exact ENNReal.add_ne_top.mpr ⟨hc, hb⟩ (top_le_iff.mp h)
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hc,
    ← ENNReal.ofReal_toReal hd] at h ⊢
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at h
  simp only [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  linarith

/-- Integrated Jensen inequality for the barycentric projection: for every convex l.s.c.
`g : X → (-∞, +∞]` and every plan `γ ∈ P(X × X)` with integrable second coordinate,
`∫ g(γ̄(x₁)) dγ.fst ≤ ∫ g(x₂) dγ.snd`. -/
theorem erealIntegral_barycentricProjection_le {γ : ProbabilityMeasure (X × X)}
    (h : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)))
    {g : X → EReal} (hnb : ∀ x, g x ≠ ⊥)
    (hc : Convex ℝ {z : X × ℝ | g z.1 ≤ (z.2 : EReal)}) (hls : LowerSemicontinuous g) :
    erealIntegral (γ : Measure (X × X)).fst (fun x => g (barycentricProjection γ x)) ≤
      erealIntegral (γ : Measure (X × X)).snd g := by
  by_cases hproper : ∃ x, g x ≠ ⊤
  · obtain ⟨L, c, haff⟩ := exists_affine_le_of_convex_lsc hnb hproper hc hls
    have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
    have hae := ae_integrable_condKernel_of_integrable_snd h
    have hbar_int := (integrable_barycentricProjection h).1
    have hneg_bound : ∀ x : X, (-g x).toENNReal ≤ ‖L‖ₑ * ‖x‖ₑ + ‖c‖ₑ := by
      intro x
      have h1 : (-g x).toENNReal ≤ (-((L x + c : ℝ) : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (haff x))
      refine h1.trans ?_
      rw [← EReal.coe_neg, EReal.toENNReal, EReal.toReal_coe]
      calc ENNReal.ofReal (-(L x + c))
          ≤ ENNReal.ofReal (|L x| + |c|) :=
            ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (L x), neg_le_abs c])
        _ ≤ ENNReal.ofReal (‖L‖ * ‖x‖ + |c|) :=
            ENNReal.ofReal_le_ofReal (by gcongr; exact L.le_opNorm x)
        _ = ENNReal.ofReal (‖L‖ * ‖x‖) + ENNReal.ofReal |c| :=
            ENNReal.ofReal_add (mul_nonneg (norm_nonneg L) (norm_nonneg x)) (abs_nonneg c)
        _ = ‖L‖ₑ * ‖x‖ₑ + ‖c‖ₑ := by
            rw [ENNReal.ofReal_mul (norm_nonneg L), ofReal_norm, ofReal_norm,
              ← Real.norm_eq_abs, ofReal_norm]
    have hneg_meas : Measurable (fun y : X => (-g y).toENNReal) :=
      hls.measurable.neg.ereal_toENNReal
    have hneg_snd_fin : (∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).snd) ≠ ∞ := by
      rw [Measure.snd, lintegral_map hneg_meas measurable_snd]
      refine ne_top_of_le_ne_top (b := ‖L‖ₑ * (∫⁻ z, ‖z.2‖ₑ ∂(γ : Measure (X × X))) + ‖c‖ₑ) ?_ ?_
      · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top enorm_ne_top h.2.ne, enorm_ne_top⟩
      · calc ∫⁻ z, (-g z.2).toENNReal ∂(γ : Measure (X × X))
            ≤ ∫⁻ z, (‖L‖ₑ * ‖z.2‖ₑ + ‖c‖ₑ) ∂(γ : Measure (X × X)) :=
              lintegral_mono fun z => hneg_bound z.2
          _ = ‖L‖ₑ * (∫⁻ z, ‖z.2‖ₑ ∂(γ : Measure (X × X))) + ‖c‖ₑ := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul _ measurable_snd.enorm, lintegral_const, measure_univ, mul_one]
    have hneg_bar_fin : (∫⁻ x, (-g (barycentricProjection γ x)).toENNReal ∂(γ : Measure (X × X)).fst) ≠ ∞ := by
      refine ne_top_of_le_ne_top
        (b := ‖L‖ₑ * (∫⁻ x, ‖barycentricProjection γ x‖ₑ ∂(γ : Measure (X × X)).fst) + ‖c‖ₑ) ?_ ?_
      · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top enorm_ne_top hbar_int.2.ne, enorm_ne_top⟩
      · calc ∫⁻ x, (-g (barycentricProjection γ x)).toENNReal ∂(γ : Measure (X × X)).fst
            ≤ ∫⁻ x, (‖L‖ₑ * ‖barycentricProjection γ x‖ₑ + ‖c‖ₑ) ∂(γ : Measure (X × X)).fst :=
              lintegral_mono fun x => hneg_bound (barycentricProjection γ x)
          _ = ‖L‖ₑ * (∫⁻ x, ‖barycentricProjection γ x‖ₑ ∂(γ : Measure (X × X)).fst) + ‖c‖ₑ := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul _ (measurable_barycentricProjection γ).enorm,
                lintegral_const, measure_univ, mul_one]
    have hfib : ∀ᵐ x ∂(γ : Measure (X × X)).fst,
        (g (barycentricProjection γ x)).toENNReal +
          (∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).condKernel x) ≤
        (∫⁻ y, (g y).toENNReal ∂(γ : Measure (X × X)).condKernel x) +
          (-g (barycentricProjection γ x)).toENNReal := by
      filter_upwards [hae] with x hx
      have hj := jensen_erealIntegral (μ := (γ : Measure (X × X)).condKernel x)
        hnb hproper hc hls hx
      have hneg_x : (∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).condKernel x) ≠ ∞ := by
        refine ne_top_of_le_ne_top
          (b := ‖L‖ₑ * (∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x) + ‖c‖ₑ) ?_ ?_
        · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top enorm_ne_top hx.2.ne, enorm_ne_top⟩
        · calc ∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).condKernel x
              ≤ ∫⁻ y, (‖L‖ₑ * ‖y‖ₑ + ‖c‖ₑ) ∂(γ : Measure (X × X)).condKernel x :=
                lintegral_mono hneg_bound
            _ = ‖L‖ₑ * (∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x) + ‖c‖ₑ := by
                rw [lintegral_add_right _ measurable_const,
                  lintegral_const_mul _ measurable_enorm,
                  lintegral_const, measure_univ, mul_one]
      have hneg_bar_x : (-g (barycentricProjection γ x)).toENNReal ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top enorm_ne_top enorm_ne_top,
          enorm_ne_top⟩) (hneg_bound _)
      change g (barycentricProjection γ x) ≤
        ((∫⁻ y, (g y).toENNReal ∂(γ : Measure (X × X)).condKernel x : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).condKernel x : ℝ≥0∞) : EReal) at hj
      rw [ereal_eq_toENNReal_sub (hnb _)] at hj
      exact ennreal_add_le_of_ereal_sub_le hneg_bar_x hneg_x hj
    have hint_fib := lintegral_mono_ae hfib
    have hpos_m : Measurable (fun z : X × X => (g z.2).toENNReal) :=
      hls.measurable.ereal_toENNReal.comp measurable_snd
    have hneg_m : Measurable (fun z : X × X => (-g z.2).toENNReal) :=
      hneg_meas.comp measurable_snd
    have hbar_pos_m : Measurable (fun x => (g (barycentricProjection γ x)).toENNReal) :=
      hls.measurable.ereal_toENNReal.comp (measurable_barycentricProjection γ)
    have hbar_neg_m : Measurable (fun x => (-g (barycentricProjection γ x)).toENNReal) :=
      hneg_meas.comp (measurable_barycentricProjection γ)
    rw [lintegral_add_left hbar_pos_m, lintegral_add_right _ hbar_neg_m] at hint_fib
    have hpos_comp :
        (∫⁻ x, ∫⁻ y, (g y).toENNReal ∂(γ : Measure (X × X)).condKernel x
          ∂(γ : Measure (X × X)).fst) =
        ∫⁻ y, (g y).toENNReal ∂(γ : Measure (X × X)).snd := by
      rw [← Measure.lintegral_compProd hpos_m, hdis, Measure.snd,
        lintegral_map hls.measurable.ereal_toENNReal measurable_snd]
    have hneg_comp :
        (∫⁻ x, ∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).condKernel x
          ∂(γ : Measure (X × X)).fst) =
        ∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).snd := by
      rw [← Measure.lintegral_compProd hneg_m, hdis, Measure.snd,
        lintegral_map hneg_meas measurable_snd]
    rw [hpos_comp, hneg_comp] at hint_fib
    exact ereal_sub_le_of_ennreal_add_le hneg_bar_fin hneg_snd_fin hint_fib
  · push Not at hproper
    have htop : erealIntegral (γ : Measure (X × X)).snd g = ⊤ := by
      unfold erealIntegral
      have h1 : (∫⁻ y, (g y).toENNReal ∂(γ : Measure (X × X)).snd) = ∞ := by simp [hproper]
      have h2 : (∫⁻ y, (-g y).toENNReal ∂(γ : Measure (X × X)).snd) = 0 := by simp [hproper]
      rw [h1, h2]; simp
    rw [htop]
    exact le_top

/-- Helper: `r ≤ 1 + r ^ p` on `ℝ≥0∞` for `p ≥ 1`. -/
private theorem ennreal_le_one_add_rpow {p : ℝ} (hp : 1 ≤ p) (r : ℝ≥0∞) : r ≤ 1 + r ^ p := by
  rcases le_or_gt r 1 with hr | hr
  · exact hr.trans le_self_add
  · calc r = r ^ (1 : ℝ) := (ENNReal.rpow_one r).symm
      _ ≤ r ^ p := ENNReal.rpow_le_rpow_of_exponent_le hr.le hp
      _ ≤ 1 + r ^ p := le_add_self

/-- Moment bound for the barycentric projection (`p ≥ 1`):
`∫⁻ ‖γ̄(x₁)‖ₑ^p dγ.fst ≤ ∫⁻ ‖x₂‖ₑ^p dγ`. -/
theorem lintegral_norm_rpow_barycentricProjection_le {γ : ProbabilityMeasure (X × X)}
    {p : ℝ} (hp : 1 ≤ p) (hfin : (∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X))) ≠ ∞) :
    ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst ≤
      ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  have hint_snd : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)) := by
    refine ⟨measurable_snd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ z, ‖z.2‖ₑ ∂(γ : Measure (X × X))
        ≤ ∫⁻ z, (1 + ‖z.2‖ₑ ^ p) ∂(γ : Measure (X × X)) :=
          lintegral_mono fun z => ennreal_le_one_add_rpow hp _
      _ = 1 + ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, measure_univ]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hfin.lt_top⟩
  have hae := ae_integrable_condKernel_of_integrable_snd hint_snd
  have hfib : ∀ᵐ x ∂(γ : Measure (X × X)).fst,
      ‖barycentricProjection γ x‖ₑ ^ p ≤
        ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x := by
    filter_upwards [hae] with x hx
    have hnorm_le : ‖barycentricProjection γ x‖ₑ ≤
        ∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x := by
      calc ‖barycentricProjection γ x‖ₑ
          = ENNReal.ofReal ‖∫ y, y ∂(γ : Measure (X × X)).condKernel x‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∫ y, ‖y‖ ∂(γ : Measure (X × X)).condKernel x) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
        _ = ∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x := by
            have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun y : X => ‖y‖) hx.norm
              (Eventually.of_forall fun _ => norm_nonneg _)
            exact h1.trans (lintegral_congr fun y => ofReal_norm y)
    rcases eq_or_lt_of_le hp with rfl | hpgt
    · simpa using hnorm_le
    · have hpq : p.HolderConjugate (p / (p - 1)) := by
        refine Real.holderConjugate_iff.mpr ⟨hpgt, ?_⟩
        field_simp [sub_ne_zero.mpr hpgt.ne']
        ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
        ((γ : Measure (X × X)).condKernel x) hpq
        measurable_enorm.aemeasurable aemeasurable_const (g := fun _ : X => (1 : ℝ≥0∞))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
        measure_univ] at hhold
      calc ‖barycentricProjection γ x‖ₑ ^ p
          ≤ (∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x) ^ p :=
            ENNReal.rpow_le_rpow hnorm_le hp0.le
        _ ≤ ((∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hhold hp0.le
        _ = ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst
      ≤ ∫⁻ x, ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x ∂(γ : Measure (X × X)).fst :=
        lintegral_mono_ae hfib
    _ = ∫⁻ z, ‖z.2‖ₑ ^ p ∂((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) :=
        (Measure.lintegral_compProd (measurable_snd.enorm.pow_const p)).symm
    _ = ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by rw [hdis]

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Elementary strict subgradient inequality for `y ↦ ‖y‖^p` (`p > 1`) on a real Hilbert space:
for `b ≠ 0`, `‖y‖^p ≥ ‖b‖^p + p ‖b‖^{p-2} ⟨b, y - b⟩`, with strict inequality whenever `y ≠ b`. -/
private theorem norm_rpow_sub_tangent_nonneg_and_pos {p : ℝ} (hp : 1 < p) {b : X} (hb : b ≠ 0)
    (y : X) :
    0 ≤ ‖y‖ ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫ ∧
      (y ≠ b → 0 < ‖y‖ ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hpow : ‖b‖ ^ (p - 2) * ‖b‖ = ‖b‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hbn.ne']; ring_nf
  have hscalar : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 1) * (t - ‖b‖) ∧
      (t ≠ ‖b‖ → 0 < t ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 1) * (t - ‖b‖)) := by
    intro t ht
    let f : ℝ → ℝ := fun u => u ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 1) * (u - ‖b‖)
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt f (p * (u ^ (p - 1) - ‖b‖ ^ (p - 1))) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => u ^ p) (p * u ^ (p - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inr hp.le)
      have h2 : HasDerivAt (fun _ : ℝ => ‖b‖ ^ p) 0 u := hasDerivAt_const u _
      have h3 : HasDerivAt (fun u : ℝ => p * ‖b‖ ^ (p - 1) * (u - ‖b‖))
          (p * ‖b‖ ^ (p - 1) * 1) u :=
        ((hasDerivAt_id u).sub_const ‖b‖).const_mul _
      convert (h1.sub h2).sub h3 using 1
      ring
    have hcont : ContinuousOn f (Ici 0) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    have hf_b : f ‖b‖ = 0 := by simp [f]
    have hstrict_right : StrictMonoOn f (Ici ‖b‖) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici ‖b‖)
        (hcont.mono (Ici_subset_Ici.mpr hbn.le)) ?_
      intro u hu
      rw [interior_Ici] at hu
      rw [(hderiv u (hbn.le.trans hu.le)).deriv]
      exact mul_pos hp0 (sub_pos.mpr (Real.rpow_lt_rpow hbn.le hu (sub_pos.mpr hp)))
    have hstrict_left : StrictAntiOn f (Icc 0 ‖b‖) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 ‖b‖)
        (hcont.mono Icc_subset_Ici_self) ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u hu.1.le).deriv]
      exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr (Real.rpow_lt_rpow hu.1.le hu.2 (sub_pos.mpr hp)))
    rcases lt_trichotomy t ‖b‖ with hlt | heq | hgt
    · have hpos : 0 < f t := by
        rw [← hf_b]; exact hstrict_left ⟨ht, hlt.le⟩ ⟨hbn.le, le_rfl⟩ hlt
      exact ⟨hpos.le, fun _ => hpos⟩
    · subst heq; exact ⟨hf_b.ge, fun h => absurd rfl h⟩
    · have hpos : 0 < f t := by
        rw [← hf_b]; exact hstrict_right le_rfl hgt.le hgt
      exact ⟨hpos.le, fun _ => hpos⟩
  have hcs : ⟪b, y⟫ ≤ ‖b‖ * ‖y‖ := real_inner_le_norm b y
  have hdiff_eq : ‖y‖ ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫ =
      (‖y‖ ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 1) * (‖y‖ - ‖b‖)) +
      p * ‖b‖ ^ (p - 2) * (‖b‖ * ‖y‖ - ⟪b, y⟫) := by
    rw [inner_sub_right, real_inner_self_eq_norm_mul_norm]
    have h1 : p * ‖b‖ ^ (p - 2) * (‖b‖ * ‖y‖) = p * ‖b‖ ^ (p - 1) * ‖y‖ := by
      calc p * ‖b‖ ^ (p - 2) * (‖b‖ * ‖y‖)
          = p * (‖b‖ ^ (p - 2) * ‖b‖) * ‖y‖ := by ring
        _ = p * ‖b‖ ^ (p - 1) * ‖y‖ := by rw [hpow]
    have h2 : p * ‖b‖ ^ (p - 2) * (‖b‖ * ‖b‖) = p * ‖b‖ ^ (p - 1) * ‖b‖ := by
      calc p * ‖b‖ ^ (p - 2) * (‖b‖ * ‖b‖)
          = p * (‖b‖ ^ (p - 2) * ‖b‖) * ‖b‖ := by ring
        _ = p * ‖b‖ ^ (p - 1) * ‖b‖ := by rw [hpow]
    linarith
  have hcoeff : 0 < p * ‖b‖ ^ (p - 2) := mul_pos hp0 (Real.rpow_pos_of_pos hbn _)
  have hsc := hscalar ‖y‖ (norm_nonneg y)
  refine ⟨?_, fun hyb => ?_⟩
  · rw [hdiff_eq]
    exact add_nonneg hsc.1 (mul_nonneg hcoeff.le (sub_nonneg.mpr hcs))
  · rw [hdiff_eq]
    by_cases hny : ‖y‖ = ‖b‖
    · have hlt : ⟪b, y⟫ < ‖b‖ * ‖y‖ := by
        rcases eq_or_lt_of_le hcs with heq | hlt
        · exfalso; apply hyb
          have hsq : ‖y - b‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, real_inner_comm, heq, hny]; ring
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        · exact hlt
      exact add_pos_of_nonneg_of_pos hsc.1 (mul_pos hcoeff (sub_pos.mpr hlt))
    · exact add_pos_of_pos_of_nonneg (hsc.2 hny) (mul_nonneg hcoeff.le (sub_nonneg.mpr hcs))

omit [SeparableSpace X] [BorelSpace X] in
/-- Strict convexity of `‖·‖^p` (`p > 1`) in Jensen's inequality: a probability measure `ν` on a
real Hilbert space with `∫ ‖y‖^p dν ≤ ‖∫ y dν‖^p` is a Dirac mass at its barycenter. -/
theorem eq_dirac_of_integral_norm_rpow_le {ν : Measure X} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p) (hint : Integrable (id : X → X) ν)
    (hpint : Integrable (fun y : X => ‖y‖ ^ p) ν)
    (hle : ∫ y, ‖y‖ ^ p ∂ν ≤ ‖∫ y, y ∂ν‖ ^ p) :
    ν = Measure.dirac (∫ y, y ∂ν) := by
  set b : X := ∫ y, y ∂ν
  have hae : ∀ᵐ y ∂ν, y = b := by
    by_cases hb : b = 0
    · have hnonneg : ∀ y : X, 0 ≤ ‖y‖ ^ p := fun y => Real.rpow_nonneg (norm_nonneg y) p
      have hzero : ∫ y, ‖y‖ ^ p ∂ν = 0 :=
        le_antisymm (by simpa [hb, Real.zero_rpow (zero_lt_one.trans hp).ne'] using hle)
          (integral_nonneg hnonneg)
      have hpt := (integral_eq_zero_iff_of_nonneg hnonneg hpint).mp hzero
      filter_upwards [hpt] with y hy
      rw [hb]
      have hny : ‖y‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hne)) p).ne' hy
      exact norm_eq_zero.mp hny
    · let g : X → ℝ := fun y => ‖y‖ ^ p - ‖b‖ ^ p - p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫
      have hg_nonneg : ∀ y : X, 0 ≤ g y := fun y =>
        (norm_rpow_sub_tangent_nonneg_and_pos hp hb y).1
      have hsub_int : Integrable (fun y : X => y - b) ν := hint.sub (integrable_const b)
      have hlin_int : Integrable (fun y : X => p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫) ν :=
        ((hsub_int.inner_const b).congr
          (Eventually.of_forall fun y => real_inner_comm _ _)).const_mul _
      have hg_int : Integrable g ν := (hpint.sub (integrable_const _)).sub hlin_int
      have hlin_zero : ∫ y, p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫ ∂ν = 0 := by
        rw [integral_const_mul, integral_inner hsub_int b,
          integral_sub (f := fun x : X => x) (g := fun _ : X => b) hint (integrable_const b),
          integral_const]
        simp [b]
      have hg_zero : ∫ y, g y ∂ν = 0 := by
        refine le_antisymm ?_ (integral_nonneg hg_nonneg)
        have hsplit : ∫ y, g y ∂ν =
            (∫ y, ‖y‖ ^ p ∂ν) - (∫ _ : X, ‖b‖ ^ p ∂ν) -
              (∫ y, p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫ ∂ν) := by
          have h1 := integral_sub (f := fun y : X => ‖y‖ ^ p - ‖b‖ ^ p)
            (g := fun y : X => p * ‖b‖ ^ (p - 2) * ⟪b, y - b⟫)
            (hpint.sub (integrable_const _)) hlin_int
          have h2 := integral_sub (f := fun y : X => ‖y‖ ^ p) (g := fun _ : X => ‖b‖ ^ p)
            hpint (integrable_const _)
          exact h1.trans (by rw [h2])
        rw [hsplit, hlin_zero, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_zero,
          sub_nonpos]
        exact hle
      have hpt := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_zero
      filter_upwards [hpt] with y hy
      by_contra hyb
      exact (norm_rpow_sub_tangent_nonneg_and_pos hp hb y).2 hyb |>.ne' hy
  have hmap : Measure.map id ν = Measure.map (fun _ : X => b) ν := Measure.map_congr hae
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hmap
  exact hmap

/-- Equality case of the barycentric `L^p`-moment inequality (`p > 1`): if
`∫⁻ ‖x₂‖ₑ^p dγ ≤ ∫⁻ ‖γ̄(x₁)‖ₑ^p dγ.fst < ∞`, then `γ` is concentrated on the graph of `γ̄`. -/
theorem eq_graphPlan_barycentricProjection_of_lintegral_norm_rpow_le
    {γ : ProbabilityMeasure (X × X)} {p : ℝ} (hp : 1 < p)
    (hfin : (∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X))) ≠ ∞)
    (hle : ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) ≤
      ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst) :
    γ = graphPlan (γ.map Prod.fst) (barycentricProjection γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  have hint_snd : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)) := by
    refine ⟨measurable_snd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ z, ‖z.2‖ₑ ∂(γ : Measure (X × X))
        ≤ ∫⁻ z, (1 + ‖z.2‖ₑ ^ p) ∂(γ : Measure (X × X)) :=
          lintegral_mono fun z => ennreal_le_one_add_rpow hp.le _
      _ = 1 + ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, measure_univ]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hfin.lt_top⟩
  have hae_int := ae_integrable_condKernel_of_integrable_snd hint_snd
  have hpint_prod : Integrable (fun z : X × X => ‖z.2‖ ^ p) (γ : Measure (X × X)) := by
    refine ⟨(measurable_snd.norm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ z : X × X, ‖‖z.2‖ ^ p‖ₑ = ‖z.2‖ₑ ^ p := fun z => by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    simp_rw [heq]
    exact hfin.lt_top
  have hpint_comp : Integrable (fun z : X × X => ‖z.2‖ ^ p)
      ((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) := by
    rwa [hdis]
  have ⟨hae_pint, hfib_int⟩ :=
    (Measure.integrable_compProd_iff hpint_comp.aestronglyMeasurable).mp hpint_comp
  have hfib_int' : Integrable (fun x => ∫ y, ‖y‖ ^ p ∂(γ : Measure (X × X)).condKernel x)
      (γ : Measure (X × X)).fst := by
    refine hfib_int.congr (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hbar_fin : (∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_norm_rpow_barycentricProjection_le hp.le hfin)
  have hbar_pint : Integrable (fun x => ‖barycentricProjection γ x‖ ^ p)
      (γ : Measure (X × X)).fst := by
    refine ⟨((measurable_barycentricProjection γ).norm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ x : X, ‖‖barycentricProjection γ x‖ ^ p‖ₑ = ‖barycentricProjection γ x‖ₑ ^ p :=
      fun x => by
        rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    simp_rw [heq]
    exact hbar_fin.lt_top
  have hfib_le : ∀ᵐ x ∂(γ : Measure (X × X)).fst,
      ‖barycentricProjection γ x‖ ^ p ≤ ∫ y, ‖y‖ ^ p ∂(γ : Measure (X × X)).condKernel x := by
    filter_upwards [hae_int, hae_pint] with x hx hxp
    have hpq : p.HolderConjugate (p / (p - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      field_simp [sub_ne_zero.mpr hp.ne']
      ring
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
      ((γ : Measure (X × X)).condKernel x) hpq
      measurable_enorm.aemeasurable aemeasurable_const (g := fun _ : X => (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      measure_univ] at hhold
    have he1 : ‖barycentricProjection γ x‖ₑ ^ p ≤
        ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x := by
      have h0 : ‖barycentricProjection γ x‖ₑ ≤
          ∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x := by
        calc ‖barycentricProjection γ x‖ₑ
            = ENNReal.ofReal ‖∫ y, y ∂(γ : Measure (X × X)).condKernel x‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (∫ y, ‖y‖ ∂(γ : Measure (X × X)).condKernel x) :=
              ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
          _ = ∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x := by
              have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun y : X => ‖y‖) hx.norm
                (Eventually.of_forall fun _ => norm_nonneg _)
              exact h1.trans (lintegral_congr fun y => ofReal_norm y)
      calc ‖barycentricProjection γ x‖ₑ ^ p
          ≤ (∫⁻ y, ‖y‖ₑ ∂(γ : Measure (X × X)).condKernel x) ^ p :=
            ENNReal.rpow_le_rpow h0 hp0.le
        _ ≤ ((∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hhold hp0.le
        _ = ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hlhs : ‖barycentricProjection γ x‖ₑ ^ p =
        ENNReal.ofReal (‖barycentricProjection γ x‖ ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    have hrhs : ∫⁻ y, ‖y‖ₑ ^ p ∂(γ : Measure (X × X)).condKernel x =
        ENNReal.ofReal (∫ y, ‖y‖ ^ p ∂(γ : Measure (X × X)).condKernel x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hxp
        (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg y) p)]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp0.le, ofReal_norm]
    rw [hlhs, hrhs] at he1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y =>
      Real.rpow_nonneg (norm_nonneg y) p)).mp he1
  have hreal_le : ∫ x, (∫ y, ‖y‖ ^ p ∂(γ : Measure (X × X)).condKernel x)
      ∂(γ : Measure (X × X)).fst ≤
      ∫ x, ‖barycentricProjection γ x‖ ^ p ∂(γ : Measure (X × X)).fst := by
    rw [← Measure.integral_compProd hpint_comp, hdis]
    have h1 : ENNReal.ofReal (∫ z, ‖z.2‖ ^ p ∂(γ : Measure (X × X))) =
        ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hpint_prod
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg z.2) p)]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z.2) hp0.le, ofReal_norm]
    have h2 : ENNReal.ofReal (∫ x, ‖barycentricProjection γ x‖ ^ p ∂(γ : Measure (X × X)).fst) =
        ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst := by
      rw [ofReal_integral_eq_lintegral_ofReal hbar_pint
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [← h1, ← h2] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg _) p)).mp hle
  have hdiff_zero :
      ∫ x, ((∫ y, ‖y‖ ^ p ∂(γ : Measure (X × X)).condKernel x) -
        ‖barycentricProjection γ x‖ ^ p) ∂(γ : Measure (X × X)).fst = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (hfib_le.mono fun x hx => sub_nonneg.mpr hx))
    rw [integral_sub hfib_int' hbar_pint]
    linarith
  have hae_eq := (integral_eq_zero_iff_of_nonneg_ae
    (hfib_le.mono fun x hx => sub_nonneg.mpr hx) (hfib_int'.sub hbar_pint)).mp hdiff_zero
  have hae_dirac : ∀ᵐ x ∂(γ : Measure (X × X)).fst,
      (γ : Measure (X × X)).condKernel x = Measure.dirac (barycentricProjection γ x) := by
    filter_upwards [hae_int, hae_pint, hae_eq] with x hx hxp heq
    exact eq_dirac_of_integral_norm_rpow_le hp hx hxp (sub_eq_zero.mp heq).le
  apply ProbabilityMeasure.toMeasure_injective
  have hgraph : ((graphPlan (γ.map Prod.fst) (barycentricProjection γ) :
      ProbabilityMeasure (X × X)) : Measure (X × X)) =
      (γ : Measure (X × X)).fst ⊗ₘ
        Kernel.deterministic (barycentricProjection γ) (measurable_barycentricProjection γ) := by
    rw [Measure.compProd_deterministic]
    rfl
  rw [hgraph]
  conv_lhs => rw [← hdis]
  refine Measure.compProd_congr ?_
  filter_upwards [hae_dirac] with x hx
  simpa [Kernel.deterministic_apply] using hx

end BarycentricProjection

/-! ### Section 2: Weak and strong convergence of vector fields (Definition 5.4.3, p. 127) -/

section VectorConvergenceDefs

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Definition 5.4.3 (`(5.4.10)`)**: a sequence of vector fields `v_n ∈ L¹(μ_n; X)` weakly
converges to `v ∈ L¹(μ; X)` if `∫ ζ(x) ⟨e_j, v_n(x)⟩ dμ_n → ∫ ζ(x) ⟨e_j, v(x)⟩ dμ` for every
cylindrical function `ζ ∈ Cyl(X)` and every basis index `j`. -/
def WeaklyConvergesVec (d : WeakNormData ι X)
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (vs : ℕ → X → X) (v : X → X) : Prop :=
  ∀ (ζ : CylindricalFun X) (j : ι),
    Tendsto (fun n => ∫ x, ζ x * ⟪d.basis j, vs n x⟫ ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, ζ x * ⟪d.basis j, v x⟫ ∂(μ : Measure X)))

/-- Basis-aligned cylindrical test condition (used in the unconditional parts of Theorem 5.4.4). -/
def WeaklyConvergesVecBasis (d : WeakNormData ι X)
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (vs : ℕ → X → X) (v : X → X) : Prop :=
  ∀ (ζ : CylindricalFun X), (∀ k, ζ.proj.vec k ∈ Set.range d.basis) → ∀ (j : ι),
    Tendsto (fun n => ∫ x, ζ x * ⟪d.basis j, vs n x⟫ ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, ζ x * ⟪d.basis j, v x⟫ ∂(μ : Measure X)))

omit [BorelSpace X] in
theorem WeaklyConvergesVec.toBasis {d : WeakNormData ι X}
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {vs : ℕ → X → X} {v : X → X}
    (h : WeaklyConvergesVec d μs μ vs v) : WeaklyConvergesVecBasis d μs μ vs v :=
  fun ζ _ j => h ζ j

/-- **Definition 5.4.3 (`(5.4.11)`)**: strong convergence of vector fields in `L^p` (`p > 1`),
combining weak convergence `(5.4.10)` with `limsup ‖v_n‖_{L^p(μ_n; X)} ≤ ‖v‖_{L^p(μ; X)}`. -/
def StronglyConvergesVecLp (d : WeakNormData ι X) (p : ℝ)
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (vs : ℕ → X → X) (v : X → X) : Prop :=
  WeaklyConvergesVec d μs μ vs v ∧
    limsup (fun n => (∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) ^ (1 / p)) atTop ≤
      (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)) ^ (1 / p)

omit [BorelSpace X] in
/-- Equivalence of the `L^p`-norm `limsup` in `(5.4.11)` with the `p`-th moment `limsup`. -/
theorem stronglyConvergesVecLp_iff_lintegral {d : WeakNormData ι X} {p : ℝ} (hp : 0 < p)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {vs : ℕ → X → X} {v : X → X} :
    StronglyConvergesVecLp d p μs μ vs v ↔
      WeaklyConvergesVec d μs μ vs v ∧
        limsup (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop ≤
          ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := by
  unfold StronglyConvergesVecLp
  apply and_congr_right
  intro _
  let e : ℝ≥0∞ ≃o ℝ≥0∞ := ENNReal.orderIsoRpow p hp
  have he_symm : ∀ t : ℝ≥0∞, e.symm t = t ^ (1 / p) := fun t => by
    apply e.injective
    rw [e.apply_symm_apply]
    change t = (t ^ (1 / p)) ^ p
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hmap : limsup (fun n => (∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) ^ (1 / p)) atTop =
      e.symm (limsup (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop) := by
    simp_rw [← he_symm]
    exact (e.symm.limsup_apply).symm
  rw [hmap, ← he_symm]
  exact e.symm.le_iff_le

/-- Separating lemma for `L¹(μ; ℝ)`: if `∫ ζ · h dμ = 0` for every basis-aligned cylindrical
function `ζ`, then `h = 0` `μ`-a.e. -/
theorem ae_eq_zero_of_forall_basis_cylindrical_mul_integral_eq_zero [Countable ι]
    (d : WeakNormData ι X) {μ : ProbabilityMeasure X} {h : X → ℝ} (hh : Integrable h (μ : Measure X))
    (h0 : ∀ ζ : CylindricalFun X, (∀ k, ζ.proj.vec k ∈ Set.range d.basis) →
      ∫ x, ζ x * h x ∂(μ : Measure X) = 0) :
    h =ᵐ[(μ : Measure X)] 0 := by
  let hpos : X → ℝ := fun x => max (h x) 0
  let hneg : X → ℝ := fun x => max (-h x) 0
  have hpos_int : Integrable hpos (μ : Measure X) := hh.pos_part
  have hneg_int : Integrable hneg (μ : Measure X) := hh.neg.pos_part
  let νpos : Measure X := (μ : Measure X).withDensity (fun x => ENNReal.ofReal (hpos x))
  let νneg : Measure X := (μ : Measure X).withDensity (fun x => ENNReal.ofReal (hneg x))
  have : IsFiniteMeasure νpos := isFiniteMeasure_withDensity_ofReal hpos_int.2
  have : IsFiniteMeasure νneg := isFiniteMeasure_withDensity_ofReal hneg_int.2
  have hint_eq : ∀ ζ : CylindricalFun X, (∀ k, ζ.proj.vec k ∈ Set.range d.basis) →
      ∫ x, ζ x ∂νpos = ∫ x, ζ x ∂νneg := by
    intro ζ hζ
    obtain ⟨C, hC⟩ := ζ.bounded
    have hζm : AEStronglyMeasurable (fun x => ζ x) (μ : Measure X) :=
      ζ.contDiff.continuous.aestronglyMeasurable
    have hζpos : Integrable (fun x => ζ x * hpos x) (μ : Measure X) :=
      (hpos_int.norm.const_mul (max C 0)).mono' (hζm.mul hpos_int.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hC x).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _))
    have hζneg : Integrable (fun x => ζ x * hneg x) (μ : Measure X) :=
      (hneg_int.norm.const_mul (max C 0)).mono' (hζm.mul hneg_int.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hC x).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _))
    have h1 : ∫ x, ζ x ∂νpos = ∫ x, hpos x * ζ x ∂(μ : Measure X) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hpos_int.aemeasurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right (h x) 0)]
    have h2 : ∫ x, ζ x ∂νneg = ∫ x, hneg x * ζ x ∂(μ : Measure X) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hneg_int.aemeasurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right (-h x) 0)]
    rw [h1, h2]
    have hsub : ∫ x, (hpos x * ζ x - hneg x * ζ x) ∂(μ : Measure X) = 0 := by
      have heq : (fun x => hpos x * ζ x - hneg x * ζ x) = fun x => ζ x * h x := by
        funext x; dsimp [hpos, hneg]
        rcases le_total 0 (h x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
      rw [heq]
      exact h0 ζ hζ
    have hpos_int' : Integrable (fun x => hpos x * ζ x) (μ : Measure X) :=
      hζpos.congr (Eventually.of_forall fun x => mul_comm _ _)
    have hneg_int' : Integrable (fun x => hneg x * ζ x) (μ : Measure X) :=
      hζneg.congr (Eventually.of_forall fun x => mul_comm _ _)
    rw [integral_sub hpos_int' hneg_int'] at hsub
    linarith
  have hmass : νpos univ = νneg univ := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let π : OrthonormalProj 1 X :=
        { vec := fun _ => d.basis i₀
          orthonormal := ⟨fun _ => d.basis.orthonormal.1 i₀,
            fun a b hab => absurd (Subsingleton.elim a b) hab⟩ }
      let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := fun k =>
        ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
      let ζ : ℕ → CylindricalFun X := fun k =>
        ⟨1, π, bump k, (bump k).contDiff, (bump k).hasCompactSupport⟩
      have hζ_basis : ∀ k (j : Fin 1), (ζ k).proj.vec j ∈ Set.range d.basis :=
        fun _ _ => ⟨i₀, rfl⟩
      have hζ_bound : ∀ k x, ‖(ζ k) x‖ ≤ (1 : ℝ) := fun k x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((bump k).nonneg)]
        exact (bump k).le_one
      have hζ_lim : ∀ x : X, Tendsto (fun k => (ζ k) x) atTop (𝓝 (1 : ℝ)) := fun x => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖π.toCLM x‖
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        symm
        apply (bump k).one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right]
        have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        change ‖π.toCLM x‖ ≤ (k : ℝ) + 1
        linarith
      have hlim_pos : Tendsto (fun k => ∫ x, (ζ k) x ∂νpos) atTop (𝓝 (∫ _ : X, (1 : ℝ) ∂νpos)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (ζ k).contDiff.continuous.aestronglyMeasurable) (integrable_const 1)
          (fun k => Eventually.of_forall (hζ_bound k)) (Eventually.of_forall hζ_lim)
      have hlim_neg : Tendsto (fun k => ∫ x, (ζ k) x ∂νneg) atTop (𝓝 (∫ _ : X, (1 : ℝ) ∂νneg)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (ζ k).contDiff.continuous.aestronglyMeasurable) (integrable_const 1)
          (fun k => Eventually.of_forall (hζ_bound k)) (Eventually.of_forall hζ_lim)
      have heq_real : ∫ _ : X, (1 : ℝ) ∂νpos = ∫ _ : X, (1 : ℝ) ∂νneg :=
        tendsto_nhds_unique hlim_pos
          (hlim_neg.congr fun k => (hint_eq (ζ k) (hζ_basis k)).symm)
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_def] at heq_real
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top νpos univ)
        (measure_ne_top νneg univ)).mp heq_real
    · let π : OrthonormalProj 0 X :=
        { vec := Fin.elim0
          orthonormal := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ }
      let ζ : CylindricalFun X :=
        ⟨0, π, fun _ => 1, contDiff_const, HasCompactSupport.of_compactSpace _⟩
      have h1 := hint_eq ζ (fun k => Fin.elim0 k)
      simp only [ζ, integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top νpos univ)
        (measure_ne_top νneg univ)).mp h1
  have hν_eq : νpos = νneg := by
    by_cases hz : νpos univ = 0
    · have hz' : νneg univ = 0 := hmass.symm.trans hz
      rw [Measure.measure_univ_eq_zero.mp hz, Measure.measure_univ_eq_zero.mp hz']
    · set c : ℝ≥0∞ := νpos univ
      have hc0 : c ≠ 0 := hz
      have hctop : c ≠ ∞ := measure_ne_top νpos univ
      have hprob_pos : IsProbabilityMeasure (c⁻¹ • νpos) := by
        constructor; simp [c, ENNReal.inv_mul_cancel hc0 hctop]
      have hprob_neg : IsProbabilityMeasure (c⁻¹ • νneg) := by
        constructor; simp [c, ← hmass, ENNReal.inv_mul_cancel hc0 hctop]
      let Ppos : ProbabilityMeasure X := ⟨c⁻¹ • νpos, hprob_pos⟩
      let Pneg : ProbabilityMeasure X := ⟨c⁻¹ • νneg, hprob_neg⟩
      have hPeq : Ppos = Pneg := by
        refine d.eq_of_forall_cylindrical_integral_eq fun ζ hζ => ?_
        change ∫ x, ζ x ∂(c⁻¹ • νpos) = ∫ x, ζ x ∂(c⁻¹ • νneg)
        rw [integral_smul_measure, integral_smul_measure, hint_eq ζ hζ]
      have hsmul : c⁻¹ • νpos = c⁻¹ • νneg := congrArg ProbabilityMeasure.toMeasure hPeq
      calc νpos = c • (c⁻¹ • νpos) := by rw [smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
        _ = c • (c⁻¹ • νneg) := by rw [hsmul]
        _ = νneg := by rw [smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
  have hpos_ae : ∀ᵐ x ∂(μ : Measure X), hpos x = 0 := by
    have hset_meas : NullMeasurableSet {x | 0 < h x} (μ : Measure X) :=
      hh.aemeasurable.nullMeasurable (measurableSet_Ioi (a := (0 : ℝ)))
    have h1 : νpos {x | 0 < h x} = νneg {x | 0 < h x} := by rw [hν_eq]
    rw [withDensity_apply' _ _, withDensity_apply' _ _] at h1
    have h2 : ∫⁻ x in {x | 0 < h x}, ENNReal.ofReal (hneg x) ∂(μ : Measure X) = 0 := by
      refine (lintegral_eq_zero_iff' hneg_int.aemeasurable.ennreal_ofReal.restrict).mpr ?_
      change ∀ᵐ x ∂(μ : Measure X).restrict {x | 0 < h x}, ENNReal.ofReal (hneg x) = 0
      rw [ae_restrict_iff'₀ hset_meas]
      refine Eventually.of_forall fun x hx => ?_
      have hx' : 0 < h x := hx
      simp [hneg, max_eq_right (neg_nonpos.mpr hx'.le)]
    rw [h2] at h1
    have hzero : ∀ᵐ x ∂(μ : Measure X).restrict {x | 0 < h x}, ENNReal.ofReal (hpos x) = 0 :=
      (lintegral_eq_zero_iff' hpos_int.aemeasurable.ennreal_ofReal.restrict).mp h1
    rw [ae_restrict_iff'₀ hset_meas] at hzero
    filter_upwards [hzero] with x hx
    by_cases hgt : 0 < h x
    · have h0' := hx hgt
      rw [ENNReal.ofReal_eq_zero] at h0'
      exact le_antisymm h0' (le_max_right _ _)
    · exact max_eq_right (not_lt.mp hgt)
  have hneg_ae : ∀ᵐ x ∂(μ : Measure X), hneg x = 0 := by
    have hset_meas : NullMeasurableSet {x | h x < 0} (μ : Measure X) :=
      hh.aemeasurable.nullMeasurable (measurableSet_Iio (a := (0 : ℝ)))
    have h1 : νneg {x | h x < 0} = νpos {x | h x < 0} := by rw [hν_eq]
    rw [withDensity_apply' _ _, withDensity_apply' _ _] at h1
    have h2 : ∫⁻ x in {x | h x < 0}, ENNReal.ofReal (hpos x) ∂(μ : Measure X) = 0 := by
      refine (lintegral_eq_zero_iff' hpos_int.aemeasurable.ennreal_ofReal.restrict).mpr ?_
      change ∀ᵐ x ∂(μ : Measure X).restrict {x | h x < 0}, ENNReal.ofReal (hpos x) = 0
      rw [ae_restrict_iff'₀ hset_meas]
      refine Eventually.of_forall fun x hx => ?_
      have hx' : h x < 0 := hx
      simp [hpos, max_eq_right hx'.le]
    rw [h2] at h1
    have hzero : ∀ᵐ x ∂(μ : Measure X).restrict {x | h x < 0}, ENNReal.ofReal (hneg x) = 0 :=
      (lintegral_eq_zero_iff' hneg_int.aemeasurable.ennreal_ofReal.restrict).mp h1
    rw [ae_restrict_iff'₀ hset_meas] at hzero
    filter_upwards [hzero] with x hx
    by_cases hlt : h x < 0
    · have h0' := hx hlt
      rw [ENNReal.ofReal_eq_zero] at h0'
      exact le_antisymm h0' (le_max_right _ _)
    · exact max_eq_right (neg_nonpos.mpr (not_lt.mp hlt))
  filter_upwards [hpos_ae, hneg_ae] with x hp hn
  have h1 : h x ≤ 0 := by
    have : max (h x) 0 = 0 := hp
    exact this ▸ le_max_left (h x) 0
  have h2 : -h x ≤ 0 := by
    have : max (-h x) 0 = 0 := hn
    exact this ▸ le_max_left (-h x) 0
  change h x = 0
  linarith

/-- Two integrable vector fields with identical integrals against all basis-aligned cylinders
and basis vectors agree `μ`-a.e. -/
theorem ae_eq_of_forall_basis_cylindrical_mul_inner_eq [Countable ι]
    (d : WeakNormData ι X) {μ : ProbabilityMeasure X} {v w : X → X}
    (hv : Integrable v (μ : Measure X)) (hw : Integrable w (μ : Measure X))
    (h : ∀ ζ : CylindricalFun X, (∀ k, ζ.proj.vec k ∈ Set.range d.basis) → ∀ j : ι,
      ∫ x, ζ x * ⟪d.basis j, v x⟫ ∂(μ : Measure X) =
        ∫ x, ζ x * ⟪d.basis j, w x⟫ ∂(μ : Measure X)) :
    v =ᵐ[(μ : Measure X)] w := by
  have hcoord : ∀ j : ι, (fun x => ⟪d.basis j, v x - w x⟫) =ᵐ[(μ : Measure X)] 0 := by
    intro j
    have hint : Integrable (fun x => ⟪d.basis j, v x - w x⟫) (μ : Measure X) :=
      ((hv.sub hw).inner_const (d.basis j)).congr (Eventually.of_forall fun x => real_inner_comm _ _)
    refine ae_eq_zero_of_forall_basis_cylindrical_mul_integral_eq_zero d hint fun ζ hζ => ?_
    obtain ⟨C, hC⟩ := ζ.bounded
    have hζv : Integrable (fun x => ζ x * ⟪d.basis j, v x⟫) (μ : Measure X) := by
      have hvj : Integrable (fun x => ⟪d.basis j, v x⟫) (μ : Measure X) :=
        (hv.inner_const (d.basis j)).congr (Eventually.of_forall fun x => real_inner_comm _ _)
      exact (hvj.norm.const_mul (max C 0)).mono'
        (ζ.contDiff.continuous.aestronglyMeasurable.mul hvj.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hC x).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _))
    have hζw : Integrable (fun x => ζ x * ⟪d.basis j, w x⟫) (μ : Measure X) := by
      have hwj : Integrable (fun x => ⟪d.basis j, w x⟫) (μ : Measure X) :=
        (hw.inner_const (d.basis j)).congr (Eventually.of_forall fun x => real_inner_comm _ _)
      exact (hwj.norm.const_mul (max C 0)).mono'
        (ζ.contDiff.continuous.aestronglyMeasurable.mul hwj.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hC x).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _))
    have hsub : (fun x => ζ x * ⟪d.basis j, v x - w x⟫) =
        fun x => ζ x * ⟪d.basis j, v x⟫ - ζ x * ⟪d.basis j, w x⟫ := by
      funext x; rw [inner_sub_right, mul_sub]
    rw [hsub, integral_sub hζv hζw, h ζ hζ j, sub_self]
  have hall : ∀ᵐ x ∂(μ : Measure X), ∀ j : ι, ⟪d.basis j, v x - w x⟫ = 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  apply sub_eq_zero.mp
  apply d.basis.repr.injective
  ext j
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, d.basis.repr_apply_apply]
  exact hx j

/-- **Definition 5.4.3 (uniqueness, p. 127)**: the weak limit of a sequence of vector fields, if it
exists in `L¹(μ; X)`, is `μ`-a.e. unique (even under basis-aligned cylindrical tests alone). -/
theorem WeaklyConvergesVecBasis.unique [Countable ι] {d : WeakNormData ι X}
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {vs : ℕ → X → X} {v w : X → X}
    (hv : Integrable v (μ : Measure X)) (hw : Integrable w (μ : Measure X))
    (h1 : WeaklyConvergesVecBasis d μs μ vs v) (h2 : WeaklyConvergesVecBasis d μs μ vs w) :
    v =ᵐ[(μ : Measure X)] w :=
  ae_eq_of_forall_basis_cylindrical_mul_inner_eq d hv hw fun ζ hζ j =>
    tendsto_nhds_unique (h1 ζ hζ j) (h2 ζ hζ j)

/-- **Definition 5.4.3 (uniqueness, p. 127)**: weak limits of vector fields are `μ`-a.e. unique. -/
theorem WeaklyConvergesVec.unique [Countable ι] {d : WeakNormData ι X}
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {vs : ℕ → X → X} {v w : X → X}
    (hv : Integrable v (μ : Measure X)) (hw : Integrable w (μ : Measure X))
    (h1 : WeaklyConvergesVec d μs μ vs v) (h2 : WeaklyConvergesVec d μs μ vs w) :
    v =ᵐ[(μ : Measure X)] w :=
  h1.toBasis.unique hv hw h2.toBasis

end VectorConvergenceDefs

/-! ### Section 3: Product-space Borel bijections and tightness helpers -/

section ProductConversions

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  (d : WeakNormData ι X)
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

/-- Push forward a plan on `X × X` to `X_ϖ × X_ϖ`. -/
noncomputable def WeakNormData.toWeakNormProd (γ : ProbabilityMeasure (X × X)) :
    ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d) :=
  γ.map (fun z => (d.toWeakNormCLM z.1, d.toWeakNormCLM z.2))

/-- Pull back a plan on `X_ϖ × X_ϖ` to `X × X`. -/
noncomputable def WeakNormData.ofWeakNormProd
    (η : ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)) :
    ProbabilityMeasure (X × X) :=
  η.map (fun z => (z.1.val, z.2.val))

/-- Push forward a plan on `X × X` to `X_ϖ × X`. -/
noncomputable def WeakNormData.toWeakNormLeftProb (γ : ProbabilityMeasure (X × X)) :
    ProbabilityMeasure (WeakNormSpace d × X) :=
  γ.map (fun z => (d.toWeakNormCLM z.1, z.2))

/-- Pull back a plan on `X_ϖ × X` to `X × X`. -/
noncomputable def WeakNormData.ofWeakNormLeftProb
    (η : ProbabilityMeasure (WeakNormSpace d × X)) :
    ProbabilityMeasure (X × X) :=
  η.map (fun z => (z.1.val, z.2))

omit [SeparableSpace X] in
private theorem WeakNormData.measurable_toProd :
    Measurable (fun z : X × X => (d.toWeakNormCLM z.1, d.toWeakNormCLM z.2)) :=
  (d.toWeakNormCLM.continuous.measurable.comp measurable_fst).prodMk
    (d.toWeakNormCLM.continuous.measurable.comp measurable_snd)

private theorem WeakNormData.measurable_ofProd :
    Measurable (fun z : WeakNormSpace d × WeakNormSpace d => (z.1.val, z.2.val)) :=
  (d.measurable_val.comp measurable_fst).prodMk (d.measurable_val.comp measurable_snd)

omit [SeparableSpace X] in
private theorem WeakNormData.measurable_toLeft :
    Measurable (fun z : X × X => (d.toWeakNormCLM z.1, z.2)) :=
  (d.toWeakNormCLM.continuous.measurable.comp measurable_fst).prodMk measurable_snd

private theorem WeakNormData.measurable_ofLeft :
    Measurable (fun z : WeakNormSpace d × X => (z.1.val, z.2)) :=
  (d.measurable_val.comp measurable_fst).prodMk measurable_snd

theorem WeakNormData.ofWeakNormProd_toWeakNormProd (γ : ProbabilityMeasure (X × X)) :
    d.ofWeakNormProd (d.toWeakNormProd γ) = γ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.ofWeakNormProd, WeakNormData.toWeakNormProd,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map d.measurable_ofProd d.measurable_toProd]
  have hid : (fun z : WeakNormSpace d × WeakNormSpace d => (z.1.val, z.2.val)) ∘
      (fun z : X × X => (d.toWeakNormCLM z.1, d.toWeakNormCLM z.2)) = id := by
    funext z; rfl
  rw [hid, Measure.map_id]

theorem WeakNormData.toWeakNormProd_ofWeakNormProd
    (η : ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)) :
    d.toWeakNormProd (d.ofWeakNormProd η) = η := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.ofWeakNormProd, WeakNormData.toWeakNormProd,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map d.measurable_toProd d.measurable_ofProd]
  have hid : (fun z : X × X => (d.toWeakNormCLM z.1, d.toWeakNormCLM z.2)) ∘
      (fun z : WeakNormSpace d × WeakNormSpace d => (z.1.val, z.2.val)) = id := by
    funext ⟨⟨x₁⟩, ⟨x₂⟩⟩; rfl
  rw [hid, Measure.map_id]

theorem WeakNormData.toWeakNormProd_injective : Function.Injective d.toWeakNormProd :=
  Function.LeftInverse.injective d.ofWeakNormProd_toWeakNormProd

theorem WeakNormData.ofWeakNormLeftProb_toWeakNormLeftProb (γ : ProbabilityMeasure (X × X)) :
    d.ofWeakNormLeftProb (d.toWeakNormLeftProb γ) = γ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.ofWeakNormLeftProb, WeakNormData.toWeakNormLeftProb,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map d.measurable_ofLeft d.measurable_toLeft]
  have hid : (fun z : WeakNormSpace d × X => (z.1.val, z.2)) ∘
      (fun z : X × X => (d.toWeakNormCLM z.1, z.2)) = id := by
    funext z; rfl
  rw [hid, Measure.map_id]

theorem WeakNormData.toWeakNormLeftProb_ofWeakNormLeftProb
    (η : ProbabilityMeasure (WeakNormSpace d × X)) :
    d.toWeakNormLeftProb (d.ofWeakNormLeftProb η) = η := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.ofWeakNormLeftProb, WeakNormData.toWeakNormLeftProb,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map d.measurable_toLeft d.measurable_ofLeft]
  have hid : (fun z : X × X => (d.toWeakNormCLM z.1, z.2)) ∘
      (fun z : WeakNormSpace d × X => (z.1.val, z.2)) = id := by
    funext ⟨⟨x₁⟩, x₂⟩; rfl
  rw [hid, Measure.map_id]

theorem WeakNormData.toWeakNormLeftProb_injective : Function.Injective d.toWeakNormLeftProb :=
  Function.LeftInverse.injective d.ofWeakNormLeftProb_toWeakNormLeftProb

omit [SeparableSpace X] in
theorem WeakNormData.map_fst_toWeakNormProd (γ : ProbabilityMeasure (X × X)) :
    (d.toWeakNormProd γ).map Prod.fst = d.toWeakNormProb (γ.map Prod.fst) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.toWeakNormProd, WeakNormData.toWeakNormProb,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst d.measurable_toProd,
    Measure.map_map d.toWeakNormCLM.continuous.measurable measurable_fst]
  rfl

omit [SeparableSpace X] in
theorem WeakNormData.map_snd_toWeakNormProd (γ : ProbabilityMeasure (X × X)) :
    (d.toWeakNormProd γ).map Prod.snd = d.toWeakNormProb (γ.map Prod.snd) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [WeakNormData.toWeakNormProd, WeakNormData.toWeakNormProb,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd d.measurable_toProd,
    Measure.map_map d.toWeakNormCLM.continuous.measurable measurable_snd]
  rfl

theorem WeakNormData.integral_toWeakNormProd (γ : ProbabilityMeasure (X × X))
    {f : X × X → ℝ} (hf : Measurable f) :
    ∫ z, f (z.1.val, z.2.val) ∂(d.toWeakNormProd γ : Measure (WeakNormSpace d × WeakNormSpace d)) =
      ∫ z, f z ∂(γ : Measure (X × X)) := by
  simp only [WeakNormData.toWeakNormProd, ProbabilityMeasure.toMeasure_map]
  exact integral_map d.measurable_toProd.aemeasurable
    (hf.comp d.measurable_ofProd).aestronglyMeasurable

theorem WeakNormData.lintegral_toWeakNormProd (γ : ProbabilityMeasure (X × X))
    {f : X × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (z.1.val, z.2.val) ∂(d.toWeakNormProd γ : Measure (WeakNormSpace d × WeakNormSpace d)) =
      ∫⁻ z, f z ∂(γ : Measure (X × X)) := by
  simp only [WeakNormData.toWeakNormProd, ProbabilityMeasure.toMeasure_map]
  exact lintegral_map (hf.comp d.measurable_ofProd) d.measurable_toProd

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X] in
/-- Uniform `p`-moment bound (`p > 0`) implies weak tightness `(5.1.32)`. -/
theorem isWeaklyTight_of_lintegral_norm_rpow_le {K : Set (Measure X)} {p : ℝ} (hp : 0 < p)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbd : ∀ μ ∈ K, ∫⁻ x, ‖x‖ₑ ^ p ∂μ ≤ C) :
    IsWeaklyTight K := by
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε.ne'
  let R : ℝ≥0 := δ⁻¹ ^ (1 / p)
  have hRp : (R : ℝ≥0∞) ^ p = ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have h1 : (R : ℝ≥0∞) = ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (1 / p) :=
      ENNReal.coe_rpow_of_nonneg (δ⁻¹ : ℝ≥0) (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine ⟨R, fun μ hμ => ?_⟩
  have hsub : (Metric.closedBall (0 : X) R)ᶜ ⊆ {x : X | (R : ℝ≥0∞) ^ p ≤ ‖x‖ₑ ^ p} := by
    intro x hx
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp only [mem_ofPred_eq]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
    exact hx.le
  calc μ (Metric.closedBall (0 : X) R)ᶜ
      ≤ μ {x : X | (R : ℝ≥0∞) ^ p ≤ ‖x‖ₑ ^ p} := measure_mono hsub
    _ ≤ (∫⁻ x, ‖x‖ₑ ^ p ∂μ) / (R : ℝ≥0∞) ^ p :=
        meas_ge_le_lintegral_div (measurable_enorm.pow_const p).aemeasurable
          (by rw [hRp]; exact ENNReal.coe_ne_zero.mpr (inv_ne_zero hδ.ne'))
          (by rw [hRp]; exact ENNReal.coe_ne_top)
    _ ≤ C / (R : ℝ≥0∞) ^ p := by gcongr; exact hbd μ hμ
    _ = C * δ := by rw [hRp, div_eq_mul_inv, ENNReal.coe_inv hδ.ne', inv_inv]
    _ ≤ ε := by rw [mul_comm]; exact hδC.le

omit [InnerProductSpace ℝ X] in
/-- Any narrowly convergent sequence in `P(X)` (strong topology) is weakly tight `(5.1.32)`. -/
theorem isWeaklyTight_of_tendsto_prob {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsWeaklyTight (range fun n => (μs n : Measure X)) := by
  have htight := radonSpace_of_polishSpace.isTightMeasureSet_range_of_tendsto hμ
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  intro ε hε
  obtain ⟨K, hK, hKμ⟩ := htight ε hε
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hK.isBounded
  refine ⟨R, fun ν hν => (measure_mono (compl_subset_compl.mpr hR)).trans (hKμ ν hν)⟩

/-- In a first-countable Hausdorff space, a sequence in a compact set whose convergent
subsequences all share the same limit `a` converges to `a`. -/
theorem tendsto_of_isCompact_of_subseq_tendsto {α : Type*} [TopologicalSpace α] [T2Space α]
    [FirstCountableTopology α] {u : ℕ → α} {K : Set α} (hK : IsCompact K)
    (hu : ∀ n, u n ∈ K) {a : α}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : α, Tendsto (u ∘ φ) atTop (𝓝 b) → b = a) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hUo, haU, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, u n ∉ U := by
    simpa [Filter.Frequently] using hfreq
  obtain ⟨φ, hφ_mono, hφ_out⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨b, _, ψ, hψ_mono, hψ_lim⟩ := hK.isSeqCompact (fun n => hu (φ n))
  have hb : b = a := hsub (φ ∘ ψ) (hφ_mono.comp hψ_mono) b hψ_lim
  subst hb
  have hev : ∀ᶠ n in atTop, u (φ (ψ n)) ∈ U := hψ_lim.eventually (hUo.mem_nhds haU)
  obtain ⟨n, hn⟩ := hev.exists
  exact hφ_out (ψ n) hn

end ProductConversions

/-! ### Section 4: Theorem 5.4.4 — compactness and convergence of vector fields (pp. 127–128) -/

section Theorem544

variable {ι : Type*} [Countable ι] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  (d : WeakNormData ι X)
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

omit [Countable ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [BorelSpace X] in
/-- A uniform `p`-moment bound (`p > 1`) implies uniform integrability of `f` (`(5.1.20)`). -/
private theorem unifIntegrableWRT_of_rpow_le {Y : Type*} [MeasurableSpace Y]
    {K : Set (Measure Y)} {f : Y → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbd : ∀ μ ∈ K, ∫⁻ y, f y ^ p ∂μ ≤ C) :
    UnifIntegrableWRT f K := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε.ne'
  let k : ℝ≥0 := δ⁻¹ ^ (1 / (p - 1))
  have hk_pos : (0 : ℝ≥0∞) < k := by
    have : (0 : ℝ≥0) < k := NNReal.rpow_pos (inv_pos.mpr hδ)
    exact ENNReal.coe_pos.mpr this
  have hkp : (k : ℝ≥0∞) ^ (p - 1) = ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have h1 : (k : ℝ≥0∞) = ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (1 / (p - 1)) :=
      ENNReal.coe_rpow_of_nonneg (δ⁻¹ : ℝ≥0) (by positivity : (0 : ℝ) ≤ 1 / (p - 1))
    rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
  refine ⟨k, fun μ hμ => ?_⟩
  have hpt : ∀ y ∈ {y | (k : ℝ≥0∞) ≤ f y}, f y ≤ (δ : ℝ≥0∞) * f y ^ p := by
    intro y hy
    change (k : ℝ≥0∞) ≤ f y at hy
    have h1 : (k : ℝ≥0∞) ^ (p - 1) ≤ f y ^ (p - 1) := ENNReal.rpow_le_rpow hy hp1.le
    rw [hkp] at h1
    have hmul : ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) * f y ≤ f y ^ p := by
      calc ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) * f y
          ≤ f y ^ (p - 1) * f y := by gcongr
        _ = f y ^ (p - 1) * f y ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = f y ^ p := by
            rw [← ENNReal.rpow_add_of_nonneg (x := f y) (p - 1) 1 hp1.le zero_le_one,
              sub_add_cancel]
    calc f y = (δ : ℝ≥0∞) * (((δ⁻¹ : ℝ≥0) : ℝ≥0∞) * f y) := by
          rw [← mul_assoc, ENNReal.coe_inv hδ.ne',
            ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hδ.ne') ENNReal.coe_ne_top, one_mul]
      _ ≤ (δ : ℝ≥0∞) * f y ^ p := by gcongr
  calc ∫⁻ y in {y | (k : ℝ≥0∞) ≤ f y}, f y ∂μ
      ≤ ∫⁻ y in {y | (k : ℝ≥0∞) ≤ f y}, (δ : ℝ≥0∞) * f y ^ p ∂μ :=
        setLIntegral_mono ((hf.pow_const p).const_mul _) hpt
    _ ≤ ∫⁻ y, (δ : ℝ≥0∞) * f y ^ p ∂μ := setLIntegral_le_lintegral _ _
    _ = (δ : ℝ≥0∞) * ∫⁻ y, f y ^ p ∂μ := lintegral_const_mul _ (hf.pow_const p)
    _ ≤ (δ : ℝ≥0∞) * C := by gcongr; exact hbd μ hμ
    _ ≤ ε := hδC.le

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X] in
/-- Helper: `∫⁻ z, ‖z.2‖ₑ ^ p ∂graphPlan μ v = ∫⁻ x, ‖v x‖ₑ ^ p ∂μ`. -/
private theorem lintegral_snd_rpow_graphPlan {μ : ProbabilityMeasure X} {v : X → X}
    (hv : AEMeasurable v (μ : Measure X)) {p : ℝ} :
    ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan μ v : Measure (X × X)) =
      ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := by
  have hsnd : ((graphPlan μ v : ProbabilityMeasure (X × X)) : Measure (X × X)).snd =
      (μ : Measure X).map v :=
    (graphPlan_mem_transportPlans μ hv).2
  calc ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan μ v : Measure (X × X))
      = ∫⁻ y, ‖y‖ₑ ^ p ∂((graphPlan μ v : Measure (X × X)).snd) := by
          rw [Measure.snd, lintegral_map (measurable_enorm.pow_const p) measurable_snd]
    _ = ∫⁻ y, ‖y‖ₑ ^ p ∂((μ : Measure X).map v) := by rw [hsnd]
    _ = ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) :=
          lintegral_map' (measurable_enorm.pow_const p).aemeasurable hv

/-- Helper: `∫ z, φ z.1 * ⟪y, z.2⟫ ∂graphPlan μ v = ∫ x, φ x * ⟪y, v x⟫ ∂μ`. -/
private theorem integral_mul_inner_graphPlan {μ : ProbabilityMeasure X} {v : X → X}
    (hv : AEMeasurable v (μ : Measure X)) {φ : X → ℝ} (hφ : Measurable φ) (y : X) :
    ∫ z, φ z.1 * ⟪y, z.2⟫ ∂(graphPlan μ v : Measure (X × X)) =
      ∫ x, φ x * ⟪y, v x⟫ ∂(μ : Measure X) := by
  simp only [graphPlan, ProbabilityMeasure.toMeasure_map]
  exact integral_map (aemeasurable_id.prodMk hv)
    ((hφ.comp measurable_fst).mul
      (continuous_inner.measurable.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable

omit [Countable ι] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)] in
/-- Helper: `‖z.2.val‖ₑ ^ p` is lower semicontinuous on `X_ϖ × X_ϖ` (`p > 0`). -/
private theorem WeakNormData.lowerSemicontinuous_snd_enorm_rpow {p : ℝ} (hp : 0 < p) :
    LowerSemicontinuous (fun z : WeakNormSpace d × WeakNormSpace d => ‖z.2.val‖ₑ ^ p) := by
  have h1 : LowerSemicontinuous (fun w : WeakNormSpace d => ‖w.val‖ₑ ^ p) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ∞ with rfl | hy
    · simp
    · let r : ℝ := (y.toReal) ^ (1 / p)
      have hpre : (fun w : WeakNormSpace d => ‖w.val‖ₑ ^ p) ⁻¹' Iic y =
          {w : WeakNormSpace d | ‖w.val‖ ≤ r} := by
        ext w
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        rw [← ofReal_norm w.val, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
          ← ENNReal.ofReal_toReal hy, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        constructor
        · intro h
          calc ‖w.val‖ = (‖w.val‖ ^ p) ^ (1 / p) := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
            _ ≤ y.toReal ^ (1 / p) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h (by positivity)
        · intro h
          calc ‖w.val‖ ^ p ≤ (y.toReal ^ (1 / p)) ^ p := Real.rpow_le_rpow (norm_nonneg _) h hp.le
            _ = y.toReal := by
                rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hpre, d.setOf_norm_val_le_eq]
      exact d.isClosed_closedBall_weakNorm 0 r
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  exact (h1.isClosed_preimage y).preimage continuous_snd

omit [Countable ι] in
/-- Core properties of any `P(X_ϖ × X_ϖ)` subsequential limit `γ` of graph plans
`γ_n = (i × v_n)#μ_n`: first marginal is `μ`, second `p`-moment is `≤ C`, `γ̄` is in `L^p(μ; X)`,
and basis-aligned cylindrical tests converge unconditionally. -/
theorem WeakNormData.subseq_limit_graphPlan_properties
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {γ : ProbabilityMeasure (X × X)}
    (hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
      (𝓝 (d.toWeakNormProd γ))) :
    γ.map Prod.fst = μ ∧
      ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) ≤ C ∧
      Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)) ∧
      Integrable (barycentricProjection γ) (μ : Measure X) ∧
      ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(μ : Measure X) ≤ C ∧
      WeaklyConvergesVecBasis d (μs ∘ φ) μ (vs ∘ φ) (barycentricProjection γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  -- 1. First marginal of `γ` is `μ`.
  have hfst : γ.map Prod.fst = μ := by
    apply d.toWeakNormProb_injective
    have h1 : Tendsto (fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))).map Prod.fst)
        atTop (𝓝 ((d.toWeakNormProd γ).map Prod.fst)) :=
      (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hγ
    rw [d.map_fst_toWeakNormProd] at h1
    have h1' : (fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))).map Prod.fst) =
        fun k => d.toWeakNormProb (μs (φ k)) := by
      funext k
      rw [d.map_fst_toWeakNormProd]
      congr 1
      apply ProbabilityMeasure.toMeasure_injective
      exact (graphPlan_mem_transportPlans (μs (φ k)) (hv_meas (φ k))).1
    rw [h1'] at h1
    exact tendsto_nhds_unique h1 (hμ.comp hφ.tendsto_atTop)
  have hfst_meas : (γ : Measure (X × X)).fst = (μ : Measure X) :=
    congrArg ProbabilityMeasure.toMeasure hfst
  -- 2. `p`-moment bound on `γ` by l.s.c. of `‖z.2.val‖ₑ ^ p` on `X_ϖ × X_ϖ`.
  have hγ_mom : ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) ≤ C := by
    have hlsc := lintegral_le_liminf_of_lowerSemicontinuous hγ
      (d.lowerSemicontinuous_snd_enorm_rpow hp0)
    have hL : ∫⁻ (z : WeakNormSpace d × WeakNormSpace d), ‖z.2.val‖ₑ ^ p
        ∂((d.toWeakNormProd γ : ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)) :
          Measure (WeakNormSpace d × WeakNormSpace d)) =
        ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) :=
      d.lintegral_toWeakNormProd γ (measurable_snd.enorm.pow_const p)
    rw [hL] at hlsc
    refine hlsc.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
      lintegral_snd_rpow_graphPlan (hv_meas (φ k))]
    exact hbd (φ k)
  -- 3. Integrability of `Prod.snd` and `barycentricProjection γ`.
  have hγ_int : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)) := by
    refine ⟨measurable_snd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ z, ‖z.2‖ₑ ∂(γ : Measure (X × X))
        ≤ ∫⁻ z, (1 + ‖z.2‖ₑ ^ p) ∂(γ : Measure (X × X)) :=
          lintegral_mono fun z => ennreal_le_one_add_rpow hp.le _
      _ = 1 + ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, measure_univ]
      _ ≤ 1 + C := add_le_add le_rfl hγ_mom
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC.lt_top⟩
  have hbar_int : Integrable (barycentricProjection γ) (μ : Measure X) := by
    rw [← hfst_meas]; exact (integrable_barycentricProjection hγ_int).1
  have hbar_mom : ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(μ : Measure X) ≤ C := by
    rw [← hfst_meas]
    exact (lintegral_norm_rpow_barycentricProjection_le hp.le (ne_top_of_le_ne_top hC hγ_mom)).trans
      hγ_mom
  -- 4. Unconditional convergence against basis-aligned cylinders `ζ` (globally continuous on `X_ϖ`).
  have hweak_basis : WeaklyConvergesVecBasis d (μs ∘ φ) μ (vs ∘ φ) (barycentricProjection γ) := by
    intro ζ hζ j
    obtain ⟨M, hM⟩ := ζ.bounded
    let F : WeakNormSpace d × WeakNormSpace d → ℝ := fun z => ζ z.1.val * ⟪d.basis j, z.2.val⟫
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun z : WeakNormSpace d × WeakNormSpace d => ζ z.1.val) :=
        (ζ.continuous_weakNorm d (fun k => Submodule.subset_span (hζ k))).comp continuous_fst
      have h2 : Continuous (fun z : WeakNormSpace d × WeakNormSpace d => ⟪d.basis j, z.2.val⟫) := by
        have h := (d.continuous_inner_basis j).comp
          (continuous_snd (X := WeakNormSpace d) (Y := WeakNormSpace d))
        exact h.congr fun z => real_inner_comm _ _
      exact h1.mul h2
    have hUI_norm : UnifIntegrableWRT (fun z : WeakNormSpace d × WeakNormSpace d => ‖z.2.val‖ₑ)
        (range fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _)) := by
      refine unifIntegrableWRT_of_rpow_le (d.measurable_val.comp measurable_snd).enorm hp hC ?_
      rintro _ ⟨k, rfl⟩
      rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
        lintegral_snd_rpow_graphPlan (hv_meas (φ k))]
      exact hbd (φ k)
    have hUI_F : UnifIntegrableWRT (fun z : WeakNormSpace d × WeakNormSpace d => ‖F z‖ₑ)
        (range fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _)) := by
      have hscal := hUI_norm.const_add_mul (d.measurable_val.comp measurable_snd).enorm 0
        (Real.toNNReal (max M 0))
      refine hscal.mono_fun fun z => ?_
      simp only [ENNReal.coe_zero, zero_add, F]
      rw [Real.enorm_eq_ofReal_abs, abs_mul]
      change ENNReal.ofReal (|ζ z.1.val| * |⟪d.basis j, z.2.val⟫|) ≤
        ENNReal.ofReal (max M 0) * ‖z.2.val‖ₑ
      calc ENNReal.ofReal (|ζ z.1.val| * |⟪d.basis j, z.2.val⟫|)
          ≤ ENNReal.ofReal (max M 0 * ‖z.2.val‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hinner : |⟪d.basis j, z.2.val⟫| ≤ ‖z.2.val‖ := by
              simpa [d.basis.orthonormal.1 j] using abs_real_inner_le_norm (d.basis j) z.2.val
            exact mul_le_mul ((hM z.1.val).trans (le_max_left _ _)) hinner (abs_nonneg _)
              (le_max_right _ _)
        _ = ENNReal.ofReal (max M 0) * ‖z.2.val‖ₑ := by
            rw [ENNReal.ofReal_mul (le_max_right _ _), ofReal_norm]
    have htend := (tendsto_integral_of_unifIntegrableWRT hγ hF_cont hUI_F).2.2
    have hF_meas : Measurable (fun z : X × X => ζ z.1 * ⟪d.basis j, z.2⟫) :=
      (ζ.contDiff.continuous.measurable.comp measurable_fst).mul
        (continuous_inner.measurable.comp (measurable_const.prodMk measurable_snd))
    have hseq : ∀ k, ∫ z, F z ∂(d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _) =
        ∫ x, ζ x * ⟪d.basis j, vs (φ k) x⟫ ∂(μs (φ k) : Measure X) := fun k => by
      rw [d.integral_toWeakNormProd _ hF_meas,
        integral_mul_inner_graphPlan (hv_meas (φ k)) ζ.contDiff.continuous.measurable]
    have hlim : ∫ z, F z ∂(d.toWeakNormProd γ : Measure _) =
        ∫ x, ζ x * ⟪d.basis j, barycentricProjection γ x⟫ ∂(μ : Measure X) := by
      rw [d.integral_toWeakNormProd _ hF_meas, ← hfst_meas]
      exact (integral_mul_inner_barycentricProjection hγ_int ζ.contDiff.continuous.measurable hM
        (d.basis j)).symm
    simp_rw [hseq, hlim] at htend
    exact htend
  exact ⟨hfst, hγ_mom, hγ_int, hbar_int, hbar_mom, hweak_basis⟩

omit [Countable ι] in
/-- Under the additional weak tightness hypothesis `(5.1.32)` on `{μ_n}`, any `P(X_ϖ × X_ϖ)`
subsequential limit `γ` of `γ_n = (i × v_n)#μ_n` gives full weak convergence `(5.4.10)` against
all cylindrical functions `ζ ∈ Cyl(X)`. -/
theorem WeakNormData.subseq_limit_graphPlan_weaklyConvergesVec_of_isWeaklyTight
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (htight : IsWeaklyTight (range fun n => (μs n : Measure X)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {γ : ProbabilityMeasure (X × X)}
    (hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
      (𝓝 (d.toWeakNormProd γ))) :
    WeaklyConvergesVec d (μs ∘ φ) μ (vs ∘ φ) (barycentricProjection γ) := by
  have ⟨hfst, _, hγ_int, _, _, _⟩ :=
    d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd hφ hγ
  have hfst_meas : (γ : Measure (X × X)).fst = (μ : Measure X) :=
    congrArg ProbabilityMeasure.toMeasure hfst
  intro ζ j
  obtain ⟨M, hM⟩ := ζ.bounded
  let F : WeakNormSpace d × WeakNormSpace d → ℝ := fun z => ζ z.1.val * ⟪d.basis j, z.2.val⟫
  have hF_meas_X : Measurable (fun z : X × X => ζ z.1 * ⟪d.basis j, z.2⟫) :=
    (ζ.contDiff.continuous.measurable.comp measurable_fst).mul
      (continuous_inner.measurable.comp (measurable_const.prodMk measurable_snd))
  have hF_meas : Measurable F := hF_meas_X.comp d.measurable_ofProd
  have hUI_norm : UnifIntegrableWRT (fun z : WeakNormSpace d × WeakNormSpace d => ‖z.2.val‖ₑ)
      (range fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _)) := by
    refine unifIntegrableWRT_of_rpow_le (d.measurable_val.comp measurable_snd).enorm hp hC ?_
    rintro _ ⟨k, rfl⟩
    rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
      lintegral_snd_rpow_graphPlan (hv_meas (φ k))]
    exact hbd (φ k)
  have hUI_F : UnifIntegrableWRT (fun z : WeakNormSpace d × WeakNormSpace d => ‖F z‖ₑ)
      (range fun k => (d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _)) := by
    have hscal := hUI_norm.const_add_mul (d.measurable_val.comp measurable_snd).enorm 0
      (Real.toNNReal (max M 0))
    refine hscal.mono_fun fun z => ?_
    simp only [ENNReal.coe_zero, zero_add, F]
    rw [Real.enorm_eq_ofReal_abs, abs_mul]
    change ENNReal.ofReal (|ζ z.1.val| * |⟪d.basis j, z.2.val⟫|) ≤
      ENNReal.ofReal (max M 0) * ‖z.2.val‖ₑ
    calc ENNReal.ofReal (|ζ z.1.val| * |⟪d.basis j, z.2.val⟫|)
        ≤ ENNReal.ofReal (max M 0 * ‖z.2.val‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hinner : |⟪d.basis j, z.2.val⟫| ≤ ‖z.2.val‖ := by
            simpa [d.basis.orthonormal.1 j] using abs_real_inner_le_norm (d.basis j) z.2.val
          exact mul_le_mul ((hM z.1.val).trans (le_max_left _ _)) hinner (abs_nonneg _)
            (le_max_right _ _)
      _ = ENNReal.ofReal (max M 0) * ‖z.2.val‖ₑ := by
          rw [ENNReal.ofReal_mul (le_max_right _ _), ofReal_norm]
  -- Apply Proposition 5.1.10 (`tendsto_integral_of_continuousOn`) on `A_R = {z | ‖z.1.val‖ ≤ R}`.
  have htend := (tendsto_integral_of_continuousOn hγ hF_meas hUI_F fun ε hε => ?_).2.2
  · have hseq : ∀ k, ∫ z, F z ∂(d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) : Measure _) =
        ∫ x, ζ x * ⟪d.basis j, vs (φ k) x⟫ ∂(μs (φ k) : Measure X) := fun k => by
      rw [d.integral_toWeakNormProd _ hF_meas_X,
        integral_mul_inner_graphPlan (hv_meas (φ k)) ζ.contDiff.continuous.measurable]
    have hlim : ∫ z, F z ∂(d.toWeakNormProd γ : Measure _) =
        ∫ x, ζ x * ⟪d.basis j, barycentricProjection γ x⟫ ∂(μ : Measure X) := by
      rw [d.integral_toWeakNormProd _ hF_meas_X, ← hfst_meas]
      exact (integral_mul_inner_barycentricProjection hγ_int ζ.contDiff.continuous.measurable hM
        (d.basis j)).symm
    simp_rw [hseq, hlim] at htend
    exact htend
  · obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨R, hR⟩ := htight δ hδ
    let A : Set (WeakNormSpace d × WeakNormSpace d) := {z | ‖z.1.val‖ ≤ R}
    refine ⟨A, ?_, ?_, ?_⟩
    · have hcl : IsClosed {w : WeakNormSpace d | ‖w.val‖ ≤ R} := by
        rw [d.setOf_norm_val_le_eq]; exact d.isClosed_closedBall_weakNorm 0 R
      exact hcl.preimage continuous_fst
    · have hB : ContinuousOn (fun w : WeakNormSpace d => toWeakSpace ℝ X w.val)
          {w : WeakNormSpace d | ‖w.val‖ ≤ R} := by
        rw [d.setOf_norm_val_le_eq]
        exact d.continuousOn_weakNorm_to_weakSpace_of_isBounded Metric.isBounded_closedBall
      have h1 : ContinuousOn (fun z : WeakNormSpace d × WeakNormSpace d => ζ z.1.val) A := by
        have hcomp := ζ.continuous_weakSpace.comp_continuousOn
          (hB.comp (continuous_fst (X := WeakNormSpace d) (Y := WeakNormSpace d)).continuousOn
            (fun z hz => hz))
        exact hcomp.congr fun z _ => rfl
      have h2 : Continuous (fun z : WeakNormSpace d × WeakNormSpace d => ⟪d.basis j, z.2.val⟫) := by
        exact ((d.continuous_inner_basis j).comp
          (continuous_snd (X := WeakNormSpace d) (Y := WeakNormSpace d))).congr fun z =>
          real_inner_comm _ _
      exact h1.mul h2.continuousOn
    · refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => ?_)) hδε
      have hA_meas : MeasurableSet A := by
        have hcl : IsClosed {w : WeakNormSpace d | ‖w.val‖ ≤ R} := by
          rw [d.setOf_norm_val_le_eq]; exact d.isClosed_closedBall_weakNorm 0 R
        exact (hcl.preimage continuous_fst).measurableSet
      rw [WeakNormData.toWeakNormProd, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply d.measurable_toProd hA_meas.compl]
      have hpre : (fun z : X × X => (d.toWeakNormCLM z.1, d.toWeakNormCLM z.2)) ⁻¹' Aᶜ =
          Prod.fst ⁻¹' (Metric.closedBall (0 : X) R)ᶜ := by
        ext z; simp [A, Metric.mem_closedBall, dist_zero_right]
      rw [hpre, ← Measure.map_apply measurable_fst
          Metric.isClosed_closedBall.measurableSet.compl]
      have hfst_k : ((graphPlan (μs (φ k)) (vs (φ k)) : ProbabilityMeasure (X × X)) :
          Measure (X × X)).fst = (μs (φ k) : Measure X) :=
        (graphPlan_mem_transportPlans (μs (φ k)) (hv_meas (φ k))).1
      change ((graphPlan (μs (φ k)) (vs (φ k)) : ProbabilityMeasure (X × X)) :
          Measure (X × X)).fst (Metric.closedBall (0 : X) R)ᶜ ≤ δ
      rw [hfst_k]
      exact hR _ ⟨φ k, rfl⟩

/-! #### Theorem 5.4.4(i): compactness of graph plans and existence of limit points -/

omit [Countable ι] in
/-- **Theorem 5.4.4(i), plan compactness (unconditional)**: under `(5.4.12)` and `μ_n → μ` in
`P(X_ϖ)`, the family of graph plans `γ_n = (i × v_n)#μ_n` is relatively compact in `P(X_ϖ × X_ϖ)`.
Does not require weak tightness `(5.1.32)` of `{μ_n}`. -/
theorem WeakNormData.isCompact_closure_weakNormProd_graphPlan
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C) :
    IsCompact (closure (range fun n => d.toWeakNormProd (graphPlan (μs n) (vs n)))) := by
  have hfst : Tendsto (fun n => (d.toWeakNormProd (graphPlan (μs n) (vs n))).map Prod.fst)
      atTop (𝓝 (d.toWeakNormProb μ)) := by
    refine hμ.congr fun n => ?_
    rw [d.map_fst_toWeakNormProd]
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    exact ((graphPlan_mem_transportPlans (μs n) (hv_meas n)).1).symm
  have hsnd : ∀ n, (d.toWeakNormProd (graphPlan (μs n) (vs n))).map Prod.snd =
      d.toWeakNormProb ((μs n).map (vs n)) := fun n => by
    rw [d.map_snd_toWeakNormProd]
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    exact (graphPlan_mem_transportPlans (μs n) (hv_meas n)).2
  refine d.isCompact_closure_range_plans_of_tendsto_fst_of_moment hfst hsnd hp (C := C.toNNReal)
    fun n => ?_
  rw [ProbabilityMeasure.toMeasure_map,
    lintegral_map' (f := fun x : X => ENNReal.ofReal (‖x‖ ^ p))
      (ENNReal.measurable_ofReal.comp
        (continuous_norm.rpow_const fun _ => Or.inr hp.le).measurable).aemeasurable (hv_meas n)]
  have hcongr : (fun x => ENNReal.ofReal (‖vs n x‖ ^ p)) = fun x => ‖vs n x‖ₑ ^ p := by
    funext x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  rw [hcongr, ENNReal.coe_toNNReal hC]
  exact hbd n

omit [Countable ι] in
/-- **Theorem 5.4.4(i), subsequential limit plan (unconditional)**: `(γ_n)` admits a subsequence
converging in `P(X_ϖ × X_ϖ)` to a plan `γ ∈ P(X × X)` with first marginal `μ`, `p`-moment `≤ C`,
and basis-aligned weak convergence of `v_{n_k}` to `γ̄`. -/
theorem WeakNormData.exists_limit_plan_graphPlan
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C) :
    ∃ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (X × X)),
      StrictMono φ ∧
      Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
        (𝓝 (d.toWeakNormProd γ)) ∧
      γ.map Prod.fst = μ ∧
      ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) ≤ C ∧
      Integrable (barycentricProjection γ) (μ : Measure X) ∧
      ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(μ : Measure X) ≤ C ∧
      WeaklyConvergesVecBasis d (μs ∘ φ) μ (vs ∘ φ) (barycentricProjection γ) := by
  have hc := d.isCompact_closure_weakNormProd_graphPlan hμ hv_meas (zero_lt_one.trans hp) hC hbd
  obtain ⟨η, _, φ, hφ, hη⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let γ : ProbabilityMeasure (X × X) := d.ofWeakNormProd η
  have hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
      (𝓝 (d.toWeakNormProd γ)) := by
    simpa only [Function.comp_def, γ, d.toWeakNormProd_ofWeakNormProd] using hη
  have ⟨hfst, hmom, _, hbar_int, hbar_mom, hwb⟩ :=
    d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd hφ hγ
  exact ⟨φ, γ, hφ, hγ, hfst, hmom, hbar_int, hbar_mom, hwb⟩

omit [Countable ι] in
/-- **Theorem 5.4.4(i), existence of weak limit points of vector fields**: when `{μ_n}` is weakly
tight `(5.1.32)`, the sequence `(v_n)` admits a subsequence converging weakly in the full sense of
Definition 5.4.3 `(5.4.10)` to the barycenter `γ̄ ∈ L^p(μ; X)` of a limit plan `γ`. -/
theorem WeakNormData.exists_weak_limit_vec_of_isWeaklyTight
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (htight : IsWeaklyTight (range fun n => (μs n : Measure X)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C) :
    ∃ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (X × X)),
      StrictMono φ ∧
      Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
        (𝓝 (d.toWeakNormProd γ)) ∧
      γ.map Prod.fst = μ ∧
      Integrable (barycentricProjection γ) (μ : Measure X) ∧
      ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(μ : Measure X) ≤ C ∧
      WeaklyConvergesVec d (μs ∘ φ) μ (vs ∘ φ) (barycentricProjection γ) := by
  obtain ⟨φ, γ, hφ, hγ, hfst, _, hbar_int, hbar_mom, _⟩ :=
    d.exists_limit_plan_graphPlan hμ hv_meas hp hC hbd
  exact ⟨φ, γ, hφ, hγ, hfst, hbar_int, hbar_mom,
    d.subseq_limit_graphPlan_weaklyConvergesVec_of_isWeaklyTight hμ htight hv_meas hp hC hbd hφ hγ⟩

/-! #### Theorem 5.4.4(ii): barycenter characterization and lower semicontinuity `(5.4.13)` -/

/-- **Theorem 5.4.4(ii), "only if" direction (unconditional)**: if `v_n → v` weakly (even on
basis-aligned cylinders), then `v` agrees `μ`-a.e. with the barycenter of every limit plan `γ`,
and automatically satisfies `∫⁻ ‖v‖ₑ^p dμ ≤ C`. -/
theorem WeakNormData.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hw : WeaklyConvergesVecBasis d μs μ vs v)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {γ : ProbabilityMeasure (X × X)}
    (hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
      (𝓝 (d.toWeakNormProd γ))) :
    v =ᵐ[(μ : Measure X)] barycentricProjection γ := by
  have ⟨_, _, _, hbar_int, _, hwb_γ⟩ :=
    d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd hφ hγ
  have hw_sub : WeaklyConvergesVecBasis d (μs ∘ φ) μ (vs ∘ φ) v :=
    fun ζ hζ j => (hw ζ hζ j).comp hφ.tendsto_atTop
  exact hw_sub.unique hv hbar_int hwb_γ

/-- **Theorem 5.4.4(ii), automatic `L^p` membership (unconditional)**: any weak limit `v ∈ L¹(μ; X)`
of a sequence satisfying `(5.4.12)` satisfies `∫⁻ ‖v‖ₑ^p dμ ≤ C`. -/
theorem WeakNormData.lintegral_norm_rpow_le_of_weaklyConvergesVecBasis
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hw : WeaklyConvergesVecBasis d μs μ vs v) :
    ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) ≤ C := by
  obtain ⟨φ, γ, hφ, hγ, _, _, _, hbar_mom, _⟩ :=
    d.exists_limit_plan_graphPlan hμ hv_meas hp hC hbd
  have hae := d.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv hw
    hφ hγ
  calc ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)
      = ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(μ : Measure X) :=
        lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    _ ≤ C := hbar_mom

/-- **Theorem 5.4.4(ii), full equivalence for basis-aligned cylinders (unconditional)**. -/
theorem WeakNormData.weaklyConvergesVecBasis_iff_forall_limit_barycentricProjection
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X)) :
    WeaklyConvergesVecBasis d μs μ vs v ↔
      ∀ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (X × X)), StrictMono φ →
        Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
          (𝓝 (d.toWeakNormProd γ)) →
        v =ᵐ[(μ : Measure X)] barycentricProjection γ := by
  constructor
  · intro hw φ γ hφ hγ
    exact d.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv hw hφ hγ
  · intro hall ζ hζ j
    have hc := d.isCompact_closure_weakNormProd_graphPlan hμ hv_meas (zero_lt_one.trans hp) hC hbd
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨U, hUo, haU, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop,
        (∫ x, ζ x * ⟪d.basis j, vs n x⟫ ∂(μs n : Measure X)) ∉ U := by
      simpa [Filter.Frequently] using hfreq
    obtain ⟨φ, hφ_mono, hφ_out⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨η, _, ψ, hψ_mono, hη⟩ :=
      hc.isSeqCompact (fun k => subset_closure (mem_range_self (φ k)))
    let γ : ProbabilityMeasure (X × X) := d.ofWeakNormProd η
    have hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ (ψ k))) (vs (φ (ψ k)))))
        atTop (𝓝 (d.toWeakNormProd γ)) := by
      simpa only [Function.comp_def, γ, d.toWeakNormProd_ofWeakNormProd] using hη
    have hae := hall (φ ∘ ψ) γ (hφ_mono.comp hψ_mono) hγ
    have hwb := (d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd
      (hφ_mono.comp hψ_mono) hγ).2.2.2.2.2 ζ hζ j
    have heq_lim : ∫ x, ζ x * ⟪d.basis j, barycentricProjection γ x⟫ ∂(μ : Measure X) =
        ∫ x, ζ x * ⟪d.basis j, v x⟫ ∂(μ : Measure X) :=
      integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    rw [heq_lim] at hwb
    obtain ⟨k, hk⟩ := (hwb.eventually (hUo.mem_nhds haU)).exists
    exact hφ_out (ψ k) hk

/-- **Theorem 5.4.4(ii), full equivalence (with weak tightness `(5.1.32)` on `{μ_n}`)**:
`v_n` weakly converges to `v` according to Definition 5.4.3 `(5.4.10)` iff `v` is `μ`-a.e. equal
to the barycenter of every limit point `γ` of `(γ_n)` in `P(X_ϖ × X_ϖ)`. -/
theorem WeakNormData.weaklyConvergesVec_iff_forall_limit_barycentricProjection
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (htight : IsWeaklyTight (range fun n => (μs n : Measure X)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X)) :
    WeaklyConvergesVec d μs μ vs v ↔
      ∀ (φ : ℕ → ℕ) (γ : ProbabilityMeasure (X × X)), StrictMono φ →
        Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
          (𝓝 (d.toWeakNormProd γ)) →
        v =ᵐ[(μ : Measure X)] barycentricProjection γ := by
  constructor
  · intro hw φ γ hφ hγ
    exact d.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv
      hw.toBasis hφ hγ
  · intro hall ζ j
    have hc := d.isCompact_closure_weakNormProd_graphPlan hμ hv_meas (zero_lt_one.trans hp) hC hbd
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨U, hUo, haU, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop,
        (∫ x, ζ x * ⟪d.basis j, vs n x⟫ ∂(μs n : Measure X)) ∉ U := by
      simpa [Filter.Frequently] using hfreq
    obtain ⟨φ, hφ_mono, hφ_out⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨η, _, ψ, hψ_mono, hη⟩ :=
      hc.isSeqCompact (fun k => subset_closure (mem_range_self (φ k)))
    let γ : ProbabilityMeasure (X × X) := d.ofWeakNormProd η
    have hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ (ψ k))) (vs (φ (ψ k)))))
        atTop (𝓝 (d.toWeakNormProd γ)) := by
      simpa only [Function.comp_def, γ, d.toWeakNormProd_ofWeakNormProd] using hη
    have hae := hall (φ ∘ ψ) γ (hφ_mono.comp hψ_mono) hγ
    have hw := d.subseq_limit_graphPlan_weaklyConvergesVec_of_isWeaklyTight hμ htight hv_meas hp hC
      hbd (hφ_mono.comp hψ_mono) hγ ζ j
    have heq_lim : ∫ x, ζ x * ⟪d.basis j, barycentricProjection γ x⟫ ∂(μ : Measure X) =
        ∫ x, ζ x * ⟪d.basis j, v x⟫ ∂(μ : Measure X) :=
      integral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    rw [heq_lim] at hw
    obtain ⟨k, hk⟩ := (hw.eventually (hUo.mem_nhds haU)).exists
    exact hφ_out (ψ k) hk

/-- **Theorem 5.4.4(ii), `(5.4.13)` (unconditional)**: for every convex l.s.c. function
`g : X → (-∞, +∞]`, weak convergence `v_n → v` (even on basis-aligned cylinders) under `(5.4.12)`
implies `∫ g(v) dμ ≤ liminf ∫ g(v_n) dμ_n`. -/
theorem WeakNormData.erealIntegral_le_liminf_of_weaklyConvergesVec
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hw : WeaklyConvergesVecBasis d μs μ vs v)
    {g : X → EReal} (hnb : ∀ x, g x ≠ ⊥)
    (hc : Convex ℝ {z : X × ℝ | g z.1 ≤ (z.2 : EReal)}) (hls : LowerSemicontinuous g) :
    erealIntegral (μ : Measure X) (fun x => g (v x)) ≤
      liminf (fun n => erealIntegral (μs n : Measure X) (fun x => g (vs n x))) atTop := by
  by_cases hproper : ∃ x, g x ≠ ⊤
  · obtain ⟨L, c, haff⟩ := exists_affine_le_of_convex_lsc hnb hproper hc hls
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hc_plans := d.isCompact_closure_weakNormProd_graphPlan hμ hv_meas hp0 hC hbd
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    have hfreq : ∃ᶠ n in atTop, erealIntegral (μs n : Measure X) (fun x => g (vs n x)) < b :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hb
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨η, _, ψ, hψ_mono, hη⟩ :=
      hc_plans.isSeqCompact (fun k => subset_closure (mem_range_self (φ k)))
    let γ : ProbabilityMeasure (X × X) := d.ofWeakNormProd η
    have hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ (ψ k))) (vs (φ (ψ k)))))
        atTop (𝓝 (d.toWeakNormProd γ)) := by
      simpa only [Function.comp_def, γ, d.toWeakNormProd_ofWeakNormProd] using hη
    have ⟨hfst, _, hγ_int, _, _, _⟩ :=
      d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd (hφ_mono.comp hψ_mono) hγ
    have hfst_meas : (γ : Measure (X × X)).fst = (μ : Measure X) :=
      congrArg ProbabilityMeasure.toMeasure hfst
    have hae := d.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv hw
      (hφ_mono.comp hψ_mono) hγ
    let νs : ℕ → ProbabilityMeasure X := fun k => (μs (φ (ψ k))).map (vs (φ (ψ k)))
    let ν : ProbabilityMeasure X := γ.map Prod.snd
    have hν_tend : Tendsto (fun k => d.toWeakNormProb (νs k)) atTop (𝓝 (d.toWeakNormProb ν)) := by
      have h1 : Tendsto (fun k => (d.toWeakNormProd (graphPlan (μs (φ (ψ k))) (vs (φ (ψ k))))).map
          Prod.snd) atTop (𝓝 ((d.toWeakNormProd γ).map Prod.snd)) :=
        (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hγ
      rw [d.map_snd_toWeakNormProd] at h1
      refine h1.congr fun k => ?_
      rw [d.map_snd_toWeakNormProd]
      congr 1
      apply ProbabilityMeasure.toMeasure_injective
      exact (graphPlan_mem_transportPlans (μs (φ (ψ k))) (hv_meas (φ (ψ k)))).2
    have hν_mom : ∀ k, ∫⁻ y, ‖y‖ₑ ^ p ∂(νs k : Measure X) ≤ C := fun k => by
      rw [ProbabilityMeasure.toMeasure_map,
        lintegral_map' (measurable_enorm.pow_const p).aemeasurable (hv_meas (φ (ψ k)))]
      exact hbd (φ (ψ k))
    have hν_wt : IsWeaklyTight (range fun k => (νs k : Measure X)) :=
      isWeaklyTight_of_lintegral_norm_rpow_le hp0 hC (by rintro _ ⟨k, rfl⟩; exact hν_mom k)
    have hUI_norm : UnifIntegrableWRT (fun x : X => ‖x‖ₑ) (range fun k => (νs k : Measure X)) :=
      unifIntegrableWRT_of_rpow_le measurable_enorm hp hC (by rintro _ ⟨k, rfl⟩; exact hν_mom k)
    have hUI_gneg : UnifIntegrableWRT (fun x : X => (-g x).toENNReal)
        (range fun k => (νs k : Measure X)) := by
      have hscal := hUI_norm.const_add_mul measurable_enorm ‖c‖₊ ‖L‖₊
      refine hscal.mono_fun fun x => ?_
      have h1 : (-g x).toENNReal ≤ (-((L x + c : ℝ) : EReal)).toENNReal :=
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (haff x))
      refine h1.trans ?_
      rw [← EReal.coe_neg, EReal.toENNReal, EReal.toReal_coe]
      calc ENNReal.ofReal (-(L x + c))
          ≤ ENNReal.ofReal (|c| + ‖L‖ * ‖x‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hL : |L x| ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
            linarith [neg_le_abs (L x), neg_le_abs c]
        _ = ENNReal.ofReal |c| + ENNReal.ofReal (‖L‖ * ‖x‖) :=
            ENNReal.ofReal_add (abs_nonneg c) (mul_nonneg (norm_nonneg L) (norm_nonneg x))
        _ = (‖c‖₊ : ℝ≥0∞) + (‖L‖₊ : ℝ≥0∞) * ‖x‖ₑ := by
            rw [ENNReal.ofReal_mul (norm_nonneg L), ofReal_norm, ofReal_norm,
              ← Real.norm_eq_abs, ofReal_norm, enorm_eq_nnnorm, enorm_eq_nnnorm]
    have hwlsc : ∀ R : ℝ,
        LowerSemicontinuousOn (fun x : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm x))
          (toWeakSpace ℝ X '' Metric.closedBall 0 R) := fun _ =>
      (lowerSemicontinuous_weakSpace_of_convex hc hls).lowerSemicontinuousOn _
    have hliminf := d.erealIntegral_le_liminf_of_isWeaklyTight hν_tend hν_wt hls.measurable
      hUI_gneg hwlsc
    -- Identify `erealIntegral (νs k) g = erealIntegral (μs (φ (ψ k))) (g ∘ vs (φ (ψ k)))`.
    have hν_eq : ∀ k, erealIntegral (νs k : Measure X) g =
        erealIntegral (μs (φ (ψ k)) : Measure X) (fun x => g (vs (φ (ψ k)) x)) := fun k => by
      unfold erealIntegral
      simp only [νs, ProbabilityMeasure.toMeasure_map]
      rw [lintegral_map' (f := fun x : X => (g x).toENNReal)
            hls.measurable.ereal_toENNReal.aemeasurable (hv_meas (φ (ψ k))),
        lintegral_map' (f := fun x : X => (-g x).toENNReal)
            hls.measurable.neg.ereal_toENNReal.aemeasurable (hv_meas (φ (ψ k)))]
    have hbar_eq : erealIntegral (μ : Measure X) (fun x => g (v x)) =
        erealIntegral (γ : Measure (X × X)).fst (fun x => g (barycentricProjection γ x)) := by
      rw [hfst_meas]
      unfold erealIntegral
      congr 2
      · exact lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
      · exact lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    calc erealIntegral (μ : Measure X) (fun x => g (v x))
        = erealIntegral (γ : Measure (X × X)).fst (fun x => g (barycentricProjection γ x)) :=
          hbar_eq
      _ ≤ erealIntegral (γ : Measure (X × X)).snd g :=
          erealIntegral_barycentricProjection_le hγ_int hnb hc hls
      _ ≤ liminf (fun k => erealIntegral (νs k : Measure X) g) atTop := hliminf
      _ = liminf (fun k => erealIntegral (μs (φ (ψ k)) : Measure X)
            (fun x => g (vs (φ (ψ k)) x))) atTop := by simp_rw [hν_eq]
      _ ≤ b := liminf_le_of_le (by isBoundedDefault) fun c hc => by
            obtain ⟨k, hk⟩ := hc.exists
            exact hk.trans (hφ_lt (ψ k)).le
  · -- Degenerate case `g ≡ ⊤`: every `erealIntegral` equals `⊤`.
    push Not at hproper
    have htop : ∀ n, erealIntegral (μs n : Measure X) (fun x => g (vs n x)) = ⊤ := fun n => by
      unfold erealIntegral
      have h1 : (∫⁻ x, (g (vs n x)).toENNReal ∂(μs n : Measure X)) = ∞ := by simp [hproper]
      have h2 : (∫⁻ x, (-g (vs n x)).toENNReal ∂(μs n : Measure X)) = 0 := by simp [hproper]
      rw [h1, h2]; simp
    simp only [htop, liminf_const]
    exact le_top

/-! #### Theorem 5.4.4(iii): strong convergence in `L^p`, `(5.4.14)`, and `(5.4.15)` -/

/-- **Theorem 5.4.4(iii), weak-strong convergence and `(5.4.14)` (unconditional)**:
if `v_n → v` strongly in `L^p` (`p > 1`), then `γ_n → (i × v)#μ` narrowly in `P(X_ϖ × X)` and
`∫⁻ ‖v_n‖ₑ^p dμ_n → ∫⁻ ‖v‖ₑ^p dμ` (and `∫ ‖v_n‖^p dμ_n → ∫ ‖v‖^p dμ`). -/
theorem WeakNormData.tendsto_weakNormLeftProb_graphPlan_of_stronglyConvergesVecLp
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hs : StronglyConvergesVecLp d p μs μ vs v) :
    Tendsto (fun n => d.toWeakNormLeftProb (graphPlan (μs n) (vs n))) atTop
        (𝓝 (d.toWeakNormLeftProb (graphPlan μ v))) ∧
      Tendsto (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop
        (𝓝 (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X))) ∧
      Tendsto (fun n => ∫ x, ‖vs n x‖ ^ p ∂(μs n : Measure X)) atTop
        (𝓝 (∫ x, ‖v x‖ ^ p ∂(μ : Measure X))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hw, hlimsup⟩ := (stronglyConvergesVecLp_iff_lintegral hp0).mp hs
  -- Step 1: Every `P(X_ϖ × X_ϖ)` subsequential limit `γ` of `(γ_n)` equals `graphPlan μ v`.
  have huniq_weak : ∀ (φ : ℕ → ℕ) (η : ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)),
      StrictMono φ →
      Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop (𝓝 η) →
      η = d.toWeakNormProd (graphPlan μ v) := by
    intro φ η hφ hη
    let γ : ProbabilityMeasure (X × X) := d.ofWeakNormProd η
    have hγ : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
        (𝓝 (d.toWeakNormProd γ)) := by
      simpa only [γ, d.toWeakNormProd_ofWeakNormProd] using hη
    have ⟨hfst, hγ_mom, _, _, _, _⟩ :=
      d.subseq_limit_graphPlan_properties hμ hv_meas hp hC hbd hφ hγ
    have hfst_meas : (γ : Measure (X × X)).fst = (μ : Measure X) :=
      congrArg ProbabilityMeasure.toMeasure hfst
    have hae := d.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv
      hw.toBasis hφ hγ
    -- Show `∫⁻ ‖z.2‖ₑ^p dγ ≤ ∫⁻ ‖γ̄(x)‖ₑ^p dγ.fst`.
    have hlsc := lintegral_le_liminf_of_lowerSemicontinuous hγ
      (d.lowerSemicontinuous_snd_enorm_rpow hp0)
    rw [d.lintegral_toWeakNormProd γ (measurable_snd.enorm.pow_const p)] at hlsc
    have hseq_eq : (fun k => ∫⁻ (z : WeakNormSpace d × WeakNormSpace d), ‖z.2.val‖ₑ ^ p
        ∂((d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k))) :
          ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)) :
          Measure (WeakNormSpace d × WeakNormSpace d))) =
        fun k => ∫⁻ x, ‖vs (φ k) x‖ₑ ^ p ∂(μs (φ k) : Measure X) := by
      funext k
      rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
        lintegral_snd_rpow_graphPlan (hv_meas (φ k))]
    rw [hseq_eq] at hlsc
    have hsub_limsup :
        limsup (fun k => ∫⁻ x, ‖vs (φ k) x‖ₑ ^ p ∂(μs (φ k) : Measure X)) atTop ≤
          limsup (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      refine limsup_le_of_le (by isBoundedDefault) ?_
      have hev := eventually_lt_of_limsup_lt hb
      exact (hφ.tendsto_atTop.eventually hev).mono fun _ h => h.le
    have hle_bar : ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) ≤
        ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst := by
      calc ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X))
          ≤ liminf (fun k => ∫⁻ x, ‖vs (φ k) x‖ₑ ^ p ∂(μs (φ k) : Measure X)) atTop := hlsc
        _ ≤ limsup (fun k => ∫⁻ x, ‖vs (φ k) x‖ₑ ^ p ∂(μs (φ k) : Measure X)) atTop :=
            liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
        _ ≤ limsup (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop := hsub_limsup
        _ ≤ ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := hlimsup
        _ = ∫⁻ x, ‖barycentricProjection γ x‖ₑ ^ p ∂(γ : Measure (X × X)).fst := by
            rw [hfst_meas]
            exact lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    have hγ_eq_bar := eq_graphPlan_barycentricProjection_of_lintegral_norm_rpow_le hp
      (ne_top_of_le_ne_top hC hγ_mom) hle_bar
    have hγ_eq_v : γ = graphPlan μ v := by
      rw [hγ_eq_bar, hfst]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [graphPlan, ProbabilityMeasure.toMeasure_map]
      refine Measure.map_congr ?_
      filter_upwards [hae] with x hx
      exact Prod.ext rfl hx.symm
    rw [← d.toWeakNormProd_ofWeakNormProd η]
    exact congrArg d.toWeakNormProd hγ_eq_v
  have hc := d.isCompact_closure_weakNormProd_graphPlan hμ hv_meas hp0 hC hbd
  have hγ_weak : Tendsto (fun n => d.toWeakNormProd (graphPlan (μs n) (vs n))) atTop
      (𝓝 (d.toWeakNormProd (graphPlan μ v))) :=
    tendsto_of_isCompact_of_subseq_tendsto hc (fun n => subset_closure (mem_range_self n))
      (fun φ hφ η hη => huniq_weak φ η hφ (by simpa only [Function.comp_def] using hη))
  -- Step 2: `(5.4.14)` convergence of `p`-moments in `ℝ≥0∞` and `ℝ`.
  have hliminf_p : ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) ≤
      liminf (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop := by
    have hlsc := lintegral_le_liminf_of_lowerSemicontinuous hγ_weak
      (d.lowerSemicontinuous_snd_enorm_rpow hp0)
    rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
      lintegral_snd_rpow_graphPlan hv.aemeasurable] at hlsc
    have hseq : (fun n => ∫⁻ (z : WeakNormSpace d × WeakNormSpace d), ‖z.2.val‖ₑ ^ p
        ∂((d.toWeakNormProd (graphPlan (μs n) (vs n)) :
          ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)) :
          Measure (WeakNormSpace d × WeakNormSpace d))) =
        fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) := by
      funext n
      rw [d.lintegral_toWeakNormProd _ (measurable_snd.enorm.pow_const p),
        lintegral_snd_rpow_graphPlan (hv_meas n)]
    rwa [hseq] at hlsc
  have hmom_tend : Tendsto (fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)) atTop
      (𝓝 (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X))) :=
    tendsto_of_le_liminf_of_limsup_le hliminf_p hlimsup
  have hv_mom_le : ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) ≤ C :=
    d.lintegral_norm_rpow_le_of_weaklyConvergesVecBasis hμ hv_meas hp hC hbd hv hw.toBasis
  have hv_mom_fin : (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)) ≠ ∞ := ne_top_of_le_ne_top hC hv_mom_le
  have hvs_pint : ∀ n, Integrable (fun x => ‖vs n x‖ ^ p) (μs n : Measure X) := fun n => by
    refine ⟨((hv_meas n).norm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ x, ‖‖vs n x‖ ^ p‖ₑ = ‖vs n x‖ₑ ^ p := fun x => by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    simp_rw [heq]
    exact (hbd n).trans_lt hC.lt_top
  have hv_pint : Integrable (fun x => ‖v x‖ ^ p) (μ : Measure X) := by
    refine ⟨(hv.aemeasurable.norm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ x, ‖‖v x‖ ^ p‖ₑ = ‖v x‖ₑ ^ p := fun x => by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    simp_rw [heq]
    exact hv_mom_fin.lt_top
  have hreal_eq_n : ∀ n, ∫ x, ‖vs n x‖ ^ p ∂(μs n : Measure X) =
      (∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X)).toReal := fun n => by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hvs_pint n)
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)
    have h2 : (∫⁻ x, ENNReal.ofReal (‖vs n x‖ ^ p) ∂(μs n : Measure X)) =
        ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) :=
      lintegral_congr fun x => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [h2] at h1
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p)]
  have hreal_eq_v : ∫ x, ‖v x‖ ^ p ∂(μ : Measure X) =
      (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)).toReal := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hv_pint
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)
    have h2 : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ p) ∂(μ : Measure X)) =
        ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) :=
      lintegral_congr fun x => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [h2] at h1
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p)]
  have hreal_tend : Tendsto (fun n => ∫ x, ‖vs n x‖ ^ p ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, ‖v x‖ ^ p ∂(μ : Measure X))) := by
    simp_rw [hreal_eq_n, hreal_eq_v]
    exact (ENNReal.tendsto_toReal hv_mom_fin).comp hmom_tend
  -- Step 3: Theorem 5.1.13 upgrades second marginals `(v_n)#μ_n → v#μ` to strong `P(X)`.
  have hsnd_weak : Tendsto (fun n => d.toWeakNormProb ((μs n).map (vs n))) atTop
      (𝓝 (d.toWeakNormProb (μ.map v))) := by
    have h1 : Tendsto (fun n => (d.toWeakNormProd (graphPlan (μs n) (vs n))).map Prod.snd) atTop
        (𝓝 ((d.toWeakNormProd (graphPlan μ v)).map Prod.snd)) :=
      (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hγ_weak
    rw [d.map_snd_toWeakNormProd] at h1
    have hlim_eq : (graphPlan μ v).map Prod.snd = μ.map v :=
      ProbabilityMeasure.toMeasure_injective (graphPlan_mem_transportPlans μ hv.aemeasurable).2
    rw [hlim_eq] at h1
    refine h1.congr fun n => ?_
    rw [d.map_snd_toWeakNormProd]
    congr 1
    exact ProbabilityMeasure.toMeasure_injective (graphPlan_mem_transportPlans (μs n) (hv_meas n)).2
  have hsnd_strong : Tendsto (fun n => (μs n).map (vs n)) atTop (𝓝 (μ.map v)) := by
    have hint_map_v : Integrable (fun y : X => ‖y‖ ^ p) ((μ.map v : ProbabilityMeasure X) : Measure X) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integrable_map_measure (continuous_norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
        hv.aemeasurable).mpr hv_pint
    have hint_map_n : ∀ n, Integrable (fun y : X => ‖y‖ ^ p)
        (((μs n).map (vs n) : ProbabilityMeasure X) : Measure X) := fun n => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integrable_map_measure (continuous_norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
        (hv_meas n)).mpr (hvs_pint n)
    have hlim_map : Tendsto (fun n => ∫ y, ‖y‖ ^ p ∂(((μs n).map (vs n) : ProbabilityMeasure X) : Measure X))
        atTop (𝓝 (∫ y, ‖y‖ ^ p ∂((μ.map v : ProbabilityMeasure X) : Measure X))) := by
      have heq_n : ∀ n, ∫ y, ‖y‖ ^ p ∂(((μs n).map (vs n) : ProbabilityMeasure X) : Measure X) =
          ∫ x, ‖vs n x‖ ^ p ∂(μs n : Measure X) := fun n => by
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map (hv_meas n) (continuous_norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable]
      have heq_v : ∫ y, ‖y‖ ^ p ∂((μ.map v : ProbabilityMeasure X) : Measure X) =
          ∫ x, ‖v x‖ ^ p ∂(μ : Measure X) := by
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map hv.aemeasurable (continuous_norm.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable]
      simp_rw [heq_n, heq_v]
      exact hreal_tend
    exact d.tendsto_of_tendsto_weakNormProb_of_tendsto_moment hp0 hsnd_weak hint_map_v hint_map_n
      hlim_map
  -- Step 4: Tightness in `X_ϖ × X` (Lemma 5.2.2) + continuous injection into `X_ϖ × X_ϖ` gives
  -- narrow convergence in `P(X_ϖ × X)`.
  have htight_fst := d.isTightMeasureSet_range_of_tendsto_weakNormProb hμ
  have htight_snd := radonSpace_of_polishSpace.isTightMeasureSet_range_of_tendsto hsnd_strong
  have htight_left : IsTightMeasureSet (ProbabilityMeasure.toMeasure ''
      range fun n => d.toWeakNormLeftProb (graphPlan (μs n) (vs n))) := by
    refine IsTightMeasureSet.prodMk ?_ ?_
    · refine htight_fst.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change (d.toWeakNormProb (μs n) : Measure _) =
        (((d.toWeakNormLeftProb (graphPlan (μs n) (vs n))).map Prod.fst :
          ProbabilityMeasure (WeakNormSpace d)) : Measure (WeakNormSpace d))
      simp only [WeakNormData.toWeakNormProb, WeakNormData.toWeakNormLeftProb,
        ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_fst d.measurable_toLeft]
      have hcomp : Prod.fst ∘ (fun z : X × X => (d.toWeakNormCLM z.1, z.2)) =
          d.toWeakNormCLM ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map d.toWeakNormCLM.continuous.measurable measurable_fst]
      congr 1
      exact ((graphPlan_mem_transportPlans (μs n) (hv_meas n)).1).symm
    · refine htight_snd.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change ((μs n).map (vs n) : Measure X) =
        (((d.toWeakNormLeftProb (graphPlan (μs n) (vs n))).map Prod.snd :
          ProbabilityMeasure X) : Measure X)
      simp only [WeakNormData.toWeakNormLeftProb, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_snd d.measurable_toLeft]
      exact ((graphPlan_mem_transportPlans (μs n) (hv_meas n)).2).symm
  have hc_left : IsCompact (closure (range fun n => d.toWeakNormLeftProb (graphPlan (μs n) (vs n)))) :=
    isCompact_closure_of_isTightMeasureSet htight_left
  have hleft_tend : Tendsto (fun n => d.toWeakNormLeftProb (graphPlan (μs n) (vs n))) atTop
      (𝓝 (d.toWeakNormLeftProb (graphPlan μ v))) := by
    refine tendsto_of_isCompact_of_subseq_tendsto hc_left (fun n => subset_closure (mem_range_self n))
      fun φ hφ η hη => ?_
    -- Push forward along the continuous map `(w, x) ↦ (w, d.toWeakNormCLM x)` to `P(X_ϖ × X_ϖ)`.
    let proj : WeakNormSpace d × X → WeakNormSpace d × WeakNormSpace d :=
      fun z => (z.1, d.toWeakNormCLM z.2)
    have hproj_cont : Continuous proj :=
      continuous_fst.prodMk (d.toWeakNormCLM.continuous.comp continuous_snd)
    have h1 : Tendsto (fun k => (d.toWeakNormLeftProb (graphPlan (μs (φ k)) (vs (φ k)))).map proj)
        atTop (𝓝 (η.map proj)) :=
      (ProbabilityMeasure.continuous_map hproj_cont).continuousAt.tendsto.comp hη
    have hmap_eq : ∀ γ' : ProbabilityMeasure (X × X),
        (d.toWeakNormLeftProb γ').map proj = d.toWeakNormProd γ' := fun γ' => by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [WeakNormData.toWeakNormLeftProb, WeakNormData.toWeakNormProd,
        ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hproj_cont.measurable d.measurable_toLeft]
      rfl
    have h1' : Tendsto (fun k => d.toWeakNormProd (graphPlan (μs (φ k)) (vs (φ k)))) atTop
        (𝓝 (η.map proj)) := by
      simpa only [hmap_eq] using h1
    have h2 : η.map proj = d.toWeakNormProd (graphPlan μ v) :=
      tendsto_nhds_unique h1' (hγ_weak.comp hφ.tendsto_atTop)
    rw [← d.toWeakNormLeftProb_ofWeakNormLeftProb η] at h2 ⊢
    rw [hmap_eq] at h2
    exact congrArg d.toWeakNormLeftProb (d.toWeakNormProd_injective h2)
  exact ⟨hleft_tend, hmom_tend, hreal_tend⟩

/-- **Theorem 5.4.4(iii), strong-topology upgrade**: if `μ_n → μ` narrowly in `P(X)` (strong
topology) and `v_n → v` strongly in `L^p` (`p > 1`), then `γ_n → (i × v)#μ` narrowly in
`P(X × X)`. -/
theorem WeakNormData.tendsto_graphPlan_of_stronglyConvergesVecLp
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hs : StronglyConvergesVecLp d p μs μ vs v) :
    Tendsto (fun n => graphPlan (μs n) (vs n)) atTop (𝓝 (graphPlan μ v)) := by
  have hμ_weak : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)) :=
    (ProbabilityMeasure.continuous_map d.toWeakNormCLM.continuous).continuousAt.tendsto.comp hμ
  have ⟨hleft_tend, _, _⟩ :=
    d.tendsto_weakNormLeftProb_graphPlan_of_stronglyConvergesVecLp hμ_weak hv_meas hp hC hbd hv hs
  have hsnd_strong : Tendsto (fun n => (μs n).map (vs n)) atTop (𝓝 (μ.map v)) := by
    have h1 : Tendsto (fun n => (d.toWeakNormLeftProb (graphPlan (μs n) (vs n))).map Prod.snd)
        atTop (𝓝 ((d.toWeakNormLeftProb (graphPlan μ v)).map Prod.snd)) :=
      (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hleft_tend
    have hmap_snd : ∀ (ν : ProbabilityMeasure X) (w : X → X), AEMeasurable w (ν : Measure X) →
        (d.toWeakNormLeftProb (graphPlan ν w)).map Prod.snd = ν.map w := fun ν w hw => by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [WeakNormData.toWeakNormLeftProb, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_snd d.measurable_toLeft]
      exact (graphPlan_mem_transportPlans ν hw).2
    rw [hmap_snd μ v hv.aemeasurable] at h1
    exact h1.congr fun n => hmap_snd (μs n) (vs n) (hv_meas n)
  have htight_fst := radonSpace_of_polishSpace.isTightMeasureSet_range_of_tendsto hμ
  have htight_snd := radonSpace_of_polishSpace.isTightMeasureSet_range_of_tendsto hsnd_strong
  have htight : IsTightMeasureSet (ProbabilityMeasure.toMeasure ''
      range fun n => graphPlan (μs n) (vs n)) := by
    refine IsTightMeasureSet.prodMk ?_ ?_
    · refine htight_fst.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, ((graphPlan_mem_transportPlans (μs n) (hv_meas n)).1).symm⟩
    · refine htight_snd.subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, ((graphPlan_mem_transportPlans (μs n) (hv_meas n)).2).symm⟩
  have hc : IsCompact (closure (range fun n => graphPlan (μs n) (vs n))) :=
    isCompact_closure_of_isTightMeasureSet htight
  refine tendsto_of_isCompact_of_subseq_tendsto hc (fun n => subset_closure (mem_range_self n))
    fun φ hφ η hη => ?_
  have hcont_left : Continuous (fun z : X × X => (d.toWeakNormCLM z.1, z.2)) :=
    (d.toWeakNormCLM.continuous.comp continuous_fst).prodMk continuous_snd
  have h1 : Tendsto (fun k => d.toWeakNormLeftProb (graphPlan (μs (φ k)) (vs (φ k)))) atTop
      (𝓝 (d.toWeakNormLeftProb η)) :=
    (ProbabilityMeasure.continuous_map hcont_left).continuousAt.tendsto.comp hη
  exact d.toWeakNormLeftProb_injective (tendsto_nhds_unique h1 (hleft_tend.comp hφ.tendsto_atTop))

/-- **Theorem 5.4.4(iii), `(5.4.15)`**: if `μ_n → μ` narrowly in `P(X)` with uniformly integrable
`p`-moments and `v_n → v` strongly in `L^p` (`p > 1`), then `∫ f(x, v_n(x)) dμ_n → ∫ f(x, v(x)) dμ`
for every continuous `f : X × X → ℝ` with `p`-growth. -/
theorem WeakNormData.tendsto_integral_of_stronglyConvergesVecLp
    {p : ℝ} (hp : 1 < p)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hμ_UI : HasUnifIntegrableMoments p (0 : X) (range fun n => (μs n : Measure X)))
    {vs : ℕ → X → X} (hv_meas : ∀ n, AEMeasurable (vs n) (μs n : Measure X))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) ≤ C)
    {v : X → X} (hv : Integrable v (μ : Measure X))
    (hs : StronglyConvergesVecLp d p μs μ vs v)
    {f : X × X → ℝ} (hf_cont : Continuous f)
    {A B : ℝ} (hf_growth : ∀ z : X × X, |f z| ≤ A + B * (‖z.1‖ ^ p + ‖z.2‖ ^ p)) :
    Integrable (fun x => f (x, v x)) (μ : Measure X) ∧
      (∀ n, Integrable (fun x => f (x, vs n x)) (μs n : Measure X)) ∧
      Tendsto (fun n => ∫ x, f (x, vs n x) ∂(μs n : Measure X)) atTop
        (𝓝 (∫ x, f (x, v x) ∂(μ : Measure X))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hμ_weak : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)) :=
    (ProbabilityMeasure.continuous_map d.toWeakNormCLM.continuous).continuousAt.tendsto.comp hμ
  have ⟨_, hmom_tend, _⟩ :=
    d.tendsto_weakNormLeftProb_graphPlan_of_stronglyConvergesVecLp hμ_weak hv_meas hp hC hbd hv hs
  have hγ_tend := d.tendsto_graphPlan_of_stronglyConvergesVecLp hμ hv_meas hp hC hbd hv hs
  -- Uniform integrability of `‖z.1‖ₑ^p` w.r.t. `{γ_n}` from `hμ_UI`.
  have hUI_fst : UnifIntegrableWRT (fun z : X × X => ‖z.1‖ₑ ^ p)
      (range fun n => (graphPlan (μs n) (vs n) : Measure (X × X))) := by
    intro ε hε
    obtain ⟨k, hk⟩ := hμ_UI ε hε
    refine ⟨k, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hfun_eq : (fun z : X × X => ‖z.1‖ₑ ^ p) =
        fun z => ENNReal.ofReal (dist z.1 (0 : X) ^ p) := by
      funext z
      rw [dist_zero_right, ← ofReal_norm z.1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hset : {z : X × X | (k : ℝ≥0∞) ≤ ‖z.1‖ₑ ^ p} =
        Prod.fst ⁻¹' {x : X | (k : ℝ≥0∞) ≤ ENNReal.ofReal (dist x (0 : X) ^ p)} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      rw [congrFun hfun_eq z]
    have hg_meas : Measurable (fun x : X => ENNReal.ofReal (dist x (0 : X) ^ p)) :=
      ENNReal.measurable_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
        fun _ => Or.inr hp0.le).measurable
    rw [hset, hfun_eq, ← setLIntegral_map (measurableSet_le measurable_const hg_meas) hg_meas
      measurable_fst]
    have hfst_n : ((graphPlan (μs n) (vs n) : ProbabilityMeasure (X × X)) : Measure (X × X)).fst =
        (μs n : Measure X) := (graphPlan_mem_transportPlans (μs n) (hv_meas n)).1
    change ∫⁻ x in {x : X | (k : ℝ≥0∞) ≤ ENNReal.ofReal (dist x 0 ^ p)},
      ENNReal.ofReal (dist x 0 ^ p) ∂((graphPlan (μs n) (vs n) : Measure (X × X)).fst) ≤ ε
    rw [hfst_n]
    exact hk _ ⟨n, rfl⟩
  -- Uniform integrability of `‖z.2‖ₑ^p` w.r.t. `{γ_n}` via `unifIntegrableWRT_of_limsup_le_lsc`.
  have hUI_snd : UnifIntegrableWRT (fun z : X × X => ‖z.2‖ₑ ^ p)
      (range fun n => (graphPlan (μs n) (vs n) : Measure (X × X))) := by
    have hcont_snd : Continuous (fun z : X × X => ‖z.2‖ₑ ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).comp (continuous_enorm.comp continuous_snd)
    have hlim_γ : limsup (fun n => ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan (μs n) (vs n) : Measure (X × X)))
        atTop ≤ ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan μ v : Measure (X × X)) := by
      have hseq : (fun n => ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan (μs n) (vs n) : Measure (X × X))) =
          fun n => ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(μs n : Measure X) :=
        funext fun n => lintegral_snd_rpow_graphPlan (hv_meas n)
      rw [hseq, lintegral_snd_rpow_graphPlan hv.aemeasurable]
      exact hmom_tend.limsup_eq.le
    have hfin_n : ∀ n, ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan (μs n) (vs n) : Measure (X × X)) < ∞ := fun n => by
      rw [lintegral_snd_rpow_graphPlan (hv_meas n)]
      exact (hbd n).trans_lt hC.lt_top
    have hfin_γ : ∫⁻ z, ‖z.2‖ₑ ^ p ∂(graphPlan μ v : Measure (X × X)) < ∞ := by
      rw [lintegral_snd_rpow_graphPlan hv.aemeasurable]
      exact (d.lintegral_norm_rpow_le_of_weaklyConvergesVecBasis hμ_weak hv_meas hp hC hbd hv
        hs.1.toBasis).trans_lt hC.lt_top
    exact unifIntegrableWRT_of_limsup_le_lsc hγ_tend hcont_snd.lowerSemicontinuous hfin_n hlim_γ
      hfin_γ
  -- Combine via `UnifIntegrableWRT.add` and `const_add_mul` to get UI of `‖f‖ₑ`.
  have hUI_sum : UnifIntegrableWRT (fun z : X × X => ‖z.1‖ₑ ^ p + ‖z.2‖ₑ ^ p)
      (range fun n => (graphPlan (μs n) (vs n) : Measure (X × X))) :=
    hUI_fst.add hUI_snd (measurable_fst.enorm.pow_const p) (measurable_snd.enorm.pow_const p)
  have hUI_f : UnifIntegrableWRT (fun z : X × X => ‖f z‖ₑ)
      (range fun n => (graphPlan (μs n) (vs n) : Measure (X × X))) := by
    have hscal := hUI_sum.const_add_mul
      ((measurable_fst.enorm.pow_const p).add (measurable_snd.enorm.pow_const p))
      (Real.toNNReal (max A 0)) (Real.toNNReal (max B 0))
    refine hscal.mono_fun fun z => ?_
    rw [Real.enorm_eq_ofReal_abs]
    change ENNReal.ofReal |f z| ≤
      ENNReal.ofReal (max A 0) + ENNReal.ofReal (max B 0) * (‖z.1‖ₑ ^ p + ‖z.2‖ₑ ^ p)
    calc ENNReal.ofReal |f z|
        ≤ ENNReal.ofReal (max A 0 + max B 0 * (‖z.1‖ ^ p + ‖z.2‖ ^ p)) := by
          refine ENNReal.ofReal_le_ofReal ((hf_growth z).trans ?_)
          have hnn : 0 ≤ ‖z.1‖ ^ p + ‖z.2‖ ^ p :=
            add_nonneg (Real.rpow_nonneg (norm_nonneg z.1) p) (Real.rpow_nonneg (norm_nonneg z.2) p)
          exact add_le_add (le_max_left A 0) (mul_le_mul_of_nonneg_right (le_max_left B 0) hnn)
      _ = ENNReal.ofReal (max A 0) +
          ENNReal.ofReal (max B 0) * (‖z.1‖ₑ ^ p + ‖z.2‖ₑ ^ p) := by
          have hz1 : ENNReal.ofReal (‖z.1‖ ^ p) = ‖z.1‖ₑ ^ p := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z.1) hp0.le, ofReal_norm]
          have hz2 : ENNReal.ofReal (‖z.2‖ ^ p) = ‖z.2‖ₑ ^ p := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z.2) hp0.le, ofReal_norm]
          rw [ENNReal.ofReal_add (le_max_right _ _)
              (mul_nonneg (le_max_right _ _) (add_nonneg (Real.rpow_nonneg (norm_nonneg z.1) p)
                (Real.rpow_nonneg (norm_nonneg z.2) p))),
            ENNReal.ofReal_mul (le_max_right _ _),
            ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg z.1) p)
              (Real.rpow_nonneg (norm_nonneg z.2) p), hz1, hz2]
  -- Apply Lemma 5.1.7 (`tendsto_integral_of_unifIntegrableWRT`).
  have ⟨hint_γ, hint_γn, htend_γ⟩ := tendsto_integral_of_unifIntegrableWRT hγ_tend hf_cont hUI_f
  have hint_v : Integrable (fun x => f (x, v x)) (μ : Measure X) :=
    (integrable_map_measure hf_cont.aestronglyMeasurable
      (aemeasurable_id.prodMk hv.aemeasurable)).mp hint_γ
  have hint_n : ∀ n, Integrable (fun x => f (x, vs n x)) (μs n : Measure X) := fun n =>
    (integrable_map_measure hf_cont.aestronglyMeasurable
      (aemeasurable_id.prodMk (hv_meas n))).mp (hint_γn n)
  have heq_n : ∀ n, ∫ z, f z ∂(graphPlan (μs n) (vs n) : Measure (X × X)) =
      ∫ x, f (x, vs n x) ∂(μs n : Measure X) := fun n => by
    simp only [graphPlan, ProbabilityMeasure.toMeasure_map]
    exact integral_map (aemeasurable_id.prodMk (hv_meas n)) hf_cont.aestronglyMeasurable
  have heq_v : ∫ z, f z ∂(graphPlan μ v : Measure (X × X)) =
      ∫ x, f (x, v x) ∂(μ : Measure X) := by
    simp only [graphPlan, ProbabilityMeasure.toMeasure_map]
    exact integral_map (aemeasurable_id.prodMk hv.aemeasurable) hf_cont.aestronglyMeasurable
  simp_rw [heq_n, heq_v] at htend_γ
  exact ⟨hint_v, hint_n, htend_γ⟩

end Theorem544

end GradientFlows
