module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.SupportMonotone
public import GradientFlows.Ch6.Rockafellar

/-!
# AGS Theorem 6.1.1: Kantorovich duality

For a lower semicontinuous cost `c : X × Y → [0, ∞]` on Radon spaces,

  `min {∫ c dγ : γ ∈ Γ(μ, ν)} = sup {∫ ϕ dμ + ∫ ψ dν : ϕ, ψ bounded continuous, ϕ ⊕ ψ ≤ c}`  (6.1.1).

The book cites the case of bounded continuous costs and approximates `c` from below. Here the
bounded Lipschitz case is proved from the c-monotonicity of the support of an optimal plan
(`cMonotone_support_of_mem_optimalPlans`, proved directly, without duality) and Rockafellar's
potential on that support: its c-transform `ψ` and the double transform `ϕ = ψ^c` are bounded and
Lipschitz, `ϕ ⊕ ψ ≤ c` everywhere and `= c` on the support (`exists_dual_pair_of_lipschitz`).
The general case follows with the book's approximation `c_h ↑ c` by bounded Lipschitz costs
(`lscApprox`, compare (5.1.4)) and narrow compactness of `Γ(μ, ν)`.

## Main theorems
* `GradientFlows.exists_dual_pair_of_lipschitz` — (6.1.1) with attained supremum, bounded
  Lipschitz costs.
* `GradientFlows.integral_add_integral_le_planCost` — weak duality.
* `GradientFlows.iSup_kantorovichCost_costApprox` — `min ∫ c_h ↑ min ∫ c`.
* `GradientFlows.kantorovichCost_eq_iSup` — **Theorem 6.1.1**.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GradientFlows

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

section Lipschitz

omit [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A uniform Lipschitz bound in the second variable passes to the c-transform. -/
theorem cTransform_sub_le {f : X × Y → ℝ} (hf0 : ∀ z, 0 ≤ f z) {K : ℝ}
    (hK : ∀ x y y', f (x, y) ≤ f (x, y') + K * dist y y') {u : X → EReal} {y y' : Y} {r : ℝ}
    (hr : cTransform (fun z ↦ ENNReal.ofReal (f z)) u y = r) :
    ((r - K * dist y y' : ℝ) : EReal) ≤ cTransform (fun z ↦ ENNReal.ofReal (f z)) u y' := by
  refine le_cTransform_iff.2 fun x ↦ ?_
  have h1 := add_cTransform_le (fun z ↦ ENNReal.ofReal (f z)) u x y
  rw [hr, EReal.coe_ennreal_ofReal, max_eq_left (hf0 _)] at h1
  rw [EReal.coe_ennreal_ofReal, max_eq_left (hf0 _)]
  induction h : u x using EReal.rec with
  | bot => simp
  | top => rw [h, EReal.top_add_coe] at h1; exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
  | coe a =>
    rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hK x y y']

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The same bound in the first variable for the c-transform of a function on `Y`. -/
theorem cTransform'_sub_le {f : X × Y → ℝ} (hf0 : ∀ z, 0 ≤ f z) {K : ℝ}
    (hK : ∀ x x' y, f (x, y) ≤ f (x', y) + K * dist x x') {v : Y → EReal} {x x' : X} {r : ℝ}
    (hr : cTransform' (fun z ↦ ENNReal.ofReal (f z)) v x = r) :
    ((r - K * dist x x' : ℝ) : EReal) ≤ cTransform' (fun z ↦ ENNReal.ofReal (f z)) v x' := by
  refine le_cTransform'_iff.2 fun y ↦ ?_
  have h1 := cTransform'_add_le (fun z ↦ ENNReal.ofReal (f z)) v x y
  rw [hr, EReal.coe_ennreal_ofReal, max_eq_left (hf0 _)] at h1
  rw [EReal.coe_ennreal_ofReal, max_eq_left (hf0 _)]
  induction h : v y using EReal.rec with
  | bot => simp
  | top => rw [h, EReal.coe_add_top] at h1; exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
  | coe a =>
    rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hK x x' y]

/-- A function `g` with real values satisfying `g y - K d(y, y') ≤ g y'` is `K`-Lipschitz. -/
theorem lipschitzWith_of_sub_le {Z : Type*} [PseudoMetricSpace Z] {g : Z → ℝ} {K : ℝ≥0}
    (h : ∀ y y', g y - K * dist y y' ≤ g y') : LipschitzWith K g :=
  LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [Real.dist_eq, abs_le]
    constructor
    · have h1 := h y' y
      rw [dist_comm] at h1
      linarith
    · linarith [h y y']

/-- **Duality for bounded Lipschitz costs, with attained supremum.** Let `c = f` with
`0 ≤ f ≤ M` and `f` `K`-Lipschitz in each variable. Then some bounded continuous `ϕ`, `ψ` with
`ϕ ⊕ ψ ≤ f` satisfy `∫ ϕ dμ + ∫ ψ dν = min ∫ f dγ`. -/
theorem exists_dual_pair_of_lipschitz (hX : RadonSpace X) (hY : RadonSpace Y) {f : X × Y → ℝ}
    {M : ℝ} {K : ℝ≥0} (hf0 : ∀ z, 0 ≤ f z) (hfM : ∀ z, f z ≤ M) (hfK : LipschitzWith K f)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ∃ ϕ : X →ᵇ ℝ, ∃ ψ : Y →ᵇ ℝ, (∀ x y, ϕ x + ψ y ≤ f (x, y)) ∧
      ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) =
        (kantorovichCost (fun z ↦ ENNReal.ofReal (f z)) μ ν).toReal := by
  set c : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z) with hcdef
  have hcont : Continuous c := ENNReal.continuous_ofReal.comp hfK.continuous
  have hfin : ∀ z, c z ≠ ⊤ := fun z ↦ ENNReal.ofReal_ne_top
  have hcr : ∀ z, (c z).toReal = f z := fun z ↦ ENNReal.toReal_ofReal (hf0 z)
  have hcE : ∀ z, (c z : EReal) = (f z : EReal) := fun z ↦ by
    rw [hcdef, EReal.coe_ennreal_ofReal, max_eq_left (hf0 z)]
  have hKx : ∀ x x' y, f (x, y) ≤ f (x', y) + K * dist x x' := fun x x' y ↦ by
    have := hfK.dist_le_mul (x, y) (x', y)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at this
    linarith [le_abs_self (f (x, y) - f (x', y))]
  have hKy : ∀ x y y', f (x, y) ≤ f (x, y') + K * dist y y' := fun x y y' ↦ by
    have := hfK.dist_le_mul (x, y) (x, y')
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at this
    linarith [le_abs_self (f (x, y) - f (x, y'))]
  -- an optimal plan and its support
  obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hY hcont.lowerSemicontinuous μ ν
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  have hcost : planCost c γ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
    calc planCost c γ ≤ ∫⁻ _, ENNReal.ofReal M ∂γm :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hfM z)
      _ = ENNReal.ofReal M := by simp
  have hmono : CMonotone c γm.support :=
    cMonotone_support_of_mem_optimalPlans hcont hfin hγ hcost
  obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support (μ := γm) (IsProbabilityMeasure.ne_zero γm)
  obtain ⟨ϕ₀, -, hϕ₀0, -, hϕ₀le, -, hϕ₀Γ⟩ := exists_rockafellar_potential hfin hmono hz₀
  have hM0 : 0 ≤ M := (hf0 z₀).trans (hfM z₀)
  -- `ϕ₀ ≤ M`
  have hϕ₀M : ∀ x, ϕ₀ x ≤ (M : EReal) := fun x ↦ by
    refine (hϕ₀le z₀ hz₀ x).trans ?_
    rw [hϕ₀0, zero_add, hcr, hcr, EReal.coe_le_coe_iff]
    linarith [hfM (x, z₀.2), hf0 z₀]
  set ψ := cTransform c ϕ₀ with hψ
  set ϕ := cTransform' c ψ with hϕ
  have hψ_le : ∀ y, ψ y ≤ (M : EReal) := fun y ↦ by
    refine (cTransform_le_csub c ϕ₀ z₀.1 y).trans ?_
    rw [csub_of_ne_top (hfin _), hϕ₀0, sub_zero, hcE]
    exact EReal.coe_le_coe_iff.2 (hfM _)
  have hψ_ge : ∀ y, ((-M : ℝ) : EReal) ≤ ψ y := fun y ↦ by
    refine le_cTransform_iff.2 fun x ↦ ?_
    rw [hcE]
    calc ϕ₀ x + ((-M : ℝ) : EReal) ≤ (M : EReal) + ((-M : ℝ) : EReal) :=
          add_le_add_left (hϕ₀M x) _
      _ = ((M + -M : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ ≤ (f (x, y) : EReal) := EReal.coe_le_coe_iff.2 (by linarith [hf0 (x, y)])
  have hψfin : ∀ y, ψ y = ((ψ y).toReal : EReal) := fun y ↦
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hψ_le y))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hψ_ge y))).symm
  have hϕ_ge0 : ∀ x, ϕ₀ x ≤ ϕ x := le_cTransform'_cTransform c ϕ₀
  have hϕ_le : ∀ x, ϕ x ≤ ((M + M : ℝ) : EReal) := fun x ↦ by
    refine (iInf_le _ z₀.2).trans ?_
    rw [csub_of_ne_top (hfin _), hcE]
    refine (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (hfM _)) (hψ_ge z₀.2)).trans ?_
    rw [← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hϕ_ge : ∀ x, ((-M : ℝ) : EReal) ≤ ϕ x := fun x ↦ by
    refine le_cTransform'_iff.2 fun y ↦ ?_
    rw [hcE]
    calc ((-M : ℝ) : EReal) + ψ y ≤ ((-M : ℝ) : EReal) + (M : EReal) := add_le_add_right (hψ_le y) _
      _ = ((-M + M : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ ≤ (f (x, y) : EReal) := EReal.coe_le_coe_iff.2 (by linarith [hf0 (x, y)])
  have hϕfin : ∀ x, ϕ x = ((ϕ x).toReal : EReal) := fun x ↦
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hϕ_le x))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hϕ_ge x))).symm
  set ψr : Y → ℝ := fun y ↦ (ψ y).toReal with hψr
  set ϕr : X → ℝ := fun x ↦ (ϕ x).toReal with hϕr
  -- Lipschitz bounds
  have hψL : LipschitzWith K ψr := lipschitzWith_of_sub_le fun y y' ↦ by
    have := cTransform_sub_le (y' := y') hf0 hKy (hψfin y)
    rw [← hψ, hψfin y'] at this
    exact EReal.coe_le_coe_iff.1 this
  have hϕL : LipschitzWith K ϕr := lipschitzWith_of_sub_le fun x x' ↦ by
    have := cTransform'_sub_le (x' := x') hf0 hKx (hϕfin x)
    rw [← hϕ, hϕfin x'] at this
    exact EReal.coe_le_coe_iff.1 this
  have hψb : ∀ y, ‖ψr y‖ ≤ M := fun y ↦ by
    have h1 := hψ_le y; have h2 := hψ_ge y
    rw [hψfin y, EReal.coe_le_coe_iff] at h1 h2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨h2, h1⟩
  have hϕb : ∀ x, ‖ϕr x‖ ≤ M + M := fun x ↦ by
    have h1 := hϕ_le x; have h2 := hϕ_ge x
    rw [hϕfin x, EReal.coe_le_coe_iff] at h1 h2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
  set Φ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ϕr hϕL.continuous (M + M) hϕb
  set Ψ : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup ψr hψL.continuous M hψb
  -- admissibility and equality on the support
  have hadm : ∀ x y, ϕr x + ψr y ≤ f (x, y) := fun x y ↦ by
    have := cTransform'_add_le c ψ x y
    change ϕ x + ψ y ≤ _ at this
    rw [hϕfin x, hψfin y, ← EReal.coe_add, hcE] at this
    exact EReal.coe_le_coe_iff.1 this
  have heq : ∀ z ∈ γm.support, ϕr z.1 + ψr z.2 = f z := fun z hz ↦ by
    refine le_antisymm (hadm z.1 z.2) ?_
    have h1 : ϕ₀ z.1 + ψ z.2 = c z := hϕ₀Γ z hz
    have h2 : ϕ₀ z.1 + ψ z.2 ≤ ϕ z.1 + ψ z.2 := add_le_add_left (hϕ_ge0 z.1) _
    rw [h1, hϕfin, hψfin, ← EReal.coe_add, hcE] at h2
    exact EReal.coe_le_coe_iff.1 h2
  refine ⟨Φ, Ψ, hadm, ?_⟩
  -- integrate against the optimal plan
  have hfst : γm.map Prod.fst = (μ : Measure X) := hγ.1.1
  have hsnd : γm.map Prod.snd = (ν : Measure Y) := hγ.1.2
  have hint1 : ∫ x, Φ x ∂(μ : Measure X) = ∫ z, ϕr z.1 ∂γm := by
    rw [← hfst, integral_map measurable_fst.aemeasurable Φ.continuous.aestronglyMeasurable]
    rfl
  have hint2 : ∫ y, Ψ y ∂(ν : Measure Y) = ∫ z, ψr z.2 ∂γm := by
    rw [← hsnd, integral_map measurable_snd.aemeasurable Ψ.continuous.aestronglyMeasurable]
    rfl
  have hiϕ : Integrable (fun z : X × Y ↦ ϕr z.1) γm :=
    (Φ.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable γm
  have hiψ : Integrable (fun z : X × Y ↦ ψr z.2) γm :=
    (Ψ.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable γm
  have hae : (fun z : X × Y ↦ ϕr z.1 + ψr z.2) =ᵐ[γm] f := by
    filter_upwards [Measure.support_mem_ae (μ := γm)] with z hz using heq z hz
  rw [hint1, hint2, ← integral_add hiϕ hiψ, integral_congr_ae hae,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0)
      hfK.continuous.aestronglyMeasurable, hγ.2.symm]
  rfl

end Lipschitz

section General

omit [SecondCountableTopology X] in
/-- **Weak duality**: for bounded continuous `ϕ`, `ψ` with `ϕ ⊕ ψ ≤ c`, and any plan `γ`,
`∫ ϕ dμ + ∫ ψ dν ≤ ∫ c dγ`. -/
theorem integral_add_integral_le_planCost {c : X × Y → ℝ≥0∞} {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν)
    (ϕ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (hadm : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)) :
    ((∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal) ≤ planCost c γ := by
  set γm : Measure (X × Y) := (γ : Measure (X × Y))
  set g : X × Y → ℝ := fun z ↦ ϕ z.1 + ψ z.2 with hg
  have hgc : Continuous g := (ϕ.continuous.comp continuous_fst).add (ψ.continuous.comp continuous_snd)
  have hfst : γm.map Prod.fst = (μ : Measure X) := hγ.1
  have hsnd : γm.map Prod.snd = (ν : Measure Y) := hγ.2
  have hiϕ : Integrable (fun z : X × Y ↦ ϕ z.1) γm :=
    (ϕ.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable γm
  have hiψ : Integrable (fun z : X × Y ↦ ψ z.2) γm :=
    (ψ.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable γm
  have hsum : ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) = ∫ z, g z ∂γm := by
    rw [← hfst, ← hsnd, integral_map measurable_fst.aemeasurable ϕ.continuous.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable,
      ← integral_add hiϕ hiψ]
  rcases eq_or_ne (planCost c γ) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hpos : ∫ z, g z ∂γm ≤ (∫⁻ z, ENNReal.ofReal (g z) ∂γm).toReal := by
    calc ∫ z, g z ∂γm ≤ ∫ z, max (g z) 0 ∂γm :=
          integral_mono (hiϕ.add hiψ) ((hiϕ.add hiψ).sup (integrable_const 0)) fun z ↦ le_max_left _ _
      _ = (∫⁻ z, ENNReal.ofReal (max (g z) 0) ∂γm).toReal :=
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ le_max_right _ _)
            (hgc.max continuous_const).aestronglyMeasurable
      _ = (∫⁻ z, ENNReal.ofReal (g z) ∂γm).toReal := by
          congr 1; refine lintegral_congr fun z ↦ ?_
          rcases le_total (g z) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
  have hle : ∫⁻ z, ENNReal.ofReal (g z) ∂γm ≤ planCost c γ := by
    refine lintegral_mono fun z ↦ ?_
    have := hadm z.1 z.2
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact max_le this (EReal.coe_ennreal_nonneg _)
  rw [hsum, ← EReal.coe_ennreal_toReal htop]
  exact EReal.coe_le_coe_iff.2 (hpos.trans (ENNReal.toReal_mono htop hle))

/-- `c_h = lscApprox c h` as a cost. -/
noncomputable def costApprox (c : X × Y → ℝ≥0∞) (h : ℕ) (z : X × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (lscApprox c h z)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem costApprox_le (c : X × Y → ℝ≥0∞) (h : ℕ) (z : X × Y) : costApprox c h z ≤ c z := by
  calc costApprox c h z ≤ ENNReal.ofReal (truncReal c h z) :=
        ENNReal.ofReal_le_ofReal (lscApprox_le_truncReal c h z)
    _ = min (c z) h := ofReal_truncReal c h z
    _ ≤ c z := min_le_left _ _

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] in
theorem kantorovichCost_mono {c c' : X × Y → ℝ≥0∞} (h : ∀ z, c z ≤ c' z)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    kantorovichCost c μ ν ≤ kantorovichCost c' μ ν :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

omit [SecondCountableTopology X] in
/-- `γ ↦ ∫ c_k dγ` is narrowly continuous. -/
theorem continuous_planCost_costApprox (c : X × Y → ℝ≥0∞) (k : ℕ) :
    Continuous (planCost (X := X) (Y := Y) (costApprox c k)) := by
  have : planCost (X := X) (Y := Y) (costApprox c k) = fun γ : ProbabilityMeasure (X × Y) ↦
      ENNReal.ofReal (∫ z, lscApproxBCF c k z ∂(γ : Measure (X × Y))) := by
    funext γ
    rw [ofReal_integral_eq_lintegral_ofReal ((lscApproxBCF c k).integrable _)
      (Eventually.of_forall fun z ↦ lscApprox_nonneg c k z)]
    rfl
  rw [this]
  exact ENNReal.continuous_ofReal.comp
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)

/-- **The approximation of Theorem 6.1.1**: `min ∫ c_h ↑ min ∫ c`. -/
theorem iSup_kantorovichCost_costApprox (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) :
    ⨆ h : ℕ, kantorovichCost (costApprox c h) μ ν = kantorovichCost c μ ν := by
  refine le_antisymm (iSup_le fun h ↦ kantorovichCost_mono (costApprox_le c h) μ ν) ?_
  set L := ⨆ h : ℕ, kantorovichCost (costApprox c h) μ ν
  have hcont : ∀ h, Continuous (costApprox c h) := fun h ↦
    ENNReal.continuous_ofReal.comp (lipschitzWith_lscApprox c h).continuous
  choose γs hγs using fun h : ℕ ↦
    exists_mem_optimalPlans hX hY (hcont h).lowerSemicontinuous μ ν
  have hK := isCompact_transportPlans μ ν (hX.isTight _) (hY.isTight _)
  obtain ⟨γ, hγ, hclus⟩ := hK.exists_mapClusterPt (f := atTop) (u := γs)
    (by rw [le_principal_iff, mem_map]; exact Eventually.of_forall fun h ↦ (hγs h).1)
  have hk : ∀ k, planCost (costApprox c k) γ ≤ L := by
    intro k
    refine (isClosed_le (continuous_planCost_costApprox c k) continuous_const).mem_of_mapClusterPt
      hclus ?_
    filter_upwards [eventually_ge_atTop k] with h hkh
    calc planCost (costApprox c k) (γs h) ≤ planCost (costApprox c h) (γs h) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (lscApprox_mono c hkh z)
      _ = kantorovichCost (costApprox c h) μ ν := (hγs h).2
      _ ≤ L := le_iSup (fun h ↦ kantorovichCost (costApprox c h) μ ν) h
  have hrep : planCost c γ = ⨆ k, planCost (costApprox c k) γ := by
    unfold planCost costApprox
    simp_rw [← iSup_ofReal_lscApprox hc]
    exact lintegral_iSup (fun k ↦ ENNReal.measurable_ofReal.comp
      (lipschitzWith_lscApprox c k).continuous.measurable)
      fun k l hkl z ↦ ENNReal.ofReal_le_ofReal (lscApprox_mono c hkl z)
  calc kantorovichCost c μ ν ≤ planCost c γ := kantorovichCost_le_planCost hγ
    _ = ⨆ k, planCost (costApprox c k) γ := hrep
    _ ≤ L := iSup_le hk

/-- **Theorem 6.1.1 (Kantorovich duality)**: for a lower semicontinuous cost
`c : X × Y → [0, ∞]` on Radon spaces, the minimum of the Kantorovich problem equals the supremum
of `∫ ϕ dμ + ∫ ψ dν` over bounded continuous `ϕ`, `ψ` with `ϕ(x) + ψ(y) ≤ c(x, y)`. -/
theorem kantorovichCost_eq_iSup (hX : RadonSpace X) (hY : RadonSpace Y) {c : X × Y → ℝ≥0∞}
    (hc : LowerSemicontinuous c) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (kantorovichCost c μ ν : EReal) =
      ⨆ (ϕ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (_ : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)),
        ((∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal) := by
  set S := ⨆ (ϕ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (_ : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)),
    ((∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · -- every `c_h`-problem is attained by an admissible pair for `c`
    have hh : ∀ h : ℕ, (kantorovichCost (costApprox c h) μ ν : EReal) ≤ S := by
      intro h
      obtain ⟨ϕ, ψ, hadm, heq⟩ := exists_dual_pair_of_lipschitz hX hY (f := lscApprox c h)
        (M := h) (K := (h : ℝ≥0)) (lscApprox_nonneg c h)
        (fun z ↦ (lscApprox_le_truncReal c h z).trans (truncReal_le c h z))
        (lipschitzWith_lscApprox c h) μ ν
      have hfin : kantorovichCost (costApprox c h) μ ν ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (h : ℝ))) ?_
        obtain ⟨γ, hγ⟩ := (transportPlans_nonempty μ ν)
        refine (kantorovichCost_le_planCost hγ).trans ?_
        calc planCost (costApprox c h) γ ≤ ∫⁻ _, ENNReal.ofReal h ∂(γ : Measure (X × Y)) :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
                ((lscApprox_le_truncReal c h z).trans (truncReal_le c h z))
          _ = ENNReal.ofReal h := by simp
      have hadm' : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y) := fun x y ↦ by
        calc ((ϕ x + ψ y : ℝ) : EReal) ≤ (lscApprox c h (x, y) : EReal) :=
              EReal.coe_le_coe_iff.2 (hadm x y)
          _ ≤ (costApprox c h (x, y) : EReal) := by
              rw [costApprox, EReal.coe_ennreal_ofReal, max_eq_left (lscApprox_nonneg c h _)]
          _ ≤ c (x, y) := EReal.coe_ennreal_le_coe_ennreal_iff.2 (costApprox_le c h _)
      change ((kantorovichCost (fun z ↦ ENNReal.ofReal (lscApprox c h z)) μ ν : ℝ≥0∞) : EReal) ≤ S
      rw [← EReal.coe_ennreal_toReal
        (show kantorovichCost (fun z ↦ ENNReal.ofReal (lscApprox c h z)) μ ν ≠ ⊤ from hfin), ← heq]
      exact le_iSup₂_of_le ϕ ψ (le_iSup_of_le hadm' le_rfl)
    have hS0 : (0 : EReal) ≤ S := (EReal.coe_ennreal_nonneg _).trans (hh 0)
    rw [← iSup_kantorovichCost_costApprox hX hY hc μ ν, ← EReal.coe_toENNReal hS0]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (iSup_le fun h ↦ ?_)
    rw [← EReal.toENNReal_coe (x := kantorovichCost (costApprox c h) μ ν)]
    exact EReal.toENNReal_le_toENNReal (hh h)
  · refine iSup₂_le fun ϕ ψ ↦ iSup_le fun hadm ↦ ?_
    obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hY hc μ ν
    rw [← hγ.2]
    exact integral_add_integral_le_planCost hγ.1 ϕ ψ hadm

end General

end GradientFlows
