module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTightFactors

/-! codex. Endpoint domains of Borel dual potentials. A suitable attaining pair takes the
prescribed poles everywhere on the far supports, including their endpoint-null parts. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}

/-- Each endpoint gives full measure to the domain on which its exponential factor is finite. -/
theorem IsBorelOptimalDualPair.ae_domains (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) :
    (∀ᵐ x ∂μ.toMeasure, f x < ⊤) ∧ (∀ᵐ y ∂ν.toMeasure, ⊥ < g y) := by
  have hc : 0 < 2 * τ := by positivity
  constructor
  · filter_upwards [ae_lt_top ((measurable_dualSourceFactor τ).comp h.measurable_source)
      h.sourceFactor_lt_top.ne] with x hx
    apply lt_top_iff_ne_top.mpr
    rintro he
    change dualSourceFactor τ (f x) < ⊤ at hx
    rw [he, dualSourceFactor, EReal.coe_mul_top_of_pos hc, EReal.exp_top] at hx
    exact (lt_irrefl _) hx
  · filter_upwards [ae_lt_top ((measurable_dualTargetFactor τ).comp h.measurable_target)
      h.targetFactor_lt_top.ne] with y hy
    apply bot_lt_iff_ne_bot.mpr
    rintro he
    change dualTargetFactor τ (g y) < ⊤ at hy
    rw [he, dualTargetFactor, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr hc), EReal.exp_top] at hy
    exact (lt_irrefl _) hy

/-- The closures of the conull domains contain the entire respective topological supports.
A support point itself can be an exceptional point of the domain. -/
theorem IsBorelOptimalDualPair.support_subset_closure_domains
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) :
    μ.toMeasure.support ⊆ closure {x | f x < ⊤} ∧
      ν.toMeasure.support ⊆ closure {y | ⊥ < g y} := by
  obtain ⟨a,b⟩ := h.ae_domains hτ
  exact ⟨Measure.support_subset_of_isClosed isClosed_closure (a.mono fun _ hx ↦ subset_closure hx),
    Measure.support_subset_of_isClosed isClosed_closure (b.mono fun _ hy ↦ subset_closure hy)⟩

/-- Short-distance admissibility gives strict one-sided bounds throughout the open neighborhoods
of the opposite supports. This includes the active parts of both endpoint supports. -/
theorem IsBorelOptimalDualPair.thickening_support_subset_domains
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) :
    Metric.thickening (Real.pi/2) ν.toMeasure.support ⊆ {x | ⊥ < f x} ∧
    Metric.thickening (Real.pi/2) μ.toMeasure.support ⊆ {y | g y < ⊤} := by
  obtain ⟨hμ,hν⟩ := h.support_subset_closure_domains hτ
  have near {S T : Set X} (hs : S ⊆ closure T) :
      Metric.thickening (Real.pi/2) S ⊆ Metric.thickening (Real.pi/2) T := by
    simpa only [Metric.thickening_closure] using Metric.thickening_subset_of_subset (Real.pi/2) hs
  constructor
  · intro x hx
    obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp (near hν hx)
    have bound := h.admissible x y hd
    change ⊥ < f x
    apply bot_lt_iff_ne_bot.mpr
    intro he
    exact (show ⊥ < g y from hy).not_ge (by simpa [he] using bound)
  · intro y hy
    obtain ⟨x,hx,hd⟩ := Metric.mem_thickening_iff.mp (near hμ hy)
    have bound := h.admissible x y ((dist_comm x y).trans_lt hd)
    exact bound.trans_lt (lt_top_iff_ne_top.mpr
      (EReal.add_ne_top (show f x < ⊤ from hx).ne (EReal.coe_ne_top _)))

variable [BorelSpace X] [SecondCountableTopology X]

/-- Choose an attaining Borel pair whose far poles are specified on the whole far supports.
This allows later tightening to preserve the pole even at a single exceptional support point. -/
theorem exists_borelOptimalDualPair_far_poles_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    (hτ : 0 < τ) :
    ∃ f g, IsBorelOptimalDualPair μ ν τ f g ∧
      (∀ x ∈ farSupport μ ν, f x = ⊥) ∧ (∀ y ∈ farSupport ν μ, g y = ⊤) := by
  classical
  obtain ⟨A,B,hA,hB,h⟩ := exists_logDensity_optimalDualPair γ hmin hτ
  let f := logDensitySourcePotential τ A (γ.1.toMeasure.fst.rnDeriv μ)
  let g := logDensityTargetPotential τ B (γ.1.toMeasure.snd.rnDeriv ν)
  let F := (farSupport μ ν).piecewise (fun _ ↦ (⊥ : EReal)) f
  let G := (farSupport ν μ).piecewise (fun _ ↦ (⊤ : EReal)) g
  have hF : Measurable F := measurable_const.piecewise (measurableSet_farSupport _ _) h.measurable_source
  have hG : Measurable G := measurable_const.piecewise (measurableSet_farSupport _ _) h.measurable_target
  have h₀ : F ≤ f := by intro x; by_cases hx : x ∈ farSupport μ ν <;> simp [F, hx]
  have h₁ : g ≤ G := by intro y; by_cases hy : y ∈ farSupport ν μ <;> simp [G, hy]
  refine ⟨F,G,h.of_improvement hτ hF hG h₀ h₁ ?_, fun x hx ↦ by simp [F,hx],
    fun y hy ↦ by simp [G,hy]⟩
  intro x y hd
  by_cases hx : x ∈ farSupport μ ν
  · have hy : y ∉ ν.toMeasure.support := fun hy ↦ hx.2 (Metric.mem_thickening_iff.mpr ⟨y,hy,hd⟩)
    have he : y ∉ farSupport ν μ := fun h ↦ hy h.1
    have hB' : y ∉ B := fun h ↦ hy (hB.subset_support h)
    simp [G,g,he,logDensityTargetPotential,hB']
  · by_cases hy : y ∈ farSupport ν μ
    · have hx' : x ∉ μ.toMeasure.support :=
        fun ha ↦ hy.2 (Metric.mem_thickening_iff.mpr ⟨x,ha,(dist_comm y x).trans_lt hd⟩)
      have hA' : x ∉ A := fun h ↦ hx' (hA.subset_support h)
      simp [F,f,hx,logDensitySourcePotential,hA']
    · simpa [F,G,hx,hy,f,g] using h.admissible x y hd

end EVIPaper.LogEntropyTransport
