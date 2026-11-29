module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.AffineMinorants

/-! Localization of the fixed-reference functional by bounded continuous cutoffs.
Proofs by claude. Integrated by codex. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction BigOperators

namespace EVIPaper.LSC

section Cut

variable {X : Type*} [MeasurableSpace X]

/-- Multiplying both measures by the same density multiplies the singular part and keeps the
Radon–Nikodym derivative. -/
theorem lebesgue_withDensity (μ ν : Measure X) [IsFiniteMeasure μ] [SigmaFinite ν]
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) [SigmaFinite (ν.withDensity ψ)] :
    (μ.withDensity ψ).singularPart (ν.withDensity ψ) = (μ.singularPart ν).withDensity ψ ∧
      μ.rnDeriv ν =ᵐ[ν.withDensity ψ] (μ.withDensity ψ).rnDeriv (ν.withDensity ψ) := by
  have hs : (μ.singularPart ν).withDensity ψ ⟂ₘ ν.withDensity ψ :=
    (Measure.mutuallySingular_singularPart μ ν).mono_ac
      (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
  have hadd : μ.withDensity ψ =
      (μ.singularPart ν).withDensity ψ + (ν.withDensity ψ).withDensity (μ.rnDeriv ν) := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add μ ν]
    rw [withDensity_add_measure, ← withDensity_mul _ (Measure.measurable_rnDeriv μ ν) hψ,
      ← withDensity_mul _ hψ (Measure.measurable_rnDeriv μ ν), mul_comm]
  exact ⟨(Measure.eq_singularPart (Measure.measurable_rnDeriv μ ν) hs hadd).symm,
    Measure.eq_rnDeriv (Measure.measurable_rnDeriv μ ν) hs hadd⟩

theorem measurable_comp_dens {G : ℝ → ℝ} (hc : ContinuousOn G (Ici 0)) (μ ν : Measure X) :
    Measurable fun x ↦ G (dens μ ν x) := by
  have hrestrict : Continuous (fun r : Ici (0 : ℝ) ↦ G r) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have hm : Measurable (fun x ↦ (⟨dens μ ν x, ENNReal.toReal_nonneg⟩ : Ici (0 : ℝ))) :=
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal).subtype_mk
  exact hrestrict.measurable.comp hm

variable {G : ℝ → ℝ} {p : ℕ → ℝ}

theorem Fhat_withDensity (hc : ContinuousOn G (Ici 0)) (μ ν : Measure X) [IsFiniteMeasure μ]
    [SigmaFinite ν] {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) [IsFiniteMeasure (ν.withDensity ψ)] :
    Fhat G (ν.withDensity ψ) p (μ.withDensity ψ) =
      ∫⁻ x, ψ x * ENNReal.ofReal (G (dens μ ν x)) ∂ν +
        slopeHat p * ∫⁻ x, ψ x ∂(μ.singularPart ν) := by
  obtain ⟨h1, h2⟩ := lebesgue_withDensity μ ν hψ
  unfold Fhat
  rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  congr 1
  have h3 : ∫⁻ x, ENNReal.ofReal (G (dens (μ.withDensity ψ) (ν.withDensity ψ) x))
      ∂(ν.withDensity ψ) = ∫⁻ x, ENNReal.ofReal (G (dens μ ν x)) ∂(ν.withDensity ψ) :=
    lintegral_congr_ae (by
      filter_upwards [h2] with x hx
      simp only [dens, hx])
  rw [h3, lintegral_withDensity_eq_lintegral_mul ν hψ (measurable_comp_dens hc μ ν).ennreal_ofReal]
  rfl

/-- Monotone cut-offs recover the functional for the full reference measure. -/
theorem Fhat_eq_iSup_cut (hc : ContinuousOn G (Ici 0)) (μ ν : Measure X) [IsFiniteMeasure μ]
    [SigmaFinite ν] {ψ : ℕ → X → ℝ≥0∞} (hψ : ∀ n, Measurable (ψ n)) (hmono : Monotone ψ)
    (hsup : ∀ x, ⨆ n, ψ n x = 1) [∀ n, IsFiniteMeasure (ν.withDensity (ψ n))] :
    Fhat G ν p μ = ⨆ n, Fhat G (ν.withDensity (ψ n)) p (μ.withDensity (ψ n)) := by
  simp_rw [Fhat_withDensity hc μ ν (hψ _)]
  have hm1 : Monotone fun n ↦ ∫⁻ x, ψ n x * ENNReal.ofReal (G (dens μ ν x)) ∂ν :=
    fun n m hnm ↦ lintegral_mono fun x ↦ mul_le_mul_left (hmono hnm x) _
  have hm2 : Monotone fun n ↦ slopeHat p * ∫⁻ x, ψ n x ∂(μ.singularPart ν) :=
    fun n m hnm ↦ mul_le_mul_right (lintegral_mono fun x ↦ hmono hnm x) _
  have hl1 : ⨆ n, ∫⁻ x, ψ n x * ENNReal.ofReal (G (dens μ ν x)) ∂ν =
      ∫⁻ x, ENNReal.ofReal (G (dens μ ν x)) ∂ν := by
    have hmeas : ∀ n, Measurable fun x ↦ ψ n x * ENNReal.ofReal (G (dens μ ν x)) :=
      fun n ↦ (hψ n).mul (measurable_comp_dens hc μ ν).ennreal_ofReal
    rw [← lintegral_iSup hmeas (fun n m hnm x ↦ mul_le_mul_left (hmono hnm x) _)]
    exact lintegral_congr fun x ↦ by rw [← ENNReal.iSup_mul, hsup, one_mul]
  have hl2 : ⨆ n, ∫⁻ x, ψ n x ∂(μ.singularPart ν) = (μ.singularPart ν) univ := by
    rw [← lintegral_iSup hψ hmono]
    simp_rw [hsup, lintegral_one]
  rw [← ENNReal.iSup_add_iSup_of_monotone hm1 hm2, ← ENNReal.mul_iSup, hl1, hl2]
  rfl

end Cut

section CutContinuity

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Multiplication of a finite measure by a bounded continuous function. -/
noncomputable def cut (t : X →ᵇ ℝ) (μ : FiniteMeasure X) : FiniteMeasure X :=
  ⟨(μ : Measure X).withDensity (fun x ↦ ENNReal.ofReal (t x)),
    isFiniteMeasure_withDensity_ofReal
      (integrable_of_bdd t.continuous.measurable (C := ‖t‖)
        (fun x ↦ by rw [← Real.norm_eq_abs]; exact t.norm_coe_le_norm x) _).hasFiniteIntegral⟩

theorem cut_toMeasure (t : X →ᵇ ℝ) (μ : FiniteMeasure X) :
    (cut t μ : Measure X) = (μ : Measure X).withDensity (fun x ↦ ENNReal.ofReal (t x)) := rfl

theorem continuous_cut (t : X →ᵇ ℝ) (ht : ∀ x, 0 ≤ t x) : Continuous (cut t) := by
  rw [continuous_iff_continuousAt]
  intro μ
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have e : ∀ μ' : FiniteMeasure X,
      ∫ x, f x ∂(cut t μ' : Measure X) = ∫ x, (t * f) x ∂(μ' : Measure X) := by
    intro μ'
    rw [cut_toMeasure, integral_withDensity_eq_integral_toReal_smul
      t.continuous.measurable.ennreal_ofReal (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (ht x)]
  simp_rw [e]
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction (t * f)).tendsto μ

end CutContinuity

section SigmaFinite

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable {G : ℝ → ℝ} {p q : ℕ → ℝ}

/-- Narrow lower semicontinuity for a sigma-finite reference measure admitting an increasing
sequence of bounded continuous cut-offs of finite reference mass. -/
theorem lowerSemicontinuous_Fhat_of_cutoffs (ν : Measure X) [SigmaFinite ν] (h : Minorants G p q)
    (hc : ContinuousOn G (Ici 0)) (t : ℕ → X →ᵇ ℝ) (ht0 : ∀ n x, 0 ≤ t n x)
    (htmono : ∀ x, Monotone fun n ↦ t n x) (htsup : ∀ x, ⨆ n, ENNReal.ofReal (t n x) = 1)
    (htfin : ∀ n, ∫⁻ x, ENNReal.ofReal (t n x) ∂ν ≠ ⊤) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ Fhat G ν p (μ : Measure X) := by
  have : ∀ n, IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (t n x)) :=
    fun n ↦ isFiniteMeasure_withDensity (htfin n)
  have e : (fun μ : FiniteMeasure X ↦ Fhat G ν p (μ : Measure X)) = fun μ : FiniteMeasure X ↦
      ⨆ n, Fhat G (ν.withDensity fun x ↦ ENNReal.ofReal (t n x)) p (cut (t n) μ : Measure X) :=
    funext fun μ ↦ Fhat_eq_iSup_cut hc (μ : Measure X) ν
      (ψ := fun n x ↦ ENNReal.ofReal (t n x))
      (fun n ↦ (t n).continuous.measurable.ennreal_ofReal)
      (fun n m hnm x ↦ ENNReal.ofReal_le_ofReal (htmono x hnm)) htsup
  rw [e]
  exact lowerSemicontinuous_iSup fun n ↦
    LowerSemicontinuous.comp (lowerSemicontinuous_Fhat _ h) (continuous_cut (t n) (ht0 n))

/-- Radial tent functions centred at a point. -/
noncomputable def tent (x₀ : X) (n : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 (min 1 ((n : ℝ) + 1 - dist x x₀)))
    (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_id.dist continuous_const)))) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_apply (x₀ : X) (n : ℕ) (x : X) :
    tent x₀ n x = max 0 (min 1 ((n : ℝ) + 1 - dist x x₀)) := rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_nonneg (x₀ : X) (n : ℕ) (x : X) : 0 ≤ tent x₀ n x := le_max_left _ _

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_le_one (x₀ : X) (n : ℕ) (x : X) : tent x₀ n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_mono (x₀ x : X) : Monotone fun n ↦ tent x₀ n x := by
  intro n m hnm
  have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  simp only [tent_apply]
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

omit [MeasurableSpace X] [BorelSpace X] in
theorem tent_iSup (x₀ x : X) : ⨆ n, ENNReal.ofReal (tent x₀ n x) = 1 := by
  apply le_antisymm
  · exact iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (tent_le_one x₀ n x)
  · obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
    refine le_trans ?_ (le_iSup _ n)
    have : tent x₀ n x = 1 := by
      rw [tent_apply, min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [this, ENNReal.ofReal_one]

theorem tent_lintegral_ne_top (ν : Measure X) (hball : ∀ (x : X) (R : ℝ),
    ν (Metric.closedBall x R) ≠ ⊤) (x₀ : X) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (tent x₀ n x) ∂ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hball x₀ (n + 1)) ?_
  calc ∫⁻ x, ENNReal.ofReal (tent x₀ n x) ∂ν
      ≤ ∫⁻ x, (Metric.closedBall x₀ ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Metric.closedBall x₀ ((n : ℝ) + 1)
        · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (tent_le_one x₀ n x)
        · rw [indicator_of_notMem hx]
          have hd : (n : ℝ) + 1 < dist x x₀ := by simpa [Metric.mem_closedBall] using hx
          have : tent x₀ n x = 0 := by
            rw [tent_apply]
            exact max_eq_left ((min_le_right _ _).trans (by linarith))
          rw [this, ENNReal.ofReal_zero]
    _ = ν (Metric.closedBall x₀ ((n : ℝ) + 1)) := by
        rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_one]


end SigmaFinite

end EVIPaper.LSC
