/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETMongeOptimality
import EVIPaper.Found.E.LETTightOptimality
import Mathlib.Tactic

/-! codex. Regression checks for LMS23, Corollary 3.5, on vanishing and positive growth,
displaced atoms, and logarithmic data that are finite only locally. -/

namespace LETMongeSolutionChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

/-- For a zero target the empty differentiability set suffices, even for a positive source.
The identity map with zero growth attains the entire squared HK cost. -/
theorem zero_target_empty_domain (μ : FiniteMeasure ℝ) :
    IsOptimalMongePair μ 0 id (fun _ ↦ 0) ∧
    mongeCost μ id (fun _ ↦ 0) = μ.toMeasure.real univ := by
  obtain ⟨f, g, h⟩ := exists_borelOptimalDualPair μ 0 zero_lt_one
  have hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ (0 : Measure ℝ)), x ∈ (∅ : Set ℝ) := by
    simp [activeSupport]
  have hreg : LogMongeRegularOn f ∅ := by simp [LogMongeRegularOn]
  have hop := h.isOptimalMongePair_logMonge zero_lt_one MeasurableSet.empty hD hreg (by simp)
  have ht : logMongeTarget 1 f ∅ = id := by
    funext x
    exact logMongeTarget_of_notMem (notMem_empty x)
  have hq : logMongeGrowth 1 f ∅ = fun _ ↦ 0 := by
    funext x
    exact logMongeGrowth_of_notMem (notMem_empty x)
  rw [ht, hq] at hop
  exact ⟨hop, by simp [mongeCost]⟩

/-- Unit atoms at zero and π/4 admit optimal logarithmic data whose actual Monge map sends
zero to π/4 with growth one. The attained squared HK distance is the squared chord length. -/
theorem displaced_unit_atoms :
    let k := Real.pi / 4
    let μ := pointMass (0 : ℝ)
    let ν := pointMass k
    ∃ f g, IsBorelOptimalDualPair μ ν 1 f g ∧
      IsOptimalMongePair μ ν (logMongeTarget 1 f {0}) (logMongeGrowth 1 f {0}) ∧
      logMongeTarget 1 f {0} 0 = k ∧ logMongeGrowth 1 f {0} 0 = 1 ∧
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = 2 - Real.sqrt 2 := by
  intro k μ ν
  have hd : dist (0 : ℝ) k = k := by simp [k, Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 4)]
  have hshort : dist (0 : ℝ) k < Real.pi / 2 := hd.trans_lt (by dsimp [k]; linarith [Real.pi_pos])
  have hsupp : (0 : ℝ) ∈ μ.toMeasure.support := by
    simpa [μ, pointMass, ae_dirac_eq] using (Measure.support_mem_ae (μ := Measure.dirac (0 : ℝ)))
  have hnear : k ∈ Metric.thickening (Real.pi / 2) μ.toMeasure.support :=
    Metric.mem_thickening_iff.mpr ⟨0, hsupp, (dist_comm k 0).trans_lt hshort⟩
  obtain ⟨f, g, h⟩ := exists_borelOptimalDualPair μ ν zero_lt_one
  have hb₀ : ⊥ < g k := by simpa [ν, pointMass, ae_dirac_eq] using (h.ae_domains zero_lt_one).2
  have hb₁ : g k < ⊤ := (h.thickening_support_subset_domains zero_lt_one).2 hnear
  let b := (g k).toReal
  have hb : g k = (b : EReal) := (EReal.coe_toReal hb₁.ne hb₀.ne').symm
  let G := fun y ↦ if y = k then g k else ⊥
  have mG : Measurable G := Measurable.ite (measurableSet_singleton k) measurable_const measurable_const
  have heG : G =ᵐ[ν.toMeasure] g := by simp [ν, pointMass, G, EventuallyEq, ae_dirac_eq]
  have hG : IsBorelOptimalDualPair μ ν 1 f G := {
    h with measurable_target := mG
           targetFactor_lt_top := (lintegral_congr_ae (heG.fun_comp (dualTargetFactor 1))).trans_lt
             h.targetFactor_lt_top
           admissible := fun x y hxy ↦ (by by_cases hy : y = k <;> simp [G, hy] : G y ≤ g y).trans
             (h.admissible x y hxy)
           targetPotential_integrable := h.targetPotential_integrable.congr
             (heG.fun_comp (fun a ↦ (dualTargetPotential 1 a).toReal)).symm
           value_eq := h.value_eq.trans (congrArg₂ (· - ·)
             (integral_congr_ae (heG.fun_comp (fun a ↦ (dualTargetPotential 1 a).toReal))).symm rfl)
    }
  let F := logBackward 1 G
  have hF := hG.of_improvement zero_lt_one (lowerSemicontinuous_logBackward 1 G).measurable mG
    ((logBackward_le_iff 1 G f).mpr hG.admissible) (le_refl G) ((logBackward_le_iff 1 G F).mp le_rfl)
  have hn (z : ℝ) : ‖k - z‖ = dist z k := by rw [dist_comm, dist_eq_norm]
  have hval {z : ℝ} (hz : dist z k < Real.pi / 2) :
      F z = ((b - shortLogCosCost 1 (k - z) : ℝ) : EReal) := by
    rw [shortLogCosCost, hn, EReal.coe_sub]
    apply le_antisymm
    · apply iSup_le
      intro y
      apply iSup_le
      intro _
      by_cases hy : y = k
      · simp [G, hy, hb]
      · simp [G, hy]
    · simpa [F, G, hb] using sub_cost_le_logBackward 1 G hz
  have hnbr : ∀ᶠ z in 𝓝 0, dist z k < Real.pi / 2 :=
    (continuous_id.dist continuous_const).continuousAt.eventually_lt_const hshort
  have hfin : ∀ᶠ z in 𝓝 0, F z ≠ ⊤ ∧ F z ≠ ⊥ := by
    filter_upwards [hnbr] with z hz
    rw [hval hz]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hdiff : DifferentiableAt ℝ (fun z ↦ (F z).toReal) 0 := by
    have hc := (hasGradientAt_shortLogCosCost zero_lt_one
      (show ‖k - 0‖ < Real.pi / 2 by rw [hn]; exact hshort)).differentiableAt
    apply ((hc.comp 0 (differentiableAt_id.const_sub k)).const_sub b).congr_of_eventuallyEq
    filter_upwards [hnbr] with z hz
    exact (congrArg EReal.toReal (hval hz)).trans (EReal.toReal_coe _)
  have hx : (0 : ℝ) ∈ ({0} : Set ℝ) := mem_singleton _
  have hreg : LogMongeRegularOn F {0} := by
    rintro _ (rfl : _ = 0)
    exact ⟨hfin, hdiff⟩
  have hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ ({0} : Set ℝ) :=
    ae_restrict_of_ae (by simp [μ, pointMass, ae_dirac_eq])
  have hfar : ν.toMeasure (farSupport ν μ) = 0 := by
    rw [show ν.toMeasure = Measure.dirac k by rfl, Measure.dirac_apply' _ (measurableSet_farSupport _ _)]
    simp [farSupport, hnear]
  have hop := hF.isOptimalMongePair_logMonge zero_lt_one (measurableSet_singleton 0) hD hreg hfar
  have hcontact : (0, k) ∈ logFiniteContact 1 F G := by
    refine ⟨hshort, _, b, hval hshort, by simp [G, hb], ?_⟩
    dsimp only
    rw [shortLogCosCost, hn]
    ring
  have ht := (eq_logMongeTarget_of_mem_logFiniteContact zero_lt_one hx hfin hdiff hF.admissible hcontact).symm
  have hmass := integral_sq_of_transportGrowthMeasure_eq
    (measurable_logMongeTarget 1 F (measurableSet_singleton 0))
    (measurable_logMongeGrowth 1 hF.measurable_source (measurableSet_singleton 0)) hop.weightedImage
  have hsq : (logMongeGrowth 1 F {0} 0 : ℝ) ^ 2 = 1 := by
    simpa [μ, ν, pointMass, measureReal_def] using hmass
  have hq : logMongeGrowth 1 F {0} 0 = 1 := by
    apply NNReal.eq
    exact (sq_eq_sq₀ (NNReal.coe_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
  refine ⟨F, G, hF, hop, ht, hq, hop.cost_eq.symm.trans ?_⟩
  rw [mongeCost, show μ.toMeasure = Measure.dirac 0 by rfl, integral_dirac, ht, hq,
    hopfLaxCos, min_eq_left hshort.le, hd]
  norm_num [k, Real.cos_pi_div_four]
  ring

/-- A logarithmic source can have a positive infinite value off the unit interval and a
nonzero gradient at zero. On the singleton domain the explicit growth is strictly positive. -/
theorem source_finite_only_nearby :
    let f : ℝ → EReal := fun z ↦ if |z| < 1 then (z : EReal) else ⊤
    logMongeTarget 1 f {0} 0 = Real.pi / 4 ∧
      (logMongeGrowth 1 f {0} 0 : ℝ) = Real.sqrt 2 ∧
      logMongeTarget 1 f {0} 2 = 2 ∧ logMongeGrowth 1 f {0} 2 = 0 := by
  intro f
  have hn : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 := continuous_abs.continuousAt.eventually_lt_const (by simp)
  have h0 : (fun z ↦ (f z).toReal) =ᶠ[𝓝 0] id := by
    filter_upwards [hn] with z hz
    simp [f, hz]
  have hgrad : gradient (fun z ↦ (f z).toReal) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).hasGradientAt'.congr_of_eventuallyEq h0).gradient
  have hf : f 0 = 0 := by simp [f]
  have hx : (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  have ho : (2 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
  rw [logMongeTarget_of_mem hx, logMongeGrowth_coe_of_mem hx, logMongeTarget_of_notMem ho,
    logMongeGrowth_of_notMem ho, hgrad, hf]
  norm_num [radialArctan, Real.arctan_one, dualSourceFactor]

#print axioms zero_target_empty_domain
#print axioms displaced_unit_atoms
#print axioms source_finite_only_nearby

end LETMongeSolutionChecks
