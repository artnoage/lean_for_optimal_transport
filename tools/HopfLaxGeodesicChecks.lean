/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxGeodesicDuality
import EVIPaper.Found.E.ReactionGeodesic
import Mathlib.Tactic

/-! codex. Regression checks for the geodesic duality and support statements of
LMS23, Theorem 5.1, at cutoff, annihilating, and constant endpoints. -/

namespace HopfLaxGeodesicChecks

open EVIPaper EVIPaper.HKMeasure EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

noncomputable def atom (x : ℝ) : HKMeasure ℝ := ⟨pointMass x⟩

noncomputable def forwardMean (γ : ℝ → HKMeasure ℝ) (f : ℝ → EReal) (t : ℝ) : ℝ :=
  profileIntegral (γ t) (forwardHopfLax t (fun z ↦ dualSourcePotential 1 (f z)))

noncomputable def backwardMean (γ : ℝ → HKMeasure ℝ) (g : ℝ → EReal) (t : ℝ) : ℝ :=
  profileIntegral (γ t) (backwardHopfLax (1 - t) (fun z ↦ dualTargetPotential 1 (g z)))

private theorem support_atom (x : ℝ) : (atom x).toFiniteMeasure.toMeasure.support = {x} := by
  change (Measure.dirac x).support = {x}
  refine le_antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_) ?_
  · simp [ae_dirac_eq]
  · apply singleton_subset_iff.mpr
    simpa [ae_dirac_eq] using (Measure.support_mem_ae (μ := Measure.dirac x))

private theorem cutoff_dirac_data :
    let k := Real.pi / 2
    let γ := reactionCurve (atom 0) (atom k)
    Sec2.IsGeodesic γ ∧ hkDistance (γ 0) (γ (1 / 2)) ^ 2 = 1 / 2 ∧
      0 ∈ (γ (1 / 2)).toFiniteMeasure.toMeasure.support ∧
      k ∈ (γ (1 / 2)).toFiniteMeasure.toMeasure.support ∧
      (0 : ℝ) ∈ farSupport (atom 0).toFiniteMeasure.toMeasure (atom k).toFiniteMeasure.toMeasure ∧
      k ∈ farSupport (atom k).toFiniteMeasure.toMeasure (atom 0).toFiniteMeasure.toMeasure := by
  intro k γ
  have hd : dist (0 : ℝ) k = k := by simp [k, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({k} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = k)
    exact hd.ge
  have hμ : (atom 0).toFiniteMeasure.toMeasure ({0} : Set ℝ)ᶜ = 0 := by simp [atom, pointMass]
  have hν : (atom k).toFiniteMeasure.toMeasure ({k} : Set ℝ)ᶜ = 0 := by simp [atom, pointMass]
  have hγ := isGeodesicBetween_reactionCurve_of_separated (measurableSet_singleton 0)
    (measurableSet_singleton k) hsep (atom 0) (atom k) hμ hν
  have hsq := hkDistance_sq_of_separated (measurableSet_singleton 0) (measurableSet_singleton k)
    hsep (atom 0) (atom k) hμ hν
  have hlen : hkDistance (atom 0) (atom k) ^ 2 = 2 := by
    convert hsq using 1
    norm_num [atom, pointMass]
  have hhalf := hγ.1.dist_sq (s := 0) (t := 1 / 2) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
  rw [dist_eq_hkDistance, dist_eq_hkDistance, reactionCurve_zero, reactionCurve_one, hlen] at hhalf
  have hmid : (γ (1 / 2)).toFiniteMeasure.toMeasure =
      ((1 / 2 : ℝ).toNNReal ^ 2) • Measure.dirac 0 + ((1 / 2 : ℝ).toNNReal ^ 2) • Measure.dirac k := by
    change (1 - 1 / 2 : ℝ).toNNReal ^ 2 • Measure.dirac 0 +
      (1 / 2 : ℝ).toNNReal ^ 2 • Measure.dirac k = _
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hmem := Measure.support_mem_ae (μ := (γ (1 / 2)).toFiniteMeasure.toMeasure)
  change ∀ᵐ x ∂(γ (1 / 2)).toFiniteMeasure.toMeasure, x ∈ (γ (1 / 2)).toFiniteMeasure.toMeasure.support at hmem
  nth_rw 2 [hmid] at hmem
  have hr : (1 / 2 : ℝ).toNNReal ^ 2 ≠ 0 := by norm_num
  rw [ae_add_measure_iff, Measure.ae_smul_measure_iff hr, Measure.ae_smul_measure_iff hr,
    ae_dirac_eq, ae_dirac_eq] at hmem
  refine ⟨hγ.1, by convert hhalf using 1 <;> norm_num [γ], hmem.1, hmem.2, ?_, ?_⟩
  · simp [farSupport, support_atom, Metric.thickening_singleton, Metric.mem_ball, hd, k]
  · simp [farSupport, support_atom, Metric.thickening_singleton, Metric.mem_ball, dist_comm k 0, hd, k]

private theorem bot_potentials_annihilation :
    IsTightOptimalDualPair (pointMass (0 : ℝ)) 0 1 (fun _ ↦ ⊥) (fun _ ↦ ⊥) := by
  let z : ℝ → EReal := fun _ ↦ ⊥
  have hadm (x y : ℝ) (_ : dist x y < Real.pi / 2) :
      z y ≤ z x + ((-Real.log (Real.cos (dist x y)) / 1 : ℝ) : EReal) := bot_le
  have hfac : dualSourceFactor 1 ⊥ = 0 := by
    rw [dualSourceFactor, EReal.coe_mul_bot_of_pos (by norm_num), EReal.exp_bot]
  refine ⟨⟨measurable_const, measurable_const, ?_, ?_, hadm, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [hfac]
  · simp
  · simp
  · simp
  · norm_num [dualSourcePotential_one_bot, hkDistance_zero_right_sq, pointMass]
  · exact le_antisymm (self_le_logBackward 1 z) ((logBackward_le_iff 1 z z).mpr hadm)
  · exact le_antisymm (by intro; exact bot_le) (logForward_le_self 1 z)

/-- At exactly π/2 the two endpoint atoms carry opposite poles. Both atoms of the
reaction midpoint are contacts, and each dual integral increment on the first half is 1/2. -/
theorem cutoff_reaction_midpoint :
    let k := Real.pi / 2
    let γ := reactionCurve (atom 0) (atom k)
    ∃ f g, IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g ∧
      f 0 = ⊥ ∧ g k = ⊤ ∧
      forwardMean γ f (1 / 2) - forwardMean γ f 0 = 1 / 2 ∧
      backwardMean γ g (1 / 2) - backwardMean γ g 0 = 1 / 2 ∧
      ({0, k} : Set ℝ) ⊆ hopfLaxContactSet (1 / 2) (fun x ↦ dualSourcePotential 1 (f x))
        (fun y ↦ dualTargetPotential 1 (g y)) := by
  intro k γ
  obtain ⟨hγ, hdist, h₀, hk, hfar₀, hfar₁⟩ := cutoff_dirac_data
  obtain ⟨f, g, h, hf, hg⟩ := exists_tightOptimalDualPair (atom 0).toFiniteMeasure
    (atom k).toFiniteMeasure zero_lt_one
  have h' : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g := by
    simpa only [γ, reactionCurve_zero, reactionCurve_one] using h
  have hc := h'.support_subset_hopfLaxContactSet hγ (t := 1 / 2) (by norm_num [mem_Icc])
  have hi := h'.geodesic_dual_attainment hγ (s := 0) (t := 1 / 2) le_rfl (by norm_num) (by norm_num)
  change forwardMean γ f (1 / 2) - forwardMean γ f 0 = _ ∧
    backwardMean γ g (1 / 2) - backwardMean γ g 0 = _ at hi
  change hkDistance (γ 0) (γ (1 / 2)) ^ 2 = 1 / 2 at hdist
  rw [hdist, show (2 * (1 / 2 - 0) : ℝ) = 1 by norm_num, div_one] at hi
  exact ⟨f, g, h', hf 0 hfar₀, hg k hfar₁, hi.1, hi.2, insert_subset (hc h₀)
    (singleton_subset_iff.mpr (hc hk))⟩

/-- A unit atom goes to zero. The terminal transformed target is identically negative infinity.
Both dual increments on the last half are nonetheless 1/4. -/
theorem annihilation_last_half :
    let z := fun _ : ℝ ↦ (⊥ : EReal)
    let γ := reactionCurve (atom 0) ⟨0⟩
    IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z ∧
      (∀ x, backwardHopfLax (1 - 1) (fun y ↦ dualTargetPotential 1 (z y)) x = ⊥) ∧
      forwardMean γ z 1 - forwardMean γ z (1 / 2) = 1 / 4 ∧
      backwardMean γ z 1 - backwardMean γ z (1 / 2) = 1 / 4 := by
  intro z γ
  have hγ : Sec2.IsGeodesic γ := (isGeodesicBetween_reactionCurve_of_sq (atom 0) ⟨0⟩
    (by simp [hkDistance_zero_right_sq])).1
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z := by
    simpa [γ, atom, z] using bot_potentials_annihilation
  have hd := hγ.dist_sq (s := 1 / 2) (t := 1) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
  rw [dist_eq_hkDistance, dist_eq_hkDistance] at hd
  have hfull : hkDistance (γ 0) (γ 1) ^ 2 = 1 := by
    simp [γ, atom, hkDistance_zero_right_sq, pointMass]
  rw [hfull] at hd
  have hi := h.geodesic_dual_attainment hγ (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl
  change forwardMean γ z 1 - forwardMean γ z (1 / 2) = _ ∧
    backwardMean γ z 1 - backwardMean γ z (1 / 2) = _ at hi
  rw [hd, show (1 - 1 / 2 : ℝ) ^ 2 * 1 / (2 * (1 - 1 / 2)) = 1 / 4 by norm_num] at hi
  exact ⟨h, fun x ↦ by simp [z], hi⟩

/-- Every constant curve, including the constant zero measure, admits tight potentials with
zero increments and contact throughout the support for every physical time. -/
theorem constant_curve (μ : HKMeasure ℝ) :
    let γ := fun _ : ℝ ↦ μ
    ∃ f g, IsTightOptimalDualPair μ.toFiniteMeasure μ.toFiniteMeasure 1 f g ∧
      (∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
        forwardMean γ f t - forwardMean γ f s = 0 ∧ backwardMean γ g t - backwardMean γ g s = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, μ.toFiniteMeasure.toMeasure.support ⊆
        hopfLaxContactSet t (fun x ↦ dualSourcePotential 1 (f x)) (fun y ↦ dualTargetPotential 1 (g y)) := by
  intro γ
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair μ.toFiniteMeasure μ.toFiniteMeasure zero_lt_one
  have hγ : Sec2.IsGeodesic γ := Sec2.isGeodesic_const μ
  have h' : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g := h
  refine ⟨f, g, h, ?_, fun t ht ↦ h'.support_subset_hopfLaxContactSet hγ ht⟩
  intro s t hs hst ht
  have hi := h'.geodesic_dual_attainment hγ hs hst ht
  change forwardMean γ f t - forwardMean γ f s = _ ∧
    backwardMean γ g t - backwardMean γ g s = _ at hi
  simpa only [γ, hkDistance_self, zero_pow two_ne_zero, zero_div] using hi

#print axioms cutoff_reaction_midpoint
#print axioms annihilation_last_half
#print axioms constant_curve

end HopfLaxGeodesicChecks
