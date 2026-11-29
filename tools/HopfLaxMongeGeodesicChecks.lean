/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxGeodesicMonge
import EVIPaper.Found.E.ReactionGeodesic
import Mathlib.Tactic

/-! codex. Regression checks for characteristic Monge transport at the angular cutoff, on the
diagonal, and on a geodesic ending at zero. At the cutoff a different fibre collapses at each end. -/

namespace HopfLaxMongeGeodesicChecks

open EVIPaper EVIPaper.HKMeasure EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport
open MeasureTheory Filter Set
open scoped Topology NNReal

noncomputable def atom (x : ℝ) : HKMeasure ℝ := ⟨pointMass x⟩

noncomputable def cutoffReaction := reactionCurve (atom 0) (atom (Real.pi / 2))

noncomputable def target (f : ℝ → EReal) (t : ℝ) :=
  hopfLaxCharacteristicMap (1 / 2) t (fun x ↦ dualSourcePotential 1 (f x))

noncomputable def growth (f : ℝ → EReal) (t x : ℝ) :=
  (hopfLaxCharacteristicGrowth (1 / 2) t (fun z ↦ dualSourcePotential 1 (f z)) x).toNNReal

private theorem support_atom (x : ℝ) : (atom x).toFiniteMeasure.toMeasure.support = {x} := by
  change (Measure.dirac x).support = {x}
  refine le_antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_) ?_
  · simp [ae_dirac_eq]
  · apply singleton_subset_iff.mpr
    simpa [ae_dirac_eq] using (Measure.support_mem_ae (μ := Measure.dirac x))

private theorem cutoff_data :
    let k := Real.pi / 2
    Sec2.IsGeodesic cutoffReaction ∧ hkDistance (cutoffReaction 0) (cutoffReaction 1) ^ 2 = 2 ∧
      ∃ f g, IsTightOptimalDualPair (cutoffReaction 0).toFiniteMeasure
        (cutoffReaction 1).toFiniteMeasure 1 f g ∧
        f 0 = ⊥ ∧ g k = ⊤ := by
  intro k
  have hd : dist (0 : ℝ) k = k := by simp [k, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({k} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = k)
    exact hd.ge
  have hμ : (atom 0).toFiniteMeasure.toMeasure ({0} : Set ℝ)ᶜ = 0 := by simp [atom, pointMass]
  have hν : (atom k).toFiniteMeasure.toMeasure ({k} : Set ℝ)ᶜ = 0 := by simp [atom, pointMass]
  have hγ := isGeodesicBetween_reactionCurve_of_separated (measurableSet_singleton 0)
    (measurableSet_singleton k) hsep (atom 0) (atom k) hμ hν
  have hlen := hkDistance_sq_of_separated (measurableSet_singleton 0) (measurableSet_singleton k)
    hsep (atom 0) (atom k) hμ hν
  obtain ⟨f, g, h, hfar, hfar'⟩ := exists_tightOptimalDualPair (atom 0).toFiniteMeasure
    (atom k).toFiniteMeasure zero_lt_one
  refine ⟨hγ.1, ?_, f, g, by simpa [cutoffReaction, k] using h, hfar 0 ?_, hfar' k ?_⟩
  · convert hlen using 1 <;> norm_num [cutoffReaction, atom, pointMass, k]
  · simp [farSupport, support_atom, Metric.thickening_singleton, Metric.mem_ball, hd, k]
  · simp [farSupport, support_atom, Metric.thickening_singleton, Metric.mem_ball, dist_comm k 0, hd, k]

private theorem cutoff_coordinates {f g : ℝ → EReal}
    (h : IsTightOptimalDualPair (cutoffReaction 0).toFiniteMeasure
      (cutoffReaction 1).toFiniteMeasure 1 f g)
    (hf : f 0 = ⊥) (hg : g (Real.pi / 2) = ⊤) {t : ℝ} (ht : t ∈ Icc 0 1) :
    target f t 0 = 0 ∧ growth f t 0 = (2 * (1 - t)).toNNReal ∧
      target f t (Real.pi / 2) = Real.pi / 2 ∧ growth f t (Real.pi / 2) = (2 * t).toNNReal := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hh (x : ℝ) := hopfLaxCharacteristic_static_fibres (s := 1 / 2) (by norm_num) (by norm_num) ht
    (fun z ↦ half_floor_le_dualSourcePotential_one (f z))
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv x
  obtain ⟨hT₀, hq₀⟩ := (hh 0).2 (by
    change dualSourcePotential 1 (f 0) = _
    simp [hf])
  obtain ⟨hT₁, hq₁⟩ := (hh (Real.pi / 2)).1 (by
    change dualTargetPotential 1 (g (Real.pi / 2)) = _
    simp [hg])
  refine ⟨hT₀, congrArg Real.toNNReal (hq₀.trans ?_), hT₁, congrArg Real.toNNReal (hq₁.trans ?_)⟩
  · ring
  · ring

/-- At the cutoff the two midpoint radii change linearly in opposite directions.
The characteristic attains the quadratic cost to every earlier and later time. -/
theorem cutoff_reaction_characteristics :
    ∃ f g, IsTightOptimalDualPair (cutoffReaction 0).toFiniteMeasure
        (cutoffReaction 1).toFiniteMeasure 1 f g ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        IsUniqueMongeSolution (cutoffReaction (1 / 2)).toFiniteMeasure
          (cutoffReaction t).toFiniteMeasure (target f t) (growth f t) ∧
        mongeCost (cutoffReaction (1 / 2)).toFiniteMeasure (target f t) (growth f t) =
          2 * (t - 1 / 2) ^ 2 ∧
        target f t 0 = 0 ∧ growth f t 0 = (2 * (1 - t)).toNNReal ∧
        target f t (Real.pi / 2) = Real.pi / 2 ∧ growth f t (Real.pi / 2) = (2 * t).toNNReal := by
  obtain ⟨hγ, hlen, f, g, h, hf, hg⟩ := cutoff_data
  refine ⟨f, g, h, ?_⟩
  intro t ht
  have sol := h.characteristic_monge hγ (s := 1 / 2) (by norm_num) (by norm_num) ht
  have hsq := hγ.dist_sq (s := 1 / 2) (t := t) (by norm_num [mem_Icc]) ht
  rw [dist_eq_hkDistance, dist_eq_hkDistance, hlen] at hsq
  exact ⟨sol, sol.cost_eq.trans (hsq.trans (by ring)), cutoff_coordinates h hf hg ht⟩

/-- One midpoint fibre collapses at zero and the other at one. The respective
weighted images are unit atoms at the two distinct endpoint locations. -/
theorem cutoff_endpoint_images :
    ∃ f, let μ := (cutoffReaction (1 / 2)).toFiniteMeasure.toMeasure
      transportGrowthMeasure μ (target f 0) (growth f 0) = Measure.dirac 0 ∧
      transportGrowthMeasure μ (target f 1) (growth f 1) = Measure.dirac (Real.pi / 2) ∧
      growth f 0 0 = 2 ∧ growth f 0 (Real.pi / 2) = 0 ∧
      growth f 1 0 = 0 ∧ growth f 1 (Real.pi / 2) = 2 := by
  obtain ⟨f, _, _, hw⟩ := cutoff_reaction_characteristics
  obtain ⟨h₀, _, _, h₀₀, _, h₀₁⟩ := hw 0 (by norm_num [mem_Icc])
  obtain ⟨h₁, _, _, h₁₀, _, h₁₁⟩ := hw 1 (by norm_num [mem_Icc])
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [cutoffReaction, atom, pointMass] using h₀.weightedImage
  · simpa [cutoffReaction, atom, pointMass] using h₁.weightedImage
  · exact ⟨by simpa using h₀₀, by simpa using h₀₁, by simpa using h₁₀, by simpa using h₁₁⟩

/-- On a constant geodesic, also for zero mass, the diagonal step gives the
identity target with unit growth and hence its unique minimizing graph plan. -/
theorem stationary_diagonal (μ : FiniteMeasure ℝ) :
    IsUniqueMongeSolution μ μ id (fun _ ↦ 1) := by
  let γ : ℝ → HKMeasure ℝ := fun _ ↦ ⟨μ⟩
  let z : ℝ → EReal := fun _ ↦ 0
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z :=
    isTightOptimalDualPair_zero_self μ zero_lt_one
  have hγ : Sec2.IsGeodesic γ := Sec2.isGeodesic_const (⟨μ⟩ : HKMeasure ℝ)
  have sol := h.characteristic_monge hγ (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num [mem_Icc])
  apply sol.of_congr_ae
  · exact .of_forall fun x ↦ hopfLaxCharacteristicMap_self _ _ x
  · exact .of_forall fun x ↦ by simp [hopfLaxCharacteristicGrowth_self]

/-- For a unit atom annihilating at time one, the midpoint characteristic has zero terminal
radius and costs 1/4. The terminal potential is −∞ and its target exponential is infinite. -/
theorem annihilation_terminal_characteristic :
    let z := fun _ : ℝ ↦ (⊥ : EReal)
    let γ := reactionCurve (atom 0) ⟨0⟩
    let μ := (γ (1 / 2)).toFiniteMeasure
    let b := backwardHopfLax (1 - 1) (fun y ↦ dualTargetPotential 1 (z y))
    IsUniqueMongeSolution μ 0 (target z 1) (growth z 1) ∧
      transportGrowthMeasure μ.toMeasure (target z 1) (growth z 1) = 0 ∧
      growth z 1 0 = 0 ∧ mongeCost μ (target z 1) (growth z 1) = 1 / 4 ∧
      ∀ x, b x = ⊥ ∧ dualTargetFactor (1 - 1 / 2) (stepTargetLog (1 - 1 / 2) (b x)) = ⊤ := by
  intro z γ μ b
  have hγ : Sec2.IsGeodesic γ := (isGeodesicBetween_reactionCurve_of_sq (atom 0) ⟨0⟩
    (by simp [hkDistance_zero_right_sq])).1
  have hadm (x y : ℝ) (_ : dist x y < Real.pi / 2) :
      z y ≤ z x + ((-Real.log (Real.cos (dist x y)) / 1 : ℝ) : EReal) := bot_le
  have hfac : dualSourceFactor 1 ⊥ = 0 := by
    rw [dualSourceFactor, EReal.coe_mul_bot_of_pos (by norm_num), EReal.exp_bot]
  have h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 z z := by
    simp only [γ, reactionCurve_zero, reactionCurve_one]
    refine ⟨⟨measurable_const, measurable_const, ?_, ?_, hadm, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [z, hfac]
    · simp
    · exact integrable_const (μ := (atom 0).toFiniteMeasure.toMeasure)
        (dualSourcePotential 1 ⊥).toReal
    · simp
    · norm_num [z, atom, dualSourcePotential_one_bot, hkDistance_zero_right_sq, pointMass]
    · exact le_antisymm (self_le_logBackward 1 z) ((logBackward_le_iff 1 z z).mpr hadm)
    · exact le_antisymm (by intro; exact bot_le) (logForward_le_self 1 z)
  have sol := h.characteristic_monge hγ (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    (by norm_num [mem_Icc])
  have sol₀ : IsUniqueMongeSolution μ (γ 1).toFiniteMeasure (target z 1) (growth z 1) := sol
  rw [show (γ 1).toFiniteMeasure = 0 by simp [γ]] at sol₀
  have hsq := hγ.dist_sq (s := 1 / 2) (t := 1) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
  rw [dist_eq_hkDistance, dist_eq_hkDistance] at hsq
  have hlen : hkDistance (γ 0) (γ 1) ^ 2 = 1 := by
    simp [γ, atom, hkDistance_zero_right_sq, pointMass]
  rw [hlen] at hsq
  have huv := ((log_tight_iff_hopfLax_tight z z).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hq := ((hopfLaxCharacteristic_static_fibres (s := 1 / 2) (t := 1) (by norm_num)
    (by norm_num) (by norm_num [mem_Icc]) (fun y ↦ half_floor_le_dualSourcePotential_one (z y))
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv 0).2
    dualSourcePotential_one_bot).2
  refine ⟨sol₀, sol₀.weightedImage, ?_, sol.cost_eq.trans (hsq.trans (by norm_num)), ?_⟩
  · simpa [growth] using congrArg Real.toNNReal hq
  · intro x
    have hb : b x = ⊥ := by simp [b, z]
    exact ⟨hb, hb ▸ dualTargetFactor_stepTargetLog_bot (by norm_num)⟩

#print axioms cutoff_reaction_characteristics
#print axioms cutoff_endpoint_images
#print axioms stationary_diagonal
#print axioms annihilation_terminal_characteristic

end HopfLaxMongeGeodesicChecks
