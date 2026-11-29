/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxMongeDiagonal
import EVIPaper.Found.G.LETLogContact
import Mathlib.Tactic

/-! codex. Tight logarithmic potentials on equal or separated endpoint measures,
propagation of a pole for a zero source, and a finite contact set with a missing limit point. -/

namespace LETTightOptimalityChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The constant zero pair is mutually tight and attains the dual value on equal endpoints,
including a unit Dirac mass, at every positive scale. -/
theorem zero_potentials_equal_endpoints {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : FiniteMeasure X) {τ : ℝ} (hτ : 0 < τ) :
    IsTightOptimalDualPair μ μ τ (fun _ ↦ 0) (fun _ ↦ 0) :=
  isTightOptimalDualPair_zero_self μ hτ

private theorem support_dirac_real (x : ℝ) : (Measure.dirac x).support = {x} := by
  refine le_antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_) ?_
  · simp [ae_dirac_eq]
  · apply singleton_subset_iff.mpr
    simpa [ae_dirac_eq] using (Measure.support_mem_ae (μ := Measure.dirac x))

/-- Two unit atoms exactly a right angle apart have a tight optimal pair with the far poles
at the atoms themselves. Their pair belongs to the extended contact set at the cutoff. -/
theorem exact_cutoff_tight_poles {τ : ℝ} (hτ : 0 < τ) :
    let k := Real.pi / 2
    let μ := pointMass (0 : ℝ)
    let ν := pointMass k
    ∃ f g, IsTightOptimalDualPair μ ν τ f g ∧ f 0 = ⊥ ∧ g k = ⊤ ∧
      (0, k) ∈ logContactSet τ f g \ logFiniteContact τ f g := by
  intro k μ ν
  obtain ⟨f, g, h, hf, hg⟩ := exists_tightOptimalDualPair μ ν hτ
  have hd : dist (0 : ℝ) k = k := by
    simp [k, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have h₀ : f 0 = ⊥ := hf 0 (by
    simp [μ, ν, pointMass, farSupport, support_dirac_real, Metric.thickening_singleton,
      Metric.mem_ball, hd, k])
  have h₁ : g k = ⊤ := hg k (by
    simp [μ, ν, pointMass, farSupport, support_dirac_real, Metric.thickening_singleton,
      Metric.mem_ball, dist_comm k 0, hd, k])
  exact ⟨f, g, h, h₀, h₁, Or.inr ⟨hd.ge, Or.inl h₀⟩, fun hm ↦ hd.ge.not_gt hm.1⟩

/-- With zero source and a unit target, the target pole at the origin forces a positive
infinite source potential at every strictly short neighbor. -/
theorem zero_source_pole_propagation {τ : ℝ} (hτ : 0 < τ) :
    ∃ f g, IsTightOptimalDualPair 0 (pointMass (0 : ℝ)) τ f g ∧ g 0 = ⊤ ∧
      ∀ x, dist x 0 < Real.pi / 2 → f x = ⊤ := by
  obtain ⟨f, g, h, _, hg⟩ := exists_tightOptimalDualPair 0 (pointMass (0 : ℝ)) hτ
  have h₁ : g 0 = ⊤ := hg 0 (by simp [farSupport, pointMass, support_dirac_real])
  refine ⟨f, g, h, h₁, ?_⟩
  intro x hx
  have hp := sub_cost_le_logBackward τ g hx
  rw [← h.source_tight, h₁, EReal.top_sub_coe] at hp
  exact top_unique hp

/-- In LMS23 Example 3.1, take one finite source value at zero. Finite contact pairs
approach the cutoff from below, where the forward value is positive infinity.
The extended contact set contains the limit and is closed. -/
theorem finite_contact_missing_cutoff :
    let k := Real.pi / 2
    let f := fun x : ℝ ↦ if x = 0 then (0 : EReal) else ⊤
    let g := logForward 1 f
    (0, k) ∈ closure (logFiniteContact 1 f g) ∧
    (0, k) ∈ logContactSet 1 f g \ logFiniteContact 1 f g ∧
    ¬ IsClosed (logFiniteContact 1 f g) ∧ IsClosed (logContactSet 1 f g) := by
  intro k f g
  have hd : dist (0 : ℝ) k = k := by
    simp [k, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hvalue (y : ℝ) (hy : dist 0 y < k) :
      g y = ((-Real.log (Real.cos (dist 0 y)) / 1 : ℝ) : EReal) := by
    apply le_antisymm
    · simpa only [f, ite_eq_left rfl, zero_add] using logForward_le_add_cost 1 f hy
    · apply le_iInf
      intro x
      apply le_iInf
      intro _
      by_cases hx : x = 0 <;> simp [f, hx]
  have hmap : MapsTo (fun y : ℝ ↦ ((0 : ℝ), y)) (Ioo 0 k) (logFiniteContact 1 f g) := by
    intro y hy
    have hshort : dist 0 y < k := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1.le]
      exact hy.2
    exact ⟨hshort, 0, _, by simp [f], hvalue y hshort, sub_zero _⟩
  have hcl : (0, k) ∈ closure (logFiniteContact 1 f g) := by
    apply hmap.closure (continuous_const.prodMk continuous_id)
    rw [closure_Ioo Real.pi_div_two_pos.ne]
    exact ⟨Real.pi_div_two_pos.le, le_rfl⟩
  have htop : g k = ⊤ := by
    by_contra hn
    obtain ⟨x, hx, hf⟩ := (logForward_lt_top_iff 1 f k).mp (lt_top_iff_ne_top.mpr hn)
    by_cases hx₀ : x = 0
    · exact hd.ge.not_gt (hx₀ ▸ hx)
    · simp [f, hx₀] at hf
  have hnot : (0, k) ∉ logFiniteContact 1 f g := fun h ↦ hd.ge.not_gt h.1
  have hls : LowerSemicontinuous f := by
    intro x a ha
    by_cases hx : x = 0
    · have ha₀ : a < 0 := by simpa [f, hx] using ha
      filter_upwards with y
      by_cases hy : y = 0 <;> simp [f, hy, ha₀, ha₀.trans_le le_top]
    · have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hx
      filter_upwards [hnear] with y hy
      simpa [f, hy, hx] using ha
  exact ⟨hcl, ⟨Or.inr ⟨hd.ge, Or.inr htop⟩, hnot⟩,
    fun h ↦ hnot (h.closure_eq ▸ hcl),
    isClosed_logContactSet_of_admissible zero_lt_one hls (upperSemicontinuous_logForward 1 f)
      (fun _ _ h ↦ logForward_le_add_cost 1 f h)⟩

#print axioms zero_potentials_equal_endpoints
#print axioms exact_cutoff_tight_poles
#print axioms zero_source_pole_propagation
#print axioms finite_contact_missing_cutoff

end LETTightOptimalityChecks
