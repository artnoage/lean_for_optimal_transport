/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HKGeodesicExistence
import EVIPaper.Found.E.HKRayEnergy
import EVIPaper.Inst.Sec2.HKMetricFacts
import Mathlib.Tactic

/-! codex. Explicit compact Euclidean, short-pair, cone-ray, and empty-base regressions. -/

open EVIPaper EVIPaper.PhysicalCone EVIPaper.Sec2 EVIPaper.Sec3 Set Real

namespace ShortConeGeodesicChecks

private noncomputable def affine (q : (ℝ × ℝ) × ℝ) : ℝ := seg q.1.1 q.1.2 q.2

private theorem affine_between (x y : ℝ) (_h : dist x y < π / 2) :
    IsGeodesicBetween (fun t ↦ affine ((x,y),t)) x y :=
  ⟨isGeodesic_seg x y, seg_zero x y, seg_one x y⟩

theorem affine_joint_cone_path :
    Measurable (fun w : (PhysicalCone ℝ × PhysicalCone ℝ) × ℝ ↦
      shortGeodesicEval affine w.2 w.1) := by
  apply measurable_shortGeodesicEval_joint
  unfold affine seg
  fun_prop

/-- A genuine angular chord with independent nonunit endpoint radii and interior times. -/
theorem unequal_radius_short_chord :
    let a := positive ((0 : ℝ), (⟨2, by norm_num⟩ : Ioi (0 : ℝ)))
    let b := positive (π / 4, (⟨3, by norm_num⟩ : Ioi (0 : ℝ)))
    dist (shortGeodesicEval affine (1/3) (a,b)) (shortGeodesicEval affine (2/3) (a,b)) =
      dist a b / 3 := by
  dsimp only
  let p : ℝ × Ioi (0 : ℝ) := (0, ⟨2, by norm_num⟩)
  let q : ℝ × Ioi (0 : ℝ) := (π/4, ⟨3, by norm_num⟩)
  have hs : dist p.1 q.1 < π / 2 := by
    change dist (0 : ℝ) (π/4) < π/2
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith only [pi_pos]
  have hg := isGeodesicBetween_shortGeodesicEval affine_between
    (Or.inr (Or.inr ((ConePair.positive_mem_shortPairs_iff p q).mpr hs)))
  have hd := hg.1.dist_eq (1/3) (by norm_num) (2/3) (by norm_num)
  simp only [shortGeodesicEval_zero, shortGeodesicEval_one] at hd
  norm_num at hd
  linarith only [hd]

/-- On the same base ray, a change of radius from one to three has midpoint distance one. -/
theorem coincident_base_nonstationary :
    let a := positive ((0 : ℝ), (⟨1, by norm_num⟩ : Ioi (0 : ℝ)))
    let b := positive ((0 : ℝ), (⟨3, by norm_num⟩ : Ioi (0 : ℝ)))
    dist a (shortGeodesicEval affine (1/2) (a,b)) = 1 := by
  let p : ℝ × Ioi (0 : ℝ) := (0, ⟨1, by norm_num⟩)
  let q : ℝ × Ioi (0 : ℝ) := (0, ⟨3, by norm_num⟩)
  have hs : dist p.1 q.1 < π / 2 := by
    simpa only [p, q, dist_self] using Real.pi_div_two_pos
  have hg := isGeodesicBetween_shortGeodesicEval affine_between
    (Or.inr (Or.inr ((ConePair.positive_mem_shortPairs_iff p q).mpr hs)))
  have hd := hg.1.dist_zero_left (t := 1/2) (by norm_num)
  rw [shortGeodesicEval_zero, shortGeodesicEval_one, dist_positive_same_base] at hd
  norm_num [p, q] at hd
  exact hd

/-- Exact radial displacement on a creation leg, at the midpoint. -/
theorem birth_midpoint_radius :
    let b := positive ((1 : ℝ), (⟨3, by norm_num⟩ : Ioi (0 : ℝ)))
    radius (shortGeodesicEval affine (1/2) (apex,b)) = 3 / 2 := by
  intro b
  have hg := isGeodesicBetween_shortGeodesicEval affine_between
    (z := (apex,b)) (Or.inl rfl)
  have hd := hg.1.dist_zero_left (t := 1/2) (by norm_num)
  calc
    _ = (1/2 : ℝ) * 3 := by simpa [b] using hd
    _ = _ := by norm_num

/-- A destruction leg has the endpoint radius as its total length. -/
theorem death_endpoint_distance (p : PhysicalCone ℝ) :
    dist (shortGeodesicEval affine 0 (p,apex)) (shortGeodesicEval affine 1 (p,apex)) = radius p := by
  simp

/-- At angular distance exactly π/2 a pair of occupied rays is outside the strict set. -/
theorem cutoff_pair : (unitLift (0 : ℝ), unitLift (π/2)) ∉ ConePair.shortPairs ℝ := by
  intro h
  have hd := (ConePair.positive_mem_shortPairs_iff ((0 : ℝ), (⟨1, by norm_num⟩ : Ioi (0 : ℝ)))
    (π/2, (⟨1, by norm_num⟩ : Ioi (0 : ℝ)))).mp h
  change dist (0 : ℝ) (π/2) < π/2 at hd
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg pi_div_two_pos.le] at hd
  exact hd.false

/-- No base point is needed in the empty-space case. -/
theorem empty_base {X : Type*} [MetricSpace X] [IsEmpty X] (g : (X × X) × ℝ → X) :
    IsGeodesicBetween (fun t ↦ shortGeodesicEval g t (apex,apex)) apex apex :=
  isGeodesicBetween_shortGeodesicEval (fun x _ _ ↦ isEmptyElim x) (Or.inl rfl)

#print axioms shortGeodesicEval_zero
#print axioms shortGeodesicEval_one
#print axioms isGeodesicBetween_shortGeodesicEval
#print axioms measurable_shortGeodesicEval_joint
#print axioms measurable_shortGeodesicEval
#print axioms affine_joint_cone_path
#print axioms unequal_radius_short_chord
#print axioms coincident_base_nonstationary
#print axioms birth_midpoint_radius
#print axioms death_endpoint_distance
#print axioms cutoff_pair
#print axioms empty_base

end ShortConeGeodesicChecks

namespace ConePathGeodesicChecks

open MeasureTheory EVIPaper PhysicalCone FiniteMeasureOps Set

/-- Even an empty base permits a nonzero cone plan: a unit atom at the double apex.
The actual constructed HK curve has zero measure at every interpolation time. -/
theorem empty_base_double_apex :
    let α := pointMass ((apex, apex) : PhysicalCone Empty × PhysicalCone Empty)
    α.toMeasure univ = 1 ∧
      ∃ γ : ℝ → HKMeasure Empty, Sec2.IsGeodesicBetween γ ⟨0⟩ ⟨0⟩ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (γ t).toFiniteMeasure.toMeasure = 0 := by
  intro α
  have he : (pointMass ()).map (fun _ ↦ ((apex : PhysicalCone Empty), apex)) = α :=
    FiniteMeasure.toMeasure_injective (Measure.map_dirac' measurable_const ())
  have ha : AdmissiblePlan ⟨0⟩ ⟨0⟩ α := by
    constructor <;> rw [← he] <;> exact homogeneousMarginalAt_const_apex _ _
  have hopt : conePlanCost α = hkCostInf (⟨0⟩ : HKMeasure Empty) ⟨0⟩ :=
    ha.cost_zero_right.trans (hkCostInf_zero_right ⟨0⟩).symm
  have hp : ∀ᵐ p ∂α.toMeasure,
      Sec2.IsGeodesicBetween (fun _ : ℝ ↦ (apex : PhysicalCone Empty)) p.1 p.2 := by
    simpa only [α, pointMass, FiniteMeasure.toMeasure_mk, ae_dirac_eq,
      Filter.eventually_pure] using
      (show Sec2.IsGeodesicBetween (fun _ : ℝ ↦ (apex : PhysicalCone Empty)) apex apex
        from ⟨Sec2.isGeodesic_const _, rfl, rfl⟩)
  obtain ⟨γ, hγ, hm⟩ := exists_hkGeodesic_of_optimal_conePaths α ha hopt
    (fun _ _ ↦ apex) (fun _ _ ↦ measurable_const) hp
  refine ⟨by simp [α, pointMass], γ, hγ, ?_⟩
  intro t ht
  exact (hm t ht).trans (homogeneousMarginal_const_apex α.toMeasure)

/-- The cost identity includes coincident times without dividing by their increment. -/
theorem equal_time_cost {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (e : ℝ → (PhysicalCone X × PhysicalCone X) → PhysicalCone X)
    (hp : ∀ᵐ p ∂α.toMeasure, Sec2.IsGeodesicBetween (fun t ↦ e t p) p.1 p.2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : Measurable (e t)) :
    conePlanCost (α.map (fun p ↦ (e t p, e t p))) = 0 := by
  simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, zero_mul]
    using conePlanCost_map_coneGeodesics α e hp ht ht he he

#print axioms PhysicalCone.radius_sq_le_of_isGeodesicBetween
#print axioms finite_homogeneousMarginal_of_ae_coneGeodesics
#print axioms conePlanCost_map_coneGeodesics
#print axioms isGeodesicBetween_of_optimal_conePaths
#print axioms exists_hkGeodesic_of_optimal_conePaths
#print axioms empty_base_double_apex
#print axioms equal_time_cost

end ConePathGeodesicChecks

namespace EVIPaper

open Set

example {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hconv : Convex ℝ K) (μ ν : HKMeasure K) :
    letI := hK.isClosed.completeSpace_coe
    ∃ Γ : ℝ → HKMeasure K, Sec2.IsGeodesicBetween Γ μ ν := by
  let _ := hK.isClosed.completeSpace_coe
  exact (hk_geodesicSpace_closed_convex hK.isClosed hconv).exists_geodesic μ ν

example (μ ν : HKMeasure (∅ : Set ℝ)) :
    letI := (show IsClosed (∅ : Set ℝ) from isClosed_empty).completeSpace_coe
    ∃ Γ : ℝ → HKMeasure (∅ : Set ℝ), Sec2.IsGeodesicBetween Γ μ ν ∧
      ∀ t, Γ t = ⟨0⟩ := by
  let _ := (show IsClosed (∅ : Set ℝ) from isClosed_empty).completeSpace_coe
  obtain ⟨Γ, hΓ⟩ := (hk_geodesicSpace_closed_convex (S := (∅ : Set ℝ)) isClosed_empty
    (convex_empty : Convex ℝ (∅ : Set ℝ))).exists_geodesic μ ν
  exact ⟨Γ, hΓ, fun _ ↦
    HKMeasure.equiv.injective (MeasureTheory.FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))⟩

example (μ : HKMeasure (Icc (0 : ℝ) 1)) :
    letI := (show IsClosed (Icc (0 : ℝ) 1) from isClosed_Icc).completeSpace_coe
    (∃ Γ : ℝ → HKMeasure (Icc (0 : ℝ) 1), Sec2.IsGeodesicBetween Γ ⟨0⟩ μ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = μ.scaleRadius t.toNNReal) ∧
    (∃ Γ : ℝ → HKMeasure (Icc (0 : ℝ) 1), Sec2.IsGeodesicBetween Γ μ ⟨0⟩ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Γ t = μ.scaleRadius (1-t).toNNReal) := by
  let _ := (show IsClosed (Icc (0 : ℝ) 1) from isClosed_Icc).completeSpace_coe
  have hspace := hk_geodesicSpace_closed_convex (S := Icc (0 : ℝ) 1) isClosed_Icc
    (convex_Icc (0 : ℝ) 1)
  constructor
  · obtain ⟨Γ, hΓ⟩ := hspace.exists_geodesic ⟨0⟩ μ
    refine ⟨Γ, hΓ, fun t ht ↦ ?_⟩
    simpa only [hΓ.2.2] using HKMeasure.eq_scaleRadius_of_geodesic_from_zero hΓ.1 hΓ.2.1 ht
  · obtain ⟨Γ, hΓ⟩ := hspace.exists_geodesic μ ⟨0⟩
    refine ⟨Γ, hΓ, fun t ht ↦ ?_⟩
    simpa only [hΓ.2.1] using HKMeasure.eq_scaleRadius_of_geodesic_to_zero hΓ.1 hΓ.2.2 ht

#print axioms LogEntropyTransport.ae_conePlanOfOrdinary_apex_or_short_of_objective_ne_top
#print axioms LogEntropyTransport.ae_conePlanOfOrdinary_apex_or_short
#print axioms continuous_clippedConvexSegment
#print axioms isGeodesicBetween_clippedConvexSegment
#print axioms exists_hkGeodesic_of_ordinary_minimizer
#print axioms hk_geodesicSpace_of_measurable_short_segments
#print axioms hk_geodesicSpace_closed_convex

end EVIPaper

#print axioms EVIPaper.Sec2.prelim_HKfacts_closed_convex
