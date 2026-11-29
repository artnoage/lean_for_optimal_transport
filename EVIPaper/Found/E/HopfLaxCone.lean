module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeCoordinates
public import EVIPaper.Found.G.HopfLaxRay

/-! codex. Cone-coordinate formulas for the forward Hopf–Lax infimum, including both apex cases. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal

variable {X : Type*}

/-- The two-homogeneous lift of a base potential, with value zero at the apex. -/
noncomputable def conePotentialLift (u : X → EReal) (p : PhysicalCone X) : EReal :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ u q.1 * ((q.2.1 ^ 2 : ℝ) : EReal))

@[simp] theorem conePotentialLift_apex (u : X → EReal) : conePotentialLift u apex = 0 := rfl

@[simp] theorem conePotentialLift_positive (u : X → EReal) (q : X × Set.Ioi (0 : ℝ)) :
    conePotentialLift u (positive q) = u q.1 * ((q.2.1 ^ 2 : ℝ) : EReal) := rfl

theorem conePotentialLift_project (u : X → EReal) (x : X) (r : ℝ≥0) :
    conePotentialLift u (ConeCoordinates.project (x, r)) = u x * (((r : ℝ) ^ 2 : ℝ) : EReal) := by
  obtain rfl | hr := eq_zero_or_pos r
  · simp [ConeCoordinates.project]
  · simp only [ConeCoordinates.project, unitLift, scale_positive (show 0 < (r : ℝ) from hr),
      conePotentialLift_positive, mul_one]

/-- A base point represents the apex and yields coordinates for every point in the cone. -/
theorem coneCoordinates_project_surjective (o : X) :
    Function.Surjective (ConeCoordinates.project (X := X)) := by
  rintro ⟨a | p⟩
  · cases a
    exact ⟨(o, 0), by simp [ConeCoordinates.project, apex]⟩
  · refine ⟨(p.1, ⟨p.2, p.2.2.le⟩), ?_⟩
    change scale (p.2 : ℝ) (unitLift p.1) = positive p
    rw [unitLift, scale_positive p.2.2]
    exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

/-- Coordinates cover the whole cone when a base point is available to represent its apex. -/
theorem iInf_physicalCone_eq_iInf_project {β : Type*} [CompleteLattice β]
    (o : X) (F : PhysicalCone X → β) :
    (⨅ q, F q) = ⨅ y : X, ⨅ s : ℝ≥0, F (ConeCoordinates.project (y, s)) := by
  apply le_antisymm
  · exact le_iInf fun y ↦ le_iInf fun s ↦ iInf_le F (ConeCoordinates.project (y, s))
  · apply le_iInf
    intro q
    obtain ⟨⟨y, r⟩, rfl⟩ := coneCoordinates_project_surjective o q
    exact iInf_le_of_le y (iInf_le _ r)

theorem costSq_project_eq_cos_pi [Dist X] (x y : X) (r s : ℝ≥0) :
    costSq (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * (r : ℝ) * (s : ℝ) * Real.cos (min (dist x y) Real.pi) := by
  obtain rfl | hr := eq_zero_or_pos r
  · simp [ConeCoordinates.project, radius_scale s.coe_nonneg]
  obtain rfl | hs := eq_zero_or_pos s
  · simp [ConeCoordinates.project, radius_scale r.coe_nonneg]
  simp only [ConeCoordinates.project, unitLift, scale_positive (show 0 < (r : ℝ) from hr),
    scale_positive (show 0 < (s : ℝ) from hs)]
  change ((r : ℝ) * 1) ^ 2 + ((s : ℝ) * 1) ^ 2 -
    2 * ((r : ℝ) * 1) * ((s : ℝ) * 1) * Real.cos (min (dist x y) Real.pi) = _
  simp

theorem halfCostSq_project_eq_cos_half_pi [PseudoMetricSpace X] (x y : X) (r s : ℝ≥0) :
    halfCostSq (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * (r : ℝ) * (s : ℝ) *
        Real.cos (min (dist x y) (Real.pi / 2)) := by
  obtain rfl | hr := eq_zero_or_pos r
  · simp [ConeCoordinates.project, halfCostSq, radius_scale s.coe_nonneg]
  obtain rfl | hs := eq_zero_or_pos s
  · simp [ConeCoordinates.project, halfCostSq, radius_scale r.coe_nonneg]
  simp only [ConeCoordinates.project, unitLift, scale_positive (show 0 < (r : ℝ) from hr),
    scale_positive (show 0 < (s : ℝ) from hs), halfCostSq_positive, mul_one]

/-- The full-angle physical cone infimum as a base-point and radius infimum. -/
theorem iInf_conePotentialLift_costSq_eq_iInf_ray [Dist X] (t : ℝ) (u : X → EReal)
    (x : X) (r : ℝ≥0) :
    (⨅ q : PhysicalCone X, conePotentialLift u q +
      ((costSq (ConeCoordinates.project (x, r)) q / (2 * t) : ℝ) : EReal)) =
      ⨅ y : X, ⨅ s : ℝ≥0, hopfLaxRay t (Real.cos (min (dist x y) Real.pi)) (u y) r s := by
  rw [iInf_physicalCone_eq_iInf_project x]
  exact iInf_congr fun y ↦ iInf_congr fun s ↦ by
    rw [conePotentialLift_project, costSq_project_eq_cos_pi]
    rfl

/-- The half-angle physical cone infimum as a base-point and radius infimum. -/
theorem iInf_conePotentialLift_halfCostSq_eq_iInf_ray [PseudoMetricSpace X] (t : ℝ)
    (u : X → EReal) (x : X) (r : ℝ≥0) :
    (⨅ q : PhysicalCone X, conePotentialLift u q +
      ((halfCostSq (ConeCoordinates.project (x, r)) q / (2 * t) : ℝ) : EReal)) =
      ⨅ y : X, ⨅ s : ℝ≥0,
        hopfLaxRay t (Real.cos (min (dist x y) (Real.pi / 2))) (u y) r s := by
  rw [iInf_physicalCone_eq_iInf_project x]
  exact iInf_congr fun y ↦ iInf_congr fun s ↦ by
    rw [conePotentialLift_project, halfCostSq_project_eq_cos_half_pi]
    rfl

end EVIPaper
