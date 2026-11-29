module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicSegment
public import EVIPaper.Found.E.HopfLaxRestrictionCost

/-! Author: codex. The radius and physical-cone distance of a signed characteristic chord. -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polar inner product of two characteristic points equals the Cartesian inner
product of their affine planar coordinates, including a collapsed radial endpoint. -/
theorem hopfLaxCharGrowth_cross_eq {τ σ a : ℝ} (p x : E)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0) :
    hopfLaxCharGrowth τ a p * hopfLaxCharGrowth σ a p *
        Real.cos (dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x)) =
      hopfLaxCharFactor τ a * hopfLaxCharFactor σ a + (τ * ‖p‖) * (σ * ‖p‖) := by
  by_cases hp : p = 0
  · subst p
    simp [hopfLaxCharGrowth_zero_gradient, abs_of_nonneg hτ, abs_of_nonneg hσ]
  have hτp := hopfLaxCharGrowth_polar p (hτ.lt_of_ne fun he ↦ hp (hzτ he.symm))
  have hσp := hopfLaxCharGrowth_polar p (hσ.lt_of_ne fun he ↦ hp (hzσ he.symm))
  rw [dist_hopfLaxCharTarget_eq_abs, Real.cos_abs, Real.cos_sub]
  calc
    _ = (hopfLaxCharGrowth τ a p * Real.cos (hopfLaxCharAngle τ a p)) *
        (hopfLaxCharGrowth σ a p * Real.cos (hopfLaxCharAngle σ a p)) +
        (hopfLaxCharGrowth τ a p * Real.sin (hopfLaxCharAngle τ a p)) *
        (hopfLaxCharGrowth σ a p * Real.sin (hopfLaxCharAngle σ a p)) := by ring
    _ = _ := by simp only [hopfLaxCharAngle, hτp.1, hτp.2, hσp.1, hσp.2]

/-- The squared radius at an affine combination of two times, in terms of the
endpoint radii and the actual distance between the endpoint base points. -/
theorem hopfLaxCharGrowth_sq_chord {τ σ a : ℝ} (p x : E) (t : ℝ)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0) :
    hopfLaxCharGrowth ((1 - t) * τ + t * σ) a p ^ 2 =
      (1 - t) ^ 2 * hopfLaxCharGrowth τ a p ^ 2 + t ^ 2 * hopfLaxCharGrowth σ a p ^ 2 +
        2 * t * (1 - t) * hopfLaxCharGrowth τ a p * hopfLaxCharGrowth σ a p *
          Real.cos (dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x)) := by
  have hcross := hopfLaxCharGrowth_cross_eq p x hτ hσ hzτ hzσ
  simp only [hopfLaxCharGrowth_sq, hopfLaxCharFactor] at hcross ⊢
  linear_combination -(2 * t * (1 - t)) * hcross

/-- On a chord of base length at most `π/2`, the cross term gives a nonnegative
contribution to the squared radius at every time in the interval. -/
theorem hopfLaxCharGrowth_sq_chord_lower {τ σ a t : ℝ} (p x : E) (ht : t ∈ Icc 0 1)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0)
    (hd : dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) ≤ Real.pi / 2) :
    (1 - t) ^ 2 * hopfLaxCharGrowth τ a p ^ 2 + t ^ 2 * hopfLaxCharGrowth σ a p ^ 2 ≤
      hopfLaxCharGrowth ((1 - t) * τ + t * σ) a p ^ 2 := by
  rw [hopfLaxCharGrowth_sq_chord p x t hτ hσ hzτ hzσ]
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans dist_nonneg, hd⟩
  have hweight : 0 ≤ 2 * t * (1 - t) := mul_nonneg (mul_nonneg (by norm_num) ht.1)
    (sub_nonneg.mpr ht.2)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
    (mul_nonneg hweight (hopfLaxCharGrowth_nonneg _ _ _)) (hopfLaxCharGrowth_nonneg _ _ _)) hcos)

/-- The physical cone point at a signed elapsed time. Radius zero gives the apex. -/
noncomputable def hopfLaxCharConePoint (τ a : ℝ) (p x : E) : PhysicalCone E :=
  ConeCoordinates.project (hopfLaxCharTarget τ a p x, (hopfLaxCharGrowth τ a p).toNNReal)

/-- The squared physical-cone distance is the squared time difference times the
squared planar speed, including a collapsed radial endpoint. -/
theorem dist_sq_hopfLaxCharConePoint {τ σ a : ℝ} (p x : E)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0) :
    dist (hopfLaxCharConePoint τ a p x) (hopfLaxCharConePoint σ a p x) ^ 2 =
      (σ - τ) ^ 2 * (4 * a ^ 2 + ‖p‖ ^ 2) := by
  rw [PhysicalCone.dist_sq, hopfLaxCharConePoint, hopfLaxCharConePoint, costSq_project_eq_cos_pi,
    min_eq_left (dist_hopfLaxCharTarget_lt_pi τ σ a p x).le]
  simp only [Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg _ _ _)]
  have hcross := hopfLaxCharGrowth_cross_eq p x hτ hσ hzτ hzσ
  simp only [hopfLaxCharGrowth_sq, hopfLaxCharFactor] at hcross ⊢
  linear_combination -2 * hcross

/-- Full cone cost of the two-time characteristic plan at one label. -/
theorem costSq_hopfLaxCharConePoint {τ σ a : ℝ} (p x : E)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0) :
    PhysicalCone.costSq (hopfLaxCharConePoint τ a p x) (hopfLaxCharConePoint σ a p x) =
      (σ - τ) ^ 2 * (4 * a ^ 2 + ‖p‖ ^ 2) := by
  rw [← PhysicalCone.dist_sq]
  exact dist_sq_hopfLaxCharConePoint p x hτ hσ hzτ hzσ

/-- Distance between two characteristic points in constant-speed form. -/
theorem dist_hopfLaxCharConePoint {τ σ a : ℝ} (p x : E)
    (hτ : 0 ≤ hopfLaxCharFactor τ a) (hσ : 0 ≤ hopfLaxCharFactor σ a)
    (hzτ : hopfLaxCharFactor τ a = 0 → p = 0) (hzσ : hopfLaxCharFactor σ a = 0 → p = 0) :
    dist (hopfLaxCharConePoint τ a p x) (hopfLaxCharConePoint σ a p x) =
      |σ - τ| * Real.sqrt (4 * a ^ 2 + ‖p‖ ^ 2) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [dist_sq_hopfLaxCharConePoint p x hτ hσ hzτ hzσ, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]

end EVIPaper
