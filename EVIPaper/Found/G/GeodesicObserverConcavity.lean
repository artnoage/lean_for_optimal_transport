module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geodesic

/-! codex. The interior comparison-time inequality for squared distance gives
the corrected observer concavity on the entire closed interval. -/

@[expose] public section
namespace EVIPaper.Sec2.IsGeodesic

open Set

/-- It is enough to compare pairs of times whose strictly weighted mean is interior.
Coincident times and zero weights are included in the resulting closed-interval theorem. -/
theorem concaveOn_of_interior_observer_bounds {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} (hγ : IsGeodesic γ) (w : X) (K : ℝ)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * a + u * b ∈ Ioo (0 : ℝ) 1 →
      (1 - u) * dist (γ a) w ^ 2 + u * dist (γ b) w ^ 2 ≤
        dist (γ ((1 - u) * a + u * b)) w ^ 2 + K * u * (1 - u) * dist (γ a) (γ b) ^ 2) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 - K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  apply concaveOn_iff_pairwise_pos.mpr
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb hne v u hv hu hsum
  have hvu : v = 1 - u := by linarith
  subst v
  have hbetween : (1 - u) * a + u * b ∈ Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · constructor
      · nlinarith only [ha.1, mul_pos hu (sub_pos.mpr hab)]
      · nlinarith only [hb.2, mul_pos hv (sub_pos.mpr hab)]
    · constructor
      · nlinarith only [hb.1, mul_pos hv (sub_pos.mpr hba)]
      · nlinarith only [ha.2, mul_pos hu (sub_pos.mpr hba)]
  have he := h a ha b hb u ⟨hu.le, by linarith⟩ hbetween
  rw [hγ.dist_sq ha hb] at he
  simp only [smul_eq_mul]
  linear_combination he / 2

end EVIPaper.Sec2.IsGeodesic
