module

public import CurvatureSign.GraphCones.Split
public import CurvatureSign.Complexes.CommonPotential

/-!
# The local common-potential estimate on a finite graph cone

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

/-- The observer-independent degree-one factor in the incoming potential. -/
noncomputable def chartPotential (p : PhysicalCone Γ) : ℝ :=
  radius p + G.coefficient * G.correction p

theorem chartPotential_scale {t : ℝ} (ht : 0 ≤ t) (p : PhysicalCone Γ) :
    G.chartPotential (scale t p) = t * G.chartPotential p := by
  simp only [chartPotential, radius_scale ht, G.correction_scale ht]
  ring

theorem chartPotential_lipschitz (hshort : ∀ i, (G.edge i).length < π) :
    ∃ L : ℝ≥0, LipschitzWith L G.chartPotential := by
  let C := (1 + π) * G.profileBound
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans G.one_le_profileBound)
  have hM := G.coefficient_nonneg
  refine ⟨⟨1 + G.coefficient * C, by positivity⟩, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Real.dist_eq]
  have hr : |radius p - radius q| ≤ dist p q := by
    simpa only [dist_apex_right] using abs_dist_sub_le p q apex
  have h := abs_add_le (radius p - radius q) (G.coefficient * (G.correction p - G.correction q))
  rw [abs_mul, abs_of_nonneg hM] at h
  have hb := h.trans (add_le_add hr (mul_le_mul_of_nonneg_left (G.correction_lip hshort p q) hM))
  dsimp only [chartPotential]
  rw [show radius p + G.coefficient * G.correction p - (radius q + G.coefficient * G.correction q) =
      (radius p - radius q) + G.coefficient * (G.correction p - G.correction q) by ring]
  change _ ≤ (1 + G.coefficient * C) * dist p q
  exact hb.trans_eq (by dsimp [C]; ring)

theorem chartPotential_convex (hshort : ∀ i, (G.edge i).length < π)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ G.chartPotential (γ t)) := by
  rcases isEmpty_or_nonempty Γ with he | ⟨⟨u⟩⟩
  · have hap (p : PhysicalCone Γ) : p = apex := by
      rcases p with ⟨v | ⟨u, _⟩⟩
      · rfl
      · exact (he.false u).elim
    simpa only [hap] using
      (convexOn_const (G.chartPotential apex) (convex_Icc (0:ℝ) 1))
  · simpa only [incoming, radius_unitLift, one_mul, chartPotential] using
      (G.curvature_on_chord hshort (unitLift u) hγ).1

/-- All three chords are prescribed. The two error coefficients are independent
of the observer position and of the choice of chords inside the apex ball. -/
theorem chartPotential_comparison (hshort : ∀ i, (G.edge i).length < π)
    {a x b w : PhysicalCone Γ} {ξ ζ η : ℝ → PhysicalCone Γ}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hη : IsGeodesicBetween η x w) {R : ℝ} (ha : radius a ≤ R)
    (hx : radius x ≤ R) (hb : radius b ≤ R) (hw : radius w ≤ R) :
    Fsq w b - Fsq w x - radius w * (G.chartPotential a + G.chartPotential b - 2*G.chartPotential x)
      ≤ upProd ξ η + R * (3 + G.coefficient * G.profileBound) * sqrt (DeltaSq ξ ζ) + dist x b^2/2 := by
  obtain ⟨_, _, hch⟩ := G.spatialChord_ball hshort ((radius_nonneg w).trans hw)
  have hi := hch w ξ hξ.1 hw (hξ.2.1.symm ▸ hx) (hξ.2.2.symm ▸ ha)
  have ho := hch w ζ hζ.1 hw (hζ.2.1.symm ▸ hx) (hζ.2.2.symm ▸ hb)
  have H := spatial_node_le hξ hζ hη le_rfl zero_le_one hi ho
    (G.angle_ball hshort hξ hζ hη hx hw ha hb)
  simp only [incoming, outgoing, Fsq, chartPotential] at H ⊢
  linarith only [H]

end CurvatureSign.GraphCone.FiniteMetricLink
