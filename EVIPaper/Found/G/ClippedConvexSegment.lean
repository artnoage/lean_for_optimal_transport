module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Planar

/-! codex. A jointly continuous, globally defined segment selection on a convex
subset of a real normed space, with the ordinary affine interpolation on the unit interval. -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- Interpolate endpoints in a convex set at the parameter clipped to [0,1]. -/
noncomputable def clippedConvexSegment (hS : Convex ℝ S) (z : (S × S) × ℝ) : S :=
  let q := max 0 (min 1 z.2)
  ⟨Sec3.seg (z.1.1 : E) (z.1.2 : E) q,
    hS z.1.1.property z.1.2.property
      (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))) (le_max_left _ _) (sub_add_cancel 1 q)⟩

/-- The segment selection is jointly continuous in both endpoints and time. -/
theorem continuous_clippedConvexSegment (hS : Convex ℝ S) :
    Continuous (clippedConvexSegment hS) := by
  apply Continuous.subtype_mk
  unfold Sec3.seg
  fun_prop

/-- Clipping outside the parameter interval preserves the entire constant-speed identity. -/
theorem isGeodesicBetween_clippedConvexSegment (hS : Convex ℝ S) (x y : S) :
    Sec2.IsGeodesicBetween (fun t ↦ clippedConvexSegment hS ((x, y), t)) x y := by
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (clippedConvexSegment hS ((x, y), t) : E) = Sec3.seg (x : E) (y : E) t := by
    simp only [clippedConvexSegment, min_eq_right ht.2, max_eq_right ht.1]
  have h₀ : clippedConvexSegment hS ((x, y), 0) = x :=
    Subtype.ext ((hval 0 Sec2.zero_mem_unit).trans (Sec3.seg_zero _ _))
  have h₁ : clippedConvexSegment hS ((x, y), 1) = y :=
    Subtype.ext ((hval 1 Sec2.one_mem_unit).trans (Sec3.seg_one _ _))
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h₀, h₁⟩
  simp only [h₀, h₁, Subtype.dist_eq, hval s hs, hval t ht]
  simpa only [Sec3.seg_zero, Sec3.seg_one] using (Sec3.isGeodesic_seg (x : E) (y : E)).dist_eq s hs t ht

end EVIPaper
