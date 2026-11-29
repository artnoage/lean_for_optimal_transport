module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geodesic

/-! Author: codex. A sharp upper speed bound forces equality on every subinterval. -/

@[expose] public section

namespace EVIPaper.Sec2

open Set

/-- A curve with Lipschitz constant bounded by its endpoint distance has constant speed. -/
theorem IsGeodesic.of_dist_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ |t - s| * dist (γ 0) (γ 1)) : IsGeodesic γ := by
  have ordered (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (γ s) (γ t) = |t - s| * dist (γ 0) (γ 1) := by
    refine le_antisymm (h s hs t ht) ?_
    have h₀ := h 0 zero_mem_unit s hs
    have h₁ := h t ht 1 one_mem_unit
    rw [sub_zero, abs_of_nonneg hs.1] at h₀
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    nlinarith [dist_triangle (γ 0) (γ s) (γ 1), dist_triangle (γ s) (γ t) (γ 1)]
  constructor
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact ordered s t hs ht hst
  · rw [dist_comm, abs_sub_comm]
    exact ordered t s ht hs hts

end EVIPaper.Sec2
