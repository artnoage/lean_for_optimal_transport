module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI

/-! Author: codex. Transport of the integrated EVI and its observer set through an isometry. -/

@[expose] public section

namespace EVIPaper.Sec2

open Set

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {i : X → Y}

/-- An isometry identifies the entire integrated EVI, including the distance term in the integral. -/
theorem eviInequality_isometry_iff (hi : Isometry i) (φ : Y → EReal) (lam : ℝ)
    (u : ℝ → X) (w : X) (a b : ℝ) :
    EVIInequality (φ ∘ i) lam u w a b ↔ EVIInequality φ lam (i ∘ u) (i w) a b := by
  simp only [EVIInequality, Function.comp_apply, hi.dist_eq]

/-- Observing an intrinsic solution on a set is equivalent to observing its image on the image set. -/
theorem isEVISolutionOn_isometry_iff (hi : Isometry i) (φ : Y → EReal) (lam : ℝ)
    (W : Set X) (u : ℝ → X) :
    IsEVISolutionOn (φ ∘ i) lam W u ↔ IsEVISolutionOn φ lam (i '' W) (i ∘ u) := by
  constructor
  · intro h
    refine ⟨h.mem_dom, hi.comp_continuousOn_iff.mpr h.continuousOn, h.intervalIntegrable, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ a b ha hab
      exact (eviInequality_isometry_iff hi φ lam u w a b).mp (h.evi w hw a b ha hab)
    · rintro _ ⟨w, hw, rfl⟩
      exact h.observer_mem_dom hw
  · intro h
    refine ⟨h.mem_dom, hi.comp_continuousOn_iff.mp h.continuousOn, h.intervalIntegrable, ?_, ?_⟩
    · intro w hw a b ha hab
      exact (eviInequality_isometry_iff hi φ lam u w a b).mpr
        (h.evi (i w) (mem_image_of_mem i hw) a b ha hab)
    · intro w hw
      exact h.observer_mem_dom (mem_image_of_mem i hw)

/-- All intrinsic observers correspond to the ambient observers in the range with energy below
positive infinity. For a functional that never takes negative infinity, these have finite energy. -/
theorem isEVISolution_isometry_iff (hi : Isometry i) (φ : Y → EReal) (lam : ℝ) (u : ℝ → X) :
    IsEVISolution (φ ∘ i) lam u ↔ IsEVISolutionOn φ lam (range i ∩ dom φ) (i ∘ u) := by
  have hw : i '' dom (φ ∘ i) = range i ∩ dom φ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
  rw [← hw]
  exact isEVISolutionOn_isometry_iff hi φ lam _ u

end EVIPaper.Sec2
