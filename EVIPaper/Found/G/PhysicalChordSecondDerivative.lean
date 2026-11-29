module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalChordSemiconcavity
import Mathlib.Tactic

/-! Author: codex. The ordinary second derivative of the full squared cone
distance along an actual geodesic at every interior time. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Sec2

private theorem deriv2_of_corrected_profile {f g g₁ g₂ : ℝ → ℝ} {C t : ℝ}
    (hg₁ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g₁ s) s)
    (hg₂ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g₁ (g₂ s) s)
    (hn : ∀ s ∈ Ioo (0 : ℝ) 1, g₂ s ≤ 0)
    (he : ∀ s ∈ Ioo (0 : ℝ) 1, g s = f s / 2 - C * s ^ 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧ deriv (deriv f) t ≤ 4 * C := by
  let f₁ := fun s ↦ 2 * (g₁ s + 2 * C * s)
  have hfirst (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt f (f₁ s) s := by
    have hquad : HasDerivAt (fun y : ℝ ↦ C * y ^ 2) (2 * C * s) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_id s).pow 2).const_mul C
    apply (((hg₁ s hs).add hquad).const_mul 2).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    change f y = 2 * (g y + C * y ^ 2)
    linarith only [he y hy]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * C * s) (2 * C) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * C)
  have hsecond : HasDerivAt f₁ (2 * (g₂ t + 2 * C)) t := ((hg₂ t ht).add hlin).const_mul 2
  have hd : HasDerivAt (deriv f) (2 * (g₂ t + 2 * C)) t := by
    apply hsecond.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using (hfirst y hy).deriv
  refine ⟨(hfirst t ht).differentiableAt, hd.differentiableAt, hd.deriv.trans_le ?_⟩
  linarith only [hn t ht]

/-- On the open time interval the actual squared distance to the observer has
two ordinary derivatives. Its second derivative is at most twice the G7
constant times the squared geodesic speed. -/
theorem deriv2_dist_sq_geodesic_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : E) {γ : ℝ → PhysicalCone E} (hγ : IsGeodesic γ) (z : PhysicalCone E) {m M D : ℝ}
    (hm : 0 < m) (hD : D < Real.pi / 2)
    (h₀ : m ≤ radius (γ 0)) (h₁ : m ≤ radius (γ 1)) (hR : radius z ≤ M)
    (hb₀ : baseWithDefault o (γ 0) ∈ Metric.closedBall o D)
    (hb₁ : baseWithDefault o (γ 1) ∈ Metric.closedBall o D)
    (hb₂ : baseWithDefault o z ∈ Metric.closedBall o D) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let f := fun s ↦ dist (γ s) z ^ 2
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t ≤ 2 * (1 + 2 * M / (m * Real.cos D)) * dist (γ 0) (γ 1) ^ 2 := by
  intro f
  obtain ⟨p₀, p₁, b, e, he, ha, hfloor, hlen, hcost⟩ :=
    exists_geodesic_observer_chord o hγ z hm hD h₀ h₁ hb₀ hb₁ hb₂
  obtain ⟨g₁, g₂, hg₁, hg₂, hn⟩ := PhysicalChord.affineComplex_cost_profile
    p₀ p₁ b e he ha (radius_nonneg z) hR hfloor
  let C := (1 + 2 * M / (m * Real.cos D)) / 2 * dist (γ 0) (γ 1) ^ 2
  obtain ⟨hd, hd', hbound⟩ := deriv2_of_corrected_profile (f := f) (C := C) hg₁ hg₂ hn
    (fun s hs ↦ by
      change _ = dist (γ s) z ^ 2 / 2 - C * s ^ 2
      rw [hcost s ⟨hs.1.le, hs.2.le⟩, hlen]) ht
  refine ⟨hd, hd', hbound.trans_eq ?_⟩
  dsimp only [C]
  ring

end EVIPaper.PhysicalCone
