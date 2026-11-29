module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.GramAngles
import Mathlib.Tactic

/-! codex. Angle products on fibres where at most one geodesic moves. This
includes the disjoint creation labels in a common-source HK lift. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Filter Set
open scoped Topology

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Shared-origin paths, with at least one stationary geodesic, have zero
comparison product on the full positive time rectangle. -/
theorem Theta_eventuallyEq_zero_of_zero_speed {γ η : ℝ → Z} (hγ : IsGeodesic γ)
    (hη : IsGeodesic η) (h₀ : γ 0 = η 0)
    (hv : dist (γ 0) (γ 1) = 0 ∨ dist (η 0) (η 1) = 0) :
    (fun p : ℝ × ℝ ↦ Theta γ η p.1 p.2) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
  have hv' : dist (γ 0) (γ 1) * dist (η 0) (η 1) = 0 := mul_eq_zero.mpr hv
  apply eventually_dbl_mem.mono
  intro p hp
  exact abs_nonpos_iff.mp (hv' ▸ abs_Theta_le hγ hη h₀ hp.1 hp.2)

/-- On a fibre with at most one moving path every pair has a genuine comparison
limit and a nonnegative upper product. The diagonal includes zero speed. -/
theorem single_active_angle_products {m : ℕ} (z : Fin m → ℝ → Z) (hg : ∀ i, IsGeodesic (z i))
    (h₀ : ∀ i j, z i 0 = z j 0) (k : Fin m)
    (hstop : ∀ i, i ≠ k → dist (z i 0) (z i 1) = 0) (i j : Fin m) :
    Tendsto (fun p : ℝ × ℝ ↦ Theta (z i) (z j) p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (upProd (z i) (z j))) ∧ 0 ≤ upProd (z i) (z j) := by
  by_cases e : i = j
  · subst j
    rw [upProd_self_eq_sq (hg i)]
    exact ⟨tendsto_const_nhds.congr' (Theta_self_eventuallyEq (hg i)).symm, sq_nonneg _⟩
  have hzero : dist (z i 0) (z i 1) = 0 ∨ dist (z j 0) (z j 1) = 0 := by
    by_cases h : i = k
    · exact Or.inr (hstop j (fun hj ↦ e (h.trans hj.symm)))
    · exact Or.inl (hstop i h)
  have ht : Tendsto (fun p : ℝ × ℝ ↦ Theta (z i) (z j) p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Theta_eventuallyEq_zero_of_zero_speed (hg i) (hg j) (h₀ i j) hzero).symm
  have hup : upProd (z i) (z j) = 0 := ht.liminf_eq
  rw [hup]
  exact ⟨ht, le_rfl⟩

end EVIPaper.Sec5
