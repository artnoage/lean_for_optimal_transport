module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.GramAngles
public import EVIPaper.Found.G.HKAlgebra
import Mathlib.Tactic

/-! codex. The HK mass bound controls each upper angle at the zero element. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Filter Set Real
open scoped Topology

variable {M : Type*} [MetricSpace M]

theorem upProd_nonneg_at_hk_zero (H : HKSpace M) {γ η : ℝ → M}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (hγ₀ : γ 0 = H.zero) (hη₀ : η 0 = H.zero) :
    0 ≤ upProd γ η := by
  apply Filter.le_liminf_of_le (isBoundedUnder_Theta_le hγ hη (hγ₀.trans hη₀.symm)).isCoboundedUnder_ge
  apply eventually_dbl_mem.mono
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  change 0 ≤ Theta γ η s t
  unfold Theta
  rw [hγ₀, hη₀, dist_comm H.zero (γ s), dist_comm H.zero (η t), H.dist_sq_zero, H.dist_sq_zero]
  exact div_nonneg (sub_nonneg.mpr (H.dist_sq_le_mass_add _ _))
    (mul_nonneg (mul_nonneg zero_le_two hs.1.le) ht.1.le)

theorem upAngle_le_pi_div_two_at_hk_zero (H : HKSpace M) {γ η : ℝ → M}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (hγ₀ : γ 0 = H.zero) (hη₀ : η 0 = H.zero) :
    upAngle γ η ≤ π / 2 := by
  apply Real.arccos_le_pi_div_two.mpr
  exact div_nonneg (upProd_nonneg_at_hk_zero H hγ hη hγ₀ hη₀) (mul_nonneg dist_nonneg dist_nonneg)

theorem gram_nonneg_at_hk_zero {m : ℕ} (H : HKSpace M) (γ : Fin m → ℝ → M)
    (hg : ∀ i, IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = H.zero)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j)) := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hθ := upAngle_le_pi_div_two_at_hk_zero H (hg i) (hg j) (h₀ i) (h₀ j)
  exact mul_nonneg (mul_nonneg (hb i) (hb j))
    (cos_nonneg_of_mem_Icc ⟨by linarith only [(upAngle_mem (γ i) (γ j)).1, pi_pos], hθ⟩)

theorem gramLAC_at_hk_zero (H : HKSpace M) (m : ℕ) : GramLAC m H.zero :=
  fun γ hg h₀ _ b hb ↦ gram_nonneg_at_hk_zero H γ hg h₀ b (fun i ↦ (hb i).le)

theorem lac_at_hk_zero (H : HKSpace M) : LAC H.zero := by
  intro γ η ζ hγ hη hζ hγ₀ hη₀ hζ₀ _ _ _
  linarith only [upAngle_le_pi_div_two_at_hk_zero H hγ hη hγ₀ hη₀,
    upAngle_le_pi_div_two_at_hk_zero H hη hζ hη₀ hζ₀,
    upAngle_le_pi_div_two_at_hk_zero H hγ hζ hγ₀ hζ₀, pi_pos]

end EVIPaper.Sec5
