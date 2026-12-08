module

public import CurvatureSign.Normed.AffineResolvent
public import EVIPaper.Found.G.Convexity

/-!
# Affine energies on every strictly convex normed-space geodesic

Equality in the triangle inequality puts the two displacements on the same
ray. Constant speed then determines the exact affine parametrization.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Set Real EVIPaper EVIPaper.Sec2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

/-- Every prescribed minimizing chord in a strictly convex normed space is
the straight affine segment, with its given parameter. -/
theorem affine_of_geodesic {γ : ℝ → V} (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ t = γ 0 + t • (γ 1-γ 0) := by
  let u := γ t-γ 0
  let v := γ 1-γ t
  have huv : u+v = γ 1-γ 0 := by dsimp [u,v]; abel
  have hu : ‖u‖ = t*dist (γ 0) (γ 1) := by
    simpa only [u, ← dist_eq_norm, dist_comm (γ t) (γ 0)] using hγ.dist_zero_left ht
  have hv : ‖v‖ = (1-t)*dist (γ 0) (γ 1) := by
    simpa only [v, ← dist_eq_norm, dist_comm (γ 1) (γ t)] using hγ.dist_one_right ht
  have hd : ‖γ 1-γ 0‖ = dist (γ 0) (γ 1) := by rw [← dist_eq_norm,dist_comm]
  have hray : SameRay ℝ u v := sameRay_iff_norm_add.mpr (by rw [huv,hd,hu,hv]; ring)
  have hall := ((SameRay.refl u).add_right hray).nonneg_smul_right ht.1
  rw [huv] at hall
  have he := hall.eq_of_norm_eq (by rw [norm_smul,Real.norm_of_nonneg ht.1,hd,hu])
  change γ t-γ 0 = _ at he
  rw [← he,add_sub_cancel]

/-- Along every ordinary chord the affine energy satisfies the endpoint
inequality at modulus zero on all subintervals. -/
theorem affineEnergy_convex_along (l : V →L[ℝ] ℝ) {γ : ℝ → V} (hγ : IsGeodesic γ) :
    IsLamConvexAlong (affineEnergy l) 0 γ := by
  intro s hs t ht _ _ θ hθ
  have hc := convexComb_mem_unit hs ht hθ
  rw [affine_of_geodesic hγ hc, affine_of_geodesic hγ hs, affine_of_geodesic hγ ht]
  simp only [affineEnergy, map_add, map_smul, smul_eq_mul, EReal.toReal_coe, EReal.coe_le_coe_iff,
    zero_div, zero_mul, sub_zero]
  linarith only

end CurvatureSign.Normed

