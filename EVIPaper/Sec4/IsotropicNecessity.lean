module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticCenterTest
public import EVIPaper.Sec4.IsotropicProfile
import Mathlib.Tactic

/-!
# Isotropic necessity on finite Hellinger–Kantorovich measures

codex. Appendix C, Theorem `nc:LMS-pointwise`(1), using antigravity's isotropic
center test and the unique measure midpoint of the quadratic perturbation.
-/

@[expose] public section

namespace EVIPaper.Sec4

open MeasureTheory Set Real
open EVIPaper.QuadraticTest

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Determinant of the isotropic center Jacobian for a scalar perturbation of the identity. -/
private theorem scalar_center_det (p k : ℝ) :
    (ContinuousLinearMap.id ℝ V - p • (k • ContinuousLinearMap.id ℝ V)).det =
      (1 - p * k) ^ Module.finrank ℝ V := by
  have heq : ContinuousLinearMap.id ℝ V - p • (k • ContinuousLinearMap.id ℝ V) =
      (1 - p * k) • ContinuousLinearMap.id ℝ V := by
    rw [smul_smul, sub_smul, one_smul]
  rw [heq]
  change LinearMap.det ((1 - p * k) • (LinearMap.id : V →ₗ[ℝ] V)) = _
  simp [LinearMap.det_smul]

variable [MeasurableSpace V] [BorelSpace V]

/-- Theorem C.1(1) on actual HK measures. Local first differentiability on the open
test band and differentiability of the first derivative at the one density `c` suffice. -/
theorem nc_LMS_pointwise_Bform (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    (c lam : ℝ) (hc : 0 < c) (band : Set ℝ) (hopen : IsOpen band) (hpos : band ⊆ Ici 0)
    (hcb : c ∈ band) (E : ℝ → EReal) (Φ : HKMeasure Ω → EReal) (hzero : E 0 = 0)
    (hfinite : ∀ u ∈ band, ((E u).toReal : EReal) = E u)
    (hagrees : CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ) (E₁ E₂ : ℝ → ℝ)
    (hE1 : ∀ u ∈ band, HasDerivAt (fun a ↦ (E a).toReal) (E₁ u) u)
    (hE2 : HasDerivAt E₁ (E₂ c) c) :
    letI := hΩ.completeSpace_coe
    Sec2.WeaklyGeodesicallyConvex Φ lam →
      ∀ x y : ℝ, 0 ≤ Bform (Module.finrank ℝ V) lam (fun a ↦ (E a).toReal) E₁ E₂ c x y := by
  classical
  let _ := hΩ.completeSpace_coe
  intro hw x y
  by_contra! hxy
  let d := Module.finrank ℝ V
  let e (a : ℝ) := (E a).toReal
  let β := -x / (d : ℝ)
  let α := y / 4
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [d]; omega)
  have hneg : Bform d lam e E₁ E₂ c (-(d : ℝ) * β) (4 * α) < 0 := by
    rwa [show -(d : ℝ) * β = x by dsimp [β]; field_simp,
      show 4 * α = y by dsimp [α]; ring]
  let b := 4 * (1 + |β|)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨τ, hτ, hband₀, hbandₘ, hexcess⟩ :=
    nc_clause1_exists_neg hd hopen hcb (inv_pos.mpr hb) hE1 hE2 hneg
  have hsmall : τ * |β| ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right hτ.2.le (abs_nonneg β)).trans ?_
    rw [inv_mul_eq_div, div_le_iff₀ hb]
    dsimp [b]
    linarith
  let M : V →L[ℝ] V := (τ * β) • ContinuousLinearMap.id ℝ V
  have hsymm : M.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.smul (c := τ * β) (by simp) LinearMap.IsSymmetric.id
  have hM : ‖M‖ ≤ 1 / 4 := by
    rw [show ‖M‖ = |τ * β| * ‖ContinuousLinearMap.id ℝ V‖ from norm_smul _ _,
      abs_mul, abs_of_pos hτ.1]
    exact (mul_le_of_le_one_right (mul_nonneg hτ.1.le (abs_nonneg _))
      ContinuousLinearMap.norm_id_le).trans hsmall
  let a := exp (-2 * α * τ)
  have ha : 0 < a := exp_pos _
  have ha' : exp (-2 * (α * τ)) = a := by dsimp [a]; rw [mul_assoc]
  have ha4 : exp (-4 * α * τ) = a ^ 2 := by
    dsimp [a]
    rw [pow_two, ← exp_add]
    congr 1
    ring
  let J (s : ℝ) := (ContinuousLinearMap.id ℝ V - fraction M (α * τ) s 0 • M).det
  have hJ (s : ℝ) : J s = (1 - fraction M (α * τ) s 0 * (τ * β)) ^ d :=
    scalar_center_det _ _
  have hJpos (s : ℝ) (hs : s ∈ sampleTimes) : 0 < J s := by
    rw [hJ]
    apply pow_pos
    have hfrac := fraction_mem M (α * τ) (sampleTimes_mem_unit hs) 0
    have hk := (mul_le_mul_of_nonneg_left (le_abs_self β) hτ.1.le).trans hsmall
    have hp := mul_le_mul_of_nonneg_left hk hfrac.1
    linarith [hfrac.2]
  have hhalf : (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) = (a + 1) / 2 := by ring
  have hpₘ : fraction M (α * τ) (1 / 2) 0 = a / (a + 1) := by
    rw [fraction, horizontal, scale_center, ha', hhalf]
    field_simp [show a + 1 ≠ 0 by linarith]
    ring
  have hJ₀ : J 0 = (1 - τ * β) ^ d := by simp [hJ]
  have hJ₁ : J 1 = 1 := by simp [hJ, fraction]
  have hJₘ : J (1 / 2) = (1 - τ * β * (a / (a + 1))) ^ d := by
    rw [hJ, hpₘ, mul_comm (a / (a + 1))]
  let u (s : ℝ) := c * ((1 - s) * exp (-2 * (α * τ)) + s) ^ 2 / J s
  have hu₀ : u 0 = c * exp (-4 * α * τ) / (1 - τ * β) ^ d := by
    dsimp only [u]
    rw [hJ₀, ha', ha4]
    simp only [sub_zero, one_mul, add_zero]
  have huₘ : u (1 / 2) = c * ((a + 1) / 2) ^ 2 / (1 - τ * β * (a / (a + 1))) ^ d := by
    dsimp only [u]
    rw [hJₘ, ha', hhalf]
  have hu₁ : u 1 = c := by simp [u, hJ₁]
  have hband (s : ℝ) (hs : s ∈ sampleTimes) : u s ∈ band := by
    simp only [sampleTimes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hu₀ ▸ hband₀
    · exact huₘ ▸ hbandₘ
    · exact hu₁ ▸ hcb
  have hterm (s : ℝ) : centerEnergyTerm e M (α * τ) c s = e (u s) * J s := rfl
  have hcneg : (1 / 2 : ℝ) * centerEnergyTerm e M (α * τ) c 0 + (1 / 2 : ℝ) * e c -
      centerEnergyTerm e M (α * τ) c (1 / 2) - lam / 8 * c * (exp (-2 * (α * τ)) - 1)^2 < 0 := by
    rw [hterm, hterm, hu₀, huₘ, hJ₀, hJₘ, ha']
    exact hexcess
  obtain ⟨z, rStar, hr, hπ, hinside⟩ := exists_center_test_ball hi
  exact nc_center_contradiction m hΩ z hr hπ hinside M hsymm hM (α * τ) c lam hc band
    hopen hpos hJpos hband E Φ hzero hfinite
    (fun q hq ↦ (hE1 q hq).continuousAt.continuousWithinAt) hagrees hcneg hw

end EVIPaper.Sec4
