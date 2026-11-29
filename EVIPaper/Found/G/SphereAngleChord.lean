module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.SphereAngleComparison
public import EVIPaper.Found.G.UnitChordObserverProfile
import Mathlib.Tactic

/-! codex. Exact comparison products for unit-radius chord lifts, at the forward
angular parameter. The source and target products are the actual Sec5.Theta. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Sec2 Sec3 Sec5 UnitChord Real Set Filter
open scoped Topology

theorem radius_mul_cos {L s : ℝ} (hL : 0 < L) (hπ : L < π) (hs : s ∈ Icc 0 1) :
    radius L s * cos (s * L) = 1 - parameter L s * (1 - cos L) := by
  have h := congrArg Complex.re (seg_parameter_eq_polar hL hπ hs)
  simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re, cos_zero,
    one_mul, mul_one] at h
  linarith only [h]

theorem radius_mul_sin {L s : ℝ} (hL : 0 < L) (hπ : L < π) (hs : s ∈ Icc 0 1) :
    radius L s * sin (s * L) = parameter L s * sin L := by
  have h := congrArg Complex.im (seg_parameter_eq_polar hL hπ hs)
  simpa only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im, sin_zero,
    one_mul, mul_zero, zero_add] using h.symm

theorem parameter_pos {L s : ℝ} (hL : 0 < L) (hπ : L < π) (hs : s ∈ Ioc 0 1) :
    0 < parameter L s := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ha : 0 < s * L := mul_pos hs.1 hL
  have haπ : s * L < π := (mul_le_of_le_one_left hL.le hs.2).trans_lt hπ
  have hr := radius_pos hL.le hπ hs'
  have h : 0 < parameter L s / radius L s := by
    rw [parameter_div_radius hL hπ hs']
    exact div_pos (sin_pos_of_pos_of_lt_pi ha haπ) (sin_pos_of_pos_of_lt_pi hL hπ)
  simpa only [zero_mul] using (lt_div_iff₀ hr).mp h

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- Exact cone comparison product at the angular parameters, before comparison
with the Euclidean base product. -/
theorem theta_lift_parameter_eq (K : MetricCone P C) {γ η : ℝ → P}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (hL : 0 < dist (γ 0) (γ 1)) (hM : 0 < dist (η 0) (η 1))
    (hLπ : dist (γ 0) (γ 1) < π) (hMπ : dist (η 0) (η 1) < π)
    {s t : ℝ} (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) :
    let L := dist (γ 0) (γ 1)
    let M := dist (η 0) (η 1)
    Theta (lift K γ 1) (lift K η 1) (parameter L s) (parameter M t) =
      (1 - cos L) * (1 - cos M) + sin L * sin M *
        ((cos (dist (γ s) (η t)) - cos (s * L) * cos (t * M)) /
          (sin (s * L) * sin (t * M))) := by
  intro L M
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hps := parameter_pos hL hLπ hs
  have hpt := parameter_pos hM hMπ ht
  have has := sin_pos_of_pos_of_lt_pi (mul_pos hs.1 hL)
    ((mul_le_of_le_one_left hL.le hs.2).trans_lt hLπ)
  have hat := sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hM)
    ((mul_le_of_le_one_left hM.le ht.2).trans_lt hMπ)
  have hcs : 1 - radius L s * cos (s * L) = parameter L s * (1 - cos L) := by
    linarith only [radius_mul_cos hL hLπ hs']
  have hct : 1 - radius M t * cos (t * M) = parameter M t * (1 - cos M) := by
    linarith only [radius_mul_cos hM hMπ ht']
  have hrs : radius L s / parameter L s = sin L / sin (s * L) :=
    (div_eq_div_iff hps.ne' has.ne').mpr (by simpa only [mul_comm] using radius_mul_sin hL hLπ hs')
  have hrt : radius M t / parameter M t = sin M / sin (t * M) :=
    (div_eq_div_iff hpt.ne' hat.ne').mpr (by simpa only [mul_comm] using radius_mul_sin hM hMπ ht')
  have hγ0 := (isGeodesicBetween_lift_equal K hγ hL hLπ zero_lt_one).2.1
  have hη0 := (isGeodesicBetween_lift_equal K hη hM hMπ zero_lt_one).2.1
  rw [Theta, hγ0, hη0, lift_parameter K hL hLπ hs', lift_parameter K hM hMπ ht',
    K.dist_sq _ _ _ _ zero_le_one (radius_pos hL.le hLπ hs').le,
    K.dist_sq _ _ _ _ zero_le_one (radius_pos hM.le hMπ ht').le,
    K.dist_sq _ _ _ _ (radius_pos hL.le hLπ hs').le (radius_pos hM.le hMπ ht').le,
    hγ.dist_zero_left hs', hη.dist_zero_left ht']
  change (1 ^ 2 + radius L s ^ 2 - 2 * 1 * radius L s * cos (s * L) +
    (1 ^ 2 + radius M t ^ 2 - 2 * 1 * radius M t * cos (t * M)) -
    (radius L s ^ 2 + radius M t ^ 2 - 2 * radius L s * radius M t *
      cos (dist (γ s) (η t)))) / (2 * parameter L s * parameter M t) = _
  calc
    _ = (1 - radius L s * cos (s * L)) * (1 - radius M t * cos (t * M)) /
          (parameter L s * parameter M t) +
        (radius L s / parameter L s) * (radius M t / parameter M t) *
          (cos (dist (γ s) (η t)) - cos (s * L) * cos (t * M)) := by
      field_simp
      ring
    _ = _ := by
      rw [hcs, hct, hrs, hrt]
      field_simp [show parameter L s ≠ 0 from hps.ne', show parameter M t ≠ 0 from hpt.ne']

/-- The exact comparison inequality for the actual Θ products. No independent
limit of either parameter is used. -/
theorem theta_lift_parameter_le (K : MetricCone P C) {γ η : ℝ → P}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    (hL : 0 < dist (γ 0) (γ 1)) (hM : 0 < dist (η 0) (η 1))
    (hπ : dist (γ 0) (γ 1) + dist (η 0) (η 1) < π)
    {s t : ℝ} (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) :
    let L := dist (γ 0) (γ 1)
    let M := dist (η 0) (η 1)
    Theta (lift K γ 1) (lift K η 1) (parameter L s) (parameter M t) ≤
      (1 - cos L) * (1 - cos M) + sin L * sin M / (L * M) * Theta γ η s t := by
  intro L M
  have hLπ : L < π := by dsimp [L]; linarith only [hπ, hM]
  have hMπ : M < π := by dsimp [M]; linarith only [hπ, hL]
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have ha : 0 < s * L := mul_pos hs.1 hL
  have hb : 0 < t * M := mul_pos ht.1 hM
  have haL : s * L ≤ L := mul_le_of_le_one_left hL.le hs.2
  have hbM : t * M ≤ M := mul_le_of_le_one_left hM.le ht.2
  have hap : s * L + t * M < π := by linarith only [haL, hbM, hπ]
  have hlo : |s * L - t * M| ≤ dist (γ s) (η t) := by
    have h := abs_dist_sub_le (γ s) (η t) (γ 0)
    have he : dist (η t) (γ 0) = t * M := by rw [h0, dist_comm, hη.dist_zero_left ht']
    simpa only [he, dist_comm (γ s) (γ 0), hγ.dist_zero_left hs'] using h
  have hhi : dist (γ s) (η t) ≤ s * L + t * M := by
    have h := dist_triangle (γ s) (γ 0) (η t)
    have he : dist (γ 0) (η t) = t * M := by rw [h0, hη.dist_zero_left ht']
    simpa only [he, dist_comm (γ s) (γ 0), hγ.dist_zero_left hs'] using h
  have hc := sphericalCosine_le_euclideanCosine ha hb hap hlo hhi
  have hmul := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (sin_pos_of_pos_of_lt_pi hL hLπ).le
      (sin_pos_of_pos_of_lt_pi hM hMπ).le)
  rw [theta_lift_parameter_eq K hγ hη hL hM hLπ hMπ hs ht]
  refine add_le_add le_rfl (hmul.trans_eq ?_)
  rw [Theta, hγ.dist_zero_left hs', hη.dist_zero_left ht']
  field_simp
  ring

end EVIPaper.SphereAngle
