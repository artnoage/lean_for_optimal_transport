module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordRay
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-! Author: codex. Projective concavity on a unit chord from the concavity of
its two sine coefficients. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Real Set

private theorem sine_coefficient_bound {L x y a b : ℝ} (hL : 0 < L) (hπ : L < π)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (sin (x * L) / sin L) + b * (sin (y * L) / sin L) ≤
      sin ((a * x + b * y) * L) / sin L := by
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * L ∈ Icc 0 π :=
    ⟨mul_nonneg ht.1 hL.le, (mul_le_of_le_one_left hL.le ht.2).trans hπ.le⟩
  have hj := strictConcaveOn_sin_Icc.concaveOn.2 (hmem x hx) (hmem y hy) ha hb hab
  simp only [smul_eq_mul] at hj
  rw [add_mul, mul_assoc, mul_assoc]
  calc
    _ = (a * sin (x * L) + b * sin (y * L)) / sin L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hj (sin_pos_of_pos_of_lt_pi hL hπ).le

/-- Any deficits in the two affine coordinates can be placed at the endpoints.
Four-point Jensen then gives the lower bound from the original two points. -/
private theorem weighted_endpoints {H : ℝ → ℝ} (hH : ConcaveOn ℝ (Icc 0 1) H)
    (h₀ : 0 ≤ H 0) (h₁ : 0 ≤ H 1) {x y z a b : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : a * (1 - x) + b * (1 - y) ≤ 1 - z) (hright : a * x + b * y ≤ z) :
    a * H x + b * H y ≤ H z := by
  let d := (1 - z) - (a * (1 - x) + b * (1 - y))
  let e := z - (a * x + b * y)
  have hd : 0 ≤ d := sub_nonneg.mpr hleft
  have he : 0 ≤ e := sub_nonneg.mpr hright
  let W : Fin 4 → ℝ := ![a, b, d, e]
  let P : Fin 4 → ℝ := ![x, y, 0, 1]
  have hw (i : Fin 4) : 0 ≤ W i := by
    fin_cases i <;> first | exact ha | exact hb | exact hd | exact he
  have hp (i : Fin 4) : P i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> first | exact hx | exact hy | exact ⟨le_rfl, zero_le_one⟩ | exact ⟨zero_le_one, le_rfl⟩
  have hsum : ∑ i, W i = 1 := by simp [W, d, e, Fin.sum_univ_succ]; ring
  have hmom : ∑ i, W i • P i = z := by simp [W, P, e, Fin.sum_univ_succ, smul_eq_mul]; ring
  have hj := hH.le_map_sum (fun i _ ↦ hw i) hsum (fun i _ ↦ hp i)
  rw [hmom] at hj
  simp [W, P, Fin.sum_univ_succ, smul_eq_mul] at hj
  linarith only [hj, mul_nonneg hd h₀, mul_nonneg he h₁]

/-- A nonnegative concave function of the affine chord parameter, divided by the chord
radius, is concave in angular time throughout the closed interval. -/
theorem concaveOn_perspective {L : ℝ} (hL : 0 < L) (hπ : L < π) {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Icc (0 : ℝ) 1) H) (hH₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H t) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ H (parameter L t) / radius L t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a * x + b * y
  have hz : z ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1 : Convex ℝ (Icc (0 : ℝ) 1)) hx hy ha hb hab
  have hcompl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hright := sine_coefficient_bound hL hπ hx hy ha hb hab
  have hleft := sine_coefficient_bound hL hπ (hcompl x hx) (hcompl y hy) ha hb hab
  rw [show a * (1 - x) + b * (1 - y) = 1 - z by dsimp [z]; linear_combination hab] at hleft
  rw [← parameter_div_radius hL hπ hx, ← parameter_div_radius hL hπ hy,
    ← parameter_div_radius hL hπ hz] at hright
  rw [← one_sub_parameter_div_radius hL hπ hx, ← one_sub_parameter_div_radius hL hπ hy,
    ← one_sub_parameter_div_radius hL hπ hz] at hleft
  let A := a / radius L x * radius L z
  let B := b / radius L y * radius L z
  have hR := radius_pos hL.le hπ hz
  have hA : 0 ≤ A := mul_nonneg (div_nonneg ha (radius_pos hL.le hπ hx).le) hR.le
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hb (radius_pos hL.le hπ hy).le) hR.le
  have rescale (X Y Z : ℝ) (hi : a * (X / radius L x) + b * (Y / radius L y) ≤ Z / radius L z) :
      A * X + B * Y ≤ Z := by
    calc
      _ = (a * (X / radius L x) + b * (Y / radius L y)) * radius L z := by dsimp [A, B]; ring
      _ ≤ _ := (le_div_iff₀ hR).mp hi
  have hj := weighted_endpoints hH (hH₀ 0 ⟨le_rfl, zero_le_one⟩) (hH₀ 1 ⟨zero_le_one, le_rfl⟩)
    (parameter_mem hL hπ hx) (parameter_mem hL hπ hy) hA hB
    (rescale _ _ _ hleft) (rescale _ _ _ hright)
  change a * (H (parameter L x) / radius L x) + b * (H (parameter L y) / radius L y) ≤
    H (parameter L z) / radius L z
  apply (le_div_iff₀ hR).mpr
  calc
    _ = A * H (parameter L x) + B * H (parameter L y) := by dsimp [A, B]; ring
    _ ≤ _ := hj

end EVIPaper.UnitChord
