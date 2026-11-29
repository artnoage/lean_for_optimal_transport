/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Author: codex. The normed-square example in G1. The definitions and upper bound
are those of the original observer certificate. The final theorems force the midpoint
and prove that the existential semiconcavity constant 3 is sharp. -/

namespace G1ObserverAudit

abbrev Point := ℝ × ℝ

def euclideanSq (v : Point) : ℝ := v.1 ^ 2 + v.2 ^ 2

def energy (v u : Point) : ℝ :=
  2 * (max (u.1 ^ 2) (u.2 ^ 2) + (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2)

noncomputable def F (v : Point) : ℝ := sInf (Set.range (energy v))

private theorem le_F (v : Point) (b : ℝ) (h : ∀ u, b ≤ energy v u) :
    b ≤ F v :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact h u)

private theorem F_le (v u : Point) : F v ≤ energy v u := by
  apply csInf_le _ (Set.mem_range_self u)
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  unfold energy
  have hm : 0 ≤ max (w.1 ^ 2) (w.2 ^ 2) :=
    le_trans (sq_nonneg _) (le_max_left _ _)
  positivity

theorem euclidean_lower (v : Point) : 2 * euclideanSq v ≤ 3 * F v := by
  have h := le_F v ((2 / 3) * euclideanSq v) (by
    intro u
    unfold euclideanSq energy
    nlinarith only [le_max_left (u.1 ^ 2) (u.2 ^ 2),
      le_max_right (u.1 ^ 2) (u.2 ^ 2), sq_nonneg (3 * u.1 - 2 * v.1),
      sq_nonneg (3 * u.2 - 2 * v.2)])
  linarith

def segment (v w : Point) (t : ℝ) : Point :=
  ((1 - t) * v.1 + t * w.1, (1 - t) * v.2 + t * w.2)

def delta (v w : Point) : Point := (w.1 - v.1, w.2 - v.2)

theorem affine_comparison (v w : Point) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * F v + t * F w - 3 * F (delta v w) * t * (1 - t) ≤
      F (segment v w t) := by
  apply le_F
  intro u
  have a := mul_le_mul_of_nonneg_left (F_le v u) (sub_nonneg.mpr ht₁)
  have b := mul_le_mul_of_nonneg_left (F_le w u) ht₀
  have c := mul_le_mul_of_nonneg_right (euclidean_lower (delta v w))
    (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))
  unfold euclideanSq delta at c
  unfold energy at a b ⊢
  unfold segment delta
  dsimp only at c ⊢
  linarith only [a, b, c]

theorem flat_horizontal (x y : ℝ) (h : y ^ 2 ≤ (x / 2) ^ 2) :
    F (x, y) = x ^ 2 := by
  apply le_antisymm
  · calc F (x, y) ≤ energy (x, y) (x / 2, y) := F_le _ _
         _ = x ^ 2 := by change 2 * (max ((x / 2) ^ 2) (y ^ 2) + _ + _) = _; rw [max_eq_left h]; ring
  · apply le_F
    rintro ⟨a, b⟩
    unfold energy
    dsimp only
    nlinarith only [le_max_left (a ^ 2) (b ^ 2), sq_nonneg (x - 2*a),
      sq_nonneg (y - b)]

theorem flat_vertical (x y : ℝ) (h : x ^ 2 ≤ (y / 2) ^ 2) :
    F (x, y) = y ^ 2 := by
  apply le_antisymm
  · calc F (x, y) ≤ energy (x, y) (x, y / 2) := F_le _ _
         _ = y ^ 2 := by change 2 * (max (x ^ 2) ((y / 2) ^ 2) + _ + _) = _; rw [max_eq_right h]; ring
  · apply le_F
    rintro ⟨a, b⟩
    unfold energy
    dsimp only
    nlinarith only [le_max_right (a ^ 2) (b ^ 2), sq_nonneg (y - 2*b),
      sq_nonneg (x - a)]

#print axioms affine_comparison

/-- Closed-form value on either diagonal of the normed square. -/
theorem diagonal_value {x y : ℝ} (he : y ^ 2 = x ^ 2) :
    F (x, y) = 4 / 3 * x ^ 2 := by
  apply le_antisymm
  · calc
      _ ≤ energy (x, y) (2 * x / 3, 2 * y / 3) := F_le _ _
      _ = _ := by
        change 2 * (max ((2 * x / 3) ^ 2) ((2 * y / 3) ^ 2) + _ + _) = _
        rw [max_eq_left (by nlinarith only [he])]
        dsimp
        nlinarith only [he]
  · have h := euclidean_lower (x, y)
    unfold euclideanSq at h
    dsimp only at h
    linarith

/-- A midpoint between the chosen endpoints must be their Euclidean midpoint.
The two inequalities hold for every metric midpoint because F is squared distance. -/
theorem forced_midpoint {c : ℝ} {m : Point}
    (hleft : F (delta (2*c, -4*c) m) ≤ 4 / 3 * c ^ 2)
    (hright : F (delta m (4*c, -2*c)) ≤ 4 / 3 * c ^ 2) :
    m = (3*c, -3*c) := by
  obtain ⟨x, y⟩ := m
  have h₀ := euclidean_lower (delta (2*c, -4*c) (x, y))
  have h₁ := euclidean_lower (delta (x, y) (4*c, -2*c))
  have hsum : (x - 3*c) ^ 2 + (y + 3*c) ^ 2 ≤ 0 := by
    unfold euclideanSq delta at h₀ h₁
    dsimp only at h₀ h₁
    unfold delta at hleft hright
    dsimp only at hleft hright
    nlinarith only [h₀, h₁, hleft, hright]
  have hx : (x - 3*c)^2 = 0 := by linarith [sq_nonneg (x - 3*c), sq_nonneg (y + 3*c)]
  have hy : (y + 3*c)^2 = 0 := by linarith [sq_nonneg (x - 3*c), sq_nonneg (y + 3*c)]
  have hx' := sq_eq_zero_iff.mp hx
  have hy' := sq_eq_zero_iff.mp hy
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

/-- For these endpoints every metric midpoint forces K ≥ 3 in the Jensen comparison.
The origin is the observer and c can be made arbitrarily small. -/
theorem sharp_at_every_midpoint {c K : ℝ} (hc : 0 < c) {m : Point}
    (hleft : F (delta (2*c, -4*c) m) ≤ F (delta (2*c, -4*c) (4*c, -2*c)) / 4)
    (hright : F (delta m (4*c, -2*c)) ≤ F (delta (2*c, -4*c) (4*c, -2*c)) / 4)
    (hJ : (F (2*c, -4*c) + F (4*c, -2*c)) / 2 ≤
      F m + K * F (delta (2*c, -4*c) (4*c, -2*c)) / 4) :
    3 ≤ K := by
  have hd : F (delta (2*c, -4*c) (4*c, -2*c)) = 16 / 3 * c ^ 2 := by
    unfold delta
    dsimp only
    rw [diagonal_value (by ring)]
    ring
  rw [hd] at hleft hright hJ
  have hm := forced_midpoint (c := c) (m := m) (by linarith only [hleft]) (by linarith only [hright])
  rw [hm, flat_vertical _ _ (by nlinarith only [sq_nonneg c]),
    flat_horizontal _ _ (by nlinarith only [sq_nonneg c]), diagonal_value (by ring)] at hJ
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hc) : (3 : ℝ) ≤ K)
  nlinarith only [hJ]

#print axioms diagonal_value
#print axioms forced_midpoint
#print axioms sharp_at_every_midpoint

end G1ObserverAudit
