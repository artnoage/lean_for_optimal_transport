module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ContactSandwich
import Mathlib.Tactic

/-! codex. Quantitative bounds for the common gradient of two functions on their
contact set, as in LMS23 Theorem 4.3(3). -/

@[expose] public section

namespace EVIPaper

open InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_le_of_quadratic_inner_bound {v : E} {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (h : ∀ w : E, 2 * ⟪v, w⟫_ℝ ≤ K * (d ^ 2 + ‖w‖ ^ 2)) : ‖v‖ ≤ K * d := by
  by_cases hv : v = 0
  · simpa only [hv, norm_zero] using mul_nonneg hK hd.le
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r := d / ‖v‖
  have hr : 0 ≤ r := div_nonneg hd.le hn.le
  have hrn : r * ‖v‖ = d := div_mul_cancel₀ _ hn.ne'
  have hw : ‖r • v‖ = d := by rw [norm_smul, Real.norm_of_nonneg hr, hrn]
  have hi : r * ‖v‖ ^ 2 = d * ‖v‖ := by
    calc
      _ = (r * ‖v‖) * ‖v‖ := by ring
      _ = d * ‖v‖ := by rw [hrn]
  have hdir := h (r • v)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw, hi] at hdir
  exact le_of_mul_le_mul_left (show d * ‖v‖ ≤ d * (K * d) by nlinarith only [hdir]) hd

section ContactSet

variable {upper lower : E → ℝ} {g : E → E} {S : Set E} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (horder : ∀ y, lower y ≤ upper y)
    (hcontact : ∀ x ∈ S, upper x = lower x)
    (hsand : ∀ x ∈ S, ContactSandwichAt upper lower A B x (g x))

include horder hcontact hsand in
private theorem contact_inner_bound {x y : E} (hx : x ∈ S) (hy : y ∈ S) (v : E) :
    2 * ⟪g x - g y, v⟫_ℝ ≤ max A B * (‖x - y‖ ^ 2 + ‖v‖ ^ 2) := by
  let C := max A B
  have cross {p q : E} (hp : p ∈ S) (hq : q ∈ S) (z : E) :
      upper p - upper q + ⟪g p, z - p⟫_ℝ - ⟪g q, z - q⟫_ℝ ≤
        C / 2 * (‖z - p‖ ^ 2 + ‖z - q‖ ^ 2) := by
    have h₁ := (hsand p hp z).2
    rw [← hcontact p hp] at h₁
    nlinarith only [h₁, (hsand q hq z).1, horder z,
      mul_nonneg (sub_nonneg.mpr (show B ≤ C from le_max_right _ _)) (sq_nonneg ‖z - p‖),
      mul_nonneg (sub_nonneg.mpr (show A ≤ C from le_max_left _ _)) (sq_nonneg ‖z - q‖)]
  -- Test on opposite sides of the midpoint so that subtracting the affine parts
  -- leaves just the pairing of the gradient difference with the chosen direction.
  let m := (1 / 2 : ℝ) • (x + y)
  let z := m + (1 / 2 : ℝ) • v
  let w := m - (1 / 2 : ℝ) • v
  have pairing : ⟪g x - g y, v⟫_ℝ =
      (⟪g x, z - x⟫_ℝ - ⟪g y, z - y⟫_ℝ) + (⟪g y, w - y⟫_ℝ - ⟪g x, w - x⟫_ℝ) := by
    rw [show v = z - w by dsimp [z, w]; module]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have radius : ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 = (‖x - y‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    rw [show z - x = (1 / 2 : ℝ) • (v - (x - y)) by dsimp [z, m]; module,
      show z - y = (1 / 2 : ℝ) • (v + (x - y)) by dsimp [z, m]; module,
      norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    nlinarith only [parallelogram_law_with_norm ℝ v (x - y)]
  have h₁ := cross hx hy z
  have h₂ := cross hy hx w
  have reflected : ‖w - y‖ ^ 2 + ‖w - x‖ ^ 2 = ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 := by
    rw [show w - y = -(z - x) by dsimp [w, z, m]; module,
      show w - x = -(z - y) by dsimp [w, z, m]; module, norm_neg, norm_neg]
  rw [reflected] at h₂
  rw [radius] at h₁ h₂
  change 2 * ⟪g x - g y, v⟫_ℝ ≤ C * (‖x - y‖ ^ 2 + ‖v‖ ^ 2)
  linarith only [h₁, h₂, pairing]

include hA horder hcontact hsand in
/-- With quadratic support constants `A` and `B`, the common gradient on the contact
set is Lipschitz with constant `max A B`. -/
theorem lipschitzOnWith_contact_gradient_max :
    LipschitzOnWith (Real.toNNReal (max A B)) g S := by
  have hC : 0 ≤ max A B := hA.trans (le_max_left _ _)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC]
  obtain rfl | hxy := eq_or_ne x y
  · simp
  exact norm_le_of_quadratic_inner_bound hC (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    (contact_inner_bound horder hcontact hsand hx hy)

include hA hB horder hcontact hsand in
/-- The bound `2 (A + B)` stated in LMS23 Theorem 4.3(3). -/
theorem lipschitzOnWith_contact_gradient :
    LipschitzOnWith (Real.toNNReal (2 * (A + B))) g S := by
  apply (lipschitzOnWith_contact_gradient_max hA horder hcontact hsand).weaken
  exact Real.toNNReal_mono (max_le (by linarith only [hA, hB]) (by linarith only [hA, hB]))

end ContactSet

/-- At a contact point, either global Lipschitz constant bounds the common gradient norm. -/
theorem norm_common_gradient_le_min [CompleteSpace E] {upper lower : E → ℝ} {p x : E}
    {K L : ℝ≥0} (hu : LipschitzWith K upper) (hl : LipschitzWith L lower)
    (hgu : HasGradientAt upper p x) (hgl : HasGradientAt lower p x) :
    ‖p‖ ≤ min (K : ℝ) (L : ℝ) := by
  have bound {f : E → ℝ} {k : ℝ≥0} (hf : LipschitzWith k f) (hg : HasGradientAt f p x) :
      ‖p‖ ≤ (k : ℝ) := by
    have h := norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hf
    simpa only [hg.hasFDerivAt.fderiv, (InnerProductSpace.toDual ℝ E).norm_map] using h
  exact le_min (bound hu hgu) (bound hl hgl)

end EVIPaper
