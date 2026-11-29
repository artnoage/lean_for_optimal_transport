module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxBounds
import Mathlib.Tactic

/-! Cone admissibility and the product characterization of Hopf–Lax optimality.
Author: codex. -/

@[expose] public section

namespace EVIPaper

private theorem hopfLaxKernel_slack {t a : ℝ} (ht : 0 < t) (hd : 0 < 1 + 2 * t * a)
    (v k : ℝ) :
    (1 / (2 * t) * (1 - k ^ 2 / (1 + 2 * t * a)) - v) * (2 * t * (1 + 2 * t * a)) =
      (1 - 2 * t * v) * (1 + 2 * t * a) - k ^ 2 := by
  field_simp [ht.ne', hd.ne']
  ring

/-- On a regular ray, lower bounds on the kernel are equivalent to product inequalities. -/
theorem le_hopfLaxKernel_coe_iff {t a : ℝ} (ht : 0 < t) (hd : 0 < 1 + 2 * t * a)
    (v k : ℝ) :
    (v : EReal) ≤ hopfLaxKernel t k (a : EReal) ↔ k ^ 2 ≤ (1 - 2 * t * v) * (1 + 2 * t * a) := by
  rw [hopfLaxKernel_regular hd, EReal.coe_le_coe_iff, ← sub_nonneg, ← sub_nonneg (b := k ^ 2),
    ← hopfLaxKernel_slack ht hd v k, mul_nonneg_iff_of_pos_right (by positivity)]

/-- Equality on a regular ray is equivalent to equality in the product bound. -/
theorem hopfLaxKernel_coe_eq_iff {t a : ℝ} (ht : 0 < t) (hd : 0 < 1 + 2 * t * a)
    (v k : ℝ) :
    hopfLaxKernel t k (a : EReal) = (v : EReal) ↔ (1 - 2 * t * v) * (1 + 2 * t * a) = k ^ 2 := by
  have hp : 2 * t * (1 + 2 * t * a) ≠ 0 := (mul_pos (by positivity) hd).ne'
  rw [hopfLaxKernel_regular hd, EReal.coe_eq_coe_iff, ← sub_eq_zero, ← sub_eq_zero (b := k ^ 2),
    ← hopfLaxKernel_slack ht hd v k, mul_eq_zero, or_iff_left hp]

variable {X : Type*} [PseudoMetricSpace X]

/-- The one-step product bound and its equality criterion at a finite source value. -/
theorem forwardHopfLax_product_of_coe {t : ℝ} (ht : 0 < t) {u : X → EReal}
    {x y : X} {a v : ℝ} (hv : forwardHopfLax t u x = (v : EReal)) (ha : u y = (a : EReal))
    (hd : 0 < 1 + 2 * t * a) :
    hopfLaxCos (dist x y) ^ 2 ≤ (1 - 2 * t * v) * (1 + 2 * t * a) ∧
      ((1 - 2 * t * v) * (1 + 2 * t * a) = hopfLaxCos (dist x y) ^ 2 ↔
        y ∈ forwardHopfLaxArgmin t u x) := by
  have hle := forwardHopfLax_le_kernel ht u x y
  rw [hv, ha] at hle
  refine ⟨(le_hopfLaxKernel_coe_iff ht hd _ _).mp hle, ?_⟩
  rw [mem_forwardHopfLaxArgmin_of_pos ht]
  rw [ha, hv, hopfLaxKernel_coe_eq_iff ht hd]

private theorem real_cone_inequality {A D k : ℝ} (hD : 0 < D) (h : k ^ 2 ≤ A * D)
    (r r' : ℝ) : 2 * r * r' * k ≤ A * r ^ 2 + D * r' ^ 2 := by
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hD).mp
  nlinarith only [sq_nonneg (D * r' - k * r), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg r)]

private theorem ereal_source_factor_coe (t a : ℝ) :
    1 + ((2 * t : ℝ) : EReal) * (a : EReal) = ((1 + 2 * t * a : ℝ) : EReal) := by
  simp only [EReal.coe_add, EReal.coe_mul, EReal.coe_one]

private theorem ereal_source_factor_top {t : ℝ} (ht : 0 < t) :
    1 + ((2 * t : ℝ) : EReal) * ⊤ = ⊤ := by
  rw [EReal.coe_mul_top_of_pos (by positivity)]
  exact EReal.coe_add_top 1

/-- The extended cone inequality at a finite forward value. A top source and zero
source radius yield a zero source contribution in extended-real arithmetic. -/
theorem forwardHopfLax_cone_inequality_of_coe {t : ℝ} (ht : 0 < t) {u : X → EReal}
    {x y : X} {v : ℝ} (hv : forwardHopfLax t u x = (v : EReal)) (ha : u y ≠ ⊥)
    (hd : 0 < 1 + 2 * t * (u y).toReal) (r r' : ℝ) :
    ((2 * r * r' * hopfLaxCos (dist x y) : ℝ) : EReal) ≤
      (((1 - 2 * t * v) * r ^ 2 : ℝ) : EReal) +
        (1 + ((2 * t : ℝ) : EReal) * u y) * ((r' ^ 2 : ℝ) : EReal) := by
  by_cases htop : u y = ⊤
  · rw [htop, ereal_source_factor_top ht]
    by_cases hz : r' = 0
    · have hcap := forwardHopfLax_le_cap ht u x
      rw [hv, EReal.coe_le_coe_iff] at hcap
      have hA : 0 ≤ 1 - 2 * t * v := by
        linarith only [(le_div_iff₀ (by positivity : 0 < 2 * t)).mp hcap]
      simpa only [hz, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), EReal.coe_zero,
        add_zero] using EReal.coe_nonneg.mpr (mul_nonneg hA (sq_nonneg r))
    · rw [EReal.top_mul_coe_of_pos (sq_pos_of_ne_zero hz), EReal.coe_add_top]
      exact le_top
  · let a := (u y).toReal
    have hreal : u y = (a : EReal) := (EReal.coe_toReal htop ha).symm
    have hprod := (forwardHopfLax_product_of_coe ht hv hreal hd).1
    rw [hreal, ereal_source_factor_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact real_cone_inequality hd hprod r r'

/-- Under a strict cap gap, the extended product also handles a top source value.
In that case its value is top and the source point cannot attain the infimum. -/
theorem forwardHopfLax_extended_product_of_lt_cap {t : ℝ} (ht : 0 < t) {u : X → EReal}
    {x y : X} {v : ℝ} (hv : forwardHopfLax t u x = (v : EReal)) (ha : u y ≠ ⊥)
    (hd : 0 < 1 + 2 * t * (u y).toReal) (hcap : v < 1 / (2 * t)) :
    let A : EReal := ((1 - 2 * t * v : ℝ) : EReal)
    let D : EReal := 1 + ((2 * t : ℝ) : EReal) * u y
    let K : EReal := ((hopfLaxCos (dist x y) ^ 2 : ℝ) : EReal)
    K ≤ A * D ∧ (A * D = K ↔ y ∈ forwardHopfLaxArgmin t u x) := by
  dsimp only
  by_cases htop : u y = ⊤
  · have hA : 0 < 1 - 2 * t * v := by
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * t)).mp hcap]
    have hnot : y ∉ forwardHopfLaxArgmin t u x := by
      rw [mem_forwardHopfLaxArgmin_of_pos ht]
      rw [htop, hopfLaxKernel_top, hv, EReal.coe_eq_coe_iff]
      exact hcap.ne'
    rw [htop, ereal_source_factor_top ht, EReal.coe_mul_top_of_pos hA]
    exact ⟨le_top, ⟨fun heq ↦ ((EReal.coe_ne_top _) heq.symm).elim,
      fun h ↦ (hnot h).elim⟩⟩
  · let a := (u y).toReal
    have hreal : u y = (a : EReal) := (EReal.coe_toReal htop ha).symm
    have hprod := forwardHopfLax_product_of_coe ht hv hreal hd
    rw [hreal, ereal_source_factor_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      EReal.coe_eq_coe_iff]
    exact hprod

/-- The finite-source product bound and equality criterion at every interior time. -/
theorem forwardHopfLax_product {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x y : X) (hy : u y ≠ ⊤) :
    let v := (forwardHopfLax t u x).toReal
    let a := (u y).toReal
    hopfLaxCos (dist x y) ^ 2 ≤ (1 - 2 * t * v) * (1 + 2 * t * a) ∧
      ((1 - 2 * t * v) * (1 + 2 * t * a) = hopfLaxCos (dist x y) ^ 2 ↔
        y ∈ forwardHopfLaxArgmin t u x) := by
  obtain ⟨hv₁, hv₂⟩ := forwardHopfLax_ne_top_and_ne_bot ht ht' hu x
  obtain ⟨hy₂, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
  exact forwardHopfLax_product_of_coe ht (EReal.coe_toReal hv₁ hv₂).symm
    (EReal.coe_toReal hy hy₂).symm hd

/-- The interior cone inequality for all radii and admissible extended-real data. -/
theorem forwardHopfLax_cone_inequality {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x y : X) (r r' : ℝ) :
    ((2 * r * r' * hopfLaxCos (dist x y) : ℝ) : EReal) ≤
      (((1 - 2 * t * (forwardHopfLax t u x).toReal) * r ^ 2 : ℝ) : EReal) +
        (1 + ((2 * t : ℝ) : EReal) * u y) * ((r' ^ 2 : ℝ) : EReal) := by
  obtain ⟨hv₁, hv₂⟩ := forwardHopfLax_ne_top_and_ne_bot ht ht' hu x
  obtain ⟨hy₂, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
  exact forwardHopfLax_cone_inequality_of_coe ht (EReal.coe_toReal hv₁ hv₂).symm hy₂ hd r r'

/-- Below the cap, product equality characterizes minimizers for every source point,
including points where the initial data are infinite. -/
theorem forwardHopfLax_extended_product {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x y : X)
    (hgap : forwardHopfLax t u x < ((1 / (2 * t) : ℝ) : EReal)) :
    let A : EReal := ((1 - 2 * t * (forwardHopfLax t u x).toReal : ℝ) : EReal)
    let D : EReal := 1 + ((2 * t : ℝ) : EReal) * u y
    let K : EReal := ((hopfLaxCos (dist x y) ^ 2 : ℝ) : EReal)
    K ≤ A * D ∧ (A * D = K ↔ y ∈ forwardHopfLaxArgmin t u x) := by
  obtain ⟨hv₁, hv₂⟩ := forwardHopfLax_ne_top_and_ne_bot ht ht' hu x
  obtain ⟨hy₂, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
  have hv := EReal.coe_toReal hv₁ hv₂
  apply forwardHopfLax_extended_product_of_lt_cap ht hv.symm hy₂ hd
  exact EReal.coe_lt_coe_iff.mp (hv.trans_lt hgap)

end EVIPaper
