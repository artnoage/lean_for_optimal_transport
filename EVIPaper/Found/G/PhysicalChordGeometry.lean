module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalConeInterpolation

/-! Author: codex. Coordinates of a Euclidean physical-cone chord in its symmetric sector. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Sec3

/-- The planar chord with endpoint angles symmetric about the positive real axis. -/
noncomputable def centeredChord (r₀ r₁ θ t : ℝ) : ℂ :=
  seg (polar (-(θ / 2)) r₀) (polar (θ / 2) r₁) t


/-- The real coordinate is the mean of the two radii times the half-angle cosine. -/
theorem centeredChord_re (r₀ r₁ θ t : ℝ) :
    (centeredChord r₀ r₁ θ t).re = ((1 - t) * r₀ + t * r₁) * Real.cos (θ / 2) := by
  simp only [centeredChord, seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re,
    Real.cos_neg]
  ring

/-- Imaginary coordinate of the chord in the symmetric frame. -/
theorem centeredChord_im (r₀ r₁ θ t : ℝ) :
    (centeredChord r₀ r₁ θ t).im = (t * r₁ - (1 - t) * r₀) * Real.sin (θ / 2) := by
  simp only [centeredChord, seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im,
    Real.sin_neg]
  ring

/-- The half-angle rotation puts the entire positive-radius chord in the right half-plane. -/
theorem centeredChord_re_pos {r₀ r₁ θ t : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hθ₀ : 0 ≤ θ) (hθπ : θ < Real.pi) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (centeredChord r₀ r₁ θ t).re := by
  rw [centeredChord_re]
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  apply mul_pos _ hc
  rcases ht.1.eq_or_lt with he | hp
  · simp [← he, hr₀]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr₀.le) (mul_pos hp hr₁)

/-- Endpoint radii at least m and half-angle at most D give the uniform radius floor. -/
theorem centeredChord_re_lower {m r₀ r₁ θ D t : ℝ} (hm : 0 ≤ m) (h₀ : m ≤ r₀) (h₁ : m ≤ r₁)
    (hθ : 0 ≤ θ) (hD : θ / 2 ≤ D) (hDπ : D < Real.pi / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    m * Real.cos D ≤ (centeredChord r₀ r₁ θ t).re := by
  rw [centeredChord_re]
  have hc : Real.cos D ≤ Real.cos (θ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hD
  have hp : 0 ≤ Real.cos (θ / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).le
  have hmean : m ≤ (1 - t) * r₀ + t * r₁ := calc
    m = (1 - t) * m + t * m := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left h₁ ht.1)
  exact (mul_le_mul_of_nonneg_left hc hm).trans (mul_le_mul_of_nonneg_right hmean hp)

/-- Cosine law written with one base-point selector, also valid for an apex observer. -/
theorem dist_sq_baseWithDefault {X : Type*} [MetricSpace X] (o : X) (p q : PhysicalCone X) :
    dist p q ^ 2 = radius p ^ 2 + radius q ^ 2 - 2 * radius p * radius q *
      Real.cos (min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi) := by
  rw [dist_eq_coneDist, coneDist_eq_angularDist o, angularDist_sq]

end EVIPaper.PhysicalCone
