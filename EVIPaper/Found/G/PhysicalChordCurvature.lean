module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Author: codex. The squared-distance curvature bound from the polar equations
of an affine chord and the second derivative of the cosine along its base line. -/

@[expose] public section

namespace EVIPaper.PhysicalChord

open Set

/-- Ordinary first and second derivative witnesses for the corrected half-cost.
They also identify a nonpositive upper bound for its second derivative. -/
theorem polar_cost_profile (r θ v q k k₁ k₂ : ℝ → ℝ) {a M R speedSq : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ r t)
    (hpolar : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt r (v t) t ∧ HasDerivAt θ (q t) t ∧
      HasDerivAt v (r t * q t ^ 2) t ∧ HasDerivAt q (-2 * v t * q t / r t) t ∧
      v t ^ 2 + r t ^ 2 * q t ^ 2 = speedSq)
    (hk₁ : ∀ s, HasDerivAt k (k₁ s) s) (hk₂ : ∀ s, HasDerivAt k₁ (k₂ s) s)
    (hk : ∀ s, -2 ≤ k₂ s + k s) :
    let f := fun t ↦
      (r t ^ 2 + R ^ 2 - 2 * R * (r t * k (θ t))) / 2 -
        ((1 + 2 * M / a) / 2 * speedSq) * t ^ 2
    ∃ f₁ f₂ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, f₂ t ≤ 0 := by
  let K := 1 + 2 * M / a
  let f := fun t ↦ (r t ^ 2 + R ^ 2 - 2 * R * (r t * k (θ t))) / 2 -
    (K / 2 * speedSq) * t ^ 2
  let f₁ := fun t ↦ r t * v t - R * (v t * k (θ t) + r t * k₁ (θ t) * q t) -
    (K * speedSq) * t
  let f₂ := fun t ↦ speedSq - R * (r t * q t ^ 2) * (k₂ (θ t) + k (θ t)) - K * speedSq
  have hd₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f₁ t) t := by
    obtain ⟨hr, hθ, _, _, _⟩ := hpolar t ht
    have hp := (hk₁ (θ t)).comp t hθ
    have hrad := (((hr.pow 2).add_const (R ^ 2)).sub ((hr.mul hp).const_mul (2 * R))).div_const 2
    convert hrad.sub (((hasDerivAt_id t).pow 2).const_mul (K / 2 * speedSq)) using 1
    · funext y
      rfl
    · dsimp [f₁, Function.comp_def]
      ring
  have hd₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    obtain ⟨hr, hθ, hv, hq, hspeed⟩ := hpolar t ht
    have hp := (hk₁ (θ t)).comp t hθ
    have hp' := (hk₂ (θ t)).comp t hθ
    have hmul := (hv.mul hp).add ((hr.mul hp').mul hq)
    have hne := (ha.trans_le (hfloor t ht)).ne'
    convert ((hr.mul hv).sub (hmul.const_mul R)).sub ((hasDerivAt_id t).const_mul (K * speedSq))
      using 1
    · funext y
      rfl
    · dsimp [f₂, Function.comp_def]
      rw [← hspeed]
      field_simp [hne]
      ring
  have hnonpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f₂ t ≤ 0 := by
    obtain ⟨_, _, _, _, hspeed⟩ := hpolar t ht
    have hf := hfloor t ht
    have hr := (ha.trans_le hf).le
    have hq : 0 ≤ r t * q t ^ 2 := mul_nonneg hr (sq_nonneg _)
    have hs : 0 ≤ speedSq := by rw [← hspeed]; positivity
    have hl : a * (r t * q t ^ 2) ≤ speedSq := calc
      _ ≤ r t * (r t * q t ^ 2) := mul_le_mul_of_nonneg_right hf hq
      _ ≤ _ := by nlinarith only [hspeed, sq_nonneg (v t)]
    have hb : R * (r t * q t ^ 2) ≤ M * speedSq / a := by
      apply (le_div_iff₀ ha).mpr
      calc
        _ = R * (a * (r t * q t ^ 2)) := by ring
        _ ≤ R * speedSq := mul_le_mul_of_nonneg_left hl hR
        _ ≤ M * speedSq := mul_le_mul_of_nonneg_right hRM hs
    have hc := mul_le_mul_of_nonneg_left (hk (θ t)) (mul_nonneg hR hq)
    dsimp only [f₂, K]
    rw [show (1 + 2 * M / a) * speedSq = speedSq + 2 * (M * speedSq / a) by ring]
    linarith
  exact ⟨f₁, f₂, hd₁, hd₂, hnonpos⟩

/-- Along a planar chord with radius at least `a`, the polar equations cancel the mixed
derivatives of `r * k(θ)`. A lower bound on `k'' + k` gives the stated semiconcavity. -/
theorem concaveOn_polar_cost (r θ v q k k₁ k₂ : ℝ → ℝ) {a M R speedSq : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ r t)
    (hpolar : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt r (v t) t ∧ HasDerivAt θ (q t) t ∧
      HasDerivAt v (r t * q t ^ 2) t ∧ HasDerivAt q (-2 * v t * q t / r t) t ∧
      v t ^ 2 + r t ^ 2 * q t ^ 2 = speedSq)
    (hk₁ : ∀ s, HasDerivAt k (k₁ s) s) (hk₂ : ∀ s, HasDerivAt k₁ (k₂ s) s)
    (hk : ∀ s, -2 ≤ k₂ s + k s) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦
      (r t ^ 2 + R ^ 2 - 2 * R * (r t * k (θ t))) / 2 -
        ((1 + 2 * M / a) / 2 * speedSq) * t ^ 2) := by
  obtain ⟨f₁, f₂, hd₁, hd₂, hnonpos⟩ :=
    polar_cost_profile r θ v q k k₁ k₂ ha hR hRM hfloor hpolar hk₁ hk₂ hk
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := f₁) (f'' := f₂) (convex_Icc 0 1)
    (fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd₁ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hd₂ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnonpos t (interior_subset ht))

end EVIPaper.PhysicalChord
