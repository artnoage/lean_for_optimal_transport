module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI
import Mathlib.Tactic

/-! codex. Existence of geodesic interpolants and their distance from adjacent exact scheme nodes. -/

@[expose] public section
namespace EVIPaper.Sec2

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- Concatenating one chosen geodesic per pair of successive nodes also matches
the right endpoints of closed time steps. -/
theorem exists_isGeodesicInterpolant_of_segments {U : ℕ → X} {τ : ℝ}
    (hτ : 0 < τ) (hseg : ∀ n, ∃ γ : ℝ → X, IsGeodesicBetween γ (U n) (U (n + 1))) :
    ∃ u : ℝ → X, IsGeodesicInterpolant τ U u := by
  choose γ hγ using hseg
  refine ⟨fun t ↦ γ ⌊t / τ⌋₊ (t / τ - ⌊t / τ⌋₊), fun n ↦ ⟨γ n, hγ n, ?_⟩⟩
  intro θ hθ
  simp only [mul_div_cancel_right₀ _ hτ.ne']
  rcases eq_or_lt_of_le hθ.2 with h₁ | hlt
  · subst θ
    rw [← Nat.cast_add_one, Nat.floor_natCast, sub_self, (hγ (n + 1)).2.1, (hγ n).2.2]
  · have hf : ⌊(n : ℝ) + θ⌋₊ = n := by
      rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hθ.1)]
      exact ⟨le_add_of_nonneg_right hθ.1, by linarith only [hlt]⟩
    rw [hf, add_sub_cancel_left]

/-- A geodesic space admits interpolants for every sequence of nodes. -/
theorem exists_isGeodesicInterpolant [GeodesicSpace X] (U : ℕ → X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ u : ℝ → X, IsGeodesicInterpolant τ U u :=
  exists_isGeodesicInterpolant_of_segments hτ fun n ↦ GeodesicSpace.exists_geodesic (U n) (U (n+1))

/-- Weak convexity supplies every joining segment of a finite-energy exact
scheme, even when geodesic existence for arbitrary endpoints is unknown. -/
theorem IsMMScheme.exists_geodesicInterpolant {φ : X → EReal} {U : ℕ → X} {τ lam : ℝ}
    (hU : IsMMScheme φ τ U) (hτ : 0 < τ) (hw : WeaklyGeodesicallyConvex φ lam) :
    ∃ u : ℝ → X, IsGeodesicInterpolant τ U u := by
  apply exists_isGeodesicInterpolant_of_segments hτ
  intro n
  obtain ⟨γ, hγ, _⟩ := hw (U n) (hU.mem_dom hτ n) (U (n+1)) (hU.mem_dom hτ (n+1))
  exact ⟨γ, hγ⟩

end EVIPaper.Sec2

namespace EVIPaper.Sec2

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The interpolant agrees with the initial node, including the zero horizon. -/
theorem IsGeodesicInterpolant.eq_zero {τ : ℝ} {U : ℕ → X} {u : ℝ → X}
    (hu : IsGeodesicInterpolant τ U u) : u 0 = U 0 := by
  obtain ⟨γ, hγ, hγu⟩ := hu 0
  simpa only [Nat.cast_zero, zero_add, zero_mul, hγ.2.1] using hγu 0 zero_mem_unit

/-- The adjacent step ends no later than t + τ. This index bound is essential
when the available energy or distance bounds hold only up to a finite horizon. -/
theorem IsGeodesicInterpolant.exists_step_bound {τ : ℝ} (hτ : 0 < τ)
    {U : ℕ → X} {u : ℝ → X} (hu : IsGeodesicInterpolant τ U u)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ t + τ ∧
      dist (u t) (piecewiseConstant τ U t) ≤ dist (U n) (U (n + 1)) := by
  rcases Nat.eq_zero_or_pos ⌈t / τ⌉₊ with hk | hk
  · have ht0 : t = 0 := by
      have h := (div_le_iff₀ hτ).mp (Nat.ceil_eq_zero.mp hk)
      linarith only [h, ht]
    subst t
    refine ⟨0, by simp, ?_⟩
    simp only [hu.eq_zero, piecewiseConstant, zero_div, Nat.ceil_zero, dist_self]
    exact dist_nonneg
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈t / τ⌉₊ = n + 1 := ⟨⌈t / τ⌉₊ - 1, by omega⟩
    have hround : ((n + 1 : ℕ) : ℝ) * τ ≤ t + τ := by
      rw [← hn]
      have hc := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)).le hτ.le
      simpa only [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] using hc
    obtain ⟨γ, hγ, hγu⟩ := hu n
    have hnlo : (n : ℝ) < t / τ := Nat.lt_ceil.mp (by omega)
    have hnhi : t / τ ≤ ((n + 1 : ℕ) : ℝ) := by rw [← hn]; exact Nat.le_ceil _
    have hθ : t / τ - n ∈ Icc (0 : ℝ) 1 := by
      push_cast at hnhi
      exact ⟨by linarith only [hnlo], by linarith only [hnhi]⟩
    have he : ((n : ℝ) + (t / τ - n)) * τ = t := by field_simp; ring
    have huθ := hγu (t / τ - n) hθ
    rw [he] at huθ
    refine ⟨n, hround, ?_⟩
    simp only [piecewiseConstant, hn, huθ]
    have hd := hγ.1.dist_one_right hθ
    rw [hγ.2.1, hγ.2.2] at hd
    rw [hd]
    exact mul_le_of_le_one_left dist_nonneg (by linarith only [hθ.1])

/-- A uniform finite-horizon step bound controls every supplied interpolant. -/
theorem IsGeodesicInterpolant.dist_piecewiseConstant_le {τ T C : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {U : ℕ → X} {u : ℝ → X}
    (hu : IsGeodesicInterpolant τ U u)
    (hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T + 1 →
      dist (U n) (U (n + 1)) ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (u t) (piecewiseConstant τ U t) ≤ C := by
  obtain ⟨n, hn, hd⟩ := hu.exists_step_bound hτ ht.1
  exact hd.trans (hstep n (by linarith only [hn, ht.2, hτ₁]))

end EVIPaper.Sec2
