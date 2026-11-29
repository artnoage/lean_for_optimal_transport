module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.FiniteEnergyGeodesic
public import EVIPaper.Sec5.Generation
import Mathlib.Tactic

/-! codex. The geodesic error on a finite, positive horizon with only the required interpolating segments. -/

@[expose] public section
namespace EVIPaper.Sec5

open Sec2 Set

variable {X : Type*} [MetricSpace X]

/-- The finite interpolant version, with both the segment index and its end time. -/
theorem IsGeodesicInterpolantUpTo.exists_step_bound {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (hN : 0 < N) {U : ℕ → X} {u : ℝ → X}
    (hu : IsGeodesicInterpolantUpTo τ N U u) {t : ℝ} (ht : 0 ≤ t) (htN : ⌈t / τ⌉₊ ≤ N) :
    ∃ n : ℕ, n < N ∧ ((n + 1 : ℕ) : ℝ) * τ ≤ t + τ ∧
      dist (u t) (piecewiseConstant τ U t) ≤ dist (U n) (U (n + 1)) := by
  rcases Nat.eq_zero_or_pos ⌈t / τ⌉₊ with hk | hk
  · have ht0 : t = 0 := by
      have h := (div_le_iff₀ hτ).mp (Nat.ceil_eq_zero.mp hk)
      linarith only [h, ht]
    subst t
    obtain ⟨γ, hγ, hγu⟩ := hu 0 hN
    have hzero : u 0 = U 0 := by
      simpa only [Nat.cast_zero, zero_add, zero_mul, hγ.2.1] using hγu 0 zero_mem_unit
    refine ⟨0, hN, by simp, ?_⟩
    simp only [hzero, piecewiseConstant, zero_div, Nat.ceil_zero, dist_self]
    exact dist_nonneg
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈t / τ⌉₊ = n + 1 := ⟨⌈t / τ⌉₊ - 1, by omega⟩
    have hnN : n < N := by omega
    have hround : ((n + 1 : ℕ) : ℝ) * τ ≤ t + τ := by
      rw [← hn]
      have hc := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)).le hτ.le
      simpa only [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] using hc
    obtain ⟨γ, hγ, hγu⟩ := hu n hnN
    have hnlo : (n : ℝ) < t / τ := Nat.lt_ceil.mp (by omega)
    have hnhi : t / τ ≤ ((n + 1 : ℕ) : ℝ) := by rw [← hn]; exact Nat.le_ceil _
    have hθ : t / τ - n ∈ Icc (0 : ℝ) 1 := by
      push_cast at hnhi
      exact ⟨by linarith only [hnlo], by linarith only [hnhi]⟩
    have he : ((n : ℝ) + (t / τ - n)) * τ = t := by field_simp; ring
    have huθ := hγu (t / τ - n) hθ
    rw [he] at huθ
    refine ⟨n, hnN, hround, ?_⟩
    simp only [piecewiseConstant, hn, huθ]
    have hd := hγ.1.dist_one_right hθ
    rw [hγ.2.1, hγ.2.2] at hd
    rw [hd]
    exact mul_le_of_le_one_left dist_nonneg (by linarith only [hθ.1])

/-- On a positive horizon only the finitely many stated geodesic segments are
required. The deterministic error is identical to the full-interpolant modulus. -/
theorem finiteEnergy_geodesic_error_upTo {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {D : Set X} {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) {x : X} (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U)
    {u : ℝ → X} (hu : IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (u t) (piecewiseConstant τ U t) ≤
        Real.sqrt (2 * mmStepBudget φ S x lam T) * Real.sqrt τ ∧
      dist (u t) (S t x) ≤ mmCombinedError φ S x lam T τ := by
  obtain ⟨n, _, hn, hd⟩ := hu.exists_step_bound hτ (Nat.ceil_pos.mpr (div_pos hT hτ)) ht.1
    (Nat.ceil_mono (div_le_div_of_nonneg_right ht.2 hτ.le))
  have hstep := hd.trans (finiteEnergy_step_length hbot hlsc hlam hw hS hD hx hT.le
    hτ hτ₁ hsmall hU₀ hU n (by linarith only [hn, ht.2, hτ₁]))
  refine ⟨hstep, ?_⟩
  have hc := finiteEnergy_constant_error hbot hlsc hlam hw hS hD hx hT.le hτ hτ₁ hsmall hU₀ hU ht
  rw [dist_comm (S t x)] at hc
  exact (dist_triangle (u t) (piecewiseConstant τ U t) (S t x)).trans
    (by simpa only [mmCombinedError, quarterRateModulus, add_comm] using add_le_add hstep hc)

end EVIPaper.Sec5
