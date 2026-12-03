module

public import GradientFlows.Ch5.ConvexResolvent
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Second-order Taylor expansion from a differentiable subgradient selection

Pointwise analytic step in Ambrosio, Gigli and Savaré, *Gradient Flows*, 2nd ed. (2008),
Theorem 5.5.4 and (5.5.4), pp. 130–131. At any point where a selection of supporting
subgradients is differentiable, its derivative is symmetric and gives the quadratic Taylor
expansion of the potential. The argument works in a real inner product space of any dimension.

Written by codex.
-/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology InnerProductSpace

namespace GradientFlows

/-- Subdivide the interval to remove the quadratic error in each increment. -/
private theorem endpoint_bound_of_quadratic_increments {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      |f t - f s| ≤ a * (t - s) + b * (t - s) ^ 2) : |f 1 - f 0| ≤ a := by
  have bound (n : ℕ) (hn : 0 < n) : |f 1 - f 0| ≤ a + b / n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let d := (n : ℝ)⁻¹
    have hd : 0 ≤ d := inv_nonneg.mpr hn'.le
    have hend : (n : ℝ) * d = 1 := mul_inv_cancel₀ hn'.ne'
    have hmem {i : ℕ} (hi : i ≤ n) : (i : ℝ) * d ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hd,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd).trans_eq hend⟩
    have grid (i : ℕ) (hi : i ≤ n) : |f ((i : ℝ) * d) - f 0| ≤ i * (a * d + b * d ^ 2) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hi' := Nat.le_of_succ_le hi
        have hstep := h _ (hmem hi') _ (hmem hi)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hd)
        have hgap : (i.succ : ℝ) * d - i * d = d := by push_cast; ring
        rw [hgap] at hstep
        calc
          |f ((i.succ : ℝ) * d) - f 0| ≤
              |f ((i.succ : ℝ) * d) - f (i * d)| + |f (i * d) - f 0| := abs_sub_le ..
          _ ≤ (a * d + b * d ^ 2) + i * (a * d + b * d ^ 2) := add_le_add hstep (ih hi')
          _ = _ := by push_cast; ring
    have hg := grid n le_rfl
    rw [hend] at hg
    convert hg using 1
    dsimp [d]
    field_simp
  have hlim : Tendsto (fun n : ℕ ↦ a + b / (n : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a) (f := atTop)).add
      (tendsto_const_div_atTop_nhds_zero_nat b)
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono bound)

/-- Integrate a supporting slope that stays within `c` of an affine function. -/
private theorem endpoint_bound_of_affine_slope {f m : ℝ → ℝ} {a b c : ℝ}
    (hs : ∀ s t, f s + (t - s) * m s ≤ f t)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, |m t - (a + t * b)| ≤ c) :
    |f 1 - f 0 - a - b / 2| ≤ c := by
  let q := fun t ↦ f t - t * a - t ^ 2 * b / 2
  have hq : |q 1 - q 0| ≤ c := by
    apply endpoint_bound_of_quadratic_increments (b := b / 2)
    intro s hs' t ht' hst
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hm s hs')).1 (sub_nonneg.mpr hst)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hm t ht')).2 (sub_nonneg.mpr hst)
    dsimp [q]
    apply abs_le.mpr
    constructor
    · nlinarith only [hs s t, h₁]
    · nlinarith only [hs t s, h₂]
  simpa [q, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : E → ℝ} {p : E → E} {H : E →L[ℝ] E} {x : E}

/-- Integrate the affine approximation to the subgradients along an arbitrary segment
inside a ball about `x`. -/
private theorem subgradient_segment_bound
    (hs : ∀ y, HasSubgradientAt g (p y) y)
    (x u v q : E) (H : E →L[ℝ] E) {R δ : ℝ} (huv : ‖u‖ + ‖v‖ ≤ R)
    (hclose : ∀ w, ‖w‖ ≤ R → ‖p (x + w) - q - H w‖ ≤ δ) :
    |g (x + (u + v)) - g (x + u) - (⟪q, v⟫_ℝ + ⟪H u, v⟫_ℝ) - ⟪H v, v⟫_ℝ / 2| ≤
      δ * ‖v‖ := by
  let y (t : ℝ) := x + (u + t • v)
  have hsupport (s t : ℝ) : g (y s) + (t - s) * ⟪p (y s), v⟫_ℝ ≤ g (y t) := by
    have hsub : y t - y s = (t - s) • v := by simp [y, sub_smul]
    simpa only [hsub, real_inner_smul_right] using hs (y s) (y t)
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |⟪p (y t), v⟫_ℝ - (⟪q, v⟫_ℝ + ⟪H u, v⟫_ℝ + t * ⟪H v, v⟫_ℝ)| ≤ δ * ‖v‖ := by
    have hw : ‖u + t • v‖ ≤ R := calc
      ‖u + t • v‖ ≤ ‖u‖ + ‖t • v‖ := norm_add_le ..
      _ ≤ ‖u‖ + ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg v) ht.2) _
      _ ≤ R := huv
    calc
      _ = |⟪p (y t) - q - H (u + t • v), v⟫_ℝ| := by
        rw [inner_sub_left, inner_sub_left, map_add, map_smul, inner_add_left,
          real_inner_smul_left]
        ring_nf
      _ ≤ ‖p (y t) - q - H (u + t • v)‖ * ‖v‖ := abs_real_inner_le_norm ..
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hclose _ hw) (norm_nonneg _)
  simpa [y] using endpoint_bound_of_affine_slope hsupport hm

private theorem derivative_bound_on_ball (hd : HasFDerivAt p H x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {R : ℝ}, R < r → ∀ w, ‖w‖ ≤ R → ‖p (x + w) - p x - H w‖ ≤ ε * R := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hε)
  exact ⟨r, hr, fun hR w hw ↦ (h (by simpa using hw.trans_lt hR)).trans
    (mul_le_mul_of_nonneg_left hw hε.le)⟩

/-- **AGS (5.5.4), pointwise Taylor expansion.** If the supporting subgradients selected by
`p` have derivative `H` at `x`, then `p x` and `H` give the second-order expansion of `g`. -/
theorem isLittleO_taylor_of_hasFDerivAt_subgradient
    (hs : ∀ y, HasSubgradientAt g (p y) y) (hd : HasFDerivAt p H x) :
    (fun y ↦ g y - g x - ⟪p x, y - x⟫_ℝ - ⟪H (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨r, hr, h⟩ := derivative_bound_on_ball hd hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hyr : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hb := subgradient_segment_bound hs x 0 (y - x) (p x) H (by simp) (h hyr)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), pow_two, mul_assoc,
    add_sub_cancel, add_sub_cancel_left] using hb

/-- The circulation along two paths across a parallelogram bounds the antisymmetric part
of the approximating linear map. -/
private theorem subgradient_symmetry_bound
    (hs : ∀ y, HasSubgradientAt g (p y) y) (x u v q : E) (H : E →L[ℝ] E)
    {δ : ℝ} (hclose : ∀ w, ‖w‖ ≤ ‖u‖ + ‖v‖ → ‖p (x + w) - q - H w‖ ≤ δ) :
    |⟪H u, v⟫_ℝ - ⟪H v, u⟫_ℝ| ≤ 2 * δ * (‖u‖ + ‖v‖) := by
  have hu := subgradient_segment_bound hs x 0 u q H (by simp [norm_nonneg]) hclose
  have hv := subgradient_segment_bound hs x 0 v q H (by simp [norm_nonneg]) hclose
  have huv := subgradient_segment_bound hs x u v q H le_rfl hclose
  have hvu := subgradient_segment_bound hs x v u q H (le_of_eq (add_comm ..)) hclose
  simp only [zero_add, add_zero, map_zero, inner_zero_left] at hu hv
  rw [add_comm v u] at hvu
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨huv₁, huv₂⟩ := abs_le.mp huv
  obtain ⟨hvu₁, hvu₂⟩ := abs_le.mp hvu
  apply abs_le.mpr
  constructor <;> linarith

/-- **AGS Theorem 5.5.4, pointwise symmetry.** A derivative of a supporting subgradient
selection is a symmetric linear operator. -/
theorem isSymmetric_of_hasFDerivAt_subgradient
    (hs : ∀ y, HasSubgradientAt g (p y) y) (hd : HasFDerivAt p H x) :
    H.toLinearMap.IsSymmetric := by
  intro u v
  let K := ‖u‖ + ‖v‖
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have bound (ε : ℝ) (hε : 0 < ε) : |⟪H u, v⟫_ℝ - ⟪H v, u⟫_ℝ| ≤ 2 * ε * K ^ 2 := by
    obtain ⟨r, hr, h⟩ := derivative_bound_on_ball hd hε
    let s := r / (K + 1)
    have hK1 : 0 < K + 1 := by linarith
    have hs' : 0 < s := div_pos hr hK1
    have hsr : s * K < r := calc
      s * K < s * (K + 1) := mul_lt_mul_of_pos_left (lt_add_one K) hs'
      _ = r := div_mul_cancel₀ _ hK1.ne'
    have hnorm : ‖s • u‖ + ‖s • v‖ = s * K := by
      simp only [K, norm_smul, Real.norm_of_nonneg hs'.le, mul_add]
    have hball (w : E) (hw : ‖w‖ ≤ ‖s • u‖ + ‖s • v‖) :
        ‖p (x + w) - p x - H w‖ ≤ ε * (s * K) := h hsr w (hw.trans_eq hnorm)
    have hh := subgradient_symmetry_bound hs x (s • u) (s • v) (p x) H hball
    rw [hnorm] at hh
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
    have he : s * (s * ⟪H u, v⟫_ℝ) - s * (s * ⟪H v, u⟫_ℝ) =
        s ^ 2 * (⟪H u, v⟫_ℝ - ⟪H v, u⟫_ℝ) := by ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)] at hh
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hs')).mp (hh.trans_eq (by ring))
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * ε * K ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ 2 * ε * K ^ 2) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hz : |⟪H u, v⟫_ℝ - ⟪H v, u⟫_ℝ| ≤ 0 := ge_of_tendsto hlim
    (Filter.Eventually.mono self_mem_nhdsWithin bound)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hz)).trans (real_inner_comm ..)

end GradientFlows
