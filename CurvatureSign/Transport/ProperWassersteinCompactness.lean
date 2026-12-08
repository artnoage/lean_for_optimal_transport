module

public import CurvatureSign.Transport.MeanPotential
public import CurvatureSign.Transport.QuadraticQuantization
public import GradientFlows.Ch5.Tightness
public import GradientFlows.Ch7.WassersteinConvergence
public import GradientFlows.Ch7.WassersteinStability
public import GradientFlows.Ch7.WassersteinCompleteness
public import EVIPaper.Sec2.EVI

/-!
# Narrow compactness, exact steps, and Wasserstein geodesics on proper spaces

On a proper metric space `Y`, any sequence of quadratic laws with uniformly bounded
second moment is tight, admits a narrowly convergent subsequence whose limit lies in
`Wasserstein Y 2`, satisfies narrow lower semicontinuity of `W₂`, and has uniformly
integrable first moments so that the mean of every Lipschitz potential converges.

This gives two immediate consequences used for the diffuse tetrahedral flow:
1. Exact proximal steps exist for every `A : Wasserstein Y 2` and every `τ > 0` for any
   Lipschitz function of a Lipschitz mean potential.
2. When `Y` is a proper geodesic space, `Wasserstein Y 2` is itself a geodesic space
   (via quantized midpoints and complete dyadic interpolation).

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace Topology GradientFlows EVIPaper.Sec2
open scoped ENNReal NNReal

section DyadicGeodesic

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

private noncomputable def dyadicChain (mid : X → X → X) (x y : X) :
    (n : ℕ) → Fin (2 ^ n + 1) → X
  | 0, ⟨0, _⟩ => x
  | 0, ⟨_ + 1, _⟩ => y
  | n + 1, ⟨k, hk⟩ =>
    if h : k % 2 = 0 then
      dyadicChain mid x y n ⟨k / 2, by omega⟩
    else
      mid (dyadicChain mid x y n ⟨k / 2, by omega⟩)
        (dyadicChain mid x y n ⟨k / 2 + 1, by omega⟩)

omit [MetricSpace X] [CompleteSpace X] in
private theorem dyadicChain_zero (mid : X → X → X) (x y : X) (n : ℕ) :
    dyadicChain mid x y n ⟨0, by positivity⟩ = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dyadicChain, Nat.zero_mod, ↓reduceDIte, Nat.zero_div]
    exact ih

omit [MetricSpace X] [CompleteSpace X] in
private theorem dyadicChain_last (mid : X → X → X) (x y : X) (n : ℕ) :
    dyadicChain mid x y n ⟨2 ^ n, Nat.lt_succ_self _⟩ = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heven : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
    simp only [dyadicChain, heven, ↓reduceDIte]
    convert ih using 2
    exact Fin.ext hdiv

omit [MetricSpace X] [CompleteSpace X] in
private theorem dyadicChain_even (mid : X → X → X) (x y : X) (n j : ℕ) (hj : j ≤ 2 ^ n) :
    dyadicChain mid x y (n + 1) ⟨2 * j, by rw [pow_succ]; omega⟩ =
      dyadicChain mid x y n ⟨j, Nat.lt_succ_of_le hj⟩ := by
  have heven : (2 * j) % 2 = 0 := by omega
  simp only [dyadicChain, heven, ↓reduceDIte]
  exact congrArg (dyadicChain mid x y n) (Fin.ext (by dsimp only; omega))

omit [MetricSpace X] [CompleteSpace X] in
private theorem dyadicChain_odd (mid : X → X → X) (x y : X) (n j : ℕ) (hj : j < 2 ^ n) :
    dyadicChain mid x y (n + 1) ⟨2 * j + 1, by rw [pow_succ]; omega⟩ =
      mid (dyadicChain mid x y n ⟨j, Nat.lt_succ_of_lt hj⟩)
        (dyadicChain mid x y n ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
  have hodd : ¬((2 * j + 1) % 2 = 0) := by omega
  simp only [dyadicChain, hodd, ↓reduceDIte]
  have h1 : (⟨(2 * j + 1) / 2, by omega⟩ : Fin (2 ^ n + 1)) = ⟨j, Nat.lt_succ_of_lt hj⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨(2 * j + 1) / 2 + 1, by omega⟩ : Fin (2 ^ n + 1)) = ⟨j + 1, Nat.succ_lt_succ hj⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [h1, h2]

omit [CompleteSpace X] in
private theorem dyadicChain_step_le {mid : X → X → X}
    (hmid : ∀ a b, dist a (mid a b) ≤ dist a b / 2 ∧ dist (mid a b) b ≤ dist a b / 2)
    (x y : X) (n : ℕ) :
    ∀ j (hj : j < 2 ^ n),
      dist (dyadicChain mid x y n ⟨j, Nat.lt_succ_of_lt hj⟩)
        (dyadicChain mid x y n ⟨j + 1, Nat.succ_lt_succ hj⟩) ≤ dist x y / 2 ^ n := by
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [dyadicChain]
  | succ n ih =>
    intro j hj
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < 2 ^ n := by rw [pow_succ] at hj; omega
      have h1 : dyadicChain mid x y (n + 1) ⟨k + k, Nat.lt_succ_of_lt hj⟩ =
          dyadicChain mid x y n ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        have heq : (⟨k + k, Nat.lt_succ_of_lt hj⟩ : Fin (2 ^ (n + 1) + 1)) =
            ⟨2 * k, by rw [pow_succ]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact dyadicChain_even mid x y n k hk.le
      have h2 : dyadicChain mid x y (n + 1) ⟨k + k + 1, Nat.succ_lt_succ hj⟩ =
          mid (dyadicChain mid x y n ⟨k, Nat.lt_succ_of_lt hk⟩)
            (dyadicChain mid x y n ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
        have heq : (⟨k + k + 1, Nat.succ_lt_succ hj⟩ : Fin (2 ^ (n + 1) + 1)) =
            ⟨2 * k + 1, by rw [pow_succ]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact dyadicChain_odd mid x y n k hk
      rw [h1, h2]
      calc dist _ _ ≤ dist (dyadicChain mid x y n ⟨k, Nat.lt_succ_of_lt hk⟩)
              (dyadicChain mid x y n ⟨k + 1, Nat.succ_lt_succ hk⟩) / 2 := (hmid _ _).1
        _ ≤ (dist x y / 2 ^ n) / 2 := div_le_div_of_nonneg_right (ih k hk) (by norm_num)
        _ = dist x y / 2 ^ (n + 1) := by rw [pow_succ, div_div]
    · have hk : k < 2 ^ n := by rw [pow_succ] at hj; omega
      have h1 : dyadicChain mid x y (n + 1) ⟨2 * k + 1, Nat.lt_succ_of_lt hj⟩ =
          mid (dyadicChain mid x y n ⟨k, Nat.lt_succ_of_lt hk⟩)
            (dyadicChain mid x y n ⟨k + 1, Nat.succ_lt_succ hk⟩) :=
        dyadicChain_odd mid x y n k hk
      have h2 : dyadicChain mid x y (n + 1) ⟨2 * k + 1 + 1, Nat.succ_lt_succ hj⟩ =
          dyadicChain mid x y n ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
        have heq : (⟨2 * k + 1 + 1, Nat.succ_lt_succ hj⟩ : Fin (2 ^ (n + 1) + 1)) =
            ⟨2 * (k + 1), by rw [pow_succ]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact dyadicChain_even mid x y n (k + 1) hk
      rw [h1, h2]
      calc dist _ _ ≤ dist (dyadicChain mid x y n ⟨k, Nat.lt_succ_of_lt hk⟩)
              (dyadicChain mid x y n ⟨k + 1, Nat.succ_lt_succ hk⟩) / 2 := (hmid _ _).2
        _ ≤ (dist x y / 2 ^ n) / 2 := div_le_div_of_nonneg_right (ih k hk) (by norm_num)
        _ = dist x y / 2 ^ (n + 1) := by rw [pow_succ, div_div]

omit [CompleteSpace X] in
private theorem dyadicChain_dist_le {mid : X → X → X}
    (hmid : ∀ a b, dist a (mid a b) ≤ dist a b / 2 ∧ dist (mid a b) b ≤ dist a b / 2)
    (x y : X) (n : ℕ) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 2 ^ n) :
    dist (dyadicChain mid x y n ⟨i, Nat.lt_succ_of_le (hi.trans hj)⟩)
      (dyadicChain mid x y n ⟨j, Nat.lt_succ_of_le hj⟩) ≤
      ((j - i : ℕ) : ℝ) * (dist x y / 2 ^ n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : i + d < 2 ^ n := by omega
    have htri := dist_triangle
      (dyadicChain mid x y n ⟨i, Nat.lt_succ_of_le (by omega)⟩)
      (dyadicChain mid x y n ⟨i + d, Nat.lt_succ_of_lt hd⟩)
      (dyadicChain mid x y n ⟨i + d + 1, Nat.succ_lt_succ hd⟩)
    have hstep := dyadicChain_step_le hmid x y n (i + d) hd
    have hprev := ih (by omega) (by omega)
    have hsub1 : i + (d + 1) - i = d + 1 := by omega
    have hsub2 : i + d - i = d := by omega
    have hfin : (⟨i + (d + 1), Nat.lt_succ_of_le hj⟩ : Fin (2 ^ n + 1)) =
        ⟨i + d + 1, Nat.succ_lt_succ hd⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin, hsub1]
    rw [hsub2] at hprev
    push_cast
    linarith only [htri, hstep, hprev]

/-- Any complete metric space admitting metric midpoints is a geodesic space. -/
theorem geodesicSpace_of_midpoints
    (hmid : ∀ a b : X, ∃ m : X, dist a m ≤ dist a b / 2 ∧ dist m b ≤ dist a b / 2) :
    GeodesicSpace X := by
  choose mid hmid_spec using hmid
  refine ⟨fun x y ↦ ?_⟩
  let idx (t : ℝ) (n : ℕ) : ℕ := min (2 ^ n) ⌊t * 2 ^ n⌋₊
  have hidx_le (t : ℝ) (n : ℕ) : idx t n ≤ 2 ^ n := min_le_left _ _
  let seq (t : ℝ) (n : ℕ) : X := dyadicChain mid x y n ⟨idx t n, Nat.lt_succ_of_le (hidx_le t n)⟩
  have hidx_step (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
      2 * idx t n ≤ idx t (n + 1) ∧ idx t (n + 1) ≤ 2 * idx t n + 1 := by
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have ht0 : 0 ≤ t * 2 ^ n := mul_nonneg ht.1 h2n.le
    have hfl1 : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ t * 2 ^ n := Nat.floor_le ht0
    have hfl2 : t * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl3 : (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) ≤ t * 2 ^ (n + 1) :=
      Nat.floor_le (mul_nonneg ht.1 (by positivity))
    have hfl4 : t * 2 ^ (n + 1) < (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by rw [pow_succ]; ring
    have hlo : 2 * ⌊t * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
      have h : ((2 * ⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) < (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) + 1 := by
        push_cast; linarith only [hfl1, hfl4, hpow]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    have hhi : ⌊t * 2 ^ (n + 1)⌋₊ ≤ 2 * ⌊t * 2 ^ n⌋₊ + 1 := by
      have h : (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) < ((2 * ⌊t * 2 ^ n⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith only [hfl2, hfl3, hpow]
      have h' : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * ⌊t * 2 ^ n⌋₊ + 2 := by exact_mod_cast h
      omega
    have hbound : ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
      have h : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ (2 ^ n : ℕ) := by
        push_cast; nlinarith only [hfl1, ht.2, h2n]
      exact_mod_cast h
    have hbound' : ⌊t * 2 ^ (n + 1)⌋₊ ≤ 2 ^ (n + 1) := by
      have h : (⌊t * 2 ^ (n + 1)⌋₊ : ℝ) ≤ (2 ^ (n + 1) : ℕ) := by
        push_cast; nlinarith only [hfl3, ht.2, (show (0 : ℝ) < 2 ^ (n + 1) by positivity)]
      exact_mod_cast h
    dsimp only [idx]
    rw [min_eq_right hbound, min_eq_right hbound']
    exact ⟨hlo, hhi⟩
  have hcauchy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : CauchySeq (seq t) := by
    apply cauchySeq_of_le_geometric_two (C := dist x y)
    intro n
    obtain ⟨hlo, hhi⟩ := hidx_step t ht n
    have h1 : seq t n = dyadicChain mid x y (n + 1) ⟨2 * idx t n, by rw [pow_succ]; have := hidx_le t n; omega⟩ :=
      (dyadicChain_even mid x y n (idx t n) (hidx_le t n)).symm
    rw [h1]
    have hd := dyadicChain_dist_le hmid_spec x y (n + 1) hlo (hidx_le t (n + 1))
    have hdiff : ((idx t (n + 1) - 2 * idx t n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show idx t (n + 1) - 2 * idx t n ≤ 1 by omega)
    calc dist _ _ ≤ ((idx t (n + 1) - 2 * idx t n : ℕ) : ℝ) * (dist x y / 2 ^ (n + 1)) := hd
      _ ≤ 1 * (dist x y / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = dist x y / 2 / 2 ^ n := by rw [one_mul, pow_succ, div_div, mul_comm (2 ^ n : ℝ) 2, ← div_div]
  have : Nonempty X := ⟨x⟩
  let γ (t : ℝ) : X := limUnder atTop (seq t)
  have hlim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (seq t) atTop (𝓝 (γ t)) :=
    (hcauchy t ht).tendsto_limUnder
  have h0 : γ 0 = x := by
    have hconst : seq 0 = fun _ ↦ x := funext fun n ↦ by
      simp only [seq, idx, zero_mul, Nat.floor_zero, min_eq_right (Nat.zero_le _)]
      exact dyadicChain_zero mid x y n
    exact tendsto_nhds_unique (hlim 0 ⟨le_rfl, zero_le_one⟩) (hconst ▸ tendsto_const_nhds)
  have h1 : γ 1 = y := by
    have hconst : seq 1 = fun _ ↦ y := funext fun n ↦ by
      have hf : ⌊(1 : ℝ) * 2 ^ n⌋₊ = 2 ^ n := by
        rw [one_mul]; exact_mod_cast Nat.floor_natCast (2 ^ n)
      simp only [seq, idx, hf, min_self]
      exact dyadicChain_last mid x y n
    exact tendsto_nhds_unique (hlim 1 ⟨zero_le_one, le_rfl⟩) (hconst ▸ tendsto_const_nhds)
  refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
  intro s hs t ht
  rw [h0, h1]
  have hconv : Tendsto (fun n ↦ dist (seq s n) (seq t n)) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hlim s hs).dist (hlim t ht)
  have happrox (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n : ℕ ↦ ((idx u n : ℝ) / 2 ^ n)) atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hfl1 : (⌊u * 2 ^ n⌋₊ : ℝ) ≤ u * 2 ^ n := Nat.floor_le (mul_nonneg hu.1 h2n.le)
    have hfl2 : u * 2 ^ n < (⌊u * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbound : ⌊u * 2 ^ n⌋₊ ≤ 2 ^ n := by
      have h : (⌊u * 2 ^ n⌋₊ : ℝ) ≤ (2 ^ n : ℕ) := by push_cast; nlinarith only [hfl1, hu.2, h2n]
      exact_mod_cast h
    have hidx_eq : idx u n = ⌊u * 2 ^ n⌋₊ := min_eq_right hbound
    rw [Real.dist_eq, hidx_eq, abs_lt]
    have hinv : (1 : ℝ) / 2 ^ n < ε := by
      calc (1 : ℝ) / 2 ^ n = (1 / 2 : ℝ) ^ n := (one_div_pow (2 : ℝ) n).symm
        _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ < ε := hN
    constructor
    · have : u - 1 / 2 ^ n < (⌊u * 2 ^ n⌋₊ : ℝ) / 2 ^ n := by
        rw [lt_div_iff₀ h2n]
        have hmul : (u - 1 / 2 ^ n) * 2 ^ n = u * 2 ^ n - 1 := by field_simp [h2n.ne']
        linarith only [hmul, hfl2]
      linarith only [this, hinv]
    · have : (⌊u * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ u := (div_le_iff₀ h2n).mpr hfl1
      linarith only [this, hε]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ |(idx t n : ℝ) / 2 ^ n - (idx s n : ℝ) / 2 ^ n| * dist x y)
      atTop (𝓝 (|t - s| * dist x y)) :=
    (((happrox t ht).sub (happrox s hs)).abs).mul_const (dist x y)
  refine le_of_tendsto_of_tendsto hconv hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rcases le_total (idx s n) (idx t n) with hst | hts
  · have hd := dyadicChain_dist_le hmid_spec x y n hst (hidx_le t n)
    have hcast : ((idx t n - idx s n : ℕ) : ℝ) = (idx t n : ℝ) - (idx s n : ℝ) :=
      Nat.cast_sub hst
    have hnn : 0 ≤ (idx t n : ℝ) / 2 ^ n - (idx s n : ℝ) / 2 ^ n := by
      rw [← sub_div]; exact div_nonneg (by linarith only [Nat.cast_le (α := ℝ).mpr hst]) h2n.le
    rw [abs_of_nonneg hnn]
    calc dist (seq s n) (seq t n) ≤ ((idx t n - idx s n : ℕ) : ℝ) * (dist x y / 2 ^ n) := hd
      _ = ((idx t n : ℝ) / 2 ^ n - (idx s n : ℝ) / 2 ^ n) * dist x y := by rw [hcast]; ring
  · have hd := dyadicChain_dist_le hmid_spec x y n hts (hidx_le s n)
    have hcast : ((idx s n - idx t n : ℕ) : ℝ) = (idx s n : ℝ) - (idx t n : ℝ) :=
      Nat.cast_sub hts
    have hnp : (idx t n : ℝ) / 2 ^ n - (idx s n : ℝ) / 2 ^ n ≤ 0 := by
      rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [Nat.cast_le (α := ℝ).mpr hts]) h2n.le
    rw [abs_of_nonpos hnp, dist_comm]
    calc dist (seq t n) (seq s n) ≤ ((idx s n - idx t n : ℕ) : ℝ) * (dist x y / 2 ^ n) := hd
      _ = -((idx t n : ℝ) / 2 ^ n - (idx s n : ℝ) / 2 ^ n) * dist x y := by rw [hcast]; ring

end DyadicGeodesic

section ProperCompactness

variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem lintegral_dist_sq_eq_wassersteinPow (o : Y) (μ : Wasserstein Y 2) :
    ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂(μ.toProbabilityMeasure : Measure Y) =
      ENNReal.ofReal (dist μ (Wasserstein.dirac 2 o) ^ 2) := by
  have hp0 : (0 : ℝ) < 2 := by norm_num
  have h1 : wassersteinPow 2 μ.toProbabilityMeasure (Wasserstein.dirac 2 o).toProbabilityMeasure =
      ENNReal.ofReal (dist μ (Wasserstein.dirac 2 o) ^ 2) := by
    rw [← wasserstein_rpow hp0, ← Wasserstein.edist_eq, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, Real.rpow_two]
  rw [← h1]
  change _ = wassersteinPow 2 μ.toProbabilityMeasure (diracProba o)
  rw [wassersteinPow_dirac_right]
  refine lintegral_congr fun x ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, Real.rpow_two]

/-- Uniform integrability of first moments from a uniform bound on second moments. -/
theorem unifIntegrable_dist_of_sq_bound (o : Y) {S : Set (Measure Y)} {M : ℝ}
    (hS : ∀ μ ∈ S, ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ ≤ ENNReal.ofReal (M ^ 2)) :
    UnifIntegrableWRT (fun x ↦ ENNReal.ofReal (dist x o)) S := by
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ _ ↦ le_top⟩
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  let kR : ℝ := max 1 (M ^ 2 / ε.toReal + 1)
  have hkR : 0 < kR := lt_of_lt_of_le one_pos (le_max_left _ _)
  let kNN : ℝ≥0 := ⟨kR, hkR.le⟩
  refine ⟨kNN, fun μ hμ ↦ ?_⟩
  have htail : ∫⁻ x in {x | (kNN : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o)},
      ENNReal.ofReal (dist x o) ∂μ ≤
      ENNReal.ofReal (1 / kR) * ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ := by
    calc ∫⁻ x in {x | (kNN : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o)},
            ENNReal.ofReal (dist x o) ∂μ
        ≤ ∫⁻ x in {x | (kNN : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o)},
            ENNReal.ofReal (1 / kR) * ENNReal.ofReal (dist x o ^ 2) ∂μ := by
          apply setLIntegral_mono' (measurableSet_le measurable_const
            (ENNReal.continuous_ofReal.comp (continuous_id.dist continuous_const)).measurable)
          intro x hx
          have hge : kR ≤ dist x o := by
            have hx' : (kNN : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o) := hx
            have h' : ENNReal.ofReal kR ≤ ENNReal.ofReal (dist x o) := by
              rwa [ENNReal.ofReal_eq_coe_nnreal hkR.le]
            exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h'
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : dist x o * kR ≤ dist x o ^ 2 := by nlinarith only [hge, dist_nonneg (x := x) (y := o)]
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hkR]
          exact h1
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 / kR) * ENNReal.ofReal (dist x o ^ 2) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (1 / kR) * ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ :=
          lintegral_const_mul _ (by fun_prop)
  refine htail.trans ?_
  calc ENNReal.ofReal (1 / kR) * ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ
      ≤ ENNReal.ofReal (1 / kR) * ENNReal.ofReal (M ^ 2) := by gcongr; exact hS μ hμ
    _ = ENNReal.ofReal (M ^ 2 / kR) := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
    _ ≤ ENNReal.ofReal ε.toReal := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hkR]
        have hk2 : M ^ 2 / ε.toReal + 1 ≤ kR := le_max_right _ _
        have hmul : (M ^ 2 / ε.toReal + 1) * ε.toReal ≤ kR * ε.toReal :=
          mul_le_mul_of_nonneg_right hk2 hε0.le
        have hdiv : M ^ 2 / ε.toReal * ε.toReal = M ^ 2 := div_mul_cancel₀ _ hε0.ne'
        nlinarith only [hmul, hdiv, hε0]
    _ = ε := ENNReal.ofReal_toReal hεt

/-- On a proper metric space, every `W₂`-bounded sequence of quadratic laws has a
narrowly convergent subsequence in `Wasserstein Y 2` along which `W₂` is lower
semicontinuous and the mean of every Lipschitz potential converges. -/
theorem narrow_compact_of_bounded_wasserstein (o : Y) {μs : ℕ → Wasserstein Y 2} {M : ℝ}
    (hbd : ∀ n, dist (μs n) (Wasserstein.dirac 2 o) ≤ M) :
    ∃ (μ : Wasserstein Y 2) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ (μs (φ n)).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) ∧
      (∀ ν : Wasserstein Y 2,
        dist ν μ ≤ atTop.liminf (fun n ↦ dist ν (μs (φ n))) ∧
        dist ν μ ^ 2 ≤ atTop.liminf (fun n ↦ dist ν (μs (φ n)) ^ 2)) ∧
      (∀ {K : ℝ≥0} {V : Y → ℝ}, LipschitzWith K V →
        Tendsto (fun n ↦ meanPotential V (μs (φ n))) atTop (𝓝 (meanPotential V μ))) := by
  have hp0 : (0 : ℝ) < 2 := by norm_num
  have hmom_bd (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂((μs n).toProbabilityMeasure : Measure Y) ≤
        ENNReal.ofReal (M ^ 2) := by
    rw [lintegral_dist_sq_eq_wassersteinPow o (μs n)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hbd n) 2)
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure Y) : Measure Y) | ν ∈ range (fun n ↦ (μs n).toProbabilityMeasure)} := by
    let C : ℝ≥0 := (M ^ 2).toNNReal
    apply isTightMeasureSet_of_lintegral_rpow_le (p := 2) hp0 o (C := C)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change ∫⁻ x, ENNReal.ofReal (dist x o ^ (2 : ℝ)) ∂((μs n).toProbabilityMeasure : Measure Y) ≤
      ENNReal.ofReal (M ^ 2)
    simpa only [Real.rpow_two] using hmom_bd n
  have hcomp : IsCompact (closure (range (fun n ↦ (μs n).toProbabilityMeasure))) :=
    isCompact_closure_of_isTight htight
  obtain ⟨π, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (x := fun n ↦ (μs n).toProbabilityMeasure) (fun n ↦ subset_closure ⟨n, rfl⟩)
  have radon : RadonSpace Y := (inferInstance : Fact (RadonSpace Y)).out
  have hπ_mom : HasFiniteMoment 2 (π : Measure Y) := by
    refine ⟨o, ?_⟩
    have hlsc := ennreal_le_liminf_of_lowerSemicontinuous (lowerSemicontinuous_wassersteinPow radon 2)
      (hlim.prodMk_nhds (tendsto_const_nhds (x := diracProba o)))
    have hle : liminf (fun n ↦ wassersteinPow 2 (μs (φ n)).toProbabilityMeasure (diracProba o)) atTop ≤
        ENNReal.ofReal (M ^ 2) := by
      apply liminf_le_of_frequently_le'
      refine (Eventually.of_forall fun n ↦ ?_).frequently
      rw [wassersteinPow_dirac_right]
      convert hmom_bd (φ n) using 1
      refine lintegral_congr fun x ↦ ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, Real.rpow_two]
    have hlt : wassersteinPow 2 π (diracProba o) < ⊤ := (hlsc.trans hle).trans_lt ENNReal.ofReal_lt_top
    rw [wassersteinPow_dirac_right] at hlt
    refine (lintegral_congr fun x ↦ ?_).symm ▸ hlt
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
  let μ : Wasserstein Y 2 := ⟨π, hπ_mom⟩
  refine ⟨μ, φ, hφ, hlim, ?_, ?_⟩
  · intro ν
    have hbdd : ∀ n, dist ν (μs (φ n)) ≤ dist ν (Wasserstein.dirac 2 o) + M := fun n ↦ by
      have ht := dist_triangle ν (Wasserstein.dirac 2 o) (μs (φ n))
      rw [dist_comm (Wasserstein.dirac 2 o) (μs (φ n))] at ht
      linarith only [ht, hbd (φ n)]
    have h1 : dist ν μ ≤ atTop.liminf (fun n ↦ dist ν (μs (φ n))) := by
      have hlsc := ennreal_le_liminf_of_lowerSemicontinuous (lowerSemicontinuous_wasserstein radon hp0.le)
        ((tendsto_const_nhds (x := ν.toProbabilityMeasure)).prodMk_nhds hlim)
      change wasserstein 2 ν.toProbabilityMeasure μ.toProbabilityMeasure ≤
        atTop.liminf (fun n ↦ wasserstein 2 ν.toProbabilityMeasure (μs (φ n)).toProbabilityMeasure) at hlsc
      have h_eq : wasserstein 2 ν.toProbabilityMeasure μ.toProbabilityMeasure = ENNReal.ofReal (dist ν μ) := by
        rw [← Wasserstein.edist_eq, edist_dist]
      have h_eq_n (n : ℕ) :
          wasserstein 2 ν.toProbabilityMeasure (μs (φ n)).toProbabilityMeasure =
            ENNReal.ofReal (dist ν (μs (φ n))) := by
        rw [← Wasserstein.edist_eq, edist_dist]
      simp_rw [h_eq, h_eq_n] at hlsc
      apply le_of_forall_lt_imp_le_of_dense
      intro c hc
      apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hbdd)
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact Eventually.of_forall fun _ ↦ hc0.le.trans dist_nonneg
      · have hlt : ENNReal.ofReal c < atTop.liminf (fun n ↦ ENNReal.ofReal (dist ν (μs (φ n)))) :=
          ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hc)).mpr hc).trans_le hlsc
        exact (eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ by
          by_contra! hlt_u
          exact hn.not_ge (ENNReal.ofReal_le_ofReal hlt_u.le)
    have h2 : dist ν μ ^ 2 ≤ atTop.liminf (fun n ↦ dist ν (μs (φ n)) ^ 2) := by
      have hlsc := ennreal_le_liminf_of_lowerSemicontinuous (lowerSemicontinuous_wassersteinPow radon 2)
        ((tendsto_const_nhds (x := ν.toProbabilityMeasure)).prodMk_nhds hlim)
      change wassersteinPow 2 ν.toProbabilityMeasure μ.toProbabilityMeasure ≤
        atTop.liminf (fun n ↦ wassersteinPow 2 ν.toProbabilityMeasure (μs (φ n)).toProbabilityMeasure) at hlsc
      have h_eq : wassersteinPow 2 ν.toProbabilityMeasure μ.toProbabilityMeasure =
          ENNReal.ofReal (dist ν μ ^ 2) := by
        rw [← wasserstein_rpow hp0, ← Wasserstein.edist_eq, edist_dist,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, Real.rpow_two]
      have h_eq_n (n : ℕ) :
          wassersteinPow 2 ν.toProbabilityMeasure (μs (φ n)).toProbabilityMeasure =
            ENNReal.ofReal (dist ν (μs (φ n)) ^ 2) := by
        rw [← wasserstein_rpow hp0, ← Wasserstein.edist_eq, edist_dist,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, Real.rpow_two]
      simp_rw [h_eq, h_eq_n] at hlsc
      apply le_of_forall_lt_imp_le_of_dense
      intro c hc
      apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦ pow_le_pow_left₀ dist_nonneg (hbdd n) 2)
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact Eventually.of_forall fun _ ↦ hc0.le.trans (sq_nonneg _)
      · have hlt : ENNReal.ofReal c < atTop.liminf (fun n ↦ ENNReal.ofReal (dist ν (μs (φ n)) ^ 2)) :=
          ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hc)).mpr hc).trans_le hlsc
        exact (eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ by
          by_contra! hlt_u
          exact hn.not_ge (ENNReal.ofReal_le_ofReal hlt_u.le)
    exact ⟨h1, h2⟩
  · intro K V hV
    have hUI : UnifIntegrableWRT (fun x ↦ ENNReal.ofReal (dist x o))
        (range fun n ↦ ((μs (φ n)).toProbabilityMeasure : Measure Y)) := by
      apply unifIntegrable_dist_of_sq_bound o
      rintro _ ⟨n, rfl⟩
      exact hmom_bd (φ n)
    have hmr : Measurable (fun x : Y ↦ ENNReal.ofReal (dist x o)) := by fun_prop
    have hle_liminf {W : Y → ℝ} (hW : LipschitzWith K W) :
        meanPotential W μ ≤ atTop.liminf (fun n ↦ meanPotential W (μs (φ n))) := by
      let b : ℝ≥0 := (|W o|).toNNReal
      have hneg (x : Y) : (-((W x : ℝ) : EReal)).toENNReal ≤
          (b : ℝ≥0∞) + (K : ℝ≥0∞) * ENNReal.ofReal (dist x o) := by
        have h1 : -(|W o| + K * dist x o) ≤ W x := by
          have hd := hW.dist_le_mul x o
          rw [Real.dist_eq] at hd
          linarith only [(abs_le.mp hd).1, neg_abs_le (W o)]
        have h2 : (-((W x : ℝ) : EReal)).toENNReal ≤ ENNReal.ofReal (|W o| + K * dist x o) := by
          rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal (by linarith only [h1])
        refine h2.trans_eq ?_
        rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg),
          ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
        rfl
      have hUIW : UnifIntegrableWRT (fun x ↦ (-((W x : ℝ) : EReal)).toENNReal)
          (range fun n ↦ ((μs (φ n)).toProbabilityMeasure : Measure Y)) :=
        (hUI.const_add_mul hmr b K).mono_fun hneg
      have hcont : LowerSemicontinuous (fun x ↦ (W x : EReal)) :=
        (EReal.continuous_coe_iff.mpr hW.continuous).lowerSemicontinuous
      have hE := (erealIntegral_le_liminf hlim hcont hUIW).1
      change erealIntegral (μ.toProbabilityMeasure : Measure Y) (fun x ↦ (W x : EReal)) ≤
        atTop.liminf (fun n ↦ erealIntegral ((μs (φ n)).toProbabilityMeasure : Measure Y) (fun x ↦ (W x : EReal))) at hE
      have hconv_eq (ν : Wasserstein Y 2) :
          erealIntegral (ν.toProbabilityMeasure : Measure Y) (fun x ↦ (W x : EReal)) =
            (meanPotential W ν : EReal) :=
        erealIntegral_coe (integrable_meanPotential hW ν)
      simp_rw [hconv_eq] at hE
      have hbdW (n : ℕ) : |meanPotential W (μs (φ n))| ≤ |meanPotential W (Wasserstein.dirac 2 o)| + K * M := by
        have hL := (meanPotential_lipschitz hW).dist_le_mul (μs (φ n)) (Wasserstein.dirac 2 o)
        rw [Real.dist_eq] at hL
        have h1 := (abs_sub_abs_le_abs_sub _ _).trans hL
        nlinarith only [h1, hbd (φ n), K.2]
      apply le_of_forall_lt_imp_le_of_dense
      intro c hc
      apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦ (abs_le.mp (hbdW n)).2)
      have hlt : (c : EReal) < atTop.liminf (fun n ↦ (meanPotential W (μs (φ n)) : EReal)) :=
        (EReal.coe_lt_coe_iff.mpr hc).trans_le hE
      exact (eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
    have h_lo := hle_liminf hV
    have hVneg : LipschitzWith K (fun x ↦ -V x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hV.dist_le_mul x y
    have h_hi' := hle_liminf hVneg
    have hneg_mean (ν : Wasserstein Y 2) : meanPotential (fun x ↦ -V x) ν = -meanPotential V ν :=
      integral_neg _
    simp_rw [hneg_mean] at h_hi'
    have hbdV (n : ℕ) : |meanPotential V (μs (φ n))| ≤ |meanPotential V (Wasserstein.dirac 2 o)| + K * M := by
      have hL := (meanPotential_lipschitz hV).dist_le_mul (μs (φ n)) (Wasserstein.dirac 2 o)
      rw [Real.dist_eq] at hL
      have h1 := (abs_sub_abs_le_abs_sub _ _).trans hL
      nlinarith only [h1, hbd (φ n), K.2]
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · exact eventually_lt_of_lt_liminf (ha.trans_le h_lo)
        (isBoundedUnder_of ⟨-(|meanPotential V (Wasserstein.dirac 2 o)| + K * M),
          fun n ↦ (abs_le.mp (hbdV n)).1⟩)
    · have hlt : -a < atTop.liminf (fun n ↦ -meanPotential V (μs (φ n))) :=
        (neg_lt_neg ha).trans_le h_hi'
      have hev := eventually_lt_of_lt_liminf hlt
        (isBoundedUnder_of ⟨-(|meanPotential V (Wasserstein.dirac 2 o)| + K * M),
          fun n ↦ by linarith only [(abs_le.mp (hbdV n)).2]⟩)
      exact hev.mono fun n hn ↦ by linarith only [hn]

/-- Exact proximal steps exist for every initial law and every `τ > 0` for any
Lipschitz scalar function of a Lipschitz mean potential on a proper metric space. -/
theorem exists_isMMStep_of_lipschitz_mean {K Lf : ℝ≥0} {V : Y → ℝ} {f : ℝ → ℝ}
    (hV : LipschitzWith K V) (hf : LipschitzWith Lf f) (A : Wasserstein Y 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ X : Wasserstein Y 2, IsMMStep (fun μ ↦ (f (meanPotential V μ) : EReal)) τ A X := by
  let E (μ : Wasserstein Y 2) : ℝ := f (meanPotential V μ)
  let Φ (μ : Wasserstein Y 2) : ℝ := E μ + dist A μ ^ 2 / (2 * τ)
  have hElip : LipschitzWith (Lf * K) E := hf.comp (meanPotential_lipschitz hV)
  have hbelow : ∀ μ : Wasserstein Y 2, E A - τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2 ≤ Φ μ := by
    intro μ
    have h1 : E A - E μ ≤ ((Lf * K : ℝ≥0) : ℝ) * dist A μ := by
      have hd := hElip.dist_le_mul A μ
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans hd
    have hsq : 0 ≤ (dist A μ - τ * ((Lf * K : ℝ≥0) : ℝ)) ^ 2 := sq_nonneg _
    have hdiv : ((Lf * K : ℝ≥0) : ℝ) * dist A μ - τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2 ≤
        dist A μ ^ 2 / (2 * τ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hsq, hτ]
    dsimp only [Φ]
    linarith only [h1, hdiv]
  have : Nonempty (Wasserstein Y 2) := ⟨A⟩
  have hBdd : BddBelow (range Φ) := ⟨E A - τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2, by rintro _ ⟨μ, rfl⟩; exact hbelow μ⟩
  let m := ⨅ μ, Φ μ
  have hm_le (μ : Wasserstein Y 2) : m ≤ Φ μ := ciInf_le hBdd μ
  have hseq (n : ℕ) : ∃ μ : Wasserstein Y 2, Φ μ < m + 1 / ((n : ℝ) + 1) := by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by linarith only [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact exists_lt_of_ciInf_lt hlt
  choose μs hμs using hseq
  obtain ⟨o⟩ := A.toProbabilityMeasure.nonempty
  -- Uniform bound on dist (μs n) (dirac 2 o)
  let R := τ * ((Lf * K : ℝ≥0) : ℝ) + Real.sqrt (2 * τ * (1 + τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2))
  have hA_bd (n : ℕ) : dist A (μs n) ≤ R := by
    have h1 : Φ (μs n) ≤ E A + 1 := by
      have h2 : m ≤ Φ A := hm_le A
      have h3 : Φ A = E A := by simp [Φ]
      have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith only [hμs n, h2, h3, h4]
    have hlip : E A - E (μs n) ≤ ((Lf * K : ℝ≥0) : ℝ) * dist A (μs n) := by
      have hd := hElip.dist_le_mul A (μs n)
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans hd
    have hq : dist A (μs n) ^ 2 / (2 * τ) ≤ ((Lf * K : ℝ≥0) : ℝ) * dist A (μs n) + 1 := by
      dsimp only [Φ] at h1; linarith only [h1, hlip]
    rw [div_le_iff₀ (by positivity)] at hq
    have hsq : (dist A (μs n) - τ * ((Lf * K : ℝ≥0) : ℝ)) ^ 2 ≤
        2 * τ * (1 + τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2) := by
      nlinarith only [hq]
    have hroot : dist A (μs n) - τ * ((Lf * K : ℝ≥0) : ℝ) ≤
        Real.sqrt (2 * τ * (1 + τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2)) := by
      calc dist A (μs n) - τ * ((Lf * K : ℝ≥0) : ℝ)
          ≤ |dist A (μs n) - τ * ((Lf * K : ℝ≥0) : ℝ)| := le_abs_self _
        _ = Real.sqrt ((dist A (μs n) - τ * ((Lf * K : ℝ≥0) : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (2 * τ * (1 + τ * ((Lf * K : ℝ≥0) : ℝ) ^ 2 / 2)) := Real.sqrt_le_sqrt hsq
    dsimp only [R]
    linarith only [hroot]
  let M := dist A (Wasserstein.dirac 2 o) + R
  have hbd (n : ℕ) : dist (μs n) (Wasserstein.dirac 2 o) ≤ M := by
    have htri := dist_triangle (μs n) A (Wasserstein.dirac 2 o)
    rw [dist_comm (μs n) A] at htri
    linarith only [htri, hA_bd n]
  obtain ⟨X, φ, hφ, _, hlsc, hmean⟩ := narrow_compact_of_bounded_wasserstein o hbd
  refine ⟨X, fun ν ↦ ?_⟩
  simp only [mmFunctional, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change Φ X ≤ Φ ν
  have hE_lim : Tendsto (fun n ↦ E (μs (φ n))) atTop (𝓝 (E X)) :=
    (hf.continuous.tendsto _).comp (hmean hV)
  have hΦ_lim : Tendsto (fun n ↦ Φ (μs (φ n))) atTop (𝓝 m) := by
    have h_ub : Tendsto (fun n ↦ m + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 m) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ub
      (fun n ↦ hm_le (μs (φ n))) (fun n ↦ (hμs (φ n)).le)
  have hdist_lim : Tendsto (fun n ↦ dist A (μs (φ n)) ^ 2 / (2 * τ)) atTop (𝓝 (m - E X)) := by
    have h := hΦ_lim.sub hE_lim
    simpa only [Φ, add_sub_cancel_left] using h
  have hdist_sq_lim : Tendsto (fun n ↦ dist A (μs (φ n)) ^ 2) atTop (𝓝 (2 * τ * (m - E X))) := by
    have h := hdist_lim.const_mul (2 * τ)
    simpa only [mul_div_cancel₀ _ (show 2 * τ ≠ 0 by positivity)] using h
  have hlscA := (hlsc A).2
  rw [hdist_sq_lim.liminf_eq] at hlscA
  have hΦX : Φ X ≤ m := by
    dsimp only [Φ]
    have : dist A X ^ 2 / (2 * τ) ≤ m - E X := (div_le_iff₀ (by positivity)).mpr (by linarith only [hlscA])
    linarith only [this]
  exact hΦX.trans (hm_le ν)

/-- If `Y` is a proper geodesic space, then `Wasserstein Y 2` is a geodesic space. -/
theorem wasserstein_geodesicSpace_of_proper [GeodesicSpace Y] :
    GeodesicSpace (Wasserstein Y 2) := by
  apply geodesicSpace_of_midpoints
  intro μ ν
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  have hmap_id (π : ProbabilityMeasure Y) : π.map id = π :=
    Subtype.ext (by simp [ProbabilityMeasure.toMeasure_map])
  have Iμ : Integrable (fun p : Y ↦ dist p o ^ 2) (μ.toProbabilityMeasure : Measure Y) :=
    integrable_mapped_radius μ.toProbabilityMeasure measurable_id
      ((hmap_id μ.toProbabilityMeasure).symm ▸ μ.hasFiniteMoment) o
  have Iν : Integrable (fun p : Y ↦ dist p o ^ 2) (ν.toProbabilityMeasure : Measure Y) :=
    integrable_mapped_radius ν.toProbabilityMeasure measurable_id
      ((hmap_id ν.toProbabilityMeasure).symm ▸ ν.hasFiniteMoment) o
  let q := finiteQuantizer o
  let μn (n : ℕ) : Wasserstein Y 2 :=
    labelLaw (rangeWeights μ.toProbabilityMeasure (q n)) (fun i ↦ i.val)
  let νn (n : ℕ) : Wasserstein Y 2 :=
    labelLaw (rangeWeights ν.toProbabilityMeasure (q n)) (fun i ↦ i.val)
  have hμn : Tendsto μn atTop (𝓝 μ) :=
    tendsto_quantized_law μ.toProbabilityMeasure o Iμ LipschitzWith.id (hmap_id _)
  have hνn : Tendsto νn atTop (𝓝 ν) :=
    tendsto_quantized_law ν.toProbabilityMeasure o Iν LipschitzWith.id (hmap_id _)
  -- For each n, build a metric midpoint m_n of (μn n, νn n) using finite support
  have hmid_n (n : ℕ) : ∃ m : Wasserstein Y 2,
      dist (μn n) m ≤ dist (μn n) (νn n) / 2 ∧ dist m (νn n) ≤ dist (μn n) (νn n) / 2 := by
    have radon : RadonSpace Y := (inferInstance : Fact (RadonSpace Y)).out
    obtain ⟨plan, opt⟩ := exists_mem_optimalPlans radon radon
      (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
      (μn n).toProbabilityMeasure (νn n).toProbabilityMeasure
    let S₁ : Finset Y := (q n).range
    let S₂ : Finset Y := (q n).range
    let P : Finset (Y × Y) := S₁ ×ˢ S₂
    -- Choose a midpoint for every pair in Y × Y, restricted to P (hence measurable!)
    have hex (p : Y × Y) : ∃ z : Y, dist p.1 z ≤ dist p.1 p.2 / 2 ∧ dist z p.2 ≤ dist p.1 p.2 / 2 := by
      obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic p.1 p.2
      refine ⟨γ (1 / 2), ?_, ?_⟩
      · have h := hγ.1.dist_zero_left (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        rw [hγ.2.1, hγ.2.2] at h; linarith only [h]
      · have h := hγ.1.dist_one_right (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
        rw [hγ.2.1, hγ.2.2] at h; linarith only [h]
    choose rawMid hrawMid using hex
    classical
    let f (p : Y × Y) : Y := if p ∈ P then rawMid p else o
    have hf_meas : Measurable f := by
      intro s hs
      have hdecomp : f ⁻¹' s =
          ((P : Set (Y × Y)) ∩ (rawMid ⁻¹' s)) ∪ ((P : Set (Y × Y))ᶜ ∩ (fun _ : Y × Y ↦ o) ⁻¹' s) := by
        ext p
        by_cases hp : p ∈ P <;> simp [f, hp]
      rw [hdecomp]
      exact ((Finset.finite_toSet P).subset inter_subset_left).measurableSet.union
        (P.measurableSet.compl.inter (measurable_const hs))
    have hP_ae : ∀ᵐ p ∂plan.toMeasure, p ∈ P := by
      have ae1 : ∀ᵐ p ∂plan.toMeasure, p.1 ∈ S₁ := by
        have hm : plan.toMeasure.fst (S₁ : Set Y)ᶜ = 0 := by
          rw [opt.1.1]
          change ((rangeWeights μ.toProbabilityMeasure (q n)).toMeasure.map (fun i : S₁ ↦ i.val)) (S₁ : Set Y)ᶜ = 0
          rw [Measure.map_apply measurable_subtype_coe S₁.measurableSet.compl]
          have hemp : (fun i : S₁ ↦ i.val) ⁻¹' (S₁ : Set Y)ᶜ = ∅ := by
            ext i; simp
          rw [hemp, measure_empty]
        rw [Measure.fst, Measure.map_apply measurable_fst S₁.measurableSet.compl] at hm
        exact measure_mono_null (fun _ hp ↦ hp) hm
      have ae2 : ∀ᵐ p ∂plan.toMeasure, p.2 ∈ S₂ := by
        have hm : plan.toMeasure.snd (S₂ : Set Y)ᶜ = 0 := by
          rw [opt.1.2]
          change ((rangeWeights ν.toProbabilityMeasure (q n)).toMeasure.map (fun i : S₂ ↦ i.val)) (S₂ : Set Y)ᶜ = 0
          rw [Measure.map_apply measurable_subtype_coe S₂.measurableSet.compl]
          have hemp : (fun i : S₂ ↦ i.val) ⁻¹' (S₂ : Set Y)ᶜ = ∅ := by
            ext i; simp
          rw [hemp, measure_empty]
        rw [Measure.snd, Measure.map_apply measurable_snd S₂.measurableSet.compl] at hm
        exact measure_mono_null (fun _ hp ↦ hp) hm
      filter_upwards [ae1, ae2] with p h1 h2
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    have hmom : HasFiniteMoment 2 (plan.map f : Measure Y) := by
      have hrad_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Y × Y, dist (f p) o ≤ B := by
        let imgs : Finset ℝ := insert 0 (P.image fun p ↦ dist (rawMid p) o)
        have hne : imgs.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
        refine ⟨imgs.max' hne, Finset.le_max' imgs 0 (Finset.mem_insert_self _ _), fun p ↦ ?_⟩
        by_cases hp : p ∈ P
        · simp only [f, hp, ↓reduceIte]
          exact Finset.le_max' imgs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        · simp only [f, hp, ↓reduceIte, dist_self]
          exact Finset.le_max' imgs 0 (Finset.mem_insert_self _ _)
      obtain ⟨B, hB, hbd_f⟩ := hrad_bd
      refine hasFiniteMoment_of_mapped_radius plan hf_meas o ?_
      exact (integrable_const (B ^ 2)).mono'
        ((hf_meas.dist measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_sq]
          exact pow_le_pow_left₀ dist_nonneg (hbd_f p) 2)
    let m : Wasserstein Y 2 := ⟨plan.map f, hmom⟩
    have marg1 : plan.map Prod.fst = (μn n).toProbabilityMeasure := Subtype.ext opt.1.1
    have marg2 : plan.map Prod.snd = (νn n).toProbabilityMeasure := Subtype.ext opt.1.2
    have hcost_int : Integrable (fun p : Y × Y ↦ dist p.1 p.2 ^ 2) plan.toMeasure :=
      integrable_mapped_distance plan measurable_fst measurable_snd
        (marg1.symm ▸ (μn n).hasFiniteMoment) (marg2.symm ▸ (νn n).hasFiniteMoment)
    refine ⟨m, ?_, ?_⟩
    · apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      have h1 := wasserstein_sq_le_particle_cost plan measurable_fst hf_meas
        (μ := μn n) (ν := m) marg1 rfl
      have h2 : ∫ p, dist p.1 (f p) ^ 2 ∂plan.toMeasure ≤ ∫ p, (dist p.1 p.2 / 2) ^ 2 ∂plan.toMeasure := by
        apply integral_mono_ae
          (integrable_mapped_distance plan measurable_fst hf_meas (marg1.symm ▸ (μn n).hasFiniteMoment) hmom)
          (by simpa only [div_pow] using hcost_int.div_const (2 ^ 2))
        filter_upwards [hP_ae] with p hp
        simp only [f, hp, ↓reduceIte]
        exact pow_le_pow_left₀ dist_nonneg (hrawMid p).1 2
      have h3 : ∫ p, (dist p.1 p.2 / 2) ^ 2 ∂plan.toMeasure = (dist (μn n) (νn n) / 2) ^ 2 := by
        simp_rw [div_pow]
        rw [integral_div, (optimal_iff_coupling_cost_eq opt.1).mp opt]
      exact (h1.trans h2).trans_eq h3
    · apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      have h1 := wasserstein_sq_le_particle_cost plan hf_meas measurable_snd
        (μ := m) (ν := νn n) rfl marg2
      have h2 : ∫ p, dist (f p) p.2 ^ 2 ∂plan.toMeasure ≤ ∫ p, (dist p.1 p.2 / 2) ^ 2 ∂plan.toMeasure := by
        apply integral_mono_ae
          (integrable_mapped_distance plan hf_meas measurable_snd hmom (marg2.symm ▸ (νn n).hasFiniteMoment))
          (by simpa only [div_pow] using hcost_int.div_const (2 ^ 2))
        filter_upwards [hP_ae] with p hp
        simp only [f, hp, ↓reduceIte]
        exact pow_le_pow_left₀ dist_nonneg (hrawMid p).2 2
      have h3 : ∫ p, (dist p.1 p.2 / 2) ^ 2 ∂plan.toMeasure = (dist (μn n) (νn n) / 2) ^ 2 := by
        simp_rw [div_pow]
        rw [integral_div, (optimal_iff_coupling_cost_eq opt.1).mp opt]
      exact (h1.trans h2).trans_eq h3
  choose ms hms using hmid_n
  -- Uniform bound on dist (ms n) (dirac 2 o)
  have hbd_seq : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, dist (ms n) (Wasserstein.dirac 2 o) ≤ M := by
    obtain ⟨M₁, hM₁⟩ := Metric.isBounded_range_iff.mp hμn.cauchySeq.isBounded_range
    obtain ⟨M₂, hM₂⟩ := Metric.isBounded_range_iff.mp hνn.cauchySeq.isBounded_range
    let B := 2 * max 0 M₁ + max 0 M₂ + dist (μn 0) (Wasserstein.dirac 2 o) + dist (μn 0) (νn 0)
    refine ⟨B, by positivity, fun n ↦ ?_⟩
    have h1 : dist (μn n) (μn 0) ≤ max 0 M₁ := (hM₁ n 0).trans (le_max_right _ _)
    have h2 : dist (νn n) (νn 0) ≤ max 0 M₂ := (hM₂ n 0).trans (le_max_right _ _)
    have h3 : dist (μn n) (νn n) ≤ max 0 M₁ + max 0 M₂ + dist (μn 0) (νn 0) := by
      have t1 := dist_triangle (μn n) (μn 0) (νn n)
      have t2 := dist_triangle (μn 0) (νn 0) (νn n)
      rw [dist_comm (νn 0) (νn n)] at t2
      linarith only [t1, t2, h1, h2]
    have t3 := dist_triangle (ms n) (μn n) (Wasserstein.dirac 2 o)
    have t4 := dist_triangle (μn n) (μn 0) (Wasserstein.dirac 2 o)
    rw [dist_comm (ms n) (μn n)] at t3
    dsimp only [B]
    linarith only [t3, t4, (hms n).1, h1, h3, le_max_left (0 : ℝ) M₁, le_max_left (0 : ℝ) M₂,
      dist_nonneg (x := μn 0) (y := νn 0)]
  obtain ⟨M, _, hbd⟩ := hbd_seq
  obtain ⟨m, φ, hφ, _, hlsc, _⟩ := narrow_compact_of_bounded_wasserstein o hbd
  refine ⟨m, ?_, ?_⟩
  · have hlim_ub : Tendsto (fun n ↦ dist μ (μn (φ n)) + dist (μn (φ n)) (νn (φ n)) / 2)
        atTop (𝓝 (dist μ ν / 2)) := by
      have h1 : Tendsto (fun n ↦ dist μ (μn (φ n))) atTop (𝓝 0) := by
        simpa only [dist_self, Function.comp_def] using
          ((tendsto_const_nhds (x := μ)).dist (hμn.comp hφ.tendsto_atTop))
      have h2 : Tendsto (fun n ↦ dist (μn (φ n)) (νn (φ n)) / 2) atTop (𝓝 (dist μ ν / 2)) :=
        ((hμn.comp hφ.tendsto_atTop).dist (hνn.comp hφ.tendsto_atTop)).div_const 2
      simpa only [zero_add] using h1.add h2
    have hle_n (n : ℕ) : dist μ (ms (φ n)) ≤ dist μ (μn (φ n)) + dist (μn (φ n)) (νn (φ n)) / 2 := by
      linarith only [dist_triangle μ (μn (φ n)) (ms (φ n)), (hms (φ n)).1]
    refine (hlsc μ).1.trans ?_
    rw [← hlim_ub.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hle_n)
      (isBoundedUnder_of ⟨0, fun _ ↦ dist_nonneg⟩)
      hlim_ub.isCoboundedUnder_ge
  · rw [dist_comm m ν]
    have hlim_ub : Tendsto (fun n ↦ dist ν (νn (φ n)) + dist (μn (φ n)) (νn (φ n)) / 2)
        atTop (𝓝 (dist μ ν / 2)) := by
      have h1 : Tendsto (fun n ↦ dist ν (νn (φ n))) atTop (𝓝 0) := by
        simpa only [dist_self, Function.comp_def] using
          ((tendsto_const_nhds (x := ν)).dist (hνn.comp hφ.tendsto_atTop))
      have h2 : Tendsto (fun n ↦ dist (μn (φ n)) (νn (φ n)) / 2) atTop (𝓝 (dist μ ν / 2)) :=
        ((hμn.comp hφ.tendsto_atTop).dist (hνn.comp hφ.tendsto_atTop)).div_const 2
      simpa only [zero_add] using h1.add h2
    have hle_n (n : ℕ) : dist ν (ms (φ n)) ≤ dist ν (νn (φ n)) + dist (μn (φ n)) (νn (φ n)) / 2 := by
      have ht := dist_triangle ν (νn (φ n)) (ms (φ n))
      rw [dist_comm (νn (φ n)) (ms (φ n))] at ht
      linarith only [ht, (hms (φ n)).2]
    refine (hlsc ν).1.trans ?_
    rw [← hlim_ub.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hle_n)
      (isBoundedUnder_of ⟨0, fun _ ↦ dist_nonneg⟩)
      hlim_ub.isCoboundedUnder_ge

end ProperCompactness

end CurvatureSign.Transport
