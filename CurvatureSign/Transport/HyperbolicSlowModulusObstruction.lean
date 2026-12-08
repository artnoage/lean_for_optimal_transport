module

public import CurvatureSign.Transport.HyperbolicOrdinaryObstruction
public import CurvatureSign.Transport.CommonBaseCurve
public import CurvatureSign.Transport.HyperbolicCAT0
public import CurvatureSign.Metric.StepCredits

/-!
# No finite-chain comparison near Dirac masses of `W₂(ℍ)` (Theorem `t:hyp-chain`)

Formalizes Theorem `t:hyp-chain` of the paper: on every set containing a positive-radius Dirac
ball `B_ρ(δ_z) ⊆ W₂(ℍ)`, the finite-chain inequality of `FiniteChainComparison` (the hypothesis
of `t:chain-generation`) fails for **every** modulus `ω : ℝ → ℝ` with
`Tendsto ω (𝓝[>] 0) (𝓝 0)` (no matter how slowly `ω(h) → 0`), and
consequently every uniformly `L`-bounded (possibly non-exact) oriented edge assignment
`S : W₂ → W₂ → W₂ → ℝ` with ordinary credit `upProd` also fails there
(`hyperbolic_no_edge_assignment_of_ball_subset` for a general energy,
`hyperbolic_no_nonexact_edge_split` for `φ ≡ 0`). Remark `r:hyp-chain-halfplane` is not
formalized.

The proof decouples the mass-speed parameter `q ↓ 0` from a fixed large train size `n`
(chosen from `Λ, ρ` alone), sending `E = (ρ / 2) √(n + 1) / q → ∞` so the step size `2 q → 0`
removes both the quadratic error `8 c K q` and the modulus term `2 K ω(2 q)` at fixed `n` while
the switch-slope lower bound stays `Ω(ρ √(n + 1)) > 4 Λ`.

Author: antigravity (docstrings aligned with the paper, and the edge-assignment corollary for a
general energy, by claude, 2026-12-08)
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real Filter Topology MeasureTheory GradientFlows EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped UpperHalfPlane BigOperators

/-! ### Section 1: Universal first-variation pairing bound and monotonicity of `transverseCost'` -/

/-- If `s ↦ Fsq w (ξ s)` has right derivative `D` at `0` along a minimizing chord `ξ : x → a`,
then `upProd ξ η ≤ -D` for every minimizing observer chord `η : x → w`. -/
theorem upProd_le_neg_deriv {X : Type*} [MetricSpace X] {a x w : X} {ξ η : ℝ → X} {D : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w)
    (hderiv : HasDerivWithinAt (fun s ↦ Fsq w (ξ s)) D (Ioi 0) 0) :
    upProd ξ η ≤ -D := by
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv
  have hle : ∀ ε > 0, D ≤ -upProd ξ η + ε := by
    intro ε hε
    apply le_of_tendsto htend
    filter_upwards [cp_firstvar_eventually hξ.1 (hξ.2.1.symm ▸ hη) hε, self_mem_nhdsWithin] with s hs _
    rw [slope_def_field, sub_zero]
    have hdiv : (Fsq w (ξ s) - Fsq w (ξ 0)) / s = (dist (ξ s) w ^ 2 - dist (ξ 0) w ^ 2) / (2 * s) := by
      unfold Fsq; ring
    rw [hdiv]
    exact hs
  have hD : D ≤ -upProd ξ η := le_of_forall_pos_le_add hle
  linarith only [hD]

/-- Derivative of `transverseCost B` is monotone on `ℝ` for every `B > 0`. -/
private theorem monotone_transverseCost_deriv {B : ℝ} (hB : 0 < B) :
    Monotone (fun u ↦ tanh u * radialFactor (transverseDist B u)) := by
  let g := fun u ↦ tanh u * radialFactor (transverseDist B u)
  have hodd : ∀ u : ℝ, g (-u) = -g u := by
    intro u; simp only [g, tanh_neg, transverseDist_even, neg_mul]
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u := by
    intro u hu
    have hd_pos : 0 < transverseDist B u :=
      (lt_of_lt_of_le hB (le_abs_self B)).trans_le (transverseDist_bounds B u).1
    have hrf_pos : 0 ≤ radialFactor (transverseDist B u) :=
      hd_pos.le.trans (radialFactor_bounds hd_pos).1
    rw [show g u = tanh u * radialFactor (transverseDist B u) from rfl, tanh_eq_sinh_div_cosh]
    exact mul_nonneg (div_nonneg (sinh_nonneg_iff.mpr hu) (cosh_pos u).le) hrf_pos
  have hmono_nn : MonotoneOn g (Ici 0) := by
    intro u hu v hv huv
    have hdu : 0 < transverseDist B u :=
      (lt_of_lt_of_le hB (le_abs_self B)).trans_le (transverseDist_bounds B u).1
    have hdv : 0 < transverseDist B v :=
      (lt_of_lt_of_le hB (le_abs_self B)).trans_le (transverseDist_bounds B v).1
    have htanh_le : tanh u ≤ tanh v := by
      have hderiv : ∀ x : ℝ, HasDerivAt tanh ((cosh x)⁻¹ ^ 2) x := by
        intro x
        rw [show tanh = fun y ↦ sinh y / cosh y by ext y; exact tanh_eq_sinh_div_cosh y]
        have hd := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
        refine hd.congr_deriv ?_
        have hcs := cosh_sq_sub_sinh_sq x
        field_simp [(cosh_pos x).ne']
        linarith only [hcs]
      exact monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
        (fun x ↦ by rw [(hderiv x).deriv]; positivity) huv
    have hdist_le : transverseDist B u ≤ transverseDist B v := by
      have hc : cosh (transverseDist B u) ≤ cosh (transverseDist B v) := by
        rw [cosh_transverseDist, cosh_transverseDist]
        have hcu : cosh u ≤ cosh v := by
          rw [cosh_le_cosh, abs_of_nonneg hu, abs_of_nonneg hv]; exact huv
        exact mul_le_mul_of_nonneg_left hcu (cosh_pos B).le
      rwa [cosh_le_cosh, abs_of_nonneg hdu.le, abs_of_nonneg hdv.le] at hc
    have hrf_le : radialFactor (transverseDist B u) ≤ radialFactor (transverseDist B v) :=
      radialFactor_strictMono.monotoneOn hdu hdv hdist_le
    have htu_nn : 0 ≤ tanh u := by
      rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr hu) (cosh_pos u).le
    exact mul_le_mul htanh_le hrf_le (hdu.le.trans (radialFactor_bounds hdu).1)
      (htu_nn.trans htanh_le)
  intro u v huv
  rcases le_total 0 u with hu | hu
  · exact hmono_nn hu (hu.trans huv) huv
  · rcases le_total 0 v with hv | hv
    · have h1 : g u ≤ 0 := by
        have := hnn (-u) (neg_nonneg.mpr hu); rw [hodd] at this; linarith only [this]
      exact h1.trans (hnn v hv)
    · have h1 := hmono_nn (neg_nonneg.mpr hv) (neg_nonneg.mpr hu) (neg_le_neg huv)
      rw [hodd, hodd] at h1
      linarith only [h1]

/-- One-step convexity lower bound for `transverseCost Z` over a step of length `2`. -/
private theorem transverseCost_step_lower {Z : ℝ} (hZ : 0 < Z) (a : ℝ) :
    2 * (tanh a * radialFactor (transverseDist Z a) -
      tanh (a + 2) * radialFactor (transverseDist Z (a + 2))) ≤
    (transverseCost Z (a + 2) - transverseCost Z a) -
      2 * (tanh (a + 2) * radialFactor (transverseDist Z (a + 2))) := by
  have hlt : a < a + 2 := by linarith
  obtain ⟨c, ⟨hac, _⟩, hc⟩ := exists_hasDerivAt_eq_slope (transverseCost Z)
    (fun u ↦ tanh u * radialFactor (transverseDist Z u)) hlt
    (fun x _ ↦ (hasDerivAt_transverseCost hZ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_transverseCost hZ x)
  have hdiff : transverseCost Z (a + 2) - transverseCost Z a =
      2 * (tanh c * radialFactor (transverseDist Z c)) := by
    rw [show a + 2 - a = 2 by ring] at hc
    have := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hc
    linarith only [this]
  have hmono := monotone_transverseCost_deriv hZ hac.le
  linarith only [hdiff, hmono]

/-- Bound on `|tanh u * radialFactor (transverseDist Z u)|` on `[-2n, 2n]`. -/
private theorem abs_transverseCost_deriv_le {Z u M : ℝ} (hZ : 0 < Z) (hu : |u| ≤ M) :
    |tanh u * radialFactor (transverseDist Z u)| ≤ Z + M + 1 := by
  have hd_pos : 0 < transverseDist Z u :=
    (lt_of_lt_of_le hZ (le_abs_self Z)).trans_le (transverseDist_bounds Z u).1
  have hrf_pos : 0 ≤ radialFactor (transverseDist Z u) :=
    hd_pos.le.trans (radialFactor_bounds hd_pos).1
  have htanh_le : |tanh u| ≤ 1 := by
    rw [tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (cosh_pos u), div_le_one (cosh_pos u)]
    rw [abs_le]
    exact ⟨by linarith only [cosh_add_sinh u, (exp_pos u).le],
      by linarith only [cosh_sub_sinh u, (exp_pos (-u)).le]⟩
  have hrf_le : radialFactor (transverseDist Z u) ≤ Z + M + 1 := by
    have h1 := (radialFactor_bounds hd_pos).2
    have h2 := (transverseDist_bounds Z u).2
    rw [abs_of_pos hZ] at h2
    linarith only [h1, h2, hu]
  rw [abs_mul, abs_of_nonneg hrf_pos]
  exact (mul_le_of_le_one_left hrf_pos htanh_le).trans hrf_le

/-- Telescoping lower bound on the baseline discrepancy over `K` steps of length `2`. -/
private theorem trainBaseline_discrepancy_lower {n K : ℕ} {Z δ : ℝ} (hZ : 0 < Z)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hKn : K + 1 ≤ n) :
    let t : ℕ → ℝ := fun j ↦ 2 * (j : ℝ) + 1 + δ;
    -(4 * ((n : ℝ) + 1) * (Z + 2 * (n : ℝ) + 1)) ≤
      (trainBaseline n Z (t K) - trainBaseline n Z (t 0)) -
        ∑ j ∈ Finset.range K, 2 * deriv (trainBaseline n Z) (t (j + 1)) := by
  intro t
  have hderiv_eq : ∀ s : ℝ, deriv (trainBaseline n Z) s =
      ∑ i : Fin (n + 1), tanh (s - 2 * i.val) * radialFactor (transverseDist Z (s - 2 * i.val)) := by
    intro s
    have hd : HasDerivAt (trainBaseline n Z)
        (∑ i : Fin (n + 1), tanh (s - 2 * i.val) * radialFactor (transverseDist Z (s - 2 * i.val))) s := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_transverseCost hZ (s - 2 * i.val)).comp s ((hasDerivAt_id s).sub_const _)
    exact hd.deriv
  have htel_i (i : Fin (n + 1)) :
      -(4 * (Z + 2 * (n : ℝ) + 1)) ≤
        (transverseCost Z (t K - 2 * i.val) - transverseCost Z (t 0 - 2 * i.val)) -
          ∑ j ∈ Finset.range K,
            2 * (tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val))) := by
    have hstep (j : ℕ) :
        2 * (tanh (t j - 2 * i.val) * radialFactor (transverseDist Z (t j - 2 * i.val)) -
          tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val))) ≤
        (transverseCost Z (t (j + 1) - 2 * i.val) - transverseCost Z (t j - 2 * i.val)) -
          2 * (tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val))) := by
      have heq : t (j + 1) - 2 * i.val = (t j - 2 * i.val) + 2 := by
        dsimp only [t]; push_cast; ring
      rw [heq]
      exact transverseCost_step_lower hZ (t j - 2 * i.val)
    have hsum := Finset.sum_le_sum (s := Finset.range K) (fun j _ ↦ hstep j)
    have htel_lhs : ∑ j ∈ Finset.range K,
        2 * (tanh (t j - 2 * i.val) * radialFactor (transverseDist Z (t j - 2 * i.val)) -
          tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val))) =
        2 * (tanh (t 0 - 2 * i.val) * radialFactor (transverseDist Z (t 0 - 2 * i.val)) -
          tanh (t K - 2 * i.val) * radialFactor (transverseDist Z (t K - 2 * i.val))) := by
      rw [← Finset.mul_sum]
      congr 1
      have haux : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (tanh (t j - 2 * i.val) * radialFactor (transverseDist Z (t j - 2 * i.val)) -
            tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val))) =
          tanh (t 0 - 2 * i.val) * radialFactor (transverseDist Z (t 0 - 2 * i.val)) -
            tanh (t m - 2 * i.val) * radialFactor (transverseDist Z (t m - 2 * i.val)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact haux K
    have htel_rhs : ∑ j ∈ Finset.range K,
        (transverseCost Z (t (j + 1) - 2 * i.val) - transverseCost Z (t j - 2 * i.val)) =
        transverseCost Z (t K - 2 * i.val) - transverseCost Z (t 0 - 2 * i.val) := by
      have haux : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (transverseCost Z (t (j + 1) - 2 * i.val) - transverseCost Z (t j - 2 * i.val)) =
          transverseCost Z (t m - 2 * i.val) - transverseCost Z (t 0 - 2 * i.val) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact haux K
    rw [htel_lhs, Finset.sum_sub_distrib, htel_rhs] at hsum
    have h0_bd : |t 0 - 2 * (i.val : ℝ)| ≤ 2 * (n : ℝ) := by
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      dsimp only [t]; simp only [Nat.cast_zero, mul_zero, zero_add]; rw [abs_le]
      exact ⟨by linarith only [hi, hδ0], by linarith only [h0, hδ1, hn1]⟩
    have hK_bd : |t K - 2 * (i.val : ℝ)| ≤ 2 * (n : ℝ) := by
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hK_le : (K : ℝ) + 1 ≤ n := by exact_mod_cast hKn
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      dsimp only [t]; rw [abs_le]
      exact ⟨by linarith only [hi, hδ0, hK0], by linarith only [h0, hδ1, hK_le]⟩
    have hb0 := abs_transverseCost_deriv_le hZ h0_bd
    have hbK := abs_transverseCost_deriv_le hZ hK_bd
    have hlo0 := neg_le_of_abs_le hb0
    have hhiK := le_of_abs_le hbK
    linarith only [hsum, hlo0, hhiK]
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ ↦ htel_i i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum_all
  have hrhs_eq :
      ∑ i : Fin (n + 1), ((transverseCost Z (t K - 2 * i.val) - transverseCost Z (t 0 - 2 * i.val)) -
        ∑ j ∈ Finset.range K,
          2 * (tanh (t (j + 1) - 2 * i.val) * radialFactor (transverseDist Z (t (j + 1) - 2 * i.val)))) =
      (trainBaseline n Z (t K) - trainBaseline n Z (t 0)) -
        ∑ j ∈ Finset.range K, 2 * deriv (trainBaseline n Z) (t (j + 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hderiv_eq, Finset.mul_sum]
  rw [hrhs_eq] at hsum_all
  linarith only [hsum_all]

/-! ### Section 2: Zero turn along the unique train geodesic -/

private theorem deltaSq_zero_on_train {n : ℕ} {q Z s₁ s₂ s₃ : ℝ}
    (hq : q ^ 2 ≤ 1) (hq0 : 0 ≤ q) (e : ℍ ≃ᵢ ℍ) (hZ : Z = 10 * ((n : ℝ) + 1))
    (h1 : s₁ ∈ Icc 0 (2 * (n : ℝ))) (h2 : s₂ ∈ Icc 0 (2 * (n : ℝ)))
    (h3 : s₃ ∈ Icc 0 (2 * (n : ℝ))) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (heq : s₂ - s₁ = s₃ - s₂)
    {ξ ζ : ℝ → Wasserstein ℍ 2}
    (hξ : IsGeodesicBetween ξ (trainLaw n hq e Z s₂) (trainLaw n hq e Z s₁))
    (hζ : IsGeodesicBetween ζ (trainLaw n hq e Z s₂) (trainLaw n hq e Z s₃)) :
    DeltaSq ξ ζ = 0 := by
  let μ := trainLaw n hq e Z
  have hξ_eq : EqOn ξ (fun u ↦ μ ((1 - u) * s₂ + u * s₁)) (Icc 0 1) := by
    intro u hu
    exact trainLaw_unique_chord hq hq0 e hZ h2 h1 hξ ⟨u, hu⟩
  have hζ_eq : EqOn ζ (fun u ↦ μ ((1 - u) * s₂ + u * s₃)) (Icc 0 1) := by
    intro u hu
    exact trainLaw_unique_chord hq hq0 e hZ h2 h3 hζ ⟨u, hu⟩
  have hd_eq : dist (ξ 0) (ξ 1) = dist (ζ 0) (ζ 1) := by
    rw [hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2, trainLaw_dist hq hq0 e hZ h2 h1,
      trainLaw_dist hq hq0 e hZ h2 h3, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr h23), heq]
  have hq_dist : ∀ u ∈ Icc (0 : ℝ) 1,
      dist (ξ u) (ζ u) = u * (dist (ξ 0) (ξ 1) + dist (ζ 0) (ζ 1)) := by
    intro u hu
    have ha : (1 - u) * s₂ + u * s₁ ∈ Icc 0 (2 * (n : ℝ)) :=
      ⟨by nlinarith only [hu.1, hu.2, h1.1, h2.1], by nlinarith only [hu.1, hu.2, h1.2, h2.2]⟩
    have hb : (1 - u) * s₂ + u * s₃ ∈ Icc 0 (2 * (n : ℝ)) :=
      ⟨by nlinarith only [hu.1, hu.2, h2.1, h3.1], by nlinarith only [hu.1, hu.2, h2.2, h3.2]⟩
    rw [hξ_eq hu, hζ_eq hu, hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2,
      trainLaw_dist hq hq0 e hZ ha hb, trainLaw_dist hq hq0 e hZ h2 h1,
      trainLaw_dist hq hq0 e hZ h2 h3]
    have hdiff : ((1 - u) * s₂ + u * s₃) - ((1 - u) * s₂ + u * s₁) = u * ((s₂ - s₁) + (s₃ - s₂)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hu.1,
      abs_of_nonneg (show 0 ≤ (s₂ - s₁) + (s₃ - s₂) by linarith only [h12, h23]),
      abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, abs_of_nonneg (sub_nonneg.mpr h23)]
    ring
  have hnn : 0 ≤ DeltaSq ξ ζ := DeltaSq_nonneg hξ.1 hζ.1 (hξ.2.1.trans hζ.2.1.symm)
  have hup_le : upProd ξ ζ ≤ -(dist (ξ 0) (ξ 1) * dist (ζ 0) (ζ 1)) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hθ⟩ := exists_delta_of_lt_upProd hξ.1 hζ.1 (hξ.2.1.trans hζ.2.1.symm) hlt
    let u := min (δ / 2) (1 / 2)
    have hu0 : 0 < u := lt_min (half_pos hδ) (by norm_num)
    have huδ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hu1 : u ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hgt := hθ u ⟨hu0, huδ⟩ u ⟨hu0, huδ⟩
    unfold Theta at hgt
    rw [hq_dist u ⟨hu0.le, hu1⟩,
      hξ.1.dist_eq 0 zero_mem_unit u ⟨hu0.le, hu1⟩,
      hζ.1.dist_eq 0 zero_mem_unit u ⟨hu0.le, hu1⟩,
      sub_zero, abs_of_pos hu0, mul_pow, mul_pow] at hgt
    have heq' : (u ^ 2 * dist (ξ 0) (ξ 1) ^ 2 + u ^ 2 * dist (ζ 0) (ζ 1) ^ 2 -
        (u * (dist (ξ 0) (ξ 1) + dist (ζ 0) (ζ 1))) ^ 2) / (2 * u * u) =
        -(dist (ξ 0) (ξ 1) * dist (ζ 0) (ζ 1)) := by
      field_simp [hu0.ne']; ring
    linarith only [hgt, heq']
  have hle : DeltaSq ξ ζ ≤ 0 := by
    unfold DeltaSq
    rw [hd_eq] at hup_le ⊢
    linarith only [hup_le]
  exact le_antisymm hle hnn

/-! ### Section 3: Theorem `t:hyp-chain` -/

/-- Exact right derivative of `s ↦ Fsq w (ξ s)` along a backward train chord
`ξ : μ(t_{j+1}) → μ(t_j)` where `t_j = 2 j + 1 + δ` (`δ ∈ (0, 1/4)`). -/
private theorem train_backward_deriv {n : ℕ} {q Z E δ : ℝ}
    (hq : q ^ 2 ≤ 1) (hq0 : 0 ≤ q) (e : ℍ ≃ᵢ ℍ) (hZ : Z = 10 * ((n : ℝ) + 1))
    (hZE : Z ≤ E) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {j : ℕ} (hj : j + 2 ≤ n)
    {ξ : ℝ → Wasserstein ℍ 2}
    (hξ : IsGeodesicBetween ξ (trainLaw n hq e Z (2 * (j + 1 : ℕ) + 1 + δ))
      (trainLaw n hq e Z (2 * (j : ℝ) + 1 + δ))) :
    HasDerivWithinAt (fun s ↦ Fsq (trainObserver n hq e Z E) (ξ s))
      (-2 * trainWeight n q * (deriv (trainBaseline n Z) (2 * (j + 1 : ℕ) + 1 + δ) -
        switchSlope Z E (1 - δ))) (Ioi 0) 0 := by
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hZpos : 0 < Z := by linarith only [hZ1]
  have hEpos : 0 < E := hZpos.trans_le hZE
  let t₁ : ℝ := 2 * (j : ℝ) + 1 + δ
  let t₂ : ℝ := 2 * ((j + 1 : ℕ) : ℝ) + 1 + δ
  have ht₂_sub : t₂ - t₁ = 2 := by dsimp [t₁, t₂]; push_cast; ring
  have ht₁_mem : t₁ ∈ Icc 0 (2 * (n : ℝ)) := by
    have hj' : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
    exact ⟨by dsimp [t₁]; positivity, by dsimp [t₁]; linarith only [hj', hδ1]⟩
  have ht₂_mem : t₂ ∈ Icc 0 (2 * (n : ℝ)) := by
    have hj' : (j : ℝ) + 2 ≤ n := by exact_mod_cast hj
    exact ⟨by dsimp [t₂]; positivity, by dsimp [t₂]; push_cast; linarith only [hj', hδ1]⟩
  have hξ_eq : EqOn ξ (fun s ↦ trainLaw n hq e Z (t₂ - 2 * s)) (Icc 0 1) := by
    intro s hs
    have h1 := trainLaw_unique_chord hq hq0 e hZ ht₂_mem ht₁_mem hξ ⟨s, hs⟩
    have hlin : (1 - s) * t₂ + s * t₁ = t₂ - 2 * s := by
      calc (1 - s) * t₂ + s * t₁ = t₂ - s * (t₂ - t₁) := by ring
        _ = t₂ - 2 * s := by rw [ht₂_sub]; ring
    rwa [hlin] at h1
  let k : Fin (n + 1) := ⟨j + 2, by omega⟩
  have hbase_diff : HasDerivAt (trainBaseline n Z) (deriv (trainBaseline n Z) t₂) t₂ := by
    have hd : DifferentiableAt ℝ (trainBaseline n Z) t₂ := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact ((hasDerivAt_transverseCost hZpos _).comp t₂ ((hasDerivAt_id t₂).sub_const _)).differentiableAt
    exact hd.hasDerivAt
  let φ_fn : ℝ → ℝ := fun s ↦ trainWeight n q *
    (trainBaseline n Z (t₂ - 2 * s) + switchCost Z E (t₂ - 2 * s - 2 * (k.val : ℝ)))
  have hlin_deriv : HasDerivAt (fun s : ℝ ↦ t₂ - 2 * s) (-2) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) t₂).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact h0.congr_deriv (by ring)
  have hφ_deriv : HasDerivAt φ_fn
      (-2 * trainWeight n q * (deriv (trainBaseline n Z) t₂ - switchSlope Z E (1 - δ))) 0 := by
    have hbase' : HasDerivAt (trainBaseline n Z) (deriv (trainBaseline n Z) t₂) (t₂ - 2 * 0) := by
      simpa only [mul_zero, sub_zero] using hbase_diff
    have h1 : HasDerivAt (fun s ↦ trainBaseline n Z (t₂ - 2 * s))
        (deriv (trainBaseline n Z) t₂ * (-2)) 0 := by
      simpa only [Function.comp_def] using hbase'.comp (0 : ℝ) hlin_deriv
    have h2 : HasDerivAt (fun s ↦ switchCost Z E (t₂ - 2 * s - 2 * (k.val : ℝ)))
        (switchSlope Z E (t₂ - 2 * (k.val : ℝ)) * (-2)) 0 := by
      have hlin2 : HasDerivAt (fun s : ℝ ↦ t₂ - 2 * s - 2 * (k.val : ℝ)) (-2) 0 :=
        hlin_deriv.sub_const _
      have hsc' : HasDerivAt (switchCost Z E) (switchSlope Z E (t₂ - 2 * (k.val : ℝ)))
          (t₂ - 2 * 0 - 2 * (k.val : ℝ)) := by
        simpa only [mul_zero, sub_zero] using hasDerivAt_switchCost hZpos hEpos (t₂ - 2 * (k.val : ℝ))
      simpa only [Function.comp_def] using hsc'.comp (0 : ℝ) hlin2
    have harg : t₂ - 2 * (k.val : ℝ) = -(1 - δ) := by
      dsimp only [t₂, k]; push_cast; ring
    rw [harg, switchSlope_odd] at h2
    have h3 := (h1.add h2).const_mul (trainWeight n q)
    refine h3.congr_deriv ?_
    ring
  refine hφ_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < min (δ / 2) 1 by positivity)] with s hs
    have hs1 : s ≤ 1 := hs.2.le.trans (min_le_right _ _)
    have hsδ : s < δ / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have ht_mem : t₂ - 2 * s ∈ Icc 0 (2 * (n : ℝ)) :=
      ⟨by linarith only [ht₁_mem.1, ht₂_sub, hs1], by linarith only [ht₂_mem.2, hs.1]⟩
    have hnear : |t₂ - 2 * s - 2 * (k.val : ℝ)| ≤ 1 := by
      have heq : t₂ - 2 * s - 2 * (k.val : ℝ) = δ - 1 - 2 * s := by
        dsimp only [t₂, k]; push_cast; ring
      rw [heq, abs_le]
      exact ⟨by linarith only [hsδ], by linarith only [hδ1, hs.1]⟩
    rw [hξ_eq ⟨hs.1.le, hs1⟩]
    have hcost := trainLaw_observer_cost hq e hZ1 hZE ht_mem
    unfold Fsq
    rw [show 1 / 2 * dist (trainLaw n hq e Z (t₂ - 2 * s)) (trainObserver n hq e Z E) ^ 2 =
        dist (trainLaw n hq e Z (t₂ - 2 * s)) (trainObserver n hq e Z E) ^ 2 / 2 by ring,
      hcost, trainProfile, trainMin_eq k hZpos hZE hnear]
  · have hnear0 : |t₂ - 2 * (k.val : ℝ)| ≤ 1 := by
      have heq : t₂ - 2 * (k.val : ℝ) = δ - 1 := by dsimp only [t₂, k]; push_cast; ring
      rw [heq, abs_le]; exact ⟨by linarith only [hδ0], by linarith only [hδ1]⟩
    rw [hξ.2.1]
    have hcost := trainLaw_observer_cost hq e hZ1 hZE ht₂_mem
    unfold Fsq φ_fn
    simp only [mul_zero, sub_zero]
    rw [show 1 / 2 * dist (trainLaw n hq e Z t₂) (trainObserver n hq e Z E) ^ 2 =
        dist (trainLaw n hq e Z t₂) (trainObserver n hq e Z E) ^ 2 / 2 by ring,
      hcost, trainProfile, trainMin_eq k hZpos hZE hnear0]

/-- **Theorem `t:hyp-chain`, first assertion:**
On every set `s ⊆ W₂(ℍ)` containing a positive-radius Dirac ball `Metric.ball (dirac 2 z) ρ`,
and for every `MSConvex φ lam` energy `φ` finite on `Metric.ball (dirac 2 z) ρ`, **no**
`FiniteChainComparison s φ lam back r Λ c ω` can hold — for **any** modulus `ω` with
`Tendsto ω (𝓝[>] 0) (𝓝 0)` (no matter how slowly `ω(h) → 0`). -/
theorem hyperbolic_no_finiteChainComparison_of_ball_subset
    {s : Set (Wasserstein ℍ 2)} (z : ℍ) {ρ : ℝ} (hρ : 0 < ρ)
    (cover : Metric.ball (Wasserstein.dirac 2 z) ρ ⊆ s)
    {φ : Wasserstein ℍ 2 → EReal} {lam : ℝ}
    (hdom : Metric.ball (Wasserstein.dirac 2 z) ρ ⊆ dom φ) (hconv : MSConvex φ lam)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (r Λ c : ℝ) (ω : ℝ → ℝ) :
    ¬ FiniteChainComparison s φ lam back r Λ c ω := by
  intro H
  have hΛ : 0 ≤ Λ := H.Λ_nonneg
  have hc : 0 ≤ c := H.c_nonneg
  have hr : 0 < r := H.r_pos
  have htanh1 : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr one_pos) (cosh_pos 1)
  -- Step 1: Fix `n ≥ 4` large enough (depending ONLY on `Λ, ρ`) so `(K/(n+1)) * (ρ/4) * √(n+1) * tanh 1 > 4 Λ + 1`!
  have hsqrt_grow : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 5) * (ρ / 4) *
      Real.sqrt ((m : ℝ) + 5) * tanh 1) atTop atTop := by
    have hge : ∀ m : ℕ, (1 / 4 : ℝ) * (ρ / 4) * tanh 1 * Real.sqrt ((m : ℝ) + 5) ≤
        ((m : ℝ) + 2) / ((m : ℝ) + 5) * (ρ / 4) * Real.sqrt ((m : ℝ) + 5) * tanh 1 := by
      intro m
      have hfrac : (1 / 4 : ℝ) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 5) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      have hpos : 0 ≤ (ρ / 4) * Real.sqrt ((m : ℝ) + 5) * tanh 1 := by positivity
      have := mul_le_mul_of_nonneg_right hfrac hpos
      linarith only [this]
    have hbase : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) * (ρ / 4) * tanh 1 * Real.sqrt ((m : ℝ) + 5)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.congr fun m ↦ by
            rw [Function.comp_apply, Real.sqrt_eq_rpow])
    exact tendsto_atTop_mono hge hbase
  obtain ⟨m₀, hm₀⟩ := (Filter.tendsto_atTop.mp hsqrt_grow (4 * Λ + 2)).exists
  let n : ℕ := m₀ + 4
  let K : ℕ := n - 2
  have hn4 : 4 ≤ n := by omega
  have hKpos : 0 < K := by omega
  have hK_eq : (K : ℝ) = (m₀ : ℝ) + 2 := by dsimp [K, n]; push_cast; ring
  have hn1_eq : (n : ℝ) + 1 = (m₀ : ℝ) + 5 := by dsimp [n]; push_cast; ring
  have hbig : 4 * Λ + 2 ≤ (K : ℝ) / ((n : ℝ) + 1) * (ρ / 4) * Real.sqrt ((n : ℝ) + 1) * tanh 1 := by
    rw [hK_eq, hn1_eq]; exact hm₀
  let Z : ℝ := 10 * ((n : ℝ) + 1)
  have hZ1 : 1 ≤ Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hZpos : 0 < Z := by linarith only [hZ1]
  obtain ⟨e, he_center⟩ := exists_trainAnchor z Z
  -- Step 2: With `n, Z` FIXED, pick `q > 0` small enough to absorb `ω(2 q)`, `8 c K q`, and baseline remainder!
  have hω_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ω h < 1 / (8 * (K : ℝ)) :=
    H.modulus_lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hω_ev)
  let q_cap := min (min (1 / 2) (min (r / 2) (δ_ω / 4)))
    (min (min (ρ / (2 * (Z + 2 * (n : ℝ) + 1))) (ρ * Real.sqrt ((n : ℝ) + 1) / (4 * (2 * (Z + 2)))))
      (min (1 / (16 * (Z + 2 * (n : ℝ) + 1))) (1 / (32 * (c + 1) * (K : ℝ)))))
  have hq_cap_pos : 0 < q_cap := by
    dsimp only [q_cap]
    have hK_r : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    exact lt_min (lt_min (by norm_num) (lt_min (half_pos hr) (by positivity)))
      (lt_min (lt_min (div_pos hρ (by positivity)) (div_pos (mul_pos hρ hsqrt_pos) (by positivity)))
        (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))))
  let q : ℝ := q_cap / 2
  have hq_pos : 0 < q := half_pos hq_cap_pos
  have hq_lt : q < q_cap := half_lt_self hq_cap_pos
  have hq_half : q ≤ 1 / 2 := hq_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq_sq : q ^ 2 ≤ 1 := by nlinarith only [hq_pos, hq_half]
  have h2q_r : 2 * q ≤ r := by
    have := hq_lt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [this]
  have h2q_ω : ω (2 * q) < 1 / (8 * (K : ℝ)) := by
    have h1 : q < δ_ω / 4 := hq_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hdist : dist (2 * q) 0 < δ_ω := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith only [h1, hδ_ω_pos]
    exact hδ_ω hdist (show (0 : ℝ) < 2 * q by positivity)
  have hq_move : q * (Z + 2 * (n : ℝ)) < ρ := by
    have h1 : q ≤ ρ / (2 * (Z + 2 * (n : ℝ) + 1)) :=
      hq_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : q * (2 * (Z + 2 * (n : ℝ) + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hq_pos]
  let E : ℝ := (ρ / 2) * Real.sqrt ((n : ℝ) + 1) / q
  have hE_ge : 2 * (Z + 2) ≤ E := by
    have h1 : q ≤ ρ * Real.sqrt ((n : ℝ) + 1) / (4 * (2 * (Z + 2))) :=
      hq_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : q * (4 * (2 * (Z + 2))) ≤ ρ * Real.sqrt ((n : ℝ) + 1) := (le_div_iff₀ (by positivity)).mp h1
    dsimp only [E]
    rw [le_div_iff₀ hq_pos]
    nlinarith only [h2, hZpos, hq_pos]
  have hZE : Z ≤ E := by linarith only [hE_ge, hZpos]
  have hEpos : 0 < E := hZpos.trans_le hZE
  have hq_base : 4 * q * (Z + 2 * (n : ℝ) + 1) ≤ 1 / 4 := by
    have h1 : q ≤ 1 / (16 * (Z + 2 * (n : ℝ) + 1)) :=
      hq_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : q * (16 * (Z + 2 * (n : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith only [h2]
  have hq_quad : 8 * c * (K : ℝ) * q ≤ 1 / 4 := by
    have h1 : q ≤ 1 / (32 * (c + 1) * (K : ℝ)) :=
      hq_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hK_r : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h2 : q * (32 * (c + 1) * (K : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hq_pos, hK_r, hc]
  -- Step 3: Pick `δ ∈ (0, 1/4)` close enough to `0` so `switchSlope Z E (1 - δ) ≥ (1 / 2) * switchSlope Z E 1`!
  have hslope1_pos : 0 < switchSlope Z E 1 :=
    lt_of_lt_of_le (mul_pos htanh1 (half_pos hEpos)) (switchSlope_one_lower hZpos hE_ge)
  have hslope_cont : ContinuousAt (fun d : ℝ ↦ switchSlope Z E (1 - d)) 0 := by
    have hcont_sc : ContinuousAt (switchSlope Z E) 1 := by
      have hd_contAt : ∀ {B : ℝ}, 0 < B → ContinuousAt (fun u : ℝ ↦ transverseDist B u) 1 := by
        intro B hB
        have hpos : 1 < cosh B * cosh (1 : ℝ) := by
          have h1 : 1 < cosh B := one_lt_cosh.mpr hB.ne'
          have h2 : 1 ≤ cosh (1 : ℝ) := one_le_cosh 1
          nlinarith only [h1, h2]
        have heq : (fun u ↦ transverseDist B u) = fun u ↦ Real.arcosh (cosh B * cosh u) := by
          ext u; rw [← cosh_transverseDist, Real.arcosh_cosh (transverseDist_nonneg B u)]
        rw [heq]
        have hmul : ContinuousAt (fun u : ℝ ↦ cosh B * cosh u) 1 := by fun_prop
        have harc : ContinuousAt Real.arcosh (cosh B * cosh (1 : ℝ)) :=
          (Real.differentiableAt_arcosh hpos).continuousAt
        exact ContinuousAt.comp (g := Real.arcosh) (f := fun u : ℝ ↦ cosh B * cosh u) harc hmul
      have hrf_cont : ∀ {v : ℝ}, 0 < v → ContinuousAt radialFactor v := fun hv ↦ by
        unfold radialFactor
        exact ((continuous_id.mul Real.continuous_cosh).continuousAt).div
          Real.continuous_sinh.continuousAt (sinh_pos_iff.mpr hv).ne'
      have hde1 : 0 < transverseDist E 1 :=
        (lt_of_lt_of_le hEpos (le_abs_self E)).trans_le (transverseDist_bounds E 1).1
      have hdz1 : 0 < transverseDist Z 1 :=
        (lt_of_lt_of_le hZpos (le_abs_self Z)).trans_le (transverseDist_bounds Z 1).1
      unfold switchSlope
      have ht_cont : Continuous tanh := by
        rw [show tanh = fun u ↦ sinh u / cosh u by ext u; exact tanh_eq_sinh_div_cosh u]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun u ↦ (cosh_pos u).ne')
      exact ht_cont.continuousAt.mul
        (((hrf_cont hde1).comp (hd_contAt hEpos)).sub ((hrf_cont hdz1).comp (hd_contAt hZpos)))
    have hsub : ContinuousAt (fun d : ℝ ↦ (1 : ℝ) - d) 0 := by fun_prop
    have hsc' : ContinuousAt (switchSlope Z E) ((1 : ℝ) - 0) := by simpa only [sub_zero] using hcont_sc
    exact hsc'.comp hsub
  have hδ_ev := hslope_cont.eventually (lt_mem_nhds (show switchSlope Z E 1 / 2 < switchSlope Z E (1 - 0) by
    rw [sub_zero]; linarith only [hslope1_pos]))
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.eventually_nhds_iff.mp hδ_ev
  let δ : ℝ := min (δ_s / 2) (1 / 8)
  have hδ0 : 0 < δ := lt_min (half_pos hδ_s_pos) (by norm_num)
  have hδ1 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hslope_δ : switchSlope Z E 1 / 2 < switchSlope Z E (1 - δ) := by
    have hdist : dist δ 0 < δ_s := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_s_pos)
    exact hδ_s hdist
  -- Step 4: Build the `K`-step chain `u j = trainLaw n hq_sq e Z (2 j + 1 + δ)` (`j = 0, ..., K + 1`)!
  let μ := trainLaw n hq_sq e Z
  let w := trainObserver n hq_sq e Z E
  let t : ℕ → ℝ := fun j ↦ 2 * (j : ℝ) + 1 + δ
  let u : ℕ → Wasserstein ℍ 2 := fun j ↦ μ (t j)
  have ht_mem : ∀ j ≤ K + 1, t j ∈ Icc 0 (2 * (n : ℝ)) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
    exact ⟨by dsimp [t]; positivity, by dsimp [t]; linarith only [hj', hδ1]⟩
  have hu_ball : ∀ j ≤ K + 1, u j ∈ Metric.ball (Wasserstein.dirac 2 z) ρ := by
    intro j hj
    rw [Metric.mem_ball, ← he_center]
    exact (trainLaw_dirac_bound hq_sq hq_pos.le e hZpos.le (ht_mem j hj)).trans_lt hq_move
  have hw_ball : w ∈ Metric.ball (Wasserstein.dirac 2 z) ρ := by
    rw [Metric.mem_ball, ← he_center]
    apply (sq_lt_sq₀ dist_nonneg hρ.le).mp
    rw [trainObserver_dirac_sq hq_sq e hZpos.le hEpos.le]
    have hZE2 : Z + E ≤ 3 / 2 * E := by linarith only [hE_ge]
    have hsq_le : (Z + E) ^ 2 ≤ (3 / 2 * E) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hZE2 2
    have hwt_pos : 0 ≤ trainWeight n q := by unfold trainWeight; positivity
    have hcalc : trainWeight n q * (3 / 2 * E) ^ 2 = 9 / 16 * ρ ^ 2 := by
      unfold trainWeight
      dsimp only [E]
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
      field_simp [hn1_pos.ne', hq_pos.ne']
      nlinarith only [hsq]
    have hmul := mul_le_mul_of_nonneg_left hsq_le hwt_pos
    nlinarith only [hmul, hcalc, sq_pos_of_pos hρ]
  have hu_dist : ∀ j ≤ K, dist (u j) (u (j + 1)) = 2 * q := by
    intro j hj
    rw [trainLaw_dist hq_sq hq_pos.le e rfl (ht_mem j (by omega)) (ht_mem (j + 1) (by omega))]
    have hdiff : t (j + 1) - t j = 2 := by dsimp [t]; push_cast; ring
    rw [hdiff, abs_of_pos two_pos, mul_comm]
  -- Choose `MSConvex φ lam`-admissible forward and observer chords!
  let fwd : ℕ → ℝ → Wasserstein ℍ 2 := fun j ↦
    if hj : j < K then (hconv (u (j + 1)) (hdom (hu_ball (j + 1) (by omega)))
      (u (j + 2)) (hdom (hu_ball (j + 2) (by omega)))).choose
    else fun _ ↦ u 0
  let obs : ℕ → ℝ → Wasserstein ℍ 2 := fun j ↦
    if hj : j < K then (hconv (u (j + 1)) (hdom (hu_ball (j + 1) (by omega))) w (hdom hw_ball)).choose
    else fun _ ↦ u 0
  have hfwd_ok : ∀ j < K, IsGeodesicBetween (fwd j) (u (j + 1)) (u (j + 2)) ∧
      EndpointInequality φ lam (fwd j) := fun j hj ↦ by
    dsimp only [fwd]; rw [dite_eq_left hj]
    exact (hconv (u (j + 1)) (hdom (hu_ball (j + 1) (by omega)))
      (u (j + 2)) (hdom (hu_ball (j + 2) (by omega)))).choose_spec
  have hobs_ok : ∀ j < K, IsGeodesicBetween (obs j) (u (j + 1)) w ∧
      EndpointInequality φ lam (obs j) := fun j hj ↦ by
    dsimp only [obs]; rw [dite_eq_left hj]
    exact (hconv (u (j + 1)) (hdom (hu_ball (j + 1) (by omega))) w (hdom hw_ball)).choose_spec
  have hadm : AdmissibleChain s φ lam r K u w fwd obs :=
    ⟨fun j hj ↦ cover (hu_ball j hj), cover hw_ball,
     fun j hj ↦ (hu_dist j hj).le.trans h2q_r, hfwd_ok, hobs_ok⟩
  have hchain := H.bound K hKpos u w fwd obs hadm
  -- Evaluate EVERY term in `hchain`!
  have hdelta0 : ∀ j < K, DeltaSq (back (u (j + 1)) (u j)) (fwd j) = 0 := by
    intro j hj
    have hξ := H.back_between (u (j + 1)) (cover (hu_ball (j + 1) (by omega)))
      (u j) (cover (hu_ball j (by omega))) ((dist_comm _ _).trans_le ((hu_dist j hj.le).le.trans h2q_r))
    exact deltaSq_zero_on_train hq_sq hq_pos.le e rfl (ht_mem j (by omega))
      (ht_mem (j + 1) (by omega)) (ht_mem (j + 2) (by omega))
      (by dsimp [t]; push_cast; linarith) (by dsimp [t]; push_cast; linarith)
      (by dsimp [t]; push_cast; ring) hξ (hfwd_ok j hj).1
  have hup_bd : ∀ j < K, upProd (back (u (j + 1)) (u j)) (obs j) ≤
      2 * trainWeight n q * (deriv (trainBaseline n Z) (t (j + 1)) - switchSlope Z E (1 - δ)) := by
    intro j hj
    have hξ := H.back_between (u (j + 1)) (cover (hu_ball (j + 1) (by omega)))
      (u j) (cover (hu_ball j (by omega))) ((dist_comm _ _).trans_le ((hu_dist j hj.le).le.trans h2q_r))
    have hder := train_backward_deriv hq_sq hq_pos.le e rfl hZE hδ0 hδ1 (show j + 2 ≤ n by omega) hξ
    have hup := upProd_le_neg_deriv hξ (hobs_ok j hj).1 hder
    linarith only [hup]
  -- Cancel `trainMin` at `t K` and `t 0`!
  have hF_diff : Fsq w (u K) - Fsq w (u 0) =
      trainWeight n q * (trainBaseline n Z (t K) - trainBaseline n Z (t 0)) := by
    have h0 := trainLaw_observer_cost hq_sq e hZ1 hZE (ht_mem 0 (Nat.zero_le _))
    have hK := trainLaw_observer_cost hq_sq e hZ1 hZE (ht_mem K (by omega))
    have hmin0 : trainMin n Z E (t 0) = switchCost Z E (δ - 1) := by
      let k0 : Fin (n + 1) := ⟨1, by omega⟩
      have hsub : t 0 - 2 * (k0.val : ℝ) = δ - 1 := by
        have hk0v : k0.val = 1 := rfl
        rw [hk0v]; dsimp only [t]; simp only [Nat.cast_zero, Nat.cast_one]; ring
      have hk0 := trainMin_eq k0 hZpos hZE (t := t 0)
        (by rw [hsub, abs_le]; exact ⟨by linarith only [hδ0], by linarith only [hδ1]⟩)
      rwa [hsub] at hk0
    have hminK : trainMin n Z E (t K) = switchCost Z E (δ - 1) := by
      let kK : Fin (n + 1) := ⟨K + 1, by omega⟩
      have hsub : t K - 2 * (kK.val : ℝ) = δ - 1 := by
        have hkKv : kK.val = K + 1 := rfl
        rw [hkKv]; dsimp only [t]; push_cast; ring
      have hkK := trainMin_eq kK hZpos hZE (t := t K)
        (by rw [hsub, abs_le]; exact ⟨by linarith only [hδ0], by linarith only [hδ1]⟩)
      rwa [hsub] at hkK
    unfold Fsq
    rw [show 1 / 2 * dist (u K) w ^ 2 = dist (u K) w ^ 2 / 2 by ring,
      show 1 / 2 * dist (u 0) w ^ 2 = dist (u 0) w ^ 2 / 2 by ring]
    change dist (trainLaw n hq_sq e Z (t K)) (trainObserver n hq_sq e Z E) ^ 2 / 2 -
      dist (trainLaw n hq_sq e Z (t 0)) (trainObserver n hq_sq e Z E) ^ 2 / 2 = _
    rw [hK, h0, trainProfile, trainProfile, hminK, hmin0]
    ring
  -- Sum the upper bounds in `hchain`!
  have hsum_up : ∑ j ∈ Finset.range K, upProd (back (u (j + 1)) (u j)) (obs j) ≤
      trainWeight n q * (∑ j ∈ Finset.range K, 2 * deriv (trainBaseline n Z) (t (j + 1))) -
        2 * (K : ℝ) * trainWeight n q * switchSlope Z E (1 - δ) := by
    have h1 := Finset.sum_le_sum (s := Finset.range K) (fun j hj ↦ hup_bd j (Finset.mem_range.mp hj))
    have h2 : ∑ j ∈ Finset.range K,
        2 * trainWeight n q * (deriv (trainBaseline n Z) (t (j + 1)) - switchSlope Z E (1 - δ)) =
        trainWeight n q * (∑ j ∈ Finset.range K, 2 * deriv (trainBaseline n Z) (t (j + 1))) -
        2 * (K : ℝ) * trainWeight n q * switchSlope Z E (1 - δ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    linarith only [h1, h2]
  have hsum_err :
      ∑ j ∈ Finset.range K, (c * (Real.sqrt (DeltaSq (back (u (j + 1)) (u j)) (fwd j)) +
        dseq u (j + 1) ^ 2 + dseq u (j + 2) ^ 2) + dseq u (j + 1) * ω (dseq u (j + 1))) =
      8 * c * (K : ℝ) * q ^ 2 + 2 * (K : ℝ) * q * ω (2 * q) := by
    have hterm : ∀ j ∈ Finset.range K,
        c * (Real.sqrt (DeltaSq (back (u (j + 1)) (u j)) (fwd j)) +
          dseq u (j + 1) ^ 2 + dseq u (j + 2) ^ 2) + dseq u (j + 1) * ω (dseq u (j + 1)) =
        8 * c * q ^ 2 + 2 * q * ω (2 * q) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hdelta0 j hj', Real.sqrt_zero, dseq_succ, dseq_succ, hu_dist j hj'.le, hu_dist (j + 1) hj']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hbd_end : Λ * (dseq u 1 + dseq u (K + 1)) = 4 * Λ * q := by
    rw [dseq_one, dseq_succ, hu_dist 0 (Nat.zero_le _), hu_dist K le_rfl]; ring
  -- Combine with baseline discrepancy bound!
  have hdisc := trainBaseline_discrepancy_lower hZpos hδ0 hδ1 (show K + 1 ≤ n by omega)
  have hwt_pos : 0 < trainWeight n q := by unfold trainWeight; positivity
  have hbase_mul := mul_le_mul_of_nonneg_left hdisc hwt_pos.le
  have hbase_simp : trainWeight n q * (-(4 * ((n : ℝ) + 1) * (Z + 2 * (n : ℝ) + 1))) =
      -(4 * q ^ 2 * (Z + 2 * (n : ℝ) + 1)) := by
    unfold trainWeight; field_simp [(show (0 : ℝ) < (n : ℝ) + 1 by positivity).ne']
  rw [hbase_simp] at hbase_mul
  have hmain_lo :
      (K : ℝ) / ((n : ℝ) + 1) * (ρ / 4) * Real.sqrt ((n : ℝ) + 1) * tanh 1 * q ≤
        2 * (K : ℝ) * trainWeight n q * switchSlope Z E (1 - δ) := by
    have hsw1 := switchSlope_one_lower hZpos hE_ge
    have hsw : tanh 1 * E / 4 ≤ switchSlope Z E (1 - δ) := by linarith only [hsw1, hslope_δ]
    have hmul := mul_le_mul_of_nonneg_left hsw (show 0 ≤ 2 * (K : ℝ) * trainWeight n q by positivity)
    have hsimp : 2 * (K : ℝ) * trainWeight n q * (tanh 1 * E / 4) =
        (K : ℝ) / ((n : ℝ) + 1) * (ρ / 4) * Real.sqrt ((n : ℝ) + 1) * tanh 1 * q := by
      unfold trainWeight; dsimp only [E]
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1_ne, hq_pos.ne']
    linarith only [hmul, hsimp]
  -- Put everything together and divide by `q > 0`!
  have hcomb : (K : ℝ) / ((n : ℝ) + 1) * (ρ / 4) * Real.sqrt ((n : ℝ) + 1) * tanh 1 * q -
      4 * q ^ 2 * (Z + 2 * (n : ℝ) + 1) ≤
      4 * Λ * q + 8 * c * (K : ℝ) * q ^ 2 + 2 * (K : ℝ) * q * ω (2 * q) := by
    rw [hF_diff, hbd_end, hsum_err] at hchain
    linarith only [hchain, hsum_up, hbase_mul, hmain_lo]
  have hdiv : (K : ℝ) / ((n : ℝ) + 1) * (ρ / 4) * Real.sqrt ((n : ℝ) + 1) * tanh 1 -
      4 * q * (Z + 2 * (n : ℝ) + 1) ≤
      4 * Λ + 8 * c * (K : ℝ) * q + 2 * (K : ℝ) * ω (2 * q) := by
    apply le_of_mul_le_mul_right _ hq_pos
    linarith only [hcomb]
  have hω_term : 2 * (K : ℝ) * ω (2 * q) < 1 / 4 := by
    have hK_r : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hmul := mul_lt_mul_of_pos_left h2q_ω (show 0 < 2 * (K : ℝ) by positivity)
    have hsimp : 2 * (K : ℝ) * (1 / (8 * (K : ℝ))) = 1 / 4 := by field_simp [hK_r.ne']; ring
    linarith only [hmul, hsimp]
  linarith only [hbig, hdiv, hq_base, hq_quad, hω_term]

/-- Any two quadratic Wasserstein laws on `ℍ` are joined by a constant-speed geodesic
(pushforward of an optimal coupling along the CAT(0) base chords). -/
private theorem exists_hyperbolic_wasserstein_geodesic (μ ν : Wasserstein ℍ 2) :
    ∃ γ : ℝ → Wasserstein ℍ 2, IsGeodesicBetween γ μ ν := by
  obtain ⟨P⟩ := exists_commonBasePlan μ μ ν
  have hC := hyperbolic_cat0
  have hzero : ∫ p, dist p.1 p.2.1 ^ 2 ∂(P.law : Measure (ℍ × ℍ × ℍ)) = 0 := by
    have h := wasserstein_sq_eq_particle_cost P.law measurable_fst
      (measurable_fst.comp measurable_snd) P.left_optimal
    simpa only [dist_self, sq, mul_zero, Function.comp_apply] using h.symm
  have hIleft : Integrable (fun p : ℍ × ℍ × ℍ ↦ dist p.1 p.2.1 ^ 2)
      (P.law : Measure (ℍ × ℍ × ℍ)) :=
    integrable_mapped_distance P.law measurable_fst (measurable_fst.comp measurable_snd)
      (P.map_anchor.symm ▸ μ.hasFiniteMoment) (P.map_left.symm ▸ μ.hasFiniteMoment)
  have hae : ∀ᵐ p ∂(P.law : Measure (ℍ × ℍ × ℍ)), p.1 = p.2.1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIleft).mp hzero
    filter_upwards [h0] with p hp
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have hcost : P.modelCost = dist μ ν ^ 2 := by
    rw [CommonBasePlan.modelCost]
    have hright := wasserstein_sq_eq_particle_cost P.law measurable_fst
      (measurable_snd.comp measurable_snd) P.right_optimal
    rw [hright]
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    simp only [Function.comp_apply, hp]
  let γ : ℝ → Wasserstein ℍ 2 := fun s ↦ P.atTime hC (Set.projIcc 0 1 zero_le_one s)
  have hγ0 : γ 0 = μ := by
    dsimp only [γ]; rw [Set.projIcc_left]; exact P.atTime_zero hC
  have hγ1 : γ 1 = ν := by
    dsimp only [γ]; rw [Set.projIcc_right]; exact P.atTime_one hC
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ |t - s| * dist μ ν := by
    intro s hs t ht
    have h := P.dist_atTime_le hC ⟨s, hs⟩ ⟨t, ht⟩
    rw [hcost, Real.sqrt_sq dist_nonneg] at h
    have hs' : Set.projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := Set.projIcc_of_mem zero_le_one hs
    have ht' : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    dsimp only [γ]; rwa [hs', ht']
  refine ⟨γ, ⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  have hord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      dist (γ a) (γ b) = (b - a) * dist μ ν := by
    intro a ha b hb hab
    have h1 := hlip 0 zero_mem_unit a ha
    have h2 := hlip a ha b hb
    have h3 := hlip b hb 1 one_mem_unit
    rw [hγ0, sub_zero, abs_of_nonneg ha.1] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h2
    rw [hγ1, abs_of_nonneg (sub_nonneg.mpr hb.2)] at h3
    linarith [dist_triangle μ (γ a) (γ b), dist_triangle μ (γ b) ν]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s hs t ht hst
  · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]; exact hord t ht s hs hts

/-- The case `φ ≡ 0`, `lam = 0` of `t:hyp-chain`: `FiniteChainComparison` fails on every positive-radius
Dirac ball of `W₂(ℍ)` for every modulus `ω(0⁺) = 0`. -/
theorem hyperbolic_no_finiteChainComparison (z : ℍ) {ρ : ℝ} (hρ : 0 < ρ)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (r Λ c : ℝ) (ω : ℝ → ℝ) :
    ¬ FiniteChainComparison (Metric.ball (Wasserstein.dirac 2 z) ρ) (fun _ ↦ (0 : EReal)) 0
      back r Λ c ω :=
  hyperbolic_no_finiteChainComparison_of_ball_subset z hρ Subset.rfl
    (fun _ _ ↦ by simp [mem_dom])
    (fun x _ y _ ↦ by
      obtain ⟨γ, hγ⟩ := exists_hyperbolic_wasserstein_geodesic x y
      exact ⟨γ, hγ, fun _ _ _ _ ↦ by simp⟩)
    back r Λ c ω

/-- **Theorem `t:hyp-chain`, second assertion:** let `s` contain a Dirac ball
`Metric.ball (dirac 2 z) ρ` of `W₂(ℍ)` and let `φ` be `MSConvex` and finite on that ball (the
paper takes `s = dom φ ∩ K` with `K ⊇ B_ρ(δ_z)`). Then no edge assignment `S` with
`|S i j w| ≤ L * dist i j` satisfies the node inequality with the pairing credit `upProd`,
error `c (Δ + h² + k²) + h ω(h)` and a modulus `ω(0⁺) = 0`, for all `a, x, b, w ∈ s` and all
admissible `ζ : x → b`, `η : x → w`. -/
theorem hyperbolic_no_edge_assignment_of_ball_subset
    {s : Set (Wasserstein ℍ 2)} (z : ℍ) {ρ r L c : ℝ} (hρ : 0 < ρ)
    (cover : Metric.ball (Wasserstein.dirac 2 z) ρ ⊆ s)
    {φ : Wasserstein ℍ 2 → EReal} {lam : ℝ}
    (hdom : Metric.ball (Wasserstein.dirac 2 z) ρ ⊆ dom φ) (hconv : MSConvex φ lam)
    (hr : 0 < r) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (S : Wasserstein ℍ 2 → Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ) (ω : ℝ → ℝ)
    (hω_nn : ∀ t ∈ Icc 0 r, 0 ≤ ω t) (hω_mono : MonotoneOn ω (Icc 0 r))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hback : ∀ x ∈ s, ∀ a ∈ s, dist x a ≤ r → IsGeodesicBetween (back x a) x a)
    (hS : ∀ i ∈ s, ∀ j ∈ s, ∀ w ∈ s, dist i j ≤ r → |S i j w| ≤ L * dist i j)
    (hnode : ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, ∀ w ∈ s, dist x a ≤ r → dist x b ≤ r →
      ∀ ζ η : ℝ → Wasserstein ℍ 2,
        IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
        IsGeodesicBetween η x w → EndpointInequality φ lam η →
        assignedIncrement S a x b w ≤
          upProd (back x a) η +
          c * (Real.sqrt (DeltaSq (back x a) ζ) + dist a x ^ 2 + dist x b ^ 2) +
          dist a x * ω (dist a x)) :
    False := by
  let ω₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else ω t
  apply hyperbolic_no_finiteChainComparison_of_ball_subset z hρ cover hdom hconv back r L c ω₀
  have hω₀_nn : ∀ t ∈ Icc 0 r, 0 ≤ ω₀ t := fun t ht ↦ by
    dsimp only [ω₀]; split_ifs; exact le_rfl; exact hω_nn t ht
  have hω₀_mono : MonotoneOn ω₀ (Icc 0 r) := by
    intro a ha b hb hab
    dsimp only [ω₀]
    split_ifs with ha0 hb0 hb0
    · exact le_rfl
    · exact hω_nn b hb
    · exact absurd (le_antisymm (hb0 ▸ hab) ha.1) ha0
    · exact hω_mono ha hb hab
  have hω₀_zero : ω₀ 0 = 0 := ite_eq_left rfl
  have hω₀_lim : Tendsto ω₀ (𝓝[>] 0) (𝓝 0) :=
    hω_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (ite_eq_right (ne_of_gt ht)).symm)
  refine ⟨hr, hL, hc, hω₀_nn, hω₀_mono, hω₀_zero, hω₀_lim, hback, ?_⟩
  intro N hN u w fwd obs hadm
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hstep := hnode (u i) (hadm.mem i (by omega)) (u (i + 1)) (hadm.mem (i + 1) (by omega))
      (u (i + 2)) (hadm.mem (i + 2) (by omega)) w hadm.observer
      ((dist_comm _ _).trans_le (hadm.short i (by omega))) (hadm.short (i + 1) (by omega))
      (fwd i) (obs i) (hadm.forward i hi').1 (hadm.forward i hi').2
      (hadm.observed i hi').1 (hadm.observed i hi').2
    have hω_eq : dist (u i) (u (i + 1)) * ω (dist (u i) (u (i + 1))) =
        dist (u i) (u (i + 1)) * ω₀ (dist (u i) (u (i + 1))) := by
      dsimp only [ω₀]; split_ifs with h0
      · rw [h0, zero_mul, zero_mul]
      · rfl
    rw [hω_eq, ← dseq_succ u i, ← dseq_succ u (i + 1), add_assoc] at hstep
    exact hstep
  have htel : ∑ i ∈ Finset.range N, assignedIncrement S (u i) (u (i + 1)) (u (i + 2)) w =
      Fsq w (u N) - Fsq w (u 0) - S (u 0) (u 1) w + S (u N) (u (N + 1)) w := by
    have haux : ∀ m : ℕ, ∑ i ∈ Finset.range m, assignedIncrement S (u i) (u (i + 1)) (u (i + 2)) w =
        Fsq w (u m) - Fsq w (u 0) - S (u 0) (u 1) w + S (u m) (u (m + 1)) w := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        unfold assignedIncrement observedIncrement
        ring
    exact haux N
  rw [htel, Finset.sum_add_distrib] at hsum
  have hS0 := (le_abs_self _).trans (hS (u 0) (hadm.mem 0 (Nat.zero_le _))
    (u 1) (hadm.mem 1 (by omega)) w hadm.observer (hadm.short 0 (Nat.zero_le _)))
  have hSN := (neg_le_abs _).trans (hS (u N) (hadm.mem N (by omega))
    (u (N + 1)) (hadm.mem (N + 1) le_rfl) w hadm.observer (hadm.short N le_rfl))
  rw [dseq_one, dseq_succ]
  linarith only [hsum, hS0, hSN]

/-- **Theorem `t:hyp-chain`, second assertion, for `φ ≡ 0`** (all minimizing geodesics
admissible): no edge assignment `S : W₂ → W₂ → W₂ → ℝ` with `|S i j w| ≤ L * dist i j`
satisfies the node inequality with the pairing credit and any modulus `ω(0⁺) = 0` on any
positive-radius Dirac ball `Metric.ball (dirac 2 z) ρ ⊆ W₂(ℍ)`. -/
theorem hyperbolic_no_nonexact_edge_split (z : ℍ) {ρ r L c : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (S : Wasserstein ℍ 2 → Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ) (ω : ℝ → ℝ)
    (hω_nn : ∀ t ∈ Icc 0 r, 0 ≤ ω t) (hω_mono : MonotoneOn ω (Icc 0 r))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hback : ∀ x ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ a ∈ Metric.ball (Wasserstein.dirac 2 z) ρ, dist x a ≤ r → IsGeodesicBetween (back x a) x a)
    (hS : ∀ i ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ j ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ w ∈ Metric.ball (Wasserstein.dirac 2 z) ρ, dist i j ≤ r → |S i j w| ≤ L * dist i j)
    (hnode : ∀ a ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ x ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ b ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      ∀ w ∈ Metric.ball (Wasserstein.dirac 2 z) ρ,
      dist x a ≤ r → dist x b ≤ r →
      ∀ ζ η : ℝ → Wasserstein ℍ 2, IsGeodesicBetween ζ x b → IsGeodesicBetween η x w →
        assignedIncrement S a x b w ≤
          upProd (back x a) η +
          c * (Real.sqrt (DeltaSq (back x a) ζ) + dist a x ^ 2 + dist x b ^ 2) +
          dist a x * ω (dist a x)) :
    False :=
  hyperbolic_no_edge_assignment_of_ball_subset z hρ Subset.rfl
    (φ := fun _ ↦ (0 : EReal)) (lam := 0)
    (fun _ _ ↦ by simp [mem_dom])
    (fun x _ y _ ↦ by
      obtain ⟨γ, hγ⟩ := exists_hyperbolic_wasserstein_geodesic x y
      exact ⟨γ, hγ, fun _ _ _ _ ↦ by simp⟩)
    hr hL hc back S ω hω_nn hω_mono hω_lim hback hS
    (fun a ha x hx b hb w hw hxa hxb ζ η hζ _ hη _ ↦
      hnode a ha x hx b hb w hw hxa hxb ζ η hζ hη)

end CurvatureSign.Transport
