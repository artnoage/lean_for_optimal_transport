module

/- Part of the formalisation of the CurvatureSign project:
   Theorem `t:G`(b) (curve-adapted node comparison with global small-step solvability,
   curves allowed to leave the patch) and the Proposition `p:G-contains` corollary
   recovering Theorem `t:main` from Theorem `t:G`(a).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Curve.Patch
public import CurvatureSign.Flows.LocalUpToGlobal

/-!
# Curve-adapted node comparison: global solvability (`t:G`(b)) and `t:main` corollary

Paper: Theorem `t:G`, part (b), and Proposition `p:G-contains`(i) (Section `s:curve`).

## Contents

* `weaklyConvexAlong_geodFamily`, `t_main_of_t_G_a` — Proposition `p:G-contains`(i) corollary:
  `t_G_a` together with `p_G_contains_split` directly implies Theorem `t:main`.
* `global_step_dist_sq_le`, `trapping_of_global_scheme` — slope-independent ball trapping for
  global minimizing-movement schemes via the quadratic lower bound, on an interval uniform for
  the chosen ball and energy sublevel.
* `global_trapped_discreteEVI`, `global_local_solution_of_slope_lt_top`,
  `global_local_solution_at` — local `EVI_λ` solution on an interval `[0, TStar]` uniform for
  the chosen ball and energy sublevel from every point of `dom φ`.
* `t_G_b`, `t_G_b_scheme_rate` — Theorem `t:G`(b) and its global `O_T(√τ)` scheme rate.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology MeasureTheory
open scoped Interval
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

/-! ### Section 1: Proposition `p:G-contains` corollary recovering Theorem `t:main` -/

/-- `MSConvex φ lam` implies weak `λ`-convexity along the geodesic family `geodFamily`. -/
theorem weaklyConvexAlong_geodFamily {φ : X → EReal} {lam r₀ : ℝ} {K : Set X}
    (hw : MSConvex φ lam) : WeaklyConvexAlong K r₀ geodFamily φ lam := by
  intro ζ v _ _ h1 _ hv _
  obtain ⟨η, hη, hconv⟩ := hw (ζ 1) h1 v hv
  exact ⟨η, dist (ζ 1) v, ⟨hη, rfl⟩,
    fun s hs => by simpa [hη.2.1, hη.2.2] using hconv (hη.2.1.symm ▸ h1) (hη.2.2.symm ▸ hv) s hs⟩

/-- **Proposition `p:G-contains`(i) corollary**: Theorem `t:G`(a) together with
`p_G_contains_split` directly implies Theorem `t:main`. -/
theorem t_main_of_t_G_a [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hpatch : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧ StronglyConvexSet K ∧
      (∃ D : ℝ, ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ D) ∧
      (∃ (A : X → X → X → ℝ) (r₀ C Λ : ℝ) (ω : ℝ → ℝ), SplitComparison K A r₀ C Λ ω) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom (restrictTop φ K),
        ∃ z : X, IsMMStep (restrictTop φ K) τ y z) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  refine t_G_a hbot hlsc hdom hw ?_
  intro x hx
  obtain ⟨K, hKc, hxK, hKs, hD, ⟨A, r₀, C, Λ, ω, hs⟩, hsolv⟩ := hpatch x hx
  refine ⟨K, hKc, hxK, hKs, hD,
    ⟨Lsplit A, geodFamily, r₀, C, 0, Λ, ω, p_G_contains_split hs, ?_,
      weaklyConvexAlong_geodFamily hw⟩, hsolv⟩
  intro ζ v σ c hζ hvK hmem s hs_mem
  have hσ : IsGeodesicBetween σ (ζ 1) v := hmem.1
  exact hKs σ hσ.1 (by rw [hσ.2.1]; exact hζ.2.1 1 one_mem_unit) (by rw [hσ.2.2]; exact hvK)
    s hs_mem

/-! ### Section 2: Uniform slope-independent trapping of global minimizing-movement schemes -/

/-- **One-step distance bound from the quadratic lower bound**: if `φ z ≥ -A - B d²(z, xStar)`,
`IsMMStep φ τ y z`, `y ∈ dom φ`, `(φ y).toReal ≤ E₀`, `dist y xStar ≤ ρ`, and `4 B τ ≤ 1/2`, then
`dist y z ^ 2 ≤ 4 τ (max E₀ 0 + A + 2 B ρ² + 1)`. -/
theorem global_step_dist_sq_le {φ : X → EReal} (hbot : NeverBot φ) {xStar y z : X}
    {A B ρ E₀ τ : ℝ} (hB : 0 ≤ B)
    (hq : ∀ w : X, ((-A - B * dist w xStar ^ 2 : ℝ) : EReal) ≤ φ w)
    (hτ : 0 < τ) (hBτ : 4 * B * τ ≤ 1 / 2)
    (hy : y ∈ dom φ) (hyE : (φ y).toReal ≤ E₀) (hyρ : dist y xStar ≤ ρ)
    (hstep : IsMMStep φ τ y z) :
    dist y z ^ 2 ≤ 4 * τ * (max E₀ 0 + A + 2 * B * ρ ^ 2 + 1) := by
  have hz : z ∈ dom φ := hstep.mem_dom hτ hy
  have hd := hstep.dist_sq_le hτ hy (hbot z)
  have hqz : -A - B * dist z xStar ^ 2 ≤ (φ z).toReal := by
    have h1 := hq z
    rw [← coe_toReal_of_mem_dom hbot hz] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have htri : dist z xStar ≤ dist y z + dist y xStar := by
    rw [dist_comm y z]; exact dist_triangle z y xStar
  have hsq : dist z xStar ^ 2 ≤ 2 * dist y z ^ 2 + 2 * dist y xStar ^ 2 := by
    have h1 : dist z xStar ^ 2 ≤ (dist y z + dist y xStar) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [sq_nonneg (dist y z - dist y xStar)]
  have hsq_ρ : dist y xStar ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg hyρ 2
  have hBsq : B * dist z xStar ^ 2 ≤ 2 * B * dist y z ^ 2 + 2 * B * ρ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsq hB
    have h2 := mul_le_mul_of_nonneg_left hsq_ρ hB
    linarith
  have hE : (φ y).toReal - (φ z).toReal ≤ max E₀ 0 + A + 2 * B * ρ ^ 2 + 2 * B * dist y z ^ 2 := by
    linarith [le_max_left E₀ 0]
  have hd2 := hd.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have h4 : 4 * B * τ * dist y z ^ 2 ≤ 1 / 2 * dist y z ^ 2 :=
    mul_le_mul_of_nonneg_right hBτ (sq_nonneg _)
  nlinarith

/-- **Slope-independent ball trapping for global schemes**: under a quadratic lower bound centered
at `xStar`, there exist `TStar ∈ (0, 1]` and `τStar ∈ (0, TStar / 4]` (depending only on
`ρ, A, B, E₀`) such that every global exact scheme with step `0 < τ ≤ τStar` started in
`ball xStar (ρ/4) ∩ {φ ≤ E₀}` stays in `ball xStar (ρ/2)` for all `n` with `n τ ≤ 2 TStar`, and
every step geodesic stays in `ball xStar (3ρ/4)`. -/
theorem trapping_of_global_scheme {φ : X → EReal} (hbot : NeverBot φ) {xStar : X}
    {A B ρ E₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hq : ∀ w : X, ((-A - B * dist w xStar ^ 2 : ℝ) : EReal) ≤ φ w) :
    ∃ TStar τStar : ℝ, 0 < TStar ∧ TStar ≤ 1 ∧ 0 < τStar ∧ τStar ≤ TStar / 4 ∧
      4 * B * τStar ≤ 1 / 2 ∧
      ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → τ ≤ τStar → IsMMScheme φ τ U →
        U 0 ∈ dom φ → (φ (U 0)).toReal ≤ E₀ → dist (U 0) xStar < ρ / 4 →
        (∀ n : ℕ, (n : ℝ) * τ ≤ 2 * TStar →
          U n ∈ dom φ ∧ (φ (U n)).toReal ≤ E₀ ∧ dist (U n) xStar < ρ / 2) ∧
        (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ 2 * TStar →
          dist (U n) (U (n + 1)) < ρ / 4 ∧
          ∀ γ : ℝ → X, IsGeodesicBetween γ (U n) (U (n + 1)) →
            ∀ s ∈ Icc (0 : ℝ) 1, dist (γ s) xStar < 3 * ρ / 4) := by
  set M₀ : ℝ := max E₀ 0 + A + 2 * B * ρ ^ 2 + 1 with hM₀def
  have hM₀ : 0 < M₀ := by have : 0 ≤ max E₀ 0 := le_max_right _ _; positivity
  set TStar : ℝ := min 1 (ρ ^ 2 / (256 * M₀)) with hTdef
  have hTpos : 0 < TStar := lt_min one_pos (by positivity)
  have hT1 : TStar ≤ 1 := min_le_left _ _
  have hTM : 256 * TStar * M₀ ≤ ρ ^ 2 := by
    have h1 : TStar ≤ ρ ^ 2 / (256 * M₀) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set τStar : ℝ := min (TStar / 4) (1 / (8 * B + 1)) with hτdef
  have hτpos : 0 < τStar := lt_min (by positivity) (by positivity)
  have hτT : τStar ≤ TStar / 4 := min_le_left _ _
  have hBτStar : 4 * B * τStar ≤ 1 / 2 := by
    have h1 : τStar ≤ 1 / (8 * B + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hτpos]
  refine ⟨TStar, τStar, hTpos, hT1, hτpos, hτT, hBτStar, ?_⟩
  intro τ U hτ hτle hU hU0dom hU0E hU0ball
  have hBτ : 4 * B * τ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hτle (by positivity)).trans hBτStar
  have hdom : ∀ n : ℕ, U n ∈ dom φ := by
    intro n
    induction n with
    | zero => exact hU0dom
    | succ n ih => exact (hU.step n).mem_dom hτ ih
  have hEanti : ∀ n : ℕ, (φ (U (n + 1))).toReal ≤ (φ (U n)).toReal := fun n =>
    EReal.toReal_le_toReal ((hU.step n).energy_le hτ) (hbot _) (mem_dom.1 (hdom n)).ne
  have hEle : ∀ n : ℕ, (φ (U n)).toReal ≤ E₀ := by
    intro n
    induction n with
    | zero => exact hU0E
    | succ n ih => exact (hEanti n).trans ih
  have hnodes : ∀ n : ℕ, (n : ℝ) * τ ≤ 2 * TStar → dist (U n) xStar < ρ / 2 := by
    intro n
    induction n with
    | zero => intro _; linarith
    | succ n ih =>
      intro hnT
      have hn_prev : (n : ℝ) * τ ≤ 2 * TStar := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have hprev : dist (U n) xStar < ρ / 2 := ih hn_prev
      have hstep_sq := global_step_dist_sq_le hbot hB hq hτ hBτ (hdom n) (hEle n)
        (by linarith : dist (U n) xStar ≤ ρ) (hU.step n)
      have hstep_lt : dist (U n) (U (n + 1)) < ρ / 4 := by
        have h1 : 4 * τ * M₀ < (ρ / 4) ^ 2 := by
          have h2 : τ ≤ TStar / 4 := hτle.trans hτT
          have h3 : 4 * τ * M₀ ≤ TStar * M₀ := by nlinarith
          nlinarith
        exact (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
          (hstep_sq.trans_lt h1)
      have hnext_ρ : dist (U (n + 1)) xStar < ρ := by
        have htri : dist (U (n + 1)) xStar ≤ dist (U n) (U (n + 1)) + dist (U n) xStar := by
          rw [dist_comm (U n) (U (n + 1))]; exact dist_triangle _ _ _
        linarith
      -- Telescoping sum of squared step lengths up to `n + 1`.
      have hsum_sq : ∑ j ∈ Finset.range (n + 1), dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * M₀ := by
        have hterm : ∀ j ∈ Finset.range (n + 1),
            dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * ((φ (U j)).toReal - (φ (U (j + 1))).toReal) :=
          fun j _ => (hU.step j).dist_sq_le hτ (hdom j) (hbot _)
        have h1 := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => (φ (U j)).toReal)] at h1
        have hq_next : -A - B * ρ ^ 2 ≤ (φ (U (n + 1))).toReal := by
          have hq1 := hq (U (n + 1))
          rw [← coe_toReal_of_mem_dom hbot (hdom (n + 1))] at hq1
          have hq2 := EReal.coe_le_coe_iff.1 hq1
          have hq3 : B * dist (U (n + 1)) xStar ^ 2 ≤ B * ρ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hnext_ρ.le 2) hB
          linarith
        have hdiff : (φ (U 0)).toReal - (φ (U (n + 1))).toReal ≤ M₀ := by
          have : 0 ≤ B * ρ ^ 2 := by positivity
          linarith [le_max_left E₀ 0]
        exact h1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
      -- Cauchy–Schwarz gives `dist (U 0) (U (n + 1)) ^ 2 ≤ 2 * ((n + 1) * τ) * M₀`.
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (fun _ => (1 : ℝ))
        (fun j => dist (U j) (U (j + 1)))
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        one_mul] at hcs
      have hdist_sum :
          dist (U 0) (U (n + 1)) ≤ ∑ j ∈ Finset.range (n + 1), dist (U j) (U (j + 1)) := by
        simpa [Nat.Ico_zero_eq_range] using dist_le_Ico_sum_dist U (Nat.zero_le (n + 1))
      have hdist_sq : dist (U 0) (U (n + 1)) ^ 2 ≤ 2 * (((n + 1 : ℕ) : ℝ) * τ) * M₀ := by
        calc dist (U 0) (U (n + 1)) ^ 2
            ≤ (∑ j ∈ Finset.range (n + 1), dist (U j) (U (j + 1))) ^ 2 :=
              pow_le_pow_left₀ dist_nonneg hdist_sum 2
          _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1), dist (U j) (U (j + 1)) ^ 2 := hcs
          _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * τ * M₀) :=
              mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
          _ = 2 * (((n + 1 : ℕ) : ℝ) * τ) * M₀ := by ring
      have hdist0_lt : dist (U 0) (U (n + 1)) < ρ / 4 := by
        have h1 : 2 * (((n + 1 : ℕ) : ℝ) * τ) * M₀ ≤ 4 * TStar * M₀ := by nlinarith
        have h2 : 4 * TStar * M₀ < (ρ / 4) ^ 2 := by nlinarith
        exact (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
          ((hdist_sq.trans h1).trans_lt h2)
      have htri : dist (U (n + 1)) xStar ≤ dist (U 0) (U (n + 1)) + dist (U 0) xStar := by
        rw [dist_comm (U 0) (U (n + 1))]; exact dist_triangle _ _ _
      linarith
  refine ⟨fun n hn => ⟨hdom n, hEle n, hnodes n hn⟩, fun n hn => ?_⟩
  have hn_prev : (n : ℝ) * τ ≤ 2 * TStar := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith
  have hprev := hnodes n hn_prev
  have hstep_sq := global_step_dist_sq_le hbot hB hq hτ hBτ (hdom n) (hEle n)
    (by linarith : dist (U n) xStar ≤ ρ) (hU.step n)
  have hstep_lt : dist (U n) (U (n + 1)) < ρ / 4 := by
    have h1 : 4 * τ * M₀ < (ρ / 4) ^ 2 := by
      have h2 : τ ≤ TStar / 4 := hτle.trans hτT
      nlinarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (hstep_sq.trans_lt h1)
  refine ⟨hstep_lt, fun γ hγ s hs => ?_⟩
  have hd_s : dist (γ s) (U n) = s * dist (U n) (U (n + 1)) := by
    rw [dist_comm, ← hγ.2.1, ← hγ.2.2]; exact hγ.1.dist_zero_left hs
  have htri : dist (γ s) xStar ≤ dist (γ s) (U n) + dist (U n) xStar := dist_triangle _ _ _
  have hsmul : s * dist (U n) (U (n + 1)) ≤ dist (U n) (U (n + 1)) :=
    mul_le_of_le_one_left dist_nonneg hs.2
  linarith

/-! ### Section 3: Trapped discrete EVI, local solutions, and Theorem `t:G`(b) -/

section GlobalLocal

variable {φ : X → EReal} {lam : ℝ} {K : Set X} {L : (ℝ → X) → X → ℝ}
  {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D : ℝ} {ω : ℝ → ℝ}

/-- Choose forward step geodesics with `EndpointInequality φ lam` and construct the `IsEAdmInterp`
for a global scheme (without assuming `K` is strongly convex). -/
private theorem exists_admInterp_lam_global {τ : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : EStanding φ (ell lam) τ N U) (hw : MSConvex φ lam) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X),
      IsEAdmInterp φ (ell lam) τ N U fwd u ∧
      (∀ n < N, EndpointInequality φ lam (fwd n)) := by
  classical
  have hex : ∀ n : ℕ, ∃ γ : ℝ → X, γ 0 = U n ∧
      (n < N → IsGeodesicBetween γ (U n) (U (n + 1)) ∧ EndpointInequality φ lam γ) := by
    intro n
    by_cases hn : n < N
    · obtain ⟨γ, hγ, hconv⟩ := hw (U n) (hS.mem_dom hn.le) (U (n + 1)) (hS.mem_dom hn)
      exact ⟨γ, hγ.2.1, fun _ => ⟨hγ, hconv⟩⟩
    · exact ⟨fun _ => U n, rfl, fun hn' => absurd hn' hn⟩
  choose fwd hfwd0 hfwd using hex
  refine ⟨fwd, fun t => fwd ⌊t / τ⌋₊ (t / τ - ⌊t / τ⌋₊), ?_, fun n hn => (hfwd n hn).2⟩
  refine ⟨fun n hn => (hfwd n hn).1,
    fun n hn => endpointInequality_mono (hfwd n hn).2 (neg_ell_le lam), ?_⟩
  intro n hn θ hθ
  have hτ := hS.tau_pos
  have e : ((n : ℝ) + θ) * τ / τ = n + θ := by field_simp
  show fwd ⌊((n : ℝ) + θ) * τ / τ⌋₊ (((n : ℝ) + θ) * τ / τ - ⌊((n : ℝ) + θ) * τ / τ⌋₊)
      = fwd n θ
  rw [e]
  rcases hθ.2.eq_or_lt with rfl | hlt
  · have hf : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hf, show (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring, hfwd0, (hfwd n hn).1.2.2]
  · have hf : ⌊(n : ℝ) + θ⌋₊ = n := by
      rw [Nat.floor_eq_iff (by linarith [hθ.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      exact ⟨by linarith [hθ.1], by linarith⟩
    rw [hf, show (n : ℝ) + θ - (n : ℝ) = θ by ring]

/-- **Discrete EVI for a trapped global scheme**: if every node up to `N = ⌈(3/2 · TStar)/τ⌉ + 1`
and every step geodesic stays inside `K`, then `U` satisfies `DiscreteEVI (restrictTop φ K)` up to
index `⌈(3/2 · TStar)/τ⌉`, with total error bounded by `curvePatchErr`. -/
private theorem global_trapped_discreteEVI (hbot : NeverBot φ) (hw : MSConvex φ lam)
    (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam φ lam)
    {x₀ : X} (hfin : metricSlope φ x₀ < ⊤) {TStar τ : ℝ} (hT0 : 0 < TStar) (hT1 : TStar ≤ 1)
    (hτ : 0 < τ) (hτT : τ ≤ TStar / 4) (hsmall : ell lam * τ ≤ 1 / 2)
    (hr : stepConst (ell lam) (slopeR φ x₀) TStar * τ ≤ r₀)
    {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x₀)
    (hnodeK : ∀ n ≤ ⌈(3 / 2 * TStar) / τ⌉₊ + 1, U n ∈ K)
    (hgeodK : ∀ n < ⌈(3 / 2 * TStar) / τ⌉₊ + 1, ∀ γ : ℝ → X,
      IsGeodesicBetween γ (U n) (U (n + 1)) → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) :
    ∃ e : ℕ → ℝ, DiscreteEVI (restrictTop φ K) (ell lam) τ ⌈(3 / 2 * TStar) / τ⌉₊ U e
        (2 * Λ * (stepConst (ell lam) (slopeR φ x₀) TStar * τ)) ∧
      ∑ n ∈ Finset.Icc 1 ⌈(3 / 2 * TStar) / τ⌉₊, e n
        ≤ curvePatchErr C C₀ D ω (ell lam) (stepConst (ell lam) (slopeR φ x₀) TStar) TStar τ := by
  set M := stepConst (ell lam) (slopeR φ x₀) TStar with hMdef
  set ℓ := ell lam with hℓdef
  set N := ⌈(3 / 2 * TStar) / τ⌉₊ + 1 with hNdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg φ x₀) TStar
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hτ1 : τ ≤ 1 := by linarith
  have hNle : N ≤ ⌈(TStar + 2) / τ⌉₊ + 1 := by
    have : ⌈(3 / 2 * TStar) / τ⌉₊ ≤ ⌈(TStar + 2) / τ⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hτ.le)
    omega
  have hS : EStanding φ ℓ τ N U :=
    EStanding.of_ms hbot hw hτ hτ1 hsmall (isMMSchemeUpTo_of_scheme hU _) (hU0 ▸ hfin)
  have hstep_full := scheme_step_le hbot hw hfin hT0.le hτ hτ1 hsmall hU hU0
  have hstep : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ :=
    fun n hn => hstep_full n (lt_of_lt_of_le hn hNle)
  obtain ⟨fwd, u', hI, hI_lam⟩ := exists_admInterp_lam_global hS hw
  have hfwdK : ∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K :=
    fun n hn => hgeodK n hn (fwd n) (hI.between n hn)
  have hsum := sum_curveNodeError_le hS hI hc hD0 hstep
  have e1 : N - 1 = ⌈(3 / 2 * TStar) / τ⌉₊ := by omega
  -- Assemble `DiscreteEVI (restrictTop φ K)`.
  have hD_evi : DiscreteEVI (restrictTop φ K) ℓ τ ⌈(3 / 2 * TStar) / τ⌉₊ U
      (curveNodeError C C₀ D ℓ τ ω U fwd) (2 * Λ * (M * τ)) := by
    have hΛ := hc.Λ_nonneg
    refine ⟨hτ, hℓ, fun n hn => ?_, fun n hn => ?_,
      curveNodeError_nonneg hc hD0 hℓ hτ.le U fwd, by positivity, ?_⟩
    · rw [dom_restrictTop]; exact ⟨hS.mem_dom (by omega), hnodeK n (by omega)⟩
    · rw [restrictTop_of_mem (hnodeK (n + 1) (by omega)), restrictTop_of_mem (hnodeK n (by omega))]
      exact (hS.scheme.step n (by omega)).energy_le hτ
    · intro v hv j k hj hjk hkN
      rw [dom_restrictTop] at hv
      have hsum_v := curve_sum_ineq hS hI (neg_ell_le lam) hI_lam hfwdK hD hc hconv hstep hr
        hv.1 hv.2 hj k hjk (by omega)
      have hL : ∀ n : ℕ, n < N → |L (fwd n) v| ≤ Λ * (M * τ) := by
        intro n hn
        have hbtw := hI.between n hn
        have hin : GeodIn K r₀ (fwd n) :=
          ⟨hbtw.1, hfwdK n hn, by rw [hbtw.2.1, hbtw.2.2]; exact (hstep n hn).trans hr⟩
        have hb := hc.L_bound (fwd n) v hin hv.2
        rw [hbtw.2.1, hbtw.2.2] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (hstep n hn) hΛ)
      have h1 := hL k (by omega)
      have h2 := hL (j - 1) (by omega)
      have a1 := neg_abs_le (L (fwd k) v)
      have a2 := le_abs_self (L (fwd (j - 1)) v)
      have hsum_eq : ∑ n ∈ Finset.Icc j k,
            (τ * ((restrictTop φ K v).toReal - (restrictTop φ K (U n)).toReal
              + ℓ / 2 * dist (U n) v ^ 2) + curveNodeError C C₀ D ℓ τ ω U fwd n)
          = ∑ n ∈ Finset.Icc j k,
            (τ * ((φ v).toReal - (φ (U n)).toReal
              + ℓ / 2 * dist (U n) v ^ 2) + curveNodeError C C₀ D ℓ τ ω U fwd n) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnN : n ≤ N := by have := (Finset.mem_Icc.1 hn).2; omega
        rw [restrictTop_of_mem hv.2, restrictTop_of_mem (hnodeK n hnN)]
      rw [hsum_eq]
      linarith
  rw [e1] at hsum
  refine ⟨_, hD_evi, hsum.trans ?_⟩
  set P : ℝ := (N : ℝ) * τ with hPdef
  have hP : P ≤ TStar + 4 := by
    have h1 := ceil_div_mul_lt hτ (by positivity : (0 : ℝ) ≤ 3 / 2 * TStar)
    have : P = (⌈(3 / 2 * TStar) / τ⌉₊ : ℝ) * τ + τ := by rw [hPdef, hNdef]; push_cast; ring
    linarith
  have hP0 : 0 ≤ P := by positivity
  have hMτ : 0 < M * τ := mul_pos hM hτ
  have hω : 0 ≤ ω (M * τ) := modulus_nonneg hc.ω_mono hc.ω_lim hMτ
  have hC := hc.C_nonneg
  have hC₀ := hc.C₀_nonneg
  have e2 : M * τ * Real.sqrt N = M * Real.sqrt τ * Real.sqrt P := by
    calc M * τ * Real.sqrt N = M * (Real.sqrt τ * Real.sqrt τ) * Real.sqrt N := by
          rw [Real.mul_self_sqrt hτ.le]
      _ = M * Real.sqrt τ * (Real.sqrt N * Real.sqrt τ) := by ring
      _ = M * Real.sqrt τ * Real.sqrt P := by rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have e3 : 2 * (N : ℝ) * (M * τ) ^ 2 = 2 * M ^ 2 * τ * P := by rw [hPdef]; ring
  have e4 : (N : ℝ) * (M * τ) * ω (M * τ) = M * P * ω (M * τ) := by rw [hPdef]; ring
  have e5 : (N : ℝ) * τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) =
      P * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ) * τ := by rw [hPdef]; ring
  rw [e2, e3, e4, e5]
  unfold curvePatchErr patchErr
  have i1 : M * Real.sqrt τ * Real.sqrt P * Real.sqrt (1 + 2 * ℓ * P)
      ≤ M * Real.sqrt τ * Real.sqrt (TStar + 4) * Real.sqrt (1 + 2 * ℓ * (TStar + 4)) := by gcongr
  have i2 : 2 * M ^ 2 * τ * P ≤ 2 * M ^ 2 * τ * (TStar + 4) := by gcongr
  have i3 : M * P * ω (M * τ) ≤ M * (TStar + 4) * ω (M * τ) := by gcongr
  have i4 : P * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ) * τ ≤
      (TStar + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ := by
    have hinner : ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ ≤
        ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left hτ1 (by positivity : (0 : ℝ) ≤ ℓ * C₀ ^ 2 / 2 * M ^ 2)
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul hP hinner (by positivity) (by linarith)) hτ.le
  have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
  linarith

/-- **Local solution on `[0, TStar]` from any finite-slope point in `ball xStar (ρ/4) ∩ {φ ≤ E₀}`**:
the uniform limit of trapped global schemes stays in `closedBall xStar (ρ/2) ⊆ interior K`,
satisfies `IsEVISolutionUpTo (restrictTop φ K) (-ell lam) TStar`, and upgrades via observer
shortening to `IsEVISolutionUpTo φ lam TStar`. -/
private theorem global_local_solution_of_slope_lt_top [CompleteSpace X]
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hKc : IsClosed K) (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam φ lam)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom φ,
      ∃ z : X, IsMMStep φ τ y z)
    {xStar : X} {A B ρ E₀ TStar τStar : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hballK : Metric.ball xStar ρ ⊆ interior K)
    (hq : ∀ w : X, ((-A - B * dist w xStar ^ 2 : ℝ) : EReal) ≤ φ w)
    (hT0 : 0 < TStar) (hT1 : TStar ≤ 1) (hτStar : 0 < τStar) (hτT : τStar ≤ TStar / 4)
    (htrap : ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → τ ≤ τStar → IsMMScheme φ τ U →
      U 0 ∈ dom φ → (φ (U 0)).toReal ≤ E₀ → dist (U 0) xStar < ρ / 4 →
      (∀ n : ℕ, (n : ℝ) * τ ≤ 2 * TStar →
        U n ∈ dom φ ∧ (φ (U n)).toReal ≤ E₀ ∧ dist (U n) xStar < ρ / 2) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ 2 * TStar →
        dist (U n) (U (n + 1)) < ρ / 4 ∧
        ∀ γ : ℝ → X, IsGeodesicBetween γ (U n) (U (n + 1)) →
          ∀ s ∈ Icc (0 : ℝ) 1, dist (γ s) xStar < 3 * ρ / 4))
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    (hx₀E : (φ x₀).toReal ≤ E₀) (hx₀ball : dist x₀ xStar < ρ / 4) :
    ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam TStar u := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨τ₀, hτ₀, hstep_solv⟩ := hsolv
  set M := stepConst (ell lam) (slopeR φ x₀) TStar with hMdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg φ x₀) TStar
  have hℓ : 0 ≤ ell lam := ell_nonneg lam
  set c := min τ₀ (min τStar (min (1 / (2 * ell lam + 1)) (r₀ / (2 * M)))) with hcdef
  have hcpos : 0 < c :=
    lt_min hτ₀ (lt_min hτStar (lt_min (by positivity) (div_pos hc.r₀_pos (by positivity))))
  set τ : ℕ → ℝ := fun i => c * (1 / ((i : ℝ) + 1)) with hτdef
  have hτpos : ∀ i, 0 < τ i := fun i => by positivity
  have hτc : ∀ i, τ i ≤ c := fun i =>
    mul_le_of_le_one_right hcpos.le ((div_le_one (by positivity)).2 (by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith))
  have hτ₀' : ∀ i, τ i ≤ τ₀ := fun i => (hτc i).trans (min_le_left _ _)
  have hτStar' : ∀ i, τ i ≤ τStar :=
    fun i => (hτc i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτT' : ∀ i, τ i ≤ TStar / 4 := fun i => (hτStar' i).trans hτT
  have hτ1' : ∀ i, τ i ≤ 1 := fun i => by linarith [hτT' i]
  have hτs' : ∀ i, ell lam * τ i ≤ 1 / 2 := fun i => by
    have h1 : τ i ≤ 1 / (2 * ell lam + 1) :=
      (hτc i).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith [hτpos i]
  have hτr' : ∀ i, M * τ i ≤ r₀ := fun i => by
    have h1 : τ i ≤ r₀ / (2 * M) :=
      (hτc i).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h1; linarith [hc.r₀_pos]
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    rwa [mul_zero] at this
  have hsch : ∀ i, ∃ V : ℕ → X, V 0 = x₀ ∧ IsMMScheme φ (τ i) V := fun i =>
    exists_scheme_of_invariant (K := dom φ) subset_rfl
      (fun y hy y' hy' => hy'.mem_dom (hτpos i) hy)
      (fun y hy => hstep_solv (τ i) (hτpos i) (hτ₀' i) y hy) hx₀
  choose U hU0 hU using hsch
  set N : ℕ → ℕ := fun i => ⌈(3 / 2 * TStar) / τ i⌉₊
  have hNmul : ∀ i, ((N i + 1 : ℕ) : ℝ) * τ i ≤ 2 * TStar := fun i => by
    have h1 := ceil_div_mul_lt (hτpos i) (by positivity : (0 : ℝ) ≤ 3 / 2 * TStar)
    push_cast; linarith [hτT' i]
  have htr : ∀ i,
      (∀ n ≤ N i + 1, U i n ∈ K ∧ dist (U i n) xStar < ρ / 2) ∧
      (∀ n < N i + 1, ∀ γ : ℝ → X, IsGeodesicBetween γ (U i n) (U i (n + 1)) →
        ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K) := by
    intro i
    have ht := htrap (hτpos i) (hτStar' i) (hU i) (hU0 i ▸ hx₀) (hU0 i ▸ hx₀E) (hU0 i ▸ hx₀ball)
    refine ⟨fun n hn => ?_, fun n hn γ hγ s hs => ?_⟩
    · have hnt : (n : ℝ) * τ i ≤ 2 * TStar := by
        have : (n : ℝ) ≤ ((N i + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        exact (mul_le_mul_of_nonneg_right this (hτpos i).le).trans (hNmul i)
      have hd := (ht.1 n hnt).2.2
      exact ⟨interior_subset (hballK (by rw [Metric.mem_ball]; linarith)), hd⟩
    · have hnt : ((n + 1 : ℕ) : ℝ) * τ i ≤ 2 * TStar := by
        have : ((n + 1 : ℕ) : ℝ) ≤ ((N i + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        exact (mul_le_mul_of_nonneg_right this (hτpos i).le).trans (hNmul i)
      have hd := (ht.2 n hnt).2 γ hγ s hs
      exact interior_subset (hballK (by rw [Metric.mem_ball]; linarith))
  have hDEVI : ∀ i, ∃ e : ℕ → ℝ,
      DiscreteEVI (restrictTop φ K) (ell lam) (τ i) (N i) (U i) e (2 * Λ * (M * τ i)) ∧
      ∑ n ∈ Finset.Icc 1 (N i), e n ≤ curvePatchErr C C₀ D ω (ell lam) M TStar (τ i) :=
    fun i => global_trapped_discreteEVI hbot hw hD0 hD hc hconv hfin hT0 hT1 (hτpos i) (hτT' i)
      (hτs' i) (hτr' i) (hU i) (hU0 i) (fun n hn => (htr i).1 n hn |>.1) (htr i).2
  choose e he hesum using hDEVI
  -- Uniform lower bound `m₀` for `restrictTop φ K` on all of `X`.
  have hxStarK : xStar ∈ K := interior_subset (hballK (Metric.mem_ball_self hρ))
  set m₀ : ℝ := -A - B * D ^ 2
  have hm_all : ∀ y : X, (m₀ : EReal) ≤ restrictTop φ K y := by
    intro y
    by_cases hyK : y ∈ K
    · rw [restrictTop_of_mem hyK]
      have hdy : dist y xStar ≤ D := hD y hyK xStar hxStarK
      have h1 : (-A - B * D ^ 2 : ℝ) ≤ -A - B * dist y xStar ^ 2 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdy 2) hB; linarith
      exact (EReal.coe_le_coe_iff.2 h1).trans (hq y)
    · simp [restrictTop, hyK]
  have hm_real : ∀ i, ∀ n ≤ N i, m₀ ≤ (restrictTop φ K (U i n)).toReal := by
    intro i n hn
    have h1 := hm_all (U i n)
    rw [← coe_toReal_of_mem_dom (neverBot_restrictTop hbot K) ((he i).mem_dom n hn)] at h1
    exact EReal.coe_le_coe_iff.1 h1
  -- Uniform Cauchy on `[0, TStar]` via `Flows.TwoGrid.two_grid`.
  set a : ℝ := (restrictTop φ K x₀).toReal - m₀
  have ha : 0 ≤ a := by
    have := hm_real 0 0 (Nat.zero_le _); rw [hU0 0] at this; linarith
  set E := Real.exp (16 * ell lam * (TStar + 1))
  set Q := C * (M * Real.sqrt (TStar + 4) * Real.sqrt (1 + 2 * ell lam * (TStar + 4))
    + 2 * M ^ 2 * (TStar + 4)) + (TStar + 4) * (ell lam * C₀ * D * M + ell lam * C₀ ^ 2 / 2 * M ^ 2)
  set K₁ : ℝ := 32 * M ^ 2 + 8 * E * ((TStar + 1) * (2 * a + 16 * ell lam * M ^ 2 + 4 * Λ * M)
    + 2 * a + 2 * Q)
  set K₂ : ℝ := 8 * E * (2 * (M * (TStar + 4)))
  have hpair : ∀ i j : ℕ, ∀ h : ℝ, τ i ≤ h ^ 2 → τ j ≤ h ^ 2 → 0 < h → h ≤ TStar / 2 →
      4 * ell lam * h ≤ 1 / 2 →
      ∀ t ∈ Icc 0 TStar, dist (pcInterp (τ i) (U i) t) (pcInterp (τ j) (U j) t) ^ 2
        ≤ K₁ * h + K₂ * ω (M * h ^ 2) := by
    intro i j h hτi hτj hh hhT hch t ht
    have hh1 : h ≤ 1 := by linarith
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hst_i : ∀ n < N i, dist (U i n) (U i (n + 1)) ≤ M * τ i := fun n hn => by
      have hle : N i ≤ ⌈(TStar + 2) / τ i⌉₊ + 1 := by
        dsimp only [N]
        have := Nat.ceil_mono
          (div_le_div_of_nonneg_right (by linarith : 3 / 2 * TStar ≤ TStar + 2) (hτpos i).le)
        omega
      exact scheme_step_le hbot hw hfin hT0.le (hτpos i) (hτ1' i) (hτs' i) (hU i) (hU0 i) n
        (lt_of_lt_of_le hn hle)
    have hst_j : ∀ n < N j, dist (U j n) (U j (n + 1)) ≤ M * τ j := fun n hn => by
      have hle : N j ≤ ⌈(TStar + 2) / τ j⌉₊ + 1 := by
        dsimp only [N]
        have := Nat.ceil_mono
          (div_le_div_of_nonneg_right (by linarith : 3 / 2 * TStar ≤ TStar + 2) (hτpos j).le)
        omega
      exact scheme_step_le hbot hw hfin hT0.le (hτpos j) (hτ1' j) (hτs' j) (hU j) (hU0 j) n
        (lt_of_lt_of_le hn hle)
    have hNi : TStar + h ≤ (N i : ℝ) * τ i := by
      have := le_ceil_div_mul (hτpos i) (3 / 2 * TStar); linarith
    have hNj : TStar + h ≤ (N j : ℝ) * τ j := by
      have := le_ceil_div_mul (hτpos j) (3 / 2 * TStar); linarith
    have hg := two_grid (he i) (he j) (neverBot_restrictTop hbot K) ((hU0 i).trans (hU0 j).symm)
      hst_i hst_j hM.le (hm_real i) (hm_real j) (hτi.trans hh2) (hτj.trans hh2) hh1 hch hT0.le
      hNi hNj ht
    rw [hU0 i] at hg
    rw [(Icc_succ_eq_Ioc 0 (N i)).symm, (Icc_succ_eq_Ioc 0 (N j)).symm] at hg
    have pU := (hesum i).trans (curvePatchErr_le hc hD0 hℓ hM hT0.le (hτpos i) hτi hh hh1)
    have pV := (hesum j).trans (curvePatchErr_le hc hD0 hℓ hM hT0.le (hτpos j) hτj hh hh1)
    exact pair_arith hM.le (Real.exp_pos _).le hT0.le hℓ hc.Λ_nonneg ha hτi hτj hh hh1 hg pU pV
  have hUC : UniformCauchySeqOn (fun i => pcInterp (τ i) (U i)) atTop (Icc 0 TStar) := by
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hMh : Tendsto (fun h : ℝ => M * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hid.pow 2).const_mul M,
        eventually_nhdsWithin_of_forall fun h hh => mul_pos hM (pow_pos (mem_Ioi.1 hh) 2)⟩
    have hg : Tendsto (fun h => K₁ * h + K₂ * ω (M * h ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul K₁).add ((hc.ω_lim.comp hMh).const_mul K₂)
    have hδ : Tendsto (fun p : ℕ × ℕ => Real.sqrt (max (τ p.1) (τ p.2)))
        (atTop ×ˢ atTop) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p =>
        Real.sqrt_pos.2 (lt_max_of_lt_left (hτpos p.1))⟩
      have h1 : Tendsto (fun p : ℕ × ℕ => max (τ p.1) (τ p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa using (hτ0.comp tendsto_fst).max (hτ0.comp tendsto_snd)
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at this
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ TStar / 2 ∧ 4 * ell lam * h ≤ 1 / 2 ∧
        K₁ * h + K₂ * ω (M * h ^ 2) < ε ^ 2 := by
      filter_upwards [self_mem_nhdsWithin,
        hid.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < TStar / 2)),
        (hid.const_mul (4 * ell lam)).eventually
          (ge_mem_nhds (by rw [mul_zero]; norm_num : 4 * ell lam * 0 < 1 / 2)),
        hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))] with h a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    filter_upwards [hδ.eventually hev] with p hp t ht
    apply hεV
    obtain ⟨h0, h1, h2, h3⟩ := hp
    have hsq : Real.sqrt (max (τ p.1) (τ p.2)) ^ 2 = max (τ p.1) (τ p.2) :=
      Real.sq_sqrt (le_max_of_le_left (hτpos p.1).le)
    have hb := hpair p.1 p.2 _ (by rw [hsq]; exact le_max_left _ _)
      (by rw [hsq]; exact le_max_right _ _) h0 h1 h2 t ht
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (hb.trans_lt h3)
  -- Extract the uniform limit `u` on `[0, TStar]`.
  set F : ℕ → ℝ → X := fun i => pcInterp (τ i) (U i)
  have hex : ∀ t ∈ Icc 0 TStar, ∃ y, Tendsto (fun i => F i t) atTop (𝓝 y) :=
    fun t ht => cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  set u : ℝ → X := fun t => limUnder atTop (fun i => F i t)
  have hlim : ∀ t ∈ Icc 0 TStar, Tendsto (fun i => F i t) atTop (𝓝 (u t)) :=
    fun t ht => tendsto_nhds_limUnder (hex t ht)
  have hu0 : u 0 = x₀ := by
    refine tendsto_nhds_unique (hlim 0 ⟨le_rfl, hT0.le⟩) ?_
    have : (fun i => F i 0) = fun _ => x₀ := funext fun i => by
      simpa [F] using (pcInterp_of_nonpos (hτpos i) (U i) le_rfl).trans (hU0 i)
    rw [this]; exact tendsto_const_nhds
  have hconv_u : TendstoUniformlyOn F u atTop (Icc 0 TStar) :=
    hUC.tendstoUniformlyOn_of_tendsto hlim
  have hlip : ∀ s ∈ Icc 0 TStar, ∀ t ∈ Icc 0 TStar, s ≤ t → dist (u s) (u t) ≤ M * (t - s) := by
    intro s hs t ht hst
    have hb : ∀ i, dist (F i s) (F i t) ≤ M * (t - s + τ i) := fun i =>
      pcInterp_dist_le (hτpos i) hM.le
        (scheme_step_le hbot hw hfin hT0.le (hτpos i) (hτ1' i) (hτs' i) (hU i) (hU0 i)) hs.1 hst
        ((Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) (hτpos i).le)).trans
          (Nat.le_succ _))
    have hr : Tendsto (fun i => M * (t - s + τ i)) atTop (𝓝 (M * (t - s))) := by
      simpa using (hτ0.const_add (t - s)).const_mul M
    exact le_of_tendsto_of_tendsto' ((hlim s hs).dist (hlim t ht)) hr hb
  have hcont : ContinuousOn u (Icc 0 TStar) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / M, div_pos hε hM, fun a ha hab => ?_⟩
    have hd : dist (u a) (u b) ≤ M * dist a b := by
      rcases le_total a b with h | h
      · have := hlip a ha b hb h; rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      · have := hlip b hb a ha h; rw [dist_comm (u a), Real.dist_eq, abs_of_nonneg (by linarith)]
        exact this
    calc dist (u a) (u b) ≤ M * dist a b := hd
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hab hM
      _ = ε := by field_simp
  -- Pass to the limit via `Flows.Limit.limit_evi`.
  have hτ' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ0, Eventually.of_forall hτpos⟩
  have herr : Tendsto (fun i => ∑ n ∈ Finset.Icc 1 (N i), e i n + 2 * Λ * (M * τ i))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun i => curvePatchErr C C₀ D ω (ell lam) M TStar (τ i) + 2 * Λ * (M * τ i))
        atTop (𝓝 0) := by
      simpa using ((curvePatchErr_tendsto (D := D) (ℓ := ell lam) (T := TStar) hc hM).comp hτ').add
        ((hτ0.const_mul M).const_mul (2 * Λ))
    refine squeeze_zero (fun i => add_nonneg (Finset.sum_nonneg fun n _ => (he i).e_nonneg n)
      (he i).beta_nonneg) (fun i => by linarith [hesum i]) hb
  obtain ⟨hdom_e, hint_e, hevi_e⟩ := limit_evi (N := N) (lowerSemicontinuous_restrictTop hlsc hKc)
    hm_all hτ0 (fun i => by have := le_ceil_div_mul (hτpos i) (3 / 2 * TStar); linarith)
    he hU0 herr hcont hconv_u
  have hweak : WeakEVISolUpTo (restrictTop φ K) (-ell lam) TStar u :=
    ⟨fun t ht => (hdom_e t ht).1, hcont, hint_e, hevi_e⟩
  have hu_res : IsEVISolutionUpTo (restrictTop φ K) (-ell lam) TStar u :=
    hweak.toIsEVISolutionUpTo (neverBot_restrictTop hbot K)
      (lowerSemicontinuous_restrictTop hlsc hKc) hT0 (fun t ht => hu0 ▸ (hdom_e t ht).2)
  -- Every point `u t` stays in `closedBall xStar (ρ/2) ⊆ ball xStar ρ ⊆ interior K`.
  have hu_int : ∀ t ∈ Icc 0 TStar, u t ∈ interior K := by
    intro t ht
    have hdle : dist (u t) xStar ≤ ρ / 2 := by
      refine le_of_tendsto ((hlim t ht).dist tendsto_const_nhds) (Eventually.of_forall fun i => ?_)
      have hceil : ⌈t / τ i⌉₊ ≤ N i + 1 := by
        dsimp only [N]
        have := Nat.ceil_mono
          (div_le_div_of_nonneg_right (by linarith [ht.2] : t ≤ 3 / 2 * TStar) (hτpos i).le)
        omega
      exact ((htr i).1 ⌈t / τ i⌉₊ hceil).2.le
    exact hballK (by rw [Metric.mem_ball]; linarith)
  exact ⟨u, hu0, isEVISolutionUpTo_of_restrictTop_interior hbot hlsc hw hKc hu_res hu_int⟩

/-- **Local solution on `[0, TStar]` from any `xStar ∈ dom φ`**: one small Euler step lands in
`ball xStar (ρ/4) ∩ {φ ≤ φ(xStar)}` with finite slope, and `λ`-contraction on the common interval
`[0, TStar]` yields a uniform Cauchy sequence converging to an `IsEVISolutionUpTo φ lam TStar`. -/
private theorem global_local_solution_at [CompleteSpace X]
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom φ,
      ∃ z : X, IsMMStep φ τ y z)
    (hKc : IsClosed K) {xStar : X} (hxStar : xStar ∈ dom φ) (hxStarint : xStar ∈ interior K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam φ lam) :
    ∃ TStar : ℝ, 0 < TStar ∧ ∃ u : ℝ → X, u 0 = xStar ∧ IsEVISolutionUpTo φ lam TStar u := by
  have : Nonempty X := ⟨xStar⟩
  have hD0 : 0 ≤ D :=
    le_trans dist_nonneg (hD xStar (interior_subset hxStarint) xStar (interior_subset hxStarint))
  obtain ⟨ρ, hρ, hballK⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hxStarint)
  obtain ⟨A, B, hA, hB, -, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hxStar
  set E₀ : ℝ := (φ xStar).toReal
  obtain ⟨TStar, τStar, hT0, hT1, hτStar, hτT, hBτStar, htrap⟩ :=
    trapping_of_global_scheme hbot hA hB hρ hq (E₀ := E₀)
  obtain ⟨τ₀, hτ₀, hstep_solv⟩ := hsolv
  set M₀ : ℝ := max E₀ 0 + A + 2 * B * ρ ^ 2 + 1
  have hM₀ : 0 < M₀ := by have : 0 ≤ max E₀ 0 := le_max_right _ _; positivity
  set c : ℝ := min τ₀ (min τStar (ρ ^ 2 / (128 * M₀)))
  have hcpos : 0 < c := lt_min hτ₀ (lt_min hτStar (by positivity))
  set σ : ℕ → ℝ := fun i => c * (1 / ((i : ℝ) + 1))
  have hσpos : ∀ i, 0 < σ i := fun i => by positivity
  have hσc : ∀ i, σ i ≤ c := fun i =>
    mul_le_of_le_one_right hcpos.le ((div_le_one (by positivity)).2 (by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith))
  have hσ0 : Tendsto σ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    rwa [mul_zero] at this
  have hstep_ex : ∀ i, ∃ y : X, IsMMStep φ (σ i) xStar y := fun i =>
    hstep_solv (σ i) (hσpos i) ((hσc i).trans (min_le_left _ _)) xStar hxStar
  choose ys hys using hstep_ex
  have hys_dom : ∀ i, ys i ∈ dom φ := fun i => (hys i).mem_dom (hσpos i) hxStar
  have hys_E : ∀ i, (φ (ys i)).toReal ≤ E₀ := fun i =>
    EReal.toReal_le_toReal ((hys i).energy_le (hσpos i)) (hbot _) (mem_dom.1 hxStar).ne
  have hys_fin : ∀ i, metricSlope φ (ys i) < ⊤ := fun i =>
    lt_of_le_of_lt (cp_euler_slope_step hbot (hσpos i) (hys i) hxStar) (EReal.coe_lt_top _)
  have hys_sq : ∀ i, dist xStar (ys i) ^ 2 ≤ 4 * σ i * M₀ := fun i => by
    have hBi : 4 * B * σ i ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((hσc i).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by positivity)).trans hBτStar
    exact global_step_dist_sq_le hbot hB hq (hσpos i) hBi hxStar le_rfl
      (by rw [dist_self]; exact hρ.le) (hys i)
  have hys_ball : ∀ i, dist (ys i) xStar < ρ / 4 := fun i => by
    have h1 : 4 * σ i * M₀ < (ρ / 4) ^ 2 := by
      have h2 : σ i ≤ ρ ^ 2 / (128 * M₀) :=
        (hσc i).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    rw [dist_comm]
    exact (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ((hys_sq i).trans_lt h1)
  have hys_tend : Tendsto ys atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun i => 4 * σ i * M₀) atTop (𝓝 0) := by
      simpa using (hσ0.const_mul 4).mul_const M₀
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2)))
    refine ⟨N, fun i hi => ?_⟩
    rw [dist_comm]
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((hys_sq i).trans_lt (hN i hi))
  -- Build a local `IsEVISolutionUpTo φ lam TStar` from each `ys i`.
  have hloc_i : ∀ i, ∃ u : ℝ → X, u 0 = ys i ∧ IsEVISolutionUpTo φ lam TStar u := fun i =>
    global_local_solution_of_slope_lt_top hbot hlsc hw hKc hD0 hD hc hconv ⟨τ₀, hτ₀, hstep_solv⟩
      hB hρ hballK hq hT0 hT1 hτStar hτT htrap (hys_dom i) (hys_fin i) (hys_E i) (hys_ball i)
  choose us hus0 hus using hloc_i
  -- Uniform Cauchy on `[0, TStar]` via finite-horizon contraction.
  set Cexp : ℝ := Real.exp (|lam| * TStar)
  have hCexp : 0 < Cexp := Real.exp_pos _
  have hcontr : ∀ i j : ℕ, ∀ t ∈ Icc 0 TStar,
      dist (us i t) (us j t) ≤ Cexp * dist (ys i) (ys j) := by
    intro i j t ht
    have h1 := isEVISolutionUpTo_contraction hbot (hus i) (hus j) le_rfl ht.1 ht.2
    rw [sub_zero, hus0 i, hus0 j] at h1
    have h2 : Real.exp (-lam * t) ≤ Cexp := Real.exp_le_exp.2 (by
      have a1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1
      have a2 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
      linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
  have hUC : UniformCauchySeqOn us atTop (Icc 0 TStar) := by
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hys_tend.cauchySeq (ε / Cexp) (div_pos hε hCexp)
    rw [Filter.eventually_prod_iff]
    refine ⟨fun i => N ≤ i, eventually_ge_atTop N, fun j => N ≤ j, eventually_ge_atTop N,
      fun {i} hi {j} hj t ht => hεV ?_⟩
    have h1 := hcontr i j t ht
    have h2 := hN i hi j hj
    rw [lt_div_iff₀ hCexp] at h2
    linarith
  have hex : ∀ t ∈ Icc 0 TStar, ∃ y, Tendsto (fun i => us i t) atTop (𝓝 y) :=
    fun t ht => cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  set u : ℝ → X := fun t => limUnder atTop (fun i => us i t)
  have hlim : ∀ t ∈ Icc 0 TStar, Tendsto (fun i => us i t) atTop (𝓝 (u t)) :=
    fun t ht => tendsto_nhds_limUnder (hex t ht)
  have hu0 : u 0 = xStar := by
    refine tendsto_nhds_unique (hlim 0 ⟨le_rfl, hT0.le⟩) ?_
    simpa only [hus0] using hys_tend
  have hconv_u : TendstoUniformlyOn us u atTop (Icc 0 TStar) :=
    hUC.tendstoUniformlyOn_of_tendsto hlim
  have hcont : ContinuousOn u (Icc 0 TStar) :=
    hconv_u.continuousOn (Eventually.of_forall fun i => (hus i).continuousOn).frequently
  -- Uniform distance bound on `us i` and `u` for dominated convergence and Fatou.
  have henergy : ∀ t ∈ Icc 0 TStar, φ (u t) ≤ φ xStar := by
    intro t ht
    by_contra hcon
    have hlt : φ xStar < φ (u t) := not_le.1 hcon
    obtain ⟨i, hi⟩ := ((hlim t ht).eventually (hlsc (u t) _ hlt)).exists
    have hle : φ (us i t) ≤ φ xStar :=
      ((hus i).energy_anti 0 t le_rfl ht.1 ht.2).trans (hus0 i ▸ (hys i).energy_le (hσpos i))
    exact (not_lt.2 hle) hi
  have hdom : ∀ t ∈ Icc 0 TStar, u t ∈ dom φ := fun t ht => lt_of_le_of_lt (henergy t ht) hxStar
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_dist hcont (continuousOn_const : ContinuousOn (fun _ : ℝ => xStar) (Icc 0 TStar)))
  have hclose : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 TStar, dist (u t) (us i t) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 hconv_u 1 one_pos
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hclose
  have hR0 : 0 ≤ R := by
    have := hR 0 ⟨le_rfl, hT0.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at this
    exact dist_nonneg.trans this
  set M_low : ℝ := -A - B * (R + 1) ^ 2
  have hlow_u : ∀ t ∈ Icc 0 TStar, M_low ≤ (φ (u t)).toReal := by
    intro t ht
    have h1 := hq (u t)
    rw [← coe_toReal_of_mem_dom hbot (hdom t ht)] at h1
    have h2 := EReal.coe_le_coe_iff.1 h1
    have h3 := hR t ht
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h3
    have h4 : B * dist (u t) xStar ^ 2 ≤ B * (R + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (by linarith) 2) hB
    linarith
  have hlow_us : ∀ i ≥ i₀, ∀ t ∈ Icc 0 TStar, M_low ≤ (φ (us i t)).toReal := by
    intro i hi t ht
    have h1 := hq (us i t)
    rw [← coe_toReal_of_mem_dom hbot ((hus i).mem_dom t ht)] at h1
    have h2 := EReal.coe_le_coe_iff.1 h1
    have h3 := hR t ht
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h3
    have h4 := hi₀ i hi t ht
    have h5 : dist (us i t) xStar ≤ R + 1 := by
      have := dist_triangle (us i t) (u t) xStar; rw [dist_comm (us i t) (u t)] at this; linarith
    have h6 : B * dist (us i t) xStar ^ 2 ≤ B * (R + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h5 2) hB
    linarith
  have hint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ TStar →
      IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t := by
    intro s t hs hst htT
    have hvc : Continuous (fun r => u (max 0 (min TStar r))) :=
      hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun r => ⟨le_max_left _ _, max_le hT0.le (min_le_left _ _)⟩
    have hmeas : Measurable (fun r => (φ (u (max 0 (min TStar r)))).toReal) :=
      (hlsc.comp hvc).measurable.ereal_toReal
    have hsub : ∀ r ∈ Ι s t, r ∈ Icc 0 TStar := fun r hr => by
      rw [Set.uIoc_of_le hst] at hr; exact ⟨by linarith [hr.1], hr.2.trans htT⟩
    refine IntervalIntegrable.mono_fun' (g := fun _ => |M_low| + |E₀|)
      intervalIntegrable_const (hmeas.aestronglyMeasurable.congr ?_) ?_
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      have h := hsub r hr; simp only [min_eq_right h.2, max_eq_right h.1]
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      have h := hsub r hr
      have hlo := hlow_u r h
      have hhi : (φ (u r)).toReal ≤ E₀ :=
        EReal.toReal_le_toReal (henergy r h) (hbot _) (mem_dom.1 hxStar).ne
      dsimp only
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le M_low, abs_nonneg E₀],
        by linarith [le_abs_self E₀, abs_nonneg M_low]⟩
  -- Pass to the limit in `EVIInequality φ lam` via Fatou and dominated convergence.
  have hevi : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 < s → s < t → t ≤ TStar → EVIInequality φ lam u w s t := by
    intro w hw' s t hs hst htT
    have hsub : uIcc s t ⊆ Icc 0 TStar := by rw [uIcc_of_le hst.le]; exact Icc_subset_Icc hs.le htT
    have hIoc : ∀ r ∈ Ι s t, r ∈ Icc 0 TStar := fun r hr => hsub (Set.uIoc_subset_uIcc hr)
    have hdc : ContinuousOn (fun r => dist (u r) w) (Icc 0 TStar) :=
      continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const)
    have hdu : IntervalIntegrable (fun r => dist (u r) w ^ 2) volume s t :=
      ((hdc.pow 2).mono hsub).intervalIntegrable
    obtain ⟨Dw, hDw⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
    have hT1_dist : Tendsto (fun i => ∫ r in s..t, dist (us (i + i₀) r) w ^ 2) atTop
        (𝓝 (∫ r in s..t, dist (u r) w ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (Dw + 1) ^ 2)
        (Eventually.of_forall fun i =>
          (((continuousOn_dist ((hus (i + i₀)).continuousOn.mono hsub)
            continuousOn_const).pow 2).aestronglyMeasurable measurableSet_uIcc).mono_set
            Set.uIoc_subset_uIcc)
        ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun i => Eventually.of_forall fun r hr => ?_
        have h1 := hi₀ (i + i₀) (by omega) r (hIoc r hr)
        have h2 := hDw r (hIoc r hr)
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h2
        have h3 := dist_triangle (us (i + i₀) r) (u r) w
        rw [dist_comm] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
      · exact Eventually.of_forall fun r hr =>
          (((hlim r (hIoc r hr)).comp (tendsto_add_atTop_nat i₀)).dist tendsto_const_nhds).pow 2
    have hlim_sh : ∀ r ∈ Icc 0 TStar, Tendsto (fun i => us (i + i₀) r) atTop (𝓝 (u r)) :=
      fun r hr => (hlim r hr).comp (tendsto_add_atTop_nat i₀)
    have hR_lim : Tendsto (fun i => (t - s) * (φ w).toReal
        - lam / 2 * (∫ r in s..t, dist (us (i + i₀) r) w ^ 2)
        - 1 / 2 * dist (us (i + i₀) t) w ^ 2 + 1 / 2 * dist (us (i + i₀) s) w ^ 2) atTop
        (𝓝 ((t - s) * (φ w).toReal - lam / 2 * (∫ r in s..t, dist (u r) w ^ 2)
          - 1 / 2 * dist (u t) w ^ 2 + 1 / 2 * dist (u s) w ^ 2)) := by
      have ht' := ((hlim_sh t ⟨hs.le.trans hst.le, htT⟩).dist (tendsto_const_nhds (x := w))).pow 2
      have hs' := ((hlim_sh s ⟨hs.le, hst.le.trans htT⟩).dist (tendsto_const_nhds (x := w))).pow 2
      exact (((tendsto_const_nhds.sub (hT1_dist.const_mul (lam / 2))).sub
        (ht'.const_mul (1 / 2))).add (hs'.const_mul (1 / 2)))
    have hfatou := fatou_intervalIntegral (f := fun i r => (φ (us (i + i₀) r)).toReal)
      (g := fun r => (φ (u r)).toReal) (c₀ := -M_low) hst.le
      (fun i => (hus (i + i₀)).intervalIntegrable_energy hbot hs.le hst.le htT)
      (hint s t hs.le hst.le htT)
      (fun i r hr => by
        rw [neg_neg]
        exact hlow_us (i + i₀) (by omega) r ⟨by linarith [hr.1], hr.2.trans htT⟩)
      (fun r hr => by rw [neg_neg]; exact hlow_u r ⟨by linarith [hr.1], hr.2.trans htT⟩)
      (fun r hr y hy => by
        have hrI : r ∈ Icc 0 TStar := ⟨by linarith [hr.1], hr.2.trans htT⟩
        have hy' : (y : EReal) < φ (u r) := by
          rw [← coe_toReal_of_mem_dom hbot (hdom r hrI)]; exact EReal.coe_lt_coe_iff.2 hy
        filter_upwards [(hlim_sh r hrI).eventually (hlsc (u r) y hy')] with i hi
        rw [← coe_toReal_of_mem_dom hbot ((hus (i + i₀)).mem_dom r hrI)] at hi
        exact EReal.coe_lt_coe_iff.1 hi)
      hR_lim (Eventually.of_forall fun i => by
        have he1 := (hus (i + i₀)).evi w hw' s t hs.le hst htT
        unfold EVIInequality at he1
        have hi_d : IntervalIntegrable (fun r => dist (us (i + i₀) r) w ^ 2) volume s t :=
          ((continuousOn_dist ((hus (i + i₀)).continuousOn.mono hsub)
            continuousOn_const).pow 2).intervalIntegrable
        rw [intervalIntegral.integral_add
          ((hus (i + i₀)).intervalIntegrable_energy hbot hs.le hst.le htT)
          (hi_d.const_mul (lam / 2)), intervalIntegral.integral_const_mul] at he1
        linarith)
    unfold EVIInequality
    rw [intervalIntegral.integral_add (hint s t hs.le hst.le htT) (hdu.const_mul (lam / 2)),
      intervalIntegral.integral_const_mul]
    linarith
  have hweak : WeakEVISolUpTo φ lam TStar u := ⟨hdom, hcont, hint, hevi⟩
  exact ⟨TStar, hT0, u, hu0,
    hweak.toIsEVISolutionUpTo hbot hlsc hT0 (fun t ht => hu0 ▸ henergy t ht)⟩

end GlobalLocal

/-- **Theorem `t:G`(b)** (curve-adapted node comparison with global small-step solvability;
curves may leave `K`, and patches `K` need not be strongly convex). Let `X` be complete and
`φ : X → (-∞, +∞]` lower semicontinuous with nonempty domain, `λ`-convex in the sense of
`MSConvex`, and having global small-step solvability. If every point of `dom φ` lies in the
interior of a closed bounded set `K` carrying a curve-adapted comparison `(GS)+(GM)` on which `φ`
is weakly `λ`-convex along `Fam`, then `φ` generates a unique `EVI_λ` flow on `closure (dom φ)`. -/
theorem t_G_b [CompleteSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom φ,
      ∃ z : X, IsMMStep φ τ y z)
    (hpatch : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
      (∃ D : ℝ, ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ D) ∧
      ∃ (L : (ℝ → X) → X → ℝ) (Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ))
          (r₀ C C₀ Λ : ℝ) (ω : ℝ → ℝ),
        CurveComparison K L Fam r₀ C C₀ Λ ω ∧
        WeaklyConvexAlong K r₀ Fam φ lam) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  obtain ⟨-, -⟩ := hdom
  refine evi_flow_of_local_upTo hbot hlsc hw fun x hx => ?_
  obtain ⟨K, hKc, hxK, ⟨D, hD⟩, ⟨L, Fam, r₀, C, C₀, Λ, ω, hc, hconv⟩⟩ := hpatch x hx
  exact global_local_solution_at hbot hlsc hw hsolv hKc hx hxK hD hc hconv

/-- **Last sentence of Theorem `t:G` (case (b))**: once `t_G_b` yields the `EVI_λ` flow `S`,
any exact global scheme from a finite-slope point converges to `S` with distance error
`O_T(√τ)`. -/
theorem t_G_b_scheme_rate {φ : X → EReal} {lam : ℝ} {S : ℝ → X → X}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hflow : IsEVIFlow φ lam (closure (dom φ)) S)
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    {T τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * ell lam * τ ≤ 1)
    {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x₀) :
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (S t x₀)
        ≤ ((Real.sqrt (T + 1) + 1) * Real.exp (3 * ell lam * (T + 1)) * slopeR φ x₀) *
            Real.sqrt τ :=
  fun _ ht => t_main_scheme_rate hbot hlsc hw hflow hx₀ hfin hτ hτ1 hsmall hU hU0 ht

end CurvatureSign
