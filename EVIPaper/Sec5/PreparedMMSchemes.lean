module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.FiniteEnergyError

/-!
# Error estimates and prepared initial data for exact minimizing movements

The two estimates of Muratori–Savaré compare a scheme with a flow from arbitrary
initial data. One finite-energy preparation works for all schemes, all geodesic
interpolants and every bounded time interval.

Author: codex
-/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Set Filter Topology Real

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {F : ℝ → X → X}

/-- The pointwise error bounds (2.30) and (2.31), including the initial-distance term.
The integrated-envelope expression is `mmGridError`. -/
def ExactMMSchemeBounds (φ : X → EReal) (lam : ℝ) (F : ℝ → X → X) : Prop :=
  ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → -12 * min lam 0 * τ ≤ 1 → IsMMScheme φ τ U →
    ∀ (x : X) {t : ℝ}, 0 ≤ t →
      let k := (⌈t / τ⌉₊ : ℝ) * τ
      let y := piecewiseConstant τ U t
      let initial := exp (-(min lam 0) * t) * dist x (U 0)
      dist (F t x) y ≤ initial + mmGridError φ (U 0) (min lam 0) τ t ∧
        (metricSlope φ (U 0) < ⊤ → dist (F t x) y ≤
          initial + (√(τ * k) + (k - t)) * exp (-3 * min lam 0 * k) * slopeR φ (U 0))

/-- An EVI flow on the whole space satisfies strong convexity along every geodesic. -/
theorem stronglyGeodesicallyConvex_of_univ_flow (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hF : IsEVIFlow φ lam univ F) : StronglyGeodesicallyConvex φ lam :=
  prelim_rem_convexity_i_endpoint_iff.mpr fun _ hγ ↦
    prelim_MS_convex hbot hlsc hF hγ (fun _ _ ↦ mem_univ _)

theorem exactMMSchemeBounds_of_flow (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hF : IsEVIFlow φ lam univ F) :
    ExactMMSchemeBounds φ lam F := by
  intro τ U hτ hsmall hU x t ht
  have hF' := isEVIFlow_mono_lam hF (min_le_left lam 0)
  have hw' := hw.mono (min_le_left lam 0)
  exact ⟨prelim_eq_MSerror hbot hlsc (min_le_right lam 0) hw' hF' (subset_univ _)
      hτ hsmall hU (mem_univ x) ht,
    fun hf ↦ prelim_eq_MSslope hbot hlsc (min_le_right lam 0) hw' hF' (subset_univ _)
      hτ hsmall hU hf (mem_univ x) ht⟩

/-- The finite-slope error is bounded by an explicit multiple of `√τ`, uniformly on `[0,T]`. -/
theorem ExactMMSchemeBounds.slope_uniform (h : ExactMMSchemeBounds φ lam F) {τ : ℝ} {U : ℕ → X}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hsmall : -12 * min lam 0 * τ ≤ 1) (hU : IsMMScheme φ τ U)
    (hslope : metricSlope φ (U 0) < ⊤) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (F t (U 0)) (piecewiseConstant τ U t) ≤
      ((√(T + 1) + 1) * exp (-3 * min lam 0 * (T + 1)) * slopeR φ (U 0)) * √τ := by
  let k := (⌈t / τ⌉₊ : ℝ) * τ
  have hk : k ≤ t + τ := mm_grid_time_le hτ ht.1
  have hkT : k ≤ T + 1 := by linarith [ht.2]
  have hτsqrt : τ ≤ √τ := by
    nlinarith only [Real.sq_sqrt hτ.le, Real.sqrt_nonneg τ, hτ.le, hτ₁,
      mul_nonneg hτ.le (sub_nonneg.mpr hτ₁)]
  have hroot : √(τ * k) + (k - t) ≤ √τ * (√(T + 1) + 1) := by
    rw [Real.sqrt_mul hτ.le]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkT) (Real.sqrt_nonneg τ),
      hk, hτsqrt]
  have he : exp (-3 * min lam 0 * k) ≤ exp (-3 * min lam 0 * (T + 1)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT (by linarith [min_le_right lam 0]))
  have hbound := (h hτ hsmall hU (U 0) ht.1).2 hslope
  simp only [dist_self, mul_zero, zero_add] at hbound
  refine hbound.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hroot he (exp_pos _).le (by positivity)) (slopeR_nonneg φ (U 0))).trans_eq ?_)
  ring

/-- A single family of finite-energy data converges to the chosen initial point and makes
all exact schemes and all their geodesic interpolants converge locally uniformly. -/
def PreparedMMData (φ : X → EReal) (F : ℝ → X → X) (x : X) : Prop :=
  ∃ z : ℝ → X, (∀ τ : ℝ, z τ ∈ dom φ) ∧ Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ U : ℕ → X, U 0 = z τ → IsMMScheme φ τ U → ∀ t ∈ Icc (0 : ℝ) T,
        dist (piecewiseConstant τ U t) (F t x) < ε ∧
          ∀ u : ℝ → X, IsGeodesicInterpolant τ U u → dist (u t) (F t x) < ε

/-- The diagonal preparation uses positive-time values of the limiting flow, so it also
applies when the prescribed initial energy is infinite. -/
theorem FiniteEnergyMMFlow.prepared (hF : FiniteEnergyMMFlow φ lam F) (x : X) :
    PreparedMMData φ F x := by
  classical
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let y (n : ℕ) := F (b n) x
  have hyd (n : ℕ) : y n ∈ dom φ := (hF.flow.solution x (mem_univ x)).mem_dom _ (hb n)
  have hy : Tendsto y atTop (𝓝 x) :=
    (hF.flow.startsAt x (mem_univ x)).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hb0, Eventually.of_forall hb⟩)
  let good (τ : ℝ) (n : ℕ) := ∀ U : ℕ → X, U 0 = y n → IsMMScheme φ τ U →
    ∀ t ∈ Icc (0 : ℝ) n, dist (piecewiseConstant τ U t) (F t (y n)) < b n ∧
      ∀ u : ℝ → X, IsGeodesicInterpolant τ U u → dist (u t) (F t (y n)) < b n
  have hg (n : ℕ) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), good τ n :=
    (hF.convergence (y n) (hyd n) n (Nat.cast_nonneg n)).eventually_uniform
      (by have := ell_nonneg lam; positivity) (hb n)
  let j (τ : ℝ) := Nat.findGreatest (good τ) ⌊τ⁻¹⌋₊
  have hj : Tendsto j (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop.mpr fun n ↦ ?_
    have hcap := (tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).eventually
      (eventually_ge_atTop n)
    filter_upwards [hcap, hg n] with τ hcapτ hgτ
    exact Nat.le_findGreatest hcapτ hgτ
  have hok : ∀ᶠ τ : ℝ in 𝓝[>] 0, good τ (j τ) :=
    (hg 0).mono fun τ h ↦ Nat.findGreatest_spec (Nat.zero_le _) h
  have hyj := hy.comp hj
  refine ⟨fun τ ↦ y (j τ), fun τ ↦ hyd _, hyj, ?_⟩
  intro T _ ε hε
  have htime : ∀ᶠ τ in 𝓝[>] 0, T ≤ (j τ : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hj).eventually (eventually_ge_atTop T)
  have hsmall : ∀ᶠ τ in 𝓝[>] 0, b (j τ) < ε / 2 :=
    (hb0.comp hj).eventually (gt_mem_nhds (half_pos hε))
  have hmul := (tendsto_iff_dist_tendsto_zero.mp hyj).const_mul (exp (|lam| * T))
  rw [mul_zero] at hmul
  filter_upwards [hok, htime, hsmall, hmul.eventually (gt_mem_nhds (half_pos hε))]
    with τ hgτ hTτ hbτ hdist
  intro U hU₀ hU t ht
  have hcomp := hgτ U hU₀ hU t ⟨ht.1, ht.2.trans hTτ⟩
  have he : exp (-lam * t) ≤ exp (|lam| * T) :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
  have hdist' := (hF.contraction (y (j τ)) x t ht.1).trans
    (mul_le_mul_of_nonneg_right he dist_nonneg)
  have finish (z : X) (hz : dist z (F t (y (j τ))) < b (j τ)) : dist z (F t x) < ε := by
    have hsum := dist_triangle z (F t (y (j τ))) (F t x)
    change exp (|lam| * T) * dist (y (j τ)) x < ε / 2 at hdist
    linarith
  exact ⟨finish _ hcomp.1, fun u hu ↦ finish _ (hcomp.2 u hu)⟩

end EVIPaper.Sec5
