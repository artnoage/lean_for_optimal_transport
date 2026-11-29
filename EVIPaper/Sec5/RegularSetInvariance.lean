module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.Generation

/-!
# The parts of Lemma 5.23 independent of semiconcavity

Author: codex.

The index `j : ℕ` denotes the paper's index `j + 2`: both the density bounds and the
slope bound use `j + 2`. Nested density classes give nested regular sets, and bounded-density,
finite-slope recovery gives (A3). A density `Horizon` gives a regular-set `Horizon` with exactly
the same time-step cutoff, by the already proved uniform slope increment. The latter statement
quantifies over every partial exact scheme and retains its continuation assertion.

No semiconcavity hypothesis is used in these results. The final assembly theorem takes (A1)
as a separate explicit hypothesis; this module does not prove the HK/SHK geometric estimate.
-/

@[expose] public section

namespace EVIPaper.Sec5

open EVIPaper.Sec2 Set Filter Topology MeasureTheory

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {dens : ℕ → Set X}

/-- The sets in `cp:eq-Aj`, with the paper's density and slope index both equal to `j + 2`.
The intended `dens j` has density between `1 / (j + 2)` and `j + 2`. -/
def regularSet (φ : X → EReal) (dens : ℕ → Set X) (j : ℕ) : Set X :=
  dens j ∩ {x | metricSlope φ x ≤ (((j : ℝ) + 2 : ℝ) : EReal)}

/-- The exact (A2) statement for `regularSet`: every partial scheme stays in a common regular
set and can be continued before the final index. -/
def RegularSetA2 {Y : Type*} [MetricSpace Y] (φ : Y → EReal) (dens : ℕ → Set Y) : Prop :=
  ∀ x₀ ∈ ⋃ j, regularSet φ dens j, ∀ T : ℝ, 0 < T → ∃ j : ℕ, ∃ τs : ℝ, 0 < τs ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τs → ∀ U : ℕ → Y, U 0 = x₀ → ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ →
      (∀ k : ℕ, k < n → IsMMStep φ τ (U k) (U (k + 1))) →
        U n ∈ regularSet φ dens j ∧
          (n < ⌈T / τ⌉₊ → ∃ V : Y, IsMMStep φ τ (U n) V)

/-- The exact (A3) statement for `regularSet`: recovery in distance and energy by regular
points. -/
def RegularSetA3 {Y : Type*} [MetricSpace Y] (φ : Y → EReal) (dens : ℕ → Set Y) : Prop :=
  ∀ x ∈ dom φ, ∃ xs : ℕ → Y, (∀ n, xs n ∈ ⋃ j, regularSet φ dens j) ∧
    Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun n ↦ φ (xs n)) atTop (𝓝 (φ x))

/-- The nestedness assertion of `cp:invariance` needs only nested density classes. -/
theorem cp_invariance_mono (hdens : Monotone dens) : Monotone (regularSet φ dens) := by
  intro i j hij x hx
  refine ⟨hdens hij hx.1, hx.2.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

/-- Finite energy on density classes gives finite energy on the regular sets. -/
theorem cp_invariance_subset_dom (hdom : ∀ j, dens j ⊆ dom φ) (j : ℕ) :
    regularSet φ dens j ⊆ dom φ := fun _ hx ↦ hdom j hx.1

/-- The printed slope bound makes every regular point have finite slope. -/
theorem cp_invariance_slope_fin {j : ℕ} {x : X} (hx : x ∈ regularSet φ dens j) :
    metricSlope φ x < ⊤ := hx.2.trans_lt (EReal.coe_lt_top _)

/-- A bounded-density point of finite slope belongs to a regular set. -/
theorem cp_invariance_mem_of_slope_fin (hdens : Monotone dens) {j : ℕ} {x : X}
    (hx : x ∈ dens j) (hfin : metricSlope φ x < ⊤) :
    ∃ k, x ∈ regularSet φ dens k := by
  refine ⟨max j ⌈slopeR φ x⌉₊, hdens (le_max_left _ _) hx, ?_⟩
  change metricSlope φ x ≤ _
  rw [← coe_slopeR hfin, EReal.coe_le_coe_iff]
  have hceil : slopeR φ x ≤ (⌈slopeR φ x⌉₊ : ℝ) := Nat.le_ceil _
  have hmax : (⌈slopeR φ x⌉₊ : ℝ) ≤ (max j ⌈slopeR φ x⌉₊ : ℕ) := by
    exact_mod_cast le_max_right j ⌈slopeR φ x⌉₊
  linarith

/-- The real slope estimate of `cp:eq-incr`, written in its uniform exponential form. -/
theorem StandingOn.slope_le_exp {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n ≤ N) :
    slopeR φ (U n) ≤ Real.exp (2 * ℓ * ((n : ℝ) * τ)) * slopeR φ (U 0) := by
  have hp := h.slope_pow n hn
  have he := h.one_le_pow_mul_exp n
  have hleft := mul_le_mul_of_nonneg_left he (slopeR_nonneg φ (U n))
  have hright := mul_le_mul_of_nonneg_right hp (Real.exp_pos (2 * ℓ * ((n : ℝ) * τ))).le
  nlinarith

/-- Uniform slope control through `ceil (T / τ)`, including the final partial step. -/
theorem StandingOn.slope_le_exp_horizon {K : Set X} {ℓ τ T : ℝ} {N : ℕ} {U : ℕ → X}
    (h : StandingOn φ K ℓ τ N U) (hT : 0 ≤ T) {n : ℕ} (hn : n ≤ N)
    (hnt : n ≤ ⌈T / τ⌉₊) :
    slopeR φ (U n) ≤ Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0) := by
  have hnτ : (n : ℝ) * τ ≤ T + 1 := by
    have hn' : (n : ℝ) ≤ (⌈T / τ⌉₊ : ℝ) := by exact_mod_cast hnt
    exact (mul_le_mul_of_nonneg_right hn' h.tau_pos.le).trans
      (ceil_mul_le h.tau_pos h.tau_le_one hT)
  exact (h.slope_le_exp hn).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnτ (by linarith [h.ell_nonneg])))
    (slopeR_nonneg φ (U 0)))

/-- The (A2) assembly in `cp:invariance` for an explicitly supplied cutoff. A density
`Horizon` and the slope increment give a regular-set `Horizon` at that same cutoff; only the
set index is enlarged. The conclusion covers every choice of all preceding minimisers.
The convexity set permits use both under global weak convexity and under sublevel convexity. -/
theorem cp_invariance_horizon (hbot : NeverBot φ) (hdens : Monotone dens)
    {ℓ T τs : ℝ} {K : Set X} {j₀ j₁ : ℕ} {x₀ : X} (hℓ : 0 ≤ ℓ)
    (hK : IsConvexitySet φ ℓ K x₀) (hx₀ : x₀ ∈ regularSet φ dens j₀) (hT : 0 ≤ T)
    (hD : Horizon φ ℓ (dens j₁) x₀ T τs) :
    Horizon φ ℓ
      (regularSet φ dens (max j₁ ⌈Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊))
      x₀ T τs := by
  refine ⟨hD.pos, hD.le_one, hD.small, ?_⟩
  intro τ hτ hτs U hU n hn hsteps
  obtain ⟨hden, hnext⟩ := hD.solvable τ hτ hτs U hU n hn hsteps
  have hS : StandingOn φ K ℓ τ n U :=
    ⟨hbot, hℓ, by simpa only [hU] using hK, hτ, hτs.trans hD.le_one,
      (mul_le_mul_of_nonneg_left hτs hℓ).trans hD.small,
      ⟨by simpa only [hU] using hK.subset_dom (hK.sub x₀ le_rfl), hsteps⟩,
      by simpa only [hU] using cp_invariance_slope_fin hx₀⟩
  refine ⟨⟨hdens (le_max_left _ _) hden, ?_⟩, hnext⟩
  change metricSlope φ (U n) ≤ _
  rw [← coe_slopeR (hS.slope_fin_all n le_rfl), EReal.coe_le_coe_iff]
  have hinit : slopeR φ (U 0) ≤ (j₀ : ℝ) + 2 := by
    have hh : metricSlope φ x₀ ≤ (((j₀ : ℝ) + 2 : ℝ) : EReal) := hx₀.2
    rw [← hU, ← coe_slopeR hS.slope_fin, EReal.coe_le_coe_iff] at hh
    exact hh
  have hbound := (hS.slope_le_exp_horizon hT le_rfl hn).trans
    (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le)
  have hceil := Nat.le_ceil (Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2))
  have hmax :
      (⌈Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊ : ℝ) ≤
        (max j₁ ⌈Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊ : ℕ) := by
    exact_mod_cast le_max_right j₁ ⌈Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊
  linarith

/-- The preceding assembly under the printed global weak `λ`-convexity assumption. -/
theorem cp_invariance_horizon_of_weak (hbot : NeverBot φ) (hdens : Monotone dens)
    (hdom : ∀ j, dens j ⊆ dom φ) {lam T τs : ℝ} {j₀ j₁ : ℕ} {x₀ : X}
    (hw : WeaklyGeodesicallyConvex φ lam) (hx₀ : x₀ ∈ regularSet φ dens j₀)
    (hT : 0 ≤ T) (hD : Horizon φ (ell lam) (dens j₁) x₀ T τs) :
    Horizon φ (ell lam)
      (regularSet φ dens
        (max j₁ ⌈Real.exp (2 * ell lam * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊)) x₀ T τs :=
  cp_invariance_horizon hbot hdens (ell_nonneg lam)
    (isConvexitySet_dom (hw.mono (neg_ell_le lam)) (hdom j₀ hx₀.1)) hx₀ hT hD

/-- **(A2)** of `cp:invariance`, without (A1). The input supplies explicit density horizons;
the proof preserves their time-step cutoff and treats all partial exact schemes. -/
theorem cp_invariance_A2 (hbot : NeverBot φ) (hdens : Monotone dens)
    (hdom : ∀ j, dens j ⊆ dom φ) {lam : ℝ} (hw : WeaklyGeodesicallyConvex φ lam)
    (hD : ∀ j₀, ∀ x₀ ∈ dens j₀, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon φ (ell lam) (dens j₁) x₀ T τs) :
    RegularSetA2 φ dens := by
  intro x₀ hx₀ T hT
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx₀
  obtain ⟨j₁, τs, hτs⟩ := hD j₀ x₀ hj₀.1 T hT
  have hH := cp_invariance_horizon_of_weak hbot hdens hdom hw hj₀ hT.le hτs
  exact ⟨_, τs, hH.pos, hH.solvable⟩

/-- **(A3)** of `cp:invariance`: Lemma `cp:recovery` supplies convergence in distance and
energy, and every one of its bounded-density, finite-slope points belongs to a regular set. -/
theorem cp_invariance_A3 (hdens : Monotone dens)
    (hrec : ∀ x ∈ dom φ, ∃ xs : ℕ → X,
      (∀ m, (∃ j, xs m ∈ dens j) ∧ metricSlope φ (xs m) < ⊤) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun m ↦ φ (xs m)) atTop (𝓝 (φ x))) :
    RegularSetA3 φ dens := by
  intro x hx
  obtain ⟨xs, hxs, hlim, henergy⟩ := hrec x hx
  refine ⟨xs, ?_, hlim, henergy⟩
  intro m
  obtain ⟨⟨j, hj⟩, hfin⟩ := hxs m
  exact mem_iUnion.mpr (cp_invariance_mem_of_slope_fin hdens hj hfin)

/-- An assembly API for `cp:invariance`. The geometric hypothesis (A1) is an explicit
remaining input, separate from the independently proved nestedness, (A2), and (A3). -/
theorem cp_invariance_assemble (hbot : NeverBot φ) (hdens : Monotone dens)
    (hdom : ∀ j, dens j ⊆ dom φ) {lam : ℝ} (hw : WeaklyGeodesicallyConvex φ lam)
    (hD : ∀ j₀, ∀ x₀ ∈ dens j₀, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon φ (ell lam) (dens j₁) x₀ T τs)
    (hrec : ∀ x ∈ dom φ, ∃ xs : ℕ → X,
      (∀ m, (∃ j, xs m ∈ dens j) ∧ metricSlope φ (xs m) < ⊤) ∧
        Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun m ↦ φ (xs m)) atTop (𝓝 (φ x)))
    {κ : ℕ → ℝ} (hA1 : ∀ j, DerivGeomHyp (κ j) (regularSet φ dens j)) :
    AbstractHyp φ (regularSet φ dens) κ :=
  ⟨cp_invariance_mono hdens, cp_invariance_subset_dom hdom,
    fun _ _ hx ↦ cp_invariance_slope_fin hx, hA1,
    cp_invariance_A2 hbot hdens hdom hw hD, cp_invariance_A3 hdens hrec⟩

end EVIPaper.Sec5
