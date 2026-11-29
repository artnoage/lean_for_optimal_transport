module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Limit
public import EVIPaper.Sec5.Generation

/-!
# Section 5.6–5.7: verification for `HK` and `SHK`, and the main theorem on compact domains

Paper: `sec-compact.tex`, Sections `cp:ss-verify` and `cp:ss-main`: Lemma `cp:invariance`,
Theorem `cp:main`, Corollary `cp:weakstrong`.

Nothing at the level of measures is proved here.  The purpose of this file is to state, as
the fields of **one structure**, exactly what Section 5 needs from the measure-level
analysis, and to derive `cp:invariance`, `cp:main` and `cp:weakstrong` from that structure,
the abstract Theorem `cp:abstract` and the interfaces for the results of Muratori–Savaré.

* `MeasureInterface 𝓔` — for a functional `𝓔 : Y → EReal` on a metric space `Y`
  (`Y = M` with an `HKSpace M`, or `Y = P` with an `HKSpace.Sphere H P`): the density-bounded
  sets `dens j` (`𝓜_{1/(j+2)}(X)`, resp. `𝓟(X) ∩ 𝓜_{1/(j+2)}(X)`), the constants `κ j`, and the facts
  `prelim:lsc`, `cp:semiconc`, `cp:exist`, `cp:density-hk`(iii) / `cp:density-shk`,
  `cp:recovery`.
* `MeasureInterface.A` — the sets `cp:eq-Aj`.
* `cp_invariance` — Lemma `cp:invariance`: the sets `A j` satisfy (A1)–(A3).  The slope part
  of (A2) is **proved** here from `cp:eq-incr` (`Standing.cp_eq_incr_slope`); only the
  density part is a field of the interface.
* `cp_main` — Theorem `cp:main`(i), and (ii) for regular initial data; `cp_main_HK`,
  `cp_main_SHK` are the two instances.
* `cp_weakstrong` — Corollary `cp:weakstrong`.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology
open EVIPaper.Sec2

/-- **What Section 5 needs from the measure-level analysis.**  `Y` is `(𝓜(X), HK)` or
`(𝓟(X), SHK)` for a compact convex `X ⊂ ℝ^d`, `𝓔` the relaxed internal energy. -/
structure MeasureInterface {Y : Type*} [MetricSpace Y] (𝓔 : Y → EReal) where
  /-- `dens j`: abstract nested sets, interpreted as densities in `[1/(j+2), j+2]`.
  The shift makes `δ = 1/(j+2)` admissible even at the natural-number index `j = 0`. -/
  dens : ℕ → Set Y
  /-- `κ j = κ(X, 1/(j+2))`, the semiconcavity constant of Proposition `cp:semiconc`. -/
  κ : ℕ → ℝ
  /-- `𝓔 > -∞` (Definition `prelim:energy`, `cp:eq-affine`). -/
  neverBot : NeverBot 𝓔
  /-- Lower semicontinuity (Lemma `prelim:lsc`). -/
  lsc : LowerSemicontinuous 𝓔
  /-- `closure (dom 𝓔)` is the whole space (Lemma `cp:recovery`, last sentence). -/
  dom_dense : Dense (dom 𝓔)
  /-- The density-bounded sets are nested. -/
  dens_mono : Monotone dens
  /-- Measures with bounded density have finite energy. -/
  dens_subset_dom : ∀ j : ℕ, dens j ⊆ dom 𝓔
  /-- **Proposition `cp:semiconc`**: `(G_{κ j})` holds on `dens j` (semiconcavity of the
  squared distance with observers in the geodesic cover, and LAC). -/
  semiconc : ∀ j : ℕ, GeomHyp (κ j) (dens j)
  /-- **Lemma `cp:exist`**: for small steps every minimisation problem of the scheme from a
  point of finite energy has a solution. -/
  exist : ∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ y ∈ dom 𝓔, ∃ ν : Y, IsMMStep 𝓔 τ y ν
  /-- **Propositions `cp:density-hk`(iii) and `cp:density-shk`** (`cp:eq-iterexp`): a scheme
  started in `dens j₀` stays, for every choice of the minimisers, in one density-bounded set
  up to the index `⌈T/τ⌉`, for all small steps. -/
  density : ∀ j₀ : ℕ, ∀ T : ℝ, 0 < T → ∃ j : ℕ, ∃ τd : ℝ, 0 < τd ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τd →
    ∀ U : ℕ → Y, U 0 ∈ dens j₀ → ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ →
      (∀ k : ℕ, k < n → IsMMStep 𝓔 τ (U k) (U (k + 1))) → U n ∈ dens j
  /-- **Lemma `cp:recovery`**: every measure of finite energy is a limit, in distance and in
  energy, of measures with bounded density and finite slope. -/
  recovery : ∀ μ ∈ dom 𝓔, ∃ zs : ℕ → Y,
    (∀ m : ℕ, (∃ j : ℕ, zs m ∈ dens j) ∧ metricSlope 𝓔 (zs m) < ⊤) ∧
      Tendsto zs atTop (𝓝 μ) ∧ Tendsto (fun m => 𝓔 (zs m)) atTop (𝓝 (𝓔 μ))

namespace MeasureInterface

variable {Y : Type*} [MetricSpace Y] {𝓔 : Y → EReal}

/-- **The sets `cp:eq-Aj`**, with a harmless reindexing of the density bounds:
density in `[1/(j+2), j+2]` and slope at most `j`. -/
def A (I : MeasureInterface 𝓔) (j : ℕ) : Set Y :=
  I.dens j ∩ {μ | metricSlope 𝓔 μ ≤ (((j : ℕ) : ℝ) : EReal)}

theorem A_mono (I : MeasureInterface 𝓔) : Monotone I.A := by
  intro i j hij μ hμ
  have h2 : metricSlope 𝓔 μ ≤ (((i : ℕ) : ℝ) : EReal) := hμ.2
  refine ⟨I.dens_mono hij hμ.1, ?_⟩
  show metricSlope 𝓔 μ ≤ (((j : ℕ) : ℝ) : EReal)
  exact le_trans h2 (EReal.coe_le_coe_iff.2 (by exact_mod_cast hij))

/-- A point of `dens j` with finite slope lies in some `A j'`. -/
theorem mem_A_of_slope_fin (I : MeasureInterface 𝓔) {μ : Y} {j : ℕ} (hμ : μ ∈ I.dens j)
    (hfin : metricSlope 𝓔 μ < ⊤) : ∃ j' : ℕ, μ ∈ I.A j' := by
  refine ⟨max j ⌈slopeR 𝓔 μ⌉₊, I.dens_mono (le_max_left _ _) hμ, ?_⟩
  show metricSlope 𝓔 μ ≤ _
  rw [← coe_slopeR hfin, EReal.coe_le_coe_iff]
  have h1 : slopeR 𝓔 μ ≤ (⌈slopeR 𝓔 μ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈slopeR 𝓔 μ⌉₊ : ℝ) ≤ ((max j ⌈slopeR 𝓔 μ⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right j ⌈slopeR 𝓔 μ⌉₊
  linarith

/-- **Lemma `cp:invariance` with the convexity hypothesis localised**: if every point `x₀` of
finite energy has a convexity set `K` for some `ℓ ≥ 0` (Sec5 `IsConvexitySet`; for a weakly
geodesically `λ`-convex functional `K = dom 𝓔`, `ℓ = -min{λ,0}`; under hypothesis (SL) of
Section 8 a sublevel), the sets `A j` are nested and satisfy (A1) with the constants `κ j`,
(A2) and (A3) of Theorem `cp:abstract`.  The slope bound of (A2) is `cp:eq-incr`
(`StandingOn.cp_eq_incr_slope`), which uses convexity between consecutive nodes only. -/
theorem cp_invariance_of_cset (I : MeasureInterface 𝓔)
    (hcs : ∀ x₀ ∈ dom 𝓔, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ K : Set Y, IsConvexitySet 𝓔 ℓ K x₀) :
    AbstractHyp 𝓔 I.A I.κ := by
  refine ⟨I.A_mono, fun j μ hμ => I.dens_subset_dom j hμ.1,
    fun j μ hμ => lt_of_le_of_lt (show metricSlope 𝓔 μ ≤ (((j : ℕ) : ℝ) : EReal) from hμ.2)
      (EReal.coe_lt_top _),
    fun j ↦ ((I.semiconc j).mono inter_subset_left).toDerivGeomHyp, ?_, ?_⟩
  · -- (A2)
    intro x₀ hx₀ T hT
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx₀
    obtain ⟨ℓ, hℓ, K, hK⟩ := hcs x₀ (I.dens_subset_dom j₀ hj₀.1)
    obtain ⟨τe, hτe, hex⟩ := I.exist
    obtain ⟨j₁, τd, hτd, hdens⟩ := I.density j₀ T hT
    have hpos : (0 : ℝ) < 1 / (2 * ℓ + 1) := by positivity
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℕ) : ℝ) := ⟨_, rfl⟩
    refine ⟨max j₁ ⌈c⌉₊, min τe (min τd (min 1 (1 / (2 * ℓ + 1)))),
      lt_min hτe (lt_min hτd (lt_min one_pos hpos)), ?_⟩
    intro τ hτ hτle U hU0 n hn hsteps
    have hτe' : τ ≤ τe := hτle.trans (min_le_left _ _)
    have hτd' : τ ≤ τd := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτ1 : τ ≤ 1 :=
      hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hτℓ : τ ≤ 1 / (2 * ℓ + 1) :=
      hτle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsmall : ℓ * τ ≤ 1 / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hτℓ hℓ
      have h3 : ℓ * (1 / (2 * ℓ + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hx₀dens : U 0 ∈ I.dens j₀ := by rw [hU0]; exact hj₀.1
    have hS : StandingOn 𝓔 K ℓ τ n U :=
      ⟨I.neverBot, hℓ, by rw [hU0]; exact hK, hτ, hτ1, hsmall,
        ⟨I.dens_subset_dom j₀ hx₀dens, hsteps⟩, by
          rw [hU0]
          have h6 : metricSlope 𝓔 x₀ ≤ (((j₀ : ℕ) : ℝ) : EReal) := hj₀.2
          exact lt_of_le_of_lt h6 (EReal.coe_lt_top _)⟩
    refine ⟨⟨I.dens_mono (le_max_left _ _) (hdens τ hτ hτd' U hx₀dens n hn hsteps), ?_⟩,
      fun _ => hex τ hτ hτe' (U n) (hS.mem_dom le_rfl)⟩
    -- the slope bound `cp:eq-incr`
    show metricSlope 𝓔 (U n) ≤ _
    have hfin := hS.slope_fin_all n le_rfl
    rw [← coe_slopeR hfin, EReal.coe_le_coe_iff]
    have h1 := hS.cp_eq_incr_slope (n := n) le_rfl
    have hp : 0 < (1 - ℓ * τ) ^ n := pow_pos (by linarith [hS.half_le]) n
    have h2 := hS.one_le_pow_mul_exp n
    have hinv : ((1 - ℓ * τ) ^ n)⁻¹ ≤ Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
      calc ((1 - ℓ * τ) ^ n)⁻¹ = ((1 - ℓ * τ) ^ n)⁻¹ * 1 := (mul_one _).symm
        _ ≤ ((1 - ℓ * τ) ^ n)⁻¹
            * ((1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ))) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hp.le)
        _ = Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    have hnτ : (n : ℝ) * τ ≤ T + 1 := by
      have h3 : (n : ℝ) ≤ (⌈T / τ⌉₊ : ℝ) := by exact_mod_cast hn
      have h4 := mul_le_mul_of_nonneg_right h3 hτ.le
      have h5 := ceil_mul_le hτ hτ1 hT.le
      linarith
    have hexp : Real.exp (2 * ℓ * ((n : ℝ) * τ)) ≤ Real.exp (2 * ℓ * (T + 1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnτ (by linarith))
    have hς0 : slopeR 𝓔 (U 0) ≤ ((j₀ : ℕ) : ℝ) := by
      have h6 : metricSlope 𝓔 x₀ ≤ (((j₀ : ℕ) : ℝ) : EReal) := hj₀.2
      rw [← hU0, ← coe_slopeR hS.slope_fin, EReal.coe_le_coe_iff] at h6
      exact h6
    have hς0' := slopeR_nonneg 𝓔 (U 0)
    have hj0 : (0 : ℝ) ≤ ((j₀ : ℕ) : ℝ) := Nat.cast_nonneg j₀
    have hE0 : 0 ≤ Real.exp (2 * ℓ * (T + 1)) := (Real.exp_pos _).le
    have h7 : slopeR 𝓔 (U n) ≤ c := by
      rw [hc]
      calc slopeR 𝓔 (U n) ≤ ((1 - ℓ * τ) ^ n)⁻¹ * slopeR 𝓔 (U 0) := h1
        _ ≤ Real.exp (2 * ℓ * (T + 1)) * slopeR 𝓔 (U 0) :=
          mul_le_mul_of_nonneg_right (hinv.trans hexp) hς0'
        _ ≤ Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hς0 hE0
    have h8 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
    have h9 : (⌈c⌉₊ : ℝ) ≤ ((max j₁ ⌈c⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right j₁ ⌈c⌉₊
    linarith
  · -- (A3)
    intro μ hμ
    obtain ⟨zs, hzs, hlim, hφ⟩ := I.recovery μ hμ
    refine ⟨zs, fun m => ?_, hlim, hφ⟩
    obtain ⟨⟨j, hj⟩, hfin⟩ := hzs m
    obtain ⟨j', hj'⟩ := I.mem_A_of_slope_fin hj hfin
    exact mem_iUnion.2 ⟨j', hj'⟩

/-- **Lemma `cp:invariance`**: if `𝓔` is weakly geodesically `λ`-convex, the sets `A j` are
nested and satisfy (A1) with the constants `κ j`, (A2) and (A3) of Theorem `cp:abstract`. -/
theorem cp_invariance (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) : AbstractHyp 𝓔 I.A I.κ :=
  I.cp_invariance_of_cset fun _ hx₀ =>
    ⟨ell lam, ell_nonneg lam, dom 𝓔, isConvexitySet_dom (hw.mono (neg_ell_le lam)) hx₀⟩

/-- **Theorem `cp:main`**, relative to the measure-level interface and the interfaces for
\cite{MuS20}.  Let `𝓔` be weakly geodesically `λ`-convex.

(i) There is an `EVI_λ` flow `S` of `𝓔` on the whole space; every `EVI_λ` solution starting
at `μ₀` is `t ↦ S t μ₀`; and `d(S t μ₀, S t ν₀) ≤ e^{-λt} d(μ₀, ν₀)`.

(ii) For every initial measure `μ₀` with density bounded above and below and finite slope,
exact schemes exist for all small steps, and all geodesic interpolants of all exact schemes
started at `μ₀` converge to `t ↦ S t μ₀` uniformly on `[0,T]`, at the rate `√τ`. -/
theorem cp_main [CompleteSpace Y] (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) (h312 : MSCor312 𝓔) (h38 : MSCor38 𝓔 lam)
    (hcontr : MSContraction 𝓔 lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : Y) (u : ℝ → Y), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ (μ₀ ν₀ : Y) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀) ∧
      ∀ μ₀ ∈ ⋃ j, I.A j, ∀ T : ℝ, 0 < T →
        (∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ (U : ℕ → Y) (w : ℝ → Y), U 0 = μ₀ ∧
          IsMMSchemeUpTo 𝓔 τ ⌈T / τ⌉₊ U ∧ IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w) ∧
        ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U : ℕ → Y, U 0 = μ₀ →
          IsMMSchemeUpTo 𝓔 τ ⌈T / τ⌉₊ U → ∀ w : ℝ → Y,
            IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
              dist (w t) (S t μ₀) ≤ C * Real.sqrt τ := by
  have hH := I.cp_invariance hw
  obtain ⟨S, hS, huniq, hconv⟩ :=
    cp_abstract I.neverBot I.lsc hw hH h312 h38 hcontr.unique
  have hcl : closure (dom 𝓔) = univ := I.dom_dense.closure_eq
  rw [hcl] at hS
  refine ⟨S, hS, fun μ₀ u hu hst t ht => huniq μ₀ (by rw [hcl]; exact mem_univ _) u hu hst t ht,
    fun μ₀ ν₀ t ht => hcontr.flow hS (mem_univ _) (mem_univ _) ht, ?_⟩
  intro μ₀ hμ₀ T hT
  exact ⟨cp_abstract_schemes_exist I.neverBot hw hH hμ₀ hT, hconv μ₀ hμ₀ T hT⟩

/-- **Corollary `cp:weakstrong`**: weak and strong geodesic `λ`-convexity coincide,
relative to the measure-level interface and the four interfaces for \cite{MuS20}. -/
theorem cp_weakstrong [CompleteSpace Y] (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) (h312 : MSCor312 𝓔) (h38 : MSCor38 𝓔 lam)
    (hcontr : MSContraction 𝓔 lam) (h310 : MSThm310 𝓔 lam) :
    StronglyGeodesicallyConvex 𝓔 lam := by
  obtain ⟨S, hS, -, -⟩ :=
    cp_abstract I.neverBot I.lsc hw (I.cp_invariance hw) h312 h38 hcontr.unique
  exact cp_strong_univ I.neverBot I.lsc h310 hS I.dom_dense.closure_eq

/-- **Theorem `cp:main`(ii), existence of the schemes**: for all small steps there is an
exact minimizing movement scheme (Sec2 `IsMMScheme`, all indices) from every initial measure
of finite energy. -/
theorem exists_scheme (I : MeasureInterface 𝓔) :
    ∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ μ₀ ∈ dom 𝓔,
      ∃ U : ℕ → Y, U 0 = μ₀ ∧ IsMMScheme 𝓔 τ U := by
  obtain ⟨τe, hτe, hex⟩ := I.exist
  exact ⟨τe, hτe, fun τ hτ hle μ₀ hμ₀ => exists_scheme_of_invariant Subset.rfl
    (fun _ hy _ hstep => hstep.mem_dom hτ hy) (fun y hy => hex τ hτ hle y hy) hμ₀⟩

/-- **The quadratic lower bound in the proof of Theorem `cp:main`(ii)**:
`𝓔(y) ≥ -a' - (ℓ+1) d²(μ₀, y)` for all `y`, from the slope inequality at a regular measure
`z` (`cp:eq-lowerphi`) and Young's inequality. -/
theorem quadratic_lower (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) {z : Y} (hz : z ∈ dom 𝓔)
    (hfin : metricSlope 𝓔 z < ⊤) (μ₀ y : Y) :
    ((-(-(𝓔 z).toReal + slopeR 𝓔 z ^ 2 / 2 + (ell lam + 1) * dist z μ₀ ^ 2)
      - (ell lam + 1) * dist μ₀ y ^ 2 : ℝ) : EReal) ≤ 𝓔 y := by
  rcases eq_or_lt_of_le (le_top : 𝓔 y ≤ ⊤) with htop | hy
  · rw [htop]
    exact le_top
  have hℓ := ell_nonneg lam
  have h := cp_euler_slope I.neverBot hℓ (hw.mono (neg_ell_le lam)) hz hfin hy
  rw [← EReal.coe_toReal (ne_of_lt hy) (I.neverBot y), EReal.coe_le_coe_iff]
  have htri := dist_triangle z μ₀ y
  have hd0 : 0 ≤ dist z y := dist_nonneg
  have hD0 : 0 ≤ dist z μ₀ := dist_nonneg
  have he0 : 0 ≤ dist μ₀ y := dist_nonneg
  have hς := slopeR_nonneg 𝓔 z
  generalize slopeR 𝓔 z = ς at *
  generalize dist z y = d at *
  generalize dist z μ₀ = D at *
  generalize dist μ₀ y = e at *
  have h1 : d ^ 2 ≤ 2 * D ^ 2 + 2 * e ^ 2 := by
    have := pow_le_pow_left₀ hd0 htri 2
    nlinarith [sq_nonneg (D - e)]
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (ell lam + 1) / 2)
  nlinarith [sq_nonneg (ς - d)]

/-- **Theorem `cp:main`(ii), convergence of the envelope**: for every `μ₀` the Moreau
envelope `𝓔_σ(μ₀)` converges to `𝓔(μ₀)` as `σ ↓ 0` (Lemma `prelim:envelope` with the
quadratic lower bound), so that the right-hand side of `prelim:eq-MSerror` tends to zero. -/
theorem cp_main_envelope (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) {μ₀ : Y} (hμ₀ : μ₀ ∈ dom 𝓔) :
    Tendsto (fun σ : ℝ => moreauYosida 𝓔 σ μ₀) (𝓝[>] (0 : ℝ)) (𝓝 (𝓔 μ₀)) := by
  obtain ⟨zs, hzs, -, -⟩ := I.recovery μ₀ hμ₀
  obtain ⟨⟨j, hj⟩, hfin⟩ := hzs 0
  exact prelim_envelope_tendsto I.lsc (by linarith [ell_nonneg lam] : (0 : ℝ) ≤ ell lam + 1)
    (I.quadratic_lower hw (I.dens_subset_dom j hj) hfin μ₀)

end MeasureInterface

/-- A flow is also a flow for every smaller constant. -/
theorem isEVIFlow_mono_lam {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam lam' : ℝ}
    {D : Set Y} {S : ℝ → Y → Y} (h : IsEVIFlow φ lam D S) (hle : lam' ≤ lam) :
    IsEVIFlow φ lam' D S :=
  ⟨h.mapsTo, h.map_zero, h.semigroup, h.continuousOn,
    fun x hx => (h.solution x hx).mono_lam hle, h.startsAt⟩

/-- **The error estimate `prelim:eq-MSerror`** of Theorem `prelim:MS-error`(a)
(\cite[Thm. 5.9]{MuS20}), as a `Prop`: for `φ : Y → (-∞, +∞]` lower semicontinuous, in a
geodesic space, for `λ ≤ 0`, `φ` weakly geodesically `λ`-convex with an `EVI_λ` flow `S` on
`closure (dom φ)`, an exact scheme `U` with step `0 < τ < 1`, `-12λτ ≤ 1`, and
`t_τ = ⌈t/τ⌉τ`, `σ = ∫_0^{3√(τ t_τ)} e^{λr} dr`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + 10 (τ t_τ)^{1/4} e^{-6λ t_τ} (φ(U⁰) - φ_σ(U⁰))^{1/2}`.

This `Prop` is a **theorem**: `msErrorEstimate` in `Sec5/MSDischarge.lean`, from
`EVIPaper.Sec2.prelim_eq_MSerror` (`Sec2/MS/Error.lean`).  It is kept as a `Prop` because
the theorems of this file and of Sections 6–7 that use the estimate were written with it as
a hypothesis; their forms without that hypothesis are `cp_main_error'`, `hk_mm'`, `shk_mm'`.

The first two hypotheses, `NeverBot φ` and `LowerSemicontinuous φ` (the standing assumptions
of the source), were added when the statement was proved: without `φ > -∞` it is false
(`MSCounterexamples.old_msErrorEstimate_false`).  The hypotheses `GeodesicSpace Y` and
`τ < 1` are those of the paper's statement; the proof uses neither. -/
def MSErrorEstimate {Y : Type*} [MetricSpace Y] (φ : Y → EReal) (lam : ℝ) : Prop :=
  NeverBot φ → LowerSemicontinuous φ → GeodesicSpace Y → lam ≤ 0 →
    WeaklyGeodesicallyConvex φ lam → ∀ S : ℝ → Y → Y,
    IsEVIFlow φ lam (closure (dom φ)) S → ∀ (τ : ℝ) (U : ℕ → Y), 0 < τ → τ < 1 →
      -12 * lam * τ ≤ 1 → IsMMScheme φ τ U → ∀ u₀ ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
        dist (S t u₀) (piecewiseConstant τ U t) ≤ Real.exp (-lam * t) * dist u₀ (U 0)
          + 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
            * Real.exp (-6 * lam * ((⌈t / τ⌉₊ : ℝ) * τ))
            * Real.sqrt ((φ (U 0)).toReal - (moreauYosida φ
                (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)), Real.exp (lam * r))
                (U 0)).toReal)

/-- **Theorem `cp:main`(ii), the error bound**: relative to the interfaces, the flow of
Theorem `cp:main` and every exact scheme `U` (step `0 < τ < 1`, `12ℓτ ≤ 1`) satisfy
`prelim:eq-MSerror` with the constant `-ℓ` and `u₀ = U⁰`. -/
theorem cp_main_error {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [GeodesicSpace Y]
    {𝓔 : Y → EReal} (I : MeasureInterface 𝓔) {lam : ℝ} (hw : WeaklyGeodesicallyConvex 𝓔 lam)
    (h312 : MSCor312 𝓔) (h38 : MSCor38 𝓔 lam) (hcontr : MSContraction 𝓔 lam)
    (hMS : MSErrorEstimate 𝓔 (-ell lam)) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧ ∀ (τ : ℝ) (U : ℕ → Y), 0 < τ → τ < 1 →
      12 * ell lam * τ ≤ 1 → IsMMScheme 𝓔 τ U → ∀ t : ℝ, 0 ≤ t →
        dist (S t (U 0)) (piecewiseConstant τ U t)
          ≤ 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
            * Real.exp (6 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ))
            * Real.sqrt ((𝓔 (U 0)).toReal - (moreauYosida 𝓔
                (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)),
                  Real.exp (-ell lam * r)) (U 0)).toReal) := by
  obtain ⟨S, hS, -, -, -⟩ := I.cp_main hw h312 h38 hcontr
  refine ⟨S, hS, fun τ U hτ hτ1 hsmall hU t ht => ?_⟩
  have hcl : closure (dom 𝓔) = univ := I.dom_dense.closure_eq
  have hS' : IsEVIFlow 𝓔 (-ell lam) (closure (dom 𝓔)) S := by
    rw [hcl]
    exact isEVIFlow_mono_lam hS (neg_ell_le lam)
  have h := hMS I.neverBot I.lsc inferInstance (by linarith [ell_nonneg lam])
    (hw.mono (neg_ell_le lam)) S hS' τ U hτ hτ1 (by linarith) hU (U 0)
    (by rw [hcl]; exact mem_univ _) t ht
  rw [dist_self, mul_zero, zero_add] at h
  have e1 : -6 * -ell lam * ((⌈t / τ⌉₊ : ℝ) * τ) = 6 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ) := by ring
  rw [e1] at h
  exact h

/-- **Theorem `cp:main` on `(𝓜(X), HK)`**: `M` carries an `HKSpace` structure (Section 2). -/
theorem cp_main_HK {M : Type*} [MetricSpace M] [CompleteSpace M] (_H : HKSpace M)
    {𝓔 : M → EReal} (I : MeasureInterface 𝓔) {lam : ℝ} (hw : WeaklyGeodesicallyConvex 𝓔 lam)
    (h312 : MSCor312 𝓔) (h38 : MSCor38 𝓔 lam) (hcontr : MSContraction 𝓔 lam) :
    ∃ S : ℝ → M → M, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : M) (u : ℝ → M), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      ∀ (μ₀ ν₀ : M) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀ := by
  obtain ⟨S, h1, h2, h3, -⟩ := I.cp_main hw h312 h38 hcontr
  exact ⟨S, h1, h2, h3⟩

/-- **Theorem `cp:main` on `(𝓟(X), SHK)`**: `P` is the sphere of an `HKSpace` (Section 2). -/
theorem cp_main_SHK {M P : Type*} [MetricSpace M] [MetricSpace P] [CompleteSpace P]
    {H : HKSpace M} (_S : H.Sphere P) {𝓔 : P → EReal} (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) (h312 : MSCor312 𝓔) (h38 : MSCor38 𝓔 lam)
    (hcontr : MSContraction 𝓔 lam) :
    ∃ S : ℝ → P → P, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : P) (u : ℝ → P), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      ∀ (μ₀ ν₀ : P) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀ := by
  obtain ⟨S, h1, h2, h3, -⟩ := I.cp_main hw h312 h38 hcontr
  exact ⟨S, h1, h2, h3⟩

end EVIPaper.Sec5
