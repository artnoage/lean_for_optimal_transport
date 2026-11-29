module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.ErrorIntegral
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Comparison
public import EVIPaper.Sec5.Cauchy
public import EVIPaper.Sec5.Limit

/-!
# Section 5.5: the abstract generation theorem

Paper: `sec-compact.tex`, Theorem `cp:abstract` and Corollary `cp:strong`.

## Hypotheses

* `AbstractHyp φ A κ`: the sets `A j` are nested, contained in `dom |∂φ|`, and satisfy
  (A1) the a.e. derivative estimate `DerivGeomHyp (κ j) (A j)`, (A2) solvability and
  invariance for small steps, (A3) recovery. This is the weaker A1 of Theorem 8.4.
  The full `(G_{κ j})` of Theorem 5.16 implies it by `GeomHyp.toDerivGeomHyp`.
  (A2) is formalised as: for every `x₀ ∈ ⋃ A j` and `T > 0` there are `j`, `τ_* > 0` such
  that for `0 < τ ≤ τ_*`, every partial scheme `U 0 = x₀, …, U n`, `n ≤ ⌈T/τ⌉`, has
  `U n ∈ A j`, and if `n < ⌈T/τ⌉` the next minimisation problem has a solution.

## Results proved without any interface (Steps 1 and 2 of the paper's proof)

* `cp_abstract_step12`: for every regular `x₀` there is a curve `u`, continuous on `ℝ`,
  with `u 0 = x₀`, `φ(u t) ≤ φ(x₀)`, which is an `EVI_{λ̂}` solution (Sec2 `IsEVISolution`,
  integral form, observers `dom φ`) starting at `x₀`, and to which **all** geodesic
  interpolants of **all** exact schemes started at `x₀` converge uniformly on `[0,T]`, with
  the rate `C √τ` (`C` depends on `T`).

## Results relative to the statements of Muratori–Savaré (Step 3 of the paper's proof)

* `MSCor312 φ`, `MSCor38 φ lam`, `MSUnique φ lam`: Muratori–Savaré, Corollary 3.12,
  Corollary 3.8 and the uniqueness part of Theorem 3.5, stated for the integral form of EVI.
  These `Prop`s were interfaces; all of them, `MSContraction` and `MSThm310` are **proved**
  in `Sec5/MSDischarge.lean` from the Section 2 layer (`Sec2/MS/`), which also states the
  unconditional forms of the theorems below.
* `cp_abstract`: Theorem `cp:abstract`.
* `MSThm310 φ lam`: Muratori–Savaré Theorem 3.10(4) (Theorem `prelim:MS-convex`).
* `cp_strong`, `cp_strong_univ`: Corollary `cp:strong`.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-! ### Hypotheses (A1)–(A3) -/

/-- **The hypotheses of Theorem `sub:abstract`**, also sufficient for `cp:abstract`.
The latter's full geometric hypothesis implies the derivative-only A1 used here. -/
structure AbstractHyp (φ : X → EReal) (A : ℕ → Set X) (κ : ℕ → ℝ) : Prop where
  /-- The sets are nested. -/
  mono : Monotone A
  /-- `A j ⊆ dom φ`. -/
  subset_dom : ∀ j : ℕ, A j ⊆ dom φ
  /-- `A j ⊆ dom |∂φ|`: finite slope. -/
  slope_fin : ∀ j : ℕ, ∀ x ∈ A j, metricSlope φ x < ⊤
  /-- **(A1)**: the a.e. geometric derivative estimate on `A j`. -/
  A1 : ∀ j : ℕ, DerivGeomHyp (κ j) (A j)
  /-- **(A2)**: for regular `x₀` and `T > 0` there are `j` and `τ_* > 0` such that for all
  steps `τ ≤ τ_*` the scheme started at `x₀` is solvable up to the index `⌈T/τ⌉` and, for
  every choice of the minimisers, stays in `A j`. -/
  A2 : ∀ x₀ ∈ ⋃ j, A j, ∀ T : ℝ, 0 < T → ∃ j : ℕ, ∃ τs : ℝ, 0 < τs ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τs → ∀ U : ℕ → X, U 0 = x₀ → ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ →
      (∀ k : ℕ, k < n → IsMMStep φ τ (U k) (U (k + 1))) →
        U n ∈ A j ∧ (n < ⌈T / τ⌉₊ → ∃ V : X, IsMMStep φ τ (U n) V)
  /-- **(A3)**: every point of `dom φ` is a limit, in distance and in energy, of regular
  points. -/
  A3 : ∀ x ∈ dom φ, ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ ⋃ j, A j) ∧ Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ x))

/-- Solvability and invariance on the horizon `T` for steps `τ ≤ τ₀`, with `τ₀ ≤ 1` and
`ℓτ₀ ≤ ½` so that the standing assumptions hold. -/
structure Horizon (φ : X → EReal) (ℓ : ℝ) (A : Set X) (x₀ : X) (T τ₀ : ℝ) : Prop where
  /-- `τ₀ > 0`. -/
  pos : 0 < τ₀
  /-- `τ₀ ≤ 1`. -/
  le_one : τ₀ ≤ 1
  /-- `ℓτ₀ ≤ ½`. -/
  small : ℓ * τ₀ ≤ 1 / 2
  /-- Partial schemes stay in `A` and can be continued. -/
  solvable : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ U : ℕ → X, U 0 = x₀ → ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ →
    (∀ k : ℕ, k < n → IsMMStep φ τ (U k) (U (k + 1))) →
      U n ∈ A ∧ (n < ⌈T / τ⌉₊ → ∃ V : X, IsMMStep φ τ (U n) V)

open Classical in
/-- A scheme built by choosing a minimiser whenever one exists. -/
noncomputable def schemeRec (φ : X → EReal) (τ : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => if h : ∃ V : X, IsMMStep φ τ (schemeRec φ τ x₀ n) V then Classical.choose h
      else schemeRec φ τ x₀ n

theorem schemeRec_step {φ : X → EReal} {τ : ℝ} {x₀ : X} {n : ℕ}
    (h : ∃ V : X, IsMMStep φ τ (schemeRec φ τ x₀ n) V) :
    IsMMStep φ τ (schemeRec φ τ x₀ n) (schemeRec φ τ x₀ (n + 1)) := by
  have e : schemeRec φ τ x₀ (n + 1) = Classical.choose h := by
    simp only [schemeRec, h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

/-- **Existence of an exact scheme for all indices**: if `K ⊆ dom φ` is invariant under exact
steps and a step exists from every point of `K`, then there is an exact scheme (Sec2
`IsMMScheme`) from every point of `K`. -/
theorem exists_scheme_of_invariant {φ : X → EReal} {τ : ℝ} {K : Set X} (hK : K ⊆ dom φ)
    (hinv : ∀ y ∈ K, ∀ y' : X, IsMMStep φ τ y y' → y' ∈ K)
    (hmin : ∀ y ∈ K, ∃ y' : X, IsMMStep φ τ y y') {x : X} (hx : x ∈ K) :
    ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ τ U := by
  have hmem : ∀ n : ℕ, schemeRec φ τ x n ∈ K := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => exact hinv _ ih _ (schemeRec_step (hmin _ ih))
  exact ⟨schemeRec φ τ x, rfl, hK hx, fun n => schemeRec_step (hmin _ (hmem n))⟩

namespace Horizon

variable {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : Set X} {x₀ : X} {T τ₀ : ℝ}

/-- Exact schemes exist up to the index `⌈T/τ⌉`. -/
theorem exists_scheme (hH : Horizon φ ℓ A x₀ T τ₀) (hx₀ : x₀ ∈ dom φ) {τ : ℝ} (hτ : 0 < τ)
    (hτ₀ : τ ≤ τ₀) : ∃ U : ℕ → X, U 0 = x₀ ∧ IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U := by
  refine ⟨schemeRec φ τ x₀, rfl, ?_⟩
  have key : ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ → ∀ k : ℕ, k < n →
      IsMMStep φ τ (schemeRec φ τ x₀ k) (schemeRec φ τ x₀ (k + 1)) := by
    intro n
    induction n with
    | zero => exact fun _ k hk => absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro hn k hk
      have ihn := ih (Nat.le_of_succ_le hn)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact ihn k h
      · rw [h]
        exact schemeRec_step
          ((hH.solvable τ hτ hτ₀ _ rfl n (Nat.le_of_succ_le hn) ihn).2 hn)
  exact ⟨hx₀, fun n hn => key (n + 1) hn n (Nat.lt_succ_self n)⟩

/-- Every exact scheme stays in `A` up to the index `⌈T/τ⌉`. -/
theorem mem (hH : Horizon φ ℓ A x₀ T τ₀) {τ : ℝ} (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) {U : ℕ → X}
    (hU0 : U 0 = x₀) {N : ℕ} (hsch : IsMMSchemeUpTo φ τ N U) {n : ℕ} (hn : n ≤ N)
    (hnT : n ≤ ⌈T / τ⌉₊) : U n ∈ A :=
  (hH.solvable τ hτ hτ₀ U hU0 n hnT (fun k hk => hsch.step k (lt_of_lt_of_le hk hn))).1

/-- Scheme data exist for every step `τ ≤ τ₀`. -/
theorem exists_data (hH : Horizon φ ℓ A x₀ T τ₀) (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hKc : IsConvexitySet φ ℓ Kc x₀) (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) :
    ∃ (U : ℕ → X) (fwd : ℕ → ℝ → X) (u : ℝ → X), IsData φ Kc ℓ A x₀ T τ U fwd u := by
  obtain ⟨U, hU0, hsch⟩ := hH.exists_scheme hx₀ hτ hτ₀
  have hS : StandingOn φ Kc ℓ τ ⌈T / τ⌉₊ U :=
    ⟨hbot, hℓ, by rw [hU0]; exact hKc, hτ, hτ₀.trans hH.le_one,
      (mul_le_mul_of_nonneg_left hτ₀ hℓ).trans hH.small, hsch, by rw [hU0]; exact hfin⟩
  obtain ⟨fwd, u, hI⟩ := hS.exists_admInterp
  exact ⟨U, fwd, u, hU0, hS, hI, fun n hn => hH.mem hτ hτ₀ hU0 hsch hn hn⟩

/-- Data of a longer scheme, restricted to this horizon. -/
theorem data_of (hH : Horizon φ ℓ A x₀ T τ₀) {B : Set X} {T' τ : ℝ} {U : ℕ → X}
    {fwd : ℕ → ℝ → X} {u : ℝ → X} (hd : IsData φ Kc ℓ B x₀ T' τ U fwd u) (hT : T ≤ T')
    (hτ₀ : τ ≤ τ₀) : IsData φ Kc ℓ A x₀ T τ U fwd u := by
  have hd' := hd.mono_T hT
  exact ⟨hd'.init, hd'.standing, hd'.interp,
    fun n hn => hH.mem hd.tau_pos hτ₀ hd.init hd'.standing.scheme hn hn⟩

/-- Data for an arbitrary scheme with an admissible interpolant. -/
theorem data_of_scheme (hH : Horizon φ ℓ A x₀ T τ₀) (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hKc : IsConvexitySet φ ℓ Kc x₀) (hfin : metricSlope φ x₀ < ⊤) {T' τ : ℝ}
    (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) (hT : T' ≤ T) {U : ℕ → X} (hU0 : U 0 = x₀)
    (hsch : IsMMSchemeUpTo φ τ ⌈T' / τ⌉₊ U) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X), IsData φ Kc ℓ A x₀ T' τ U fwd u := by
  have hS : StandingOn φ Kc ℓ τ ⌈T' / τ⌉₊ U :=
    ⟨hbot, hℓ, by rw [hU0]; exact hKc, hτ, hτ₀.trans hH.le_one,
      (mul_le_mul_of_nonneg_left hτ₀ hℓ).trans hH.small, hsch, by rw [hU0]; exact hfin⟩
  obtain ⟨fwd, u, hI⟩ := hS.exists_admInterp
  have hle : ⌈T' / τ⌉₊ ≤ ⌈T / τ⌉₊ := Nat.ceil_le_ceil (div_le_div_of_nonneg_right hT hτ.le)
  exact ⟨fwd, u, hU0, hS, hI, fun n hn => hH.mem hτ hτ₀ hU0 hsch hn (hn.trans hle)⟩

end Horizon

/-! ### The diagonal sequence of interpolants -/

/-- Running minimum of a sequence. -/
noncomputable def runMin (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k + 1 => min (runMin a k) (a (k + 1))

theorem runMin_pos {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) : ∀ k, 0 < runMin a k := by
  intro k
  induction k with
  | zero => exact ha 0
  | succ k ih => exact lt_min ih (ha (k + 1))

theorem runMin_le (a : ℕ → ℝ) : ∀ k K : ℕ, K ≤ k → runMin a k ≤ a K := by
  intro k
  induction k with
  | zero =>
    intro K hK
    have : K = 0 := Nat.le_zero.1 hK
    rw [this]
    exact le_rfl
  | succ k ih =>
    intro K hK
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hK) with h | h
    · exact (min_le_left _ _).trans (ih K (Nat.lt_succ_iff.1 h))
    · rw [h]
      exact min_le_right _ _

/-- A point `x₀` from which the scheme can be run on every time horizon, with a convexity
set `Kc` (`Kc = dom φ` in Section 5; a sublevel in Section 8). -/
structure Regular (φ : X → EReal) (Kc : Set X) (ℓ : ℝ) (A : ℕ → Set X) (x₀ : X) : Prop where
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `ℓ ≥ 0`. -/
  ell_nonneg : 0 ≤ ℓ
  /-- `Kc` is a convexity set for `x₀`: weak `(-ℓ)`-convexity between the points of `Kc`. -/
  cset : IsConvexitySet φ ℓ Kc x₀
  /-- `x₀ ∈ dom φ`. -/
  mem_dom : x₀ ∈ dom φ
  /-- Finite slope at `x₀`. -/
  slope_fin : metricSlope φ x₀ < ⊤
  /-- A horizon for every `T`. -/
  horizon : ∀ T : ℝ, 0 < T → ∃ j : ℕ, ∃ τ₀ : ℝ, Horizon φ ℓ (A j) x₀ T τ₀

/-- A diagonal sequence of scheme data: the `k`-th has step `st k ≤ 1/(k+1)`, and for every
`K ≤ k` it is scheme data on the horizon `K + 1` with nodes in `A (jj K)`. -/
structure Diag (φ : X → EReal) (Kc : Set X) (ℓ : ℝ) (A : ℕ → Set X) (x₀ : X) (jj : ℕ → ℕ)
    (st : ℕ → ℝ) (U : ℕ → ℕ → X) (fwd : ℕ → ℕ → ℝ → X) (v : ℕ → ℝ → X) : Prop where
  /-- The steps are positive. -/
  st_pos : ∀ k : ℕ, 0 < st k
  /-- The steps tend to zero. -/
  st_le : ∀ k : ℕ, st k ≤ 1 / ((k : ℝ) + 1)
  /-- A horizon for `K + 1`. -/
  horizon : ∀ K : ℕ, ∃ τ₀ : ℝ, Horizon φ ℓ (A (jj K)) x₀ ((K : ℝ) + 1) τ₀
  /-- Scheme data on every earlier horizon. -/
  data : ∀ K k : ℕ, K ≤ k →
    IsData φ Kc ℓ (A (jj K)) x₀ ((K : ℝ) + 1) (st k) (U k) (fwd k) (v k)

theorem Regular.exists_diag {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : ℕ → Set X} {x₀ : X}
    (hR : Regular φ Kc ℓ A x₀) :
    ∃ (jj : ℕ → ℕ) (st : ℕ → ℝ) (U : ℕ → ℕ → X) (fwd : ℕ → ℕ → ℝ → X) (v : ℕ → ℝ → X),
      Diag φ Kc ℓ A x₀ jj st U fwd v := by
  have hT : ∀ K : ℕ, (0 : ℝ) < (K : ℝ) + 1 := fun K => by positivity
  choose jj τ₀ hH using fun K : ℕ => hR.horizon ((K : ℝ) + 1) (hT K)
  have hpos : ∀ k, 0 < runMin τ₀ k := runMin_pos (fun k => (hH k).pos)
  have hst_pos : ∀ k : ℕ, 0 < runMin τ₀ k / ((k : ℝ) + 1) := fun k => div_pos (hpos k) (hT k)
  have hst_le : ∀ k : ℕ, runMin τ₀ k / ((k : ℝ) + 1) ≤ runMin τ₀ k := fun k =>
    div_le_self (hpos k).le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hdata : ∀ k : ℕ, ∃ (U : ℕ → X) (fwd : ℕ → ℝ → X) (u : ℝ → X),
      IsData φ Kc ℓ (A (jj k)) x₀ ((k : ℝ) + 1) (runMin τ₀ k / ((k : ℝ) + 1)) U fwd u := fun k =>
    (hH k).exists_data hR.neverBot hR.ell_nonneg hR.cset hR.mem_dom hR.slope_fin (hst_pos k)
      ((hst_le k).trans (runMin_le τ₀ k k le_rfl))
  choose U fwd v hd using hdata
  refine ⟨jj, fun k => runMin τ₀ k / ((k : ℝ) + 1), U, fwd, v, hst_pos, ?_,
    fun K => ⟨τ₀ K, hH K⟩, ?_⟩
  · intro k
    have h1 : runMin τ₀ k ≤ 1 := (runMin_le τ₀ k k le_rfl).trans (hH k).le_one
    exact div_le_div_of_nonneg_right h1 (hT k).le
  · intro K k hKk
    have hc : (K : ℝ) ≤ k := by exact_mod_cast hKk
    exact (hH K).data_of (hd k) (by linarith) ((hst_le k).trans (runMin_le τ₀ k K hKk))

theorem Diag.st_tendsto {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : ℕ → Set X} {x₀ : X}
    {jj : ℕ → ℕ}
    {st : ℕ → ℝ} {U : ℕ → ℕ → X} {fwd : ℕ → ℕ → ℝ → X} {v : ℕ → ℝ → X}
    (hD : Diag φ Kc ℓ A x₀ jj st U fwd v) : Tendsto st atTop (𝓝 0) :=
  squeeze_zero (fun k => (hD.st_pos k).le) hD.st_le tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Step 1 of Theorem `cp:abstract`: existence of the limit curve.**  In a complete space
the diagonal sequence of interpolants converges at every time. -/
theorem Diag.exists_limit [CompleteSpace X] {φ : X → EReal} {Kc : Set X} {ℓ : ℝ}
    {A : ℕ → Set X} {x₀ : X} {jj : ℕ → ℕ} {st : ℕ → ℝ} {U : ℕ → ℕ → X} {fwd : ℕ → ℕ → ℝ → X} {v : ℕ → ℝ → X}
    (hD : Diag φ Kc ℓ A x₀ jj st U fwd v) {κ : ℕ → ℝ} (hgeom : ∀ j, DerivGeomHyp (κ j) (A j)) :
    ∃ u : ℝ → X, ∀ t : ℝ, Tendsto (fun k => v k (max t 0)) atTop (𝓝 (u t)) := by
  have key : ∀ t : ℝ, ∃ p : X, Tendsto (fun k => v k (max t 0)) atTop (𝓝 p) := by
    intro t
    obtain ⟨K, hK⟩ : ∃ K : ℕ, max t 0 ≤ (K : ℝ) := ⟨⌈max t 0⌉₊, Nat.le_ceil _⟩
    have ht' : max t 0 ∈ Icc (0 : ℝ) ((K : ℝ) + 1) := ⟨le_max_right _ _, by linarith⟩
    have hTK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hℓ := (hD.data 0 0 le_rfl).standing.ell_nonneg
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = cauchyConst ℓ (κ (jj K)) ((K : ℝ) + 1) (slopeR φ x₀) :=
      ⟨_, rfl⟩
    have hQ : 0 ≤ Q := by
      rw [hQdef]
      exact cauchyConst_nonneg hℓ (hgeom (jj K)).nonneg hTK.le
    have hc : CauchySeq (fun i => v (i + K) (max t 0)) := by
      refine cauchySeq_of_le_tendsto_0
        (fun N : ℕ => Real.sqrt (Q * (2 * (1 / ((N : ℝ) + 1))))) ?_ ?_
      · intro n m N hn hm
        have h1 := (hD.data K (n + K) (Nat.le_add_left _ _)).dist_sq_le
          (hD.data K (m + K) (Nat.le_add_left _ _)) (hgeom (jj K)) hTK ht'
        rw [← hQdef] at h1
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have h2 : st (n + K) ≤ 1 / ((N : ℝ) + 1) :=
          (hD.st_le (n + K)).trans (one_div_le_one_div_of_le hNpos (by push_cast; linarith))
        have h3 : st (m + K) ≤ 1 / ((N : ℝ) + 1) :=
          (hD.st_le (m + K)).trans (one_div_le_one_div_of_le hNpos (by push_cast; linarith))
        have h4 : dist (v (n + K) (max t 0)) (v (m + K) (max t 0)) ^ 2
            ≤ Q * (2 * (1 / ((N : ℝ) + 1))) := by
          have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hQ
          linarith
        have h5 := Real.abs_le_sqrt h4
        rwa [abs_of_nonneg dist_nonneg] at h5
      · have h1 : Tendsto (fun N : ℕ => Q * (2 * (1 / ((N : ℝ) + 1)))) atTop (𝓝 (Q * (2 * 0))) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_mul Q
        have h2 : Tendsto (fun N : ℕ => Real.sqrt (Q * (2 * (1 / ((N : ℝ) + 1))))) atTop
            (𝓝 (Real.sqrt (Q * (2 * 0)))) := (Real.continuous_sqrt.tendsto _).comp h1
        rw [mul_zero, mul_zero, Real.sqrt_zero] at h2
        exact h2
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨p, (tendsto_add_atTop_iff_nat K).1 hp⟩
  choose u hu using key
  exact ⟨u, hu⟩

/-! ### The limit curve and its properties -/

/-- `w` interpolates the nodes `U 0, …, U N` by geodesics (the finite-horizon form of Sec2
`IsGeodesicInterpolant`; the geodesics need not be admissible). -/
def IsGeodesicInterpolantUpTo (τ : ℝ) (N : ℕ) (U : ℕ → X) (w : ℝ → X) : Prop :=
  ∀ n : ℕ, n < N → ∃ γ : ℝ → X, IsGeodesicBetween γ (U n) (U (n + 1)) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, w ((n + θ) * τ) = γ θ

theorem IsGeodesicInterpolant.upTo {τ : ℝ} {U : ℕ → X} {w : ℝ → X}
    (h : IsGeodesicInterpolant τ U w) (N : ℕ) : IsGeodesicInterpolantUpTo τ N U w :=
  fun n _ => h n

/-- The diagonal sequence together with its limit `u` and the hypotheses used in Step 2. -/
structure LimitData (φ : X → EReal) (Kc : Set X) (ℓ : ℝ) (A : ℕ → Set X) (κ : ℕ → ℝ)
    (x₀ : X) (jj : ℕ → ℕ) (st : ℕ → ℝ) (U : ℕ → ℕ → X) (fwd : ℕ → ℕ → ℝ → X) (v : ℕ → ℝ → X)
    (u : ℝ → X) : Prop where
  /-- The diagonal sequence. -/
  diag : Diag φ Kc ℓ A x₀ jj st U fwd v
  /-- Convergence at every time (times `t < 0` are mapped to `0`). -/
  lim : ∀ t : ℝ, Tendsto (fun k => v k (max t 0)) atTop (𝓝 (u t))
  /-- The sets are nested. -/
  mono : Monotone A
  /-- (A1). -/
  geom : ∀ j : ℕ, DerivGeomHyp (κ j) (A j)
  /-- Lower semicontinuity. -/
  lsc : LowerSemicontinuous φ

namespace LimitData

variable {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : ℕ → Set X} {κ : ℕ → ℝ} {x₀ : X}
  {jj : ℕ → ℕ} {st : ℕ → ℝ} {U : ℕ → ℕ → X} {fwd : ℕ → ℕ → ℝ → X} {v : ℕ → ℝ → X} {u : ℝ → X}

theorem neverBot (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : NeverBot φ :=
  (h.diag.data 0 0 le_rfl).standing.neverBot

theorem ell_nonneg (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : 0 ≤ ℓ :=
  (h.diag.data 0 0 le_rfl).standing.ell_nonneg

theorem cset (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : IsConvexitySet φ ℓ Kc x₀ := by
  have h1 := (h.diag.data 0 0 le_rfl).standing.cset
  rwa [(h.diag.data 0 0 le_rfl).init] at h1

theorem x₀_mem_dom (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : x₀ ∈ dom φ :=
  (h.diag.data 0 0 le_rfl).mem_dom

theorem slope_fin (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : metricSlope φ x₀ < ⊤ :=
  (h.diag.data 0 0 le_rfl).slope_fin

/-- The tail of the diagonal sequence is a family on the horizon `K + 1`. -/
theorem family (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) (K : ℕ) :
    Family φ Kc ℓ (A (jj K)) x₀ ((K : ℝ) + 1) (fun i => st (i + K)) (fun i => U (i + K))
      (fun i => fwd (i + K)) (fun i => v (i + K)) u := by
  refine ⟨fun i => h.diag.data K (i + K) (Nat.le_add_left _ _),
    (tendsto_add_atTop_iff_nat K).2 h.diag.st_tendsto, fun t ht => ?_⟩
  have h1 := h.lim t
  rw [max_eq_left ht.1] at h1
  exact (tendsto_add_atTop_iff_nat K).2 h1

theorem eq_max (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) (t : ℝ) : u t = u (max t 0) := by
  have h1 := h.lim (max t 0)
  rw [max_eq_left (le_max_right t 0)] at h1
  exact tendsto_nhds_unique (h.lim t) h1

/-- The limit curve is `M_K`-Lipschitz on `(-∞, K+1]`. -/
theorem lipschitz (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) (K : ℕ) {s t : ℝ} (hst : s ≤ t)
    (htK : t ≤ (K : ℝ) + 1) :
    dist (u s) (u t) ≤ lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀) * (t - s) := by
  have hTK : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  have hM : 0 ≤ lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have h1 := (h.family K).lipschitz hTK (le_max_right s 0) (max_le_max hst le_rfl)
    (max_le htK hTK)
  rw [← h.eq_max s, ← h.eq_max t] at h1
  have h2 : max t 0 - max s 0 ≤ t - s := by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs]
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht]; linarith
      · rw [max_eq_left ht]; linarith
    · rw [max_eq_left hs, max_eq_left (hs.trans hst)]
  have h3 := mul_le_mul_of_nonneg_left h2 hM
  linarith

theorem continuous (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨K, hK⟩ : ∃ K : ℕ, t < (K : ℝ) + 1 := ⟨⌈t⌉₊, by linarith [Nat.le_ceil t]⟩
  have hM : 0 ≤ lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hlip : LipschitzOnWith (Real.toNNReal (lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀))) u
      (Iic ((K : ℝ) + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hM, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have h1 := h.lipschitz K hxy hy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
    · have h1 := h.lipschitz K hxy hx
      rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
  exact hlip.continuousOn.continuousAt (Iic_mem_nhds hK)

theorem init (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : u 0 = x₀ :=
  (h.family 0).init (by norm_num)

theorem energy_le (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) (t : ℝ) : φ (u t) ≤ φ x₀ := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, max t 0 < (K : ℝ) + 1 :=
    ⟨⌈max t 0⌉₊, by linarith [Nat.le_ceil (max t 0)]⟩
  rw [h.eq_max t]
  exact (h.family K).energy_le h.lsc (by positivity) (le_max_right t 0) hK

theorem mem_dom (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) (t : ℝ) : u t ∈ dom φ :=
  lt_of_le_of_lt (h.energy_le t) h.x₀_mem_dom

theorem intervalIntegrable (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, t < (K : ℝ) + 1 := ⟨⌈t⌉₊, by linarith [Nat.le_ceil t]⟩
  have hF := h.family K
  have hTK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hmeas : Measurable (fun r => (φ (u r)).toReal) :=
    measurable_ereal_toReal.comp (h.lsc.comp h.continuous).measurable
  refine Measure.integrableOn_of_bounded
    (M := |(φ x₀).toReal| + |lowConst φ ℓ x₀ ((K : ℝ) + 1)|) measure_Ioc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 : 0 ≤ r := hs.trans hr.1.le
  have hrT : r < (K : ℝ) + 1 := lt_of_le_of_lt hr.2 hK
  have h1 := hF.lower h.lsc hTK hr0 hrT
  have h2 : (φ (u r)).toReal ≤ (φ x₀).toReal :=
    EReal.toReal_le_toReal (h.energy_le r) (h.neverBot _) (ne_of_lt h.x₀_mem_dom)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_abs_self (lowConst φ ℓ x₀ ((K : ℝ) + 1)), abs_nonneg ((φ x₀).toReal)]
  · linarith [le_abs_self ((φ x₀).toReal), abs_nonneg (lowConst φ ℓ x₀ ((K : ℝ) + 1))]

/-- **Step 2, regular observers** (in the convexity set `Kc`). -/
theorem evi_regular (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) {m : ℕ} {v₀ : X}
    (hv₀ : v₀ ∈ A m) (hdom : v₀ ∈ Kc) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    EVIInequality φ (-2 * (ℓ + 1)) u v₀ s t := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, t < (K : ℝ) + 1 := ⟨⌈t⌉₊, by linarith [Nat.le_ceil t]⟩
  have hF := (h.family K).mono_A (h.mono (le_max_left (jj K) m))
  exact hF.evi_regular h.lsc (h.geom (max (jj K) m)) (by positivity)
    (subset_geodCover _ (h.mono (le_max_right (jj K) m) hv₀)) hdom hs hst hK
    (h.intervalIntegrable hs hst)

/-- **Step 2, all observers that are recovered inside the convexity set**: the integrated
`EVI_{λ̂}` holds for every observer `w` of finite energy which is the limit, in distance and
in energy, of regular points lying in `Kc`.  For `Kc = dom φ` this is every observer of finite
energy, by (A3). -/
theorem evi_dom (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) {w : X} (hw : w ∈ dom φ)
    (hrec : ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ (⋃ j, A j) ∩ Kc) ∧ Tendsto xs atTop (𝓝 w) ∧
      Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ w)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    EVIInequality φ (-2 * (ℓ + 1)) u w s t := by
  obtain ⟨xs, hxs, hlim, hφ⟩ := hrec
  have hreg : ∀ m, EVIInequality φ (-2 * (ℓ + 1)) u (xs m) s t := fun m => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hxs m).1
    exact h.evi_regular hj (hxs m).2 hs hst
  unfold EVIInequality at hreg ⊢
  have hint := h.intervalIntegrable hs hst
  have hcu := h.continuous
  have hdw : ∀ z : X, IntervalIntegrable
      (fun r => (φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) z ^ 2) volume s t := fun z =>
    hint.add ((continuous_const.mul ((hcu.dist continuous_const).pow 2)).intervalIntegrable _ _)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, t < (K : ℝ) + 1 := ⟨⌈t⌉₊, by linarith [Nat.le_ceil t]⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀) * (t - s) + dist (u s) w := ⟨_, rfl⟩
  have hD : ∀ r ∈ Icc s t, dist (u r) w ≤ D := by
    intro r hr
    have hM : 0 ≤ lipConst ℓ ((K : ℝ) + 1) (slopeR φ x₀) :=
      mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
    have h1 := h.lipschitz K hr.1 (hr.2.trans hK.le)
    have h2 := dist_triangle (u r) (u s) w
    rw [dist_comm (u r) (u s)] at h2
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) hM
    rw [hDdef]
    linarith
  have h0 : Tendsto (fun m => dist (xs m) w) atTop (𝓝 0) := by
    have h1 := hlim.dist (tendsto_const_nhds (x := w))
    rwa [dist_self] at h1
  have hI : Tendsto (fun m => ∫ r in s..t,
      ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) (xs m) ^ 2)) atTop
      (𝓝 (∫ r in s..t, ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) w ^ 2))) := by
    refine tendsto_intervalIntegral_of_dist_le hst
      (δ := fun m => |-2 * (ℓ + 1) / 2| * (dist (xs m) w * (2 * D + dist (xs m) w)))
      (fun m => hdw (xs m)) (hdw w) ?_ ?_
    · have h1 := (h0.mul (h0.const_add (2 * D))).const_mul |-2 * (ℓ + 1) / 2|
      simpa using h1
    · intro m r hr
      have hb := hD r hr
      have h3 := dist_triangle (u r) (xs m) w
      have h4 := dist_triangle (u r) w (xs m)
      rw [dist_comm w (xs m)] at h4
      have ha0 : 0 ≤ dist (u r) (xs m) := dist_nonneg
      have hb0 : 0 ≤ dist (u r) w := dist_nonneg
      have he0 : 0 ≤ dist (xs m) w := dist_nonneg
      have e : (φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) (xs m) ^ 2
          - ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) w ^ 2)
          = -2 * (ℓ + 1) / 2 * (dist (u r) (xs m) ^ 2 - dist (u r) w ^ 2) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      generalize dist (u r) (xs m) = a at *
      generalize dist (u r) w = b at *
      generalize dist (xs m) w = d at *
      rw [abs_le]
      constructor <;> nlinarith
  have hLHS : Tendsto (fun m => 1 / 2 * dist (u t) (xs m) ^ 2 - 1 / 2 * dist (u s) (xs m) ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) (xs m) ^ 2)) atTop
      (𝓝 (1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) w ^ 2))) :=
    (((((tendsto_const_nhds (x := u t)).dist hlim).pow 2).const_mul (1 / 2)).sub
      ((((tendsto_const_nhds (x := u s)).dist hlim).pow 2).const_mul (1 / 2))).add hI
  have hRHS : Tendsto (fun m => (t - s) * (φ (xs m)).toReal) atTop
      (𝓝 ((t - s) * (φ w).toReal)) :=
    ((EReal.tendsto_toReal (ne_of_lt hw) (h.neverBot w)).comp hφ).const_mul _
  exact le_of_tendsto_of_tendsto' hLHS hRHS hreg

/-- The limit curve satisfies the integrated `EVI_{λ̂}`, `λ̂ = -2(ℓ+1)`, with the observers of
a set `W ⊆ dom φ` each of which is recovered by regular points in the convexity set. -/
theorem isEVISolutionOn (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) {W : Set X}
    (hW : W ⊆ dom φ)
    (hrec : ∀ w ∈ W, ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ (⋃ j, A j) ∩ Kc) ∧
      Tendsto xs atTop (𝓝 w) ∧ Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ w))) :
    IsEVISolutionOn φ (-2 * (ℓ + 1)) W u :=
  ⟨fun t _ => h.mem_dom t, h.continuous.continuousOn,
    fun _ _ hs hst => h.intervalIntegrable hs.le hst,
    fun w hw _ _ hs hst => h.evi_dom (hW hw) (hrec w hw) hs.le hst.le, hW⟩

/-- The limit curve is an `EVI_{λ̂}` solution, `λ̂ = -2(ℓ+1)` (the case `Kc = dom φ`, with
(A3)). -/
theorem isEVISolution (h : LimitData φ (dom φ) ℓ A κ x₀ jj st U fwd v u)
    (hdomA : ∀ j : ℕ, A j ⊆ dom φ)
    (hA3 : ∀ x ∈ dom φ, ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ ⋃ j, A j) ∧ Tendsto xs atTop (𝓝 x) ∧
      Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ x))) :
    IsEVISolution φ (-2 * (ℓ + 1)) u :=
  h.isEVISolutionOn Subset.rfl fun w hw => by
    obtain ⟨xs, h1, h2, h3⟩ := hA3 w hw
    exact ⟨xs, fun m => ⟨h1 m, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h1 m)
      exact hdomA j hj⟩, h2, h3⟩

theorem startsAt (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) : StartsAt u x₀ := by
  have h1 : Tendsto u (𝓝 0) (𝓝 (u 0)) := h.continuous.tendsto 0
  rw [h.init] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- **Convergence of all geodesic interpolants** of all exact schemes started at `x₀`,
uniformly on `[0,T]`, with the rate `√τ`. -/
theorem convergence (h : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u) {T : ℝ} (hT : 0 < T) :
    ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U' : ℕ → X, U' 0 = x₀ →
      IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U' → ∀ w : ℝ → X,
        IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U' w → ∀ t ∈ Icc (0 : ℝ) T,
          dist (w t) (u t) ≤ C * Real.sqrt τ := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, T ≤ (K : ℝ) + 1 := ⟨⌈T⌉₊, by linarith [Nat.le_ceil T]⟩
  obtain ⟨τ₀, hH⟩ := h.diag.horizon K
  have hℓ := h.ell_nonneg
  have hκ := (h.geom (jj K)).nonneg
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = lipConst ℓ T (slopeR φ x₀) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = cauchyConst ℓ (κ (jj K)) T (slopeR φ x₀) := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hQ : 0 ≤ Q := by
    rw [hQdef]
    exact cauchyConst_nonneg hℓ hκ hT.le
  refine ⟨2 * M + Real.sqrt Q, τ₀, hH.pos, ?_⟩
  intro τ hτ hτ₀ U' hU0 hsch w hw t ht
  obtain ⟨fwd', w', hd⟩ := hH.data_of_scheme h.neverBot hℓ h.cset h.slope_fin hτ hτ₀ hK hU0 hsch
  have hF := (h.family K).mono_T hK
  have h1 := hF.dist_sq_le (h.geom (jj K)) hT hd ht
  rw [← hQdef] at h1
  have h2 : dist (w' t) (u t) ≤ Real.sqrt (Q * τ) := by
    have := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg dist_nonneg] at this
  -- both interpolants are within one step of the node
  obtain ⟨n, hn, hc1, hc2⟩ := exists_cell_index_closed hτ hT ht.1 ht.2
  obtain ⟨hθ, hw't⟩ := hd.interp.eq_cell hτ hn hc1 hc2
  obtain ⟨γ, hγ, hγw⟩ := hw n hn
  have hwt : w t = γ (t / τ - n) := by
    have e : ((n : ℝ) + (t / τ - n)) * τ = t := by
      field_simp
      ring
    have := hγw (t / τ - n) hθ
    rwa [e] at this
  have hstep : dist (U' n) (U' (n + 1)) ≤ τ * M := by
    have h3 := hd.standing.step_le hT.le rfl hn
    rw [hd.init] at h3
    rw [hMdef]
    exact h3
  have hd1 : dist (U' n) (w t) ≤ τ * M := by
    rw [hwt]
    have h3 := hγ.1.dist_zero_left hθ
    rw [hγ.2.1, hγ.2.2] at h3
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hθ.2 (dist_nonneg (x := U' n) (y := U' (n + 1)))
    linarith
  have hd2 : dist (U' n) (w' t) ≤ τ * M := by
    rw [hw't]
    have hb := hd.interp.between n hn
    have h3 := hb.1.dist_zero_left hθ
    rw [hb.2.1, hb.2.2] at h3
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hθ.2 (dist_nonneg (x := U' n) (y := U' (n + 1)))
    linarith
  have h5 : dist (w t) (u t) ≤ 2 * (τ * M) + Real.sqrt (Q * τ) := by
    have t1 := dist_triangle (w t) (U' n) (w' t)
    have t2 := dist_triangle (w t) (w' t) (u t)
    rw [dist_comm (w t) (U' n)] at t1
    linarith
  have hτ1 : τ ≤ 1 := hτ₀.trans hH.le_one
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hs1 : Real.sqrt τ ≤ 1 := by
    have := Real.sqrt_le_sqrt hτ1
    rwa [Real.sqrt_one] at this
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hτs : τ ≤ Real.sqrt τ := by nlinarith
  rw [Real.sqrt_mul hQ τ] at h5
  have h6 := mul_le_mul_of_nonneg_right hτs (by linarith : (0 : ℝ) ≤ 2 * M)
  nlinarith

end LimitData

/-! ### Theorem `cp:abstract`, Steps 1 and 2 (no interface) -/

/-- Under (A2), every regular point is `Regular` for every `ℓ ≥ 0` and every convexity set
`Kc` for it: the standing assumptions hold for `τ ≤ min{τ_*, 1, (2ℓ+1)^{-1}}`. -/
theorem AbstractHyp.regular_on {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : ℕ → Set X}
    {κ : ℕ → ℝ} (hH : AbstractHyp φ A κ) (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) {x₀ : X}
    (hx₀ : x₀ ∈ ⋃ j, A j) (hKc : IsConvexitySet φ ℓ Kc x₀) : Regular φ Kc ℓ A x₀ := by
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx₀
  refine ⟨hbot, hℓ, hKc, hH.subset_dom j₀ hj₀, hH.slope_fin j₀ x₀ hj₀, ?_⟩
  intro T hT
  obtain ⟨j, τs, hτs, hsol⟩ := hH.A2 x₀ hx₀ T hT
  have hpos : (0 : ℝ) < 1 / (2 * ℓ + 1) := by positivity
  refine ⟨j, min τs (min 1 (1 / (2 * ℓ + 1))), lt_min hτs (lt_min one_pos hpos),
    (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have h1 : min τs (min 1 (1 / (2 * ℓ + 1))) ≤ 1 / (2 * ℓ + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hℓ
    have h3 : ℓ * (1 / (2 * ℓ + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · intro τ hτ hτle
    exact hsol τ hτ (hτle.trans (min_le_left _ _))

/-- Under (A2), every regular point is `Regular` for `ℓ = -min{λ,0}` and `Kc = dom φ`, for a
weakly geodesically `λ`-convex functional. -/
theorem AbstractHyp.regular {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X} {κ : ℕ → ℝ}
    (hH : AbstractHyp φ A κ) (hbot : NeverBot φ) (hw : WeaklyGeodesicallyConvex φ lam) {x₀ : X}
    (hx₀ : x₀ ∈ ⋃ j, A j) : Regular φ (dom φ) (ell lam) A x₀ := by
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx₀
  exact hH.regular_on hbot (ell_nonneg lam) hx₀
    (isConvexitySet_dom (hw.mono (neg_ell_le lam)) (hH.subset_dom j₀ hj₀))

/-- An admissible interpolant is a geodesic interpolant. -/
theorem IsAdmInterp.isGeodesicInterpolantUpTo {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    {fwd : ℕ → ℝ → X} {u : ℝ → X} (hI : IsAdmInterp φ ℓ τ N U fwd u) :
    IsGeodesicInterpolantUpTo τ N U u :=
  fun n hn => ⟨fwd n, hI.between n hn, hI.eq n hn⟩

/-- **Theorem `cp:abstract`, Steps 1 and 2** (proved from Mathlib and Section 2 alone).
Let `X` be a complete metric space, `φ : X → (-∞,∞]` lower semicontinuous and weakly
geodesically `λ`-convex, and let `A j`, `κ j` satisfy (A1)–(A3).  For every regular point
`x₀ ∈ ⋃ A j` there is a continuous curve `u` with `u 0 = x₀` which

* is an `EVI_{λ̂}` solution of `φ` starting at `x₀`, `λ̂ = -2(ℓ+1)`, `ℓ = -min{λ,0}`
  (integral form `prelim:eq-intEVI`, all observers in `dom φ`);
* satisfies `φ(u t) ≤ φ(x₀)`;
* is the uniform limit on every `[0,T]` of **all** geodesic interpolants of **all** exact
  schemes started at `x₀`, with `d(w(t), u(t)) ≤ C √τ` for steps `τ ≤ τ₁`. -/
theorem cp_abstract_step12 [CompleteSpace X] {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X}
    {κ : ℕ → ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hH : AbstractHyp φ A κ) {x₀ : X}
    (hx₀ : x₀ ∈ ⋃ j, A j) :
    ∃ u : ℝ → X, u 0 = x₀ ∧ Continuous u ∧ StartsAt u x₀ ∧ IsEVISolution φ (lamHat lam) u ∧
      (∀ t : ℝ, φ (u t) ≤ φ x₀) ∧
      ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U : ℕ → X,
        U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (u t) ≤ C * Real.sqrt τ := by
  obtain ⟨jj, st, U, fwd, v, hD⟩ := (hH.regular hbot hw hx₀).exists_diag
  obtain ⟨u, hu⟩ := hD.exists_limit hH.A1
  have hL : LimitData φ (dom φ) (ell lam) A κ x₀ jj st U fwd v u :=
    ⟨hD, hu, hH.mono, hH.A1, hlsc⟩
  exact ⟨u, hL.init, hL.continuous, hL.startsAt, hL.isEVISolution hH.subset_dom hH.A3,
    hL.energy_le, fun T hT => hL.convergence hT⟩

/-- **Steps 1 and 2 of Theorem `cp:abstract` with the convexity hypothesis localised to a
set `Kc`** (the form used in Section 8 with `K` a sublevel).  Let `X` be complete,
`φ : X → (-∞,∞]` lower semicontinuous, `A j`, `κ j` as in (A1)–(A3) (only (A1), (A2) and
`A j ⊆ dom |∂φ|` are used), `ℓ ≥ 0`, `x₀ ∈ ⋃ A j`, and `Kc` a convexity set for `x₀`
(`IsConvexitySet φ ℓ Kc x₀`).  Then there is a continuous curve `u` with `u 0 = x₀` which

* satisfies `φ(u t) ≤ φ(x₀)`, and `t ↦ φ(u t)` is locally integrable;
* satisfies the integrated `EVI_{λ̂}`, `λ̂ = -2(ℓ+1)`, for `0 ≤ s ≤ t` and every observer `w`
  of finite energy that is the limit, in distance and in energy, of regular points in `Kc`;
* is the uniform limit on every `[0,T]` of all geodesic interpolants of all exact schemes
  started at `x₀`, with `d(w(t), u(t)) ≤ C √τ` for steps `τ ≤ τ₁`. -/
theorem cp_abstract_step12_on [CompleteSpace X] {φ : X → EReal} {Kc : Set X} {ℓ : ℝ}
    {A : ℕ → Set X} {κ : ℕ → ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hℓ : 0 ≤ ℓ) (hH : AbstractHyp φ A κ) {x₀ : X} (hx₀ : x₀ ∈ ⋃ j, A j)
    (hKc : IsConvexitySet φ ℓ Kc x₀) :
    ∃ u : ℝ → X, u 0 = x₀ ∧ Continuous u ∧ (∀ t : ℝ, φ (u t) ≤ φ x₀) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t) ∧
      (∀ w ∈ dom φ, (∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ (⋃ j, A j) ∩ Kc) ∧
          Tendsto xs atTop (𝓝 w) ∧ Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ w))) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → EVIInequality φ (-2 * (ℓ + 1)) u w s t) ∧
      ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U : ℕ → X,
        U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (u t) ≤ C * Real.sqrt τ := by
  obtain ⟨jj, st, U, fwd, v, hD⟩ := (hH.regular_on hbot hℓ hx₀ hKc).exists_diag
  obtain ⟨u, hu⟩ := hD.exists_limit hH.A1
  have hL : LimitData φ Kc ℓ A κ x₀ jj st U fwd v u := ⟨hD, hu, hH.mono, hH.A1, hlsc⟩
  exact ⟨u, hL.init, hL.continuous, hL.energy_le, fun s t hs hst => hL.intervalIntegrable hs hst,
    fun w hw hrec s t hs hst => hL.evi_dom hw hrec hs hst, fun T hT => hL.convergence hT⟩

/-- Existence of the schemes with a convexity set `Kc`: for a regular `x₀` and `T > 0`, exact
schemes up to the index `⌈T/τ⌉` and geodesic interpolants exist for all small steps. -/
theorem cp_abstract_schemes_exist_on {φ : X → EReal} {Kc : Set X} {ℓ : ℝ} {A : ℕ → Set X}
    {κ : ℕ → ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hH : AbstractHyp φ A κ) {x₀ : X}
    (hx₀ : x₀ ∈ ⋃ j, A j) (hKc : IsConvexitySet φ ℓ Kc x₀) {T : ℝ} (hT : 0 < T) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ (U : ℕ → X) (w : ℝ → X), U 0 = x₀ ∧
      IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U ∧ IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w := by
  have hR := hH.regular_on hbot hℓ hx₀ hKc
  obtain ⟨j, τ₀, hHor⟩ := hR.horizon T hT
  refine ⟨τ₀, hHor.pos, fun τ hτ hτ₀ => ?_⟩
  obtain ⟨U, fwd, u, hd⟩ := hHor.exists_data hR.neverBot hR.ell_nonneg hR.cset hR.mem_dom
    hR.slope_fin hτ hτ₀
  exact ⟨U, u, hd.init, hd.standing.scheme, hd.interp.isGeodesicInterpolantUpTo⟩

/-- **Theorem `cp:abstract`, existence of the schemes**: for a regular `x₀` and `T > 0`,
exact schemes up to the index `⌈T/τ⌉` and geodesic interpolants exist for all small steps. -/
theorem cp_abstract_schemes_exist {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X} {κ : ℕ → ℝ}
    (hbot : NeverBot φ) (hw : WeaklyGeodesicallyConvex φ lam) (hH : AbstractHyp φ A κ) {x₀ : X}
    (hx₀ : x₀ ∈ ⋃ j, A j) {T : ℝ} (hT : 0 < T) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ (U : ℕ → X) (w : ℝ → X), U 0 = x₀ ∧
      IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U ∧ IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w := by
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx₀
  exact cp_abstract_schemes_exist_on hbot (ell_nonneg lam) hH hx₀
    (isConvexitySet_dom (hw.mono (neg_ell_le lam)) (hH.subset_dom j₀ hj₀)) hT

/-! ### Step 3: interfaces for the results of Muratori–Savaré, and Theorem `cp:abstract` -/

/-- `λ`-convexity in the sense of \cite[Def. 2.x, Sec. 2.3]{MuS20}: any two points of
`dom φ` are joined by a geodesic along which the endpoint inequality `prelim:eq-convex`
holds.  Weak geodesic `λ`-convexity implies it (`msConvex_of_weak`). -/
def MSConvex (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ x ∈ dom φ, ∀ y ∈ dom φ, ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧ EndpointInequality φ lam γ

theorem msConvex_of_weak {φ : X → EReal} {lam : ℝ} (h : WeaklyGeodesicallyConvex φ lam) :
    MSConvex φ lam := fun x hx y hy =>
  let ⟨γ, hγ, hc⟩ := h x hx y hy
  ⟨γ, hγ, hc.endpointInequality⟩

/-- **\cite[Cor. 3.12]{MuS20}** ("`EVI_λ` with different `λ`"), in the integral form of EVI:
for `φ : X → (-∞, +∞]` lower semicontinuous, if `λ₁ < λ₂`, `φ` is `λ₂`-convex and `u` is an
`EVI_{λ₁}` solution, then `u` is an `EVI_{λ₂}` solution.

This `Prop` was an interface; it is now a theorem (`msCor312` in `Sec5/MSDischarge.lean`,
from Sec2 `ms_cor_3_12`).  The standing assumptions of \cite{MuS20} on `φ` (`NeverBot φ`,
`LowerSemicontinuous φ`) were added when it was proved: without `NeverBot φ` the statement
is false (see the project's working notes (not part of this repository), chapter "Muratori–Savaré", Finding 2). -/
def MSCor312 (φ : X → EReal) : Prop :=
  NeverBot φ → LowerSemicontinuous φ →
    ∀ lam₁ lam₂ : ℝ, lam₁ < lam₂ → MSConvex φ lam₂ → ∀ u : ℝ → X,
      IsEVISolution φ lam₁ u → IsEVISolution φ lam₂ u

/-- **Uniqueness of `EVI_λ` solutions with prescribed initial datum**
(\cite[Thm. 3.5]{MuS20}, quoted in Proposition `prelim:EVIprop`).  This `Prop` was an
interface; it is now a theorem (`msUnique` in `Sec5/MSDischarge.lean`), as stated, for every
`φ : X → EReal`. -/
def MSUnique (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ (u v : ℝ → X) (x : X), IsEVISolution φ lam u → IsEVISolution φ lam v → StartsAt u x →
    StartsAt v x → ∀ t : ℝ, 0 < t → u t = v t

/-- The set `D` of \cite[Cor. 3.8]{MuS20}: all points of all `EVI_λ` solutions starting in
`D₀` (including the initial points). -/
def trajSet (φ : X → EReal) (lam : ℝ) (D₀ : Set X) : Set X :=
  D₀ ∪ {y | ∃ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x ∧
    ∃ t : ℝ, 0 < t ∧ y = u t}

/-- **\cite[Cor. 3.8]{MuS20}** ("construction of `EVI_λ` gradient flows"): for
`φ : X → (-∞, +∞]`, if from every point of `D₀ ⊆ closure (dom φ)` there starts an `EVI_λ`
solution and `φ` has complete sublevels, then there is an `EVI_λ` flow on the closure of the
set of all points of these solutions.

This `Prop` was an interface; it is now a theorem (`msCor38` in `Sec5/MSDischarge.lean`, from
Sec2 `ms_cor_3_8`).  The standing assumption `NeverBot φ` of \cite{MuS20} was added when it
was proved (see the project's working notes (not part of this repository), chapter "Muratori–Savaré", Finding 3). -/
def MSCor38 (φ : X → EReal) (lam : ℝ) : Prop :=
  NeverBot φ → ∀ D₀ : Set X, D₀ ⊆ closure (dom φ) → (∀ c : ℝ, IsComplete (sublevel φ c)) →
    (∀ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x) →
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (trajSet φ lam D₀)) S

/-- **Theorem `cp:abstract`**, relative to the three statements `MSCor312`, `MSCor38`,
`MSUnique` of \cite{MuS20} (all three are proved in `Sec5/MSDischarge.lean`; the
unconditional form is `cp_abstract'` there).  There is an `EVI_λ` flow `S` of `φ` on `closure (dom φ)`; every `EVI_λ`
solution starting at a point `x` of `closure (dom φ)` is `t ↦ S t x`; and for every regular
`x₀` all geodesic interpolants of all exact schemes started at `x₀` converge to `t ↦ S t x₀`
uniformly on `[0,T]` as `τ ↓ 0`. -/
theorem cp_abstract [CompleteSpace X] {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X} {κ : ℕ → ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : WeaklyGeodesicallyConvex φ lam)
    (hH : AbstractHyp φ A κ) (h312 : MSCor312 φ) (h38 : MSCor38 φ lam)
    (huniq : MSUnique φ lam) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      (∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x) ∧
      ∀ x₀ ∈ ⋃ j, A j, ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ U : ℕ → X, U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (S t x₀) ≤ C * Real.sqrt τ := by
  -- Steps 1–2 and Cor. 3.12: `EVI_λ` solutions from regular points
  have hsol : ∀ x ∈ ⋃ j, A j, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x := by
    intro x hx
    obtain ⟨u, -, -, hst, hevi, -, -⟩ := cp_abstract_step12 hbot hlsc hw hH hx
    exact ⟨u, h312 hbot hlsc (lamHat lam) lam (lamHat_lt lam) (msConvex_of_weak hw) u hevi, hst⟩
  have hsub : (⋃ j, A j) ⊆ closure (dom φ) := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact subset_closure (hH.subset_dom j hj)
  -- the sublevels are complete
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨S, hS⟩ := h38 hbot (⋃ j, A j) hsub hcomplete hsol
  -- the closure of the trajectories is the closure of the domain, by (A3)
  have hclos : closure (trajSet φ lam (⋃ j, A j)) = closure (dom φ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (hy | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact hH.subset_dom j hj
      · exact hu.mem_dom t ht
    · apply closure_minimal _ isClosed_closure
      intro x hx
      obtain ⟨xs, hxs, hlim, -⟩ := hH.A3 x hx
      exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun m => Or.inl (hxs m))
  rw [hclos] at hS
  refine ⟨S, hS, ?_, ?_⟩
  · intro x hx u hu hst t ht
    exact huniq u (fun t => S t x) x hu (hS.solution x hx) hst (hS.startsAt x hx) t ht
  · intro x₀ hx₀ T hT
    obtain ⟨u, hu0, -, hst, hevi, -, hconv⟩ := cp_abstract_step12 hbot hlsc hw hH hx₀
    have hevi' := h312 hbot hlsc (lamHat lam) lam (lamHat_lt lam) (msConvex_of_weak hw) u hevi
    have hx₀' := hsub hx₀
    have heq : ∀ t : ℝ, 0 ≤ t → u t = S t x₀ := by
      intro t ht
      rcases eq_or_lt_of_le ht with h0 | hpos
      · rw [← h0, hu0, hS.map_zero x₀ hx₀']
      · exact huniq u (fun t => S t x₀) x₀ hevi' (hS.solution x₀ hx₀') hst
          (hS.startsAt x₀ hx₀') t hpos
    obtain ⟨C, τ₁, hτ₁, hc⟩ := hconv T hT
    refine ⟨C, τ₁, hτ₁, fun τ hτ hle U hU0 hsch w hw' t ht => ?_⟩
    rw [← heq t ht.1]
    exact hc τ hτ hle U hU0 hsch w hw' t ht

/-- **The contraction estimate `prelim:eq-contraction`** for two `EVI_λ` solutions
(\cite[Thm. 3.5]{MuS20}, quoted in Proposition `prelim:EVIprop`).  This `Prop` was an
interface; it is now a theorem (`msContraction` in `Sec5/MSDischarge.lean`, from Sec2
`evi_contraction`), as stated, for every `φ : X → EReal`. -/
def MSContraction (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ u v : ℝ → X, IsEVISolution φ lam u → IsEVISolution φ lam v → ∀ s t : ℝ, 0 < s → s < t →
    dist (u t) (v t) ≤ Real.exp (-lam * (t - s)) * dist (u s) (v s)

/-- The contraction estimate, passed to `s ↓ 0` for solutions starting at `x` and `y`.  This is
Sec2 `evi_contraction_of_startsAt`; the hypothesis `MSContraction φ lam` (a theorem, see
`msContraction`) is kept in the signature and is not used. -/
theorem MSContraction.dist_le {φ : X → EReal} {lam : ℝ} (_h : MSContraction φ lam)
    {u v : ℝ → X} {x y : X} (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v)
    (hux : StartsAt u x) (hvy : StartsAt v y) {t : ℝ} (ht : 0 < t) :
    dist (u t) (v t) ≤ Real.exp (-lam * t) * dist x y :=
  evi_contraction_of_startsAt hu hv hux hvy ht

/-- The contraction estimate implies uniqueness for prescribed initial data. -/
theorem MSContraction.unique {φ : X → EReal} {lam : ℝ} (h : MSContraction φ lam) :
    MSUnique φ lam := by
  intro u v x hu hv hux hvx t ht
  have h1 := h.dist_le hu hv hux hvx ht
  rw [dist_self, mul_zero] at h1
  exact dist_le_zero.1 h1

/-- **`λ`-contractivity of an `EVI_λ` flow** (the sentence after Proposition
`prelim:EVIprop`).  This is Sec2 `evi_flow_contraction`; the hypothesis `MSContraction φ lam`
is kept in the signature and is not used. -/
theorem MSContraction.flow {φ : X → EReal} {lam : ℝ} (_h : MSContraction φ lam) {D : Set X}
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) {x y : X} (hx : x ∈ D) (hy : y ∈ D) {t : ℝ}
    (ht : 0 ≤ t) : dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y :=
  evi_flow_contraction hS hx hy ht

/-! ### Corollary `cp:strong` -/

/-- **\cite[Thm. 3.10(4)]{MuS20}** (Theorem `prelim:MS-convex`): for `φ : X → (-∞, +∞]` lower
semicontinuous, an `EVI_λ` flow in a set `D ⊆ closure (dom φ)` implies the endpoint
inequality `prelim:eq-convex` along every geodesic contained in `D` (with endpoints of
finite energy; for other geodesics the inequality is void).

This `Prop` was an interface; it is now a theorem (`msThm310` in `Sec5/MSDischarge.lean`,
from Sec2 `prelim_MS_convex`).  The standing assumptions of \cite{MuS20} on `φ`
(`NeverBot φ`, `LowerSemicontinuous φ`) were added when it was proved: without lower
semicontinuity the statement is false (see the project's working notes (not part of this repository), chapter "Muratori–Savaré", Finding 1). -/
def MSThm310 (φ : X → EReal) (lam : ℝ) : Prop :=
  NeverBot φ → LowerSemicontinuous φ →
    ∀ (D : Set X) (S : ℝ → X → X), D ⊆ closure (dom φ) → IsEVIFlow φ lam D S →
      ∀ γ : ℝ → X, IsGeodesic γ → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) → EndpointInequality φ lam γ

/-- **Corollary `cp:strong`**, relative to `MSThm310`: if `φ : X → (-∞, +∞]` is lower
semicontinuous and has an `EVI_λ` flow on `closure (dom φ)`, then `φ` is `λ`-convex along
every geodesic that lies in `closure (dom φ)`. -/
theorem cp_strong {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h310 : MSThm310 φ lam) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (dom φ)) : IsLamConvexAlong φ lam γ :=
  isLamConvexAlong_of_endpointInequality_restrictions hγ fun _ ha _ hb =>
    h310 hbot hlsc _ S subset_rfl hS _ (hγ.reparam ha hb)
      (fun _ ht => hin _ (affine_mem_unit ha hb ht))

/-- **Corollary `cp:strong`**, second sentence: if `closure (dom φ)` is the whole space,
then `φ` is strongly geodesically `λ`-convex. -/
theorem cp_strong_univ {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (h310 : MSThm310 φ lam) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) (hdense : closure (dom φ) = univ) :
    StronglyGeodesicallyConvex φ lam :=
  fun _ hγ _ _ => cp_strong hbot hlsc h310 hS hγ (fun _ _ => by rw [hdense]; exact mem_univ _)

/-- **Corollary `cp:strong` under the assumptions of Theorem `cp:abstract`**, relative to
the four interfaces. -/
theorem cp_strong_of_abstract [CompleteSpace X] {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X}
    {κ : ℕ → ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hH : AbstractHyp φ A κ) (h312 : MSCor312 φ)
    (h38 : MSCor38 φ lam) (huniq : MSUnique φ lam) (h310 : MSThm310 φ lam) {γ : ℝ → X}
    (hγ : IsGeodesic γ) (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (dom φ)) :
    IsLamConvexAlong φ lam γ := by
  obtain ⟨S, hS, -, -⟩ := cp_abstract hbot hlsc hw hH h312 h38 huniq
  exact cp_strong hbot hlsc h310 hS hγ hin

end EVIPaper.Sec5
