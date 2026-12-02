module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   The discrete EVI with errors for the nodes of a minimizing movement.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.MSDischarge

/-!
# The discrete EVI with errors

Throughout, `X` is a pseudometric space.

* `Fsq v y = ½ d²(y, v)`: the squared distance to the observer `v`.
* `pcInterp τ U t = U ⌈t/τ⌉₊`: for `τ > 0`, the piecewise-constant interpolant, `U n` on
  `((n-1)τ, nτ]` and `U 0` for `t ≤ 0`.
* `restrictTop φ K`: `φ` on `K` and `+∞` outside. Its domain is `dom φ ∩ K`. When `dom φ ∩ K`
  is nonempty its steps are the minimizers over `K`, so the restriction `φ|_K` with the
  restricted distance is this functional. (If `dom φ ∩ K = ∅`, every point is formally a step.)
* `DiscreteEVI φ ℓ τ N U e β`: the nodes `U 0, …, U N` have nonincreasing energy below `+∞`
  (finite when `φ` never takes the value `-∞`), and
  for every observer `v ∈ dom φ` and `1 ≤ j ≤ k ≤ N`,
  `F_v(U k) - F_v(U (j-1)) ≤ ∑_{n=j}^{k} (τ [φ(v) - φ(U n) + (ℓ/2) d²(U n, v)] + e n) + β`.
  The errors `e n ≥ 0` do not depend on the observer. The constant `β ≥ 0` collects boundary
  terms.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [PseudoMetricSpace X]

/-- The squared distance to the observer, `F_v(y) = ½ d²(y, v)`. -/
noncomputable def Fsq (v y : X) : ℝ := 1 / 2 * dist y v ^ 2

/-- The piecewise-constant interpolant `ū^τ(t) = U ⌈t/τ⌉₊`. -/
noncomputable def pcInterp (τ : ℝ) (U : ℕ → X) (t : ℝ) : X := U ⌈t / τ⌉₊

omit [PseudoMetricSpace X] in
theorem pcInterp_node {τ : ℝ} (hτ : 0 < τ) (U : ℕ → X) (n : ℕ) :
    pcInterp τ U (n * τ) = U n := by
  unfold pcInterp
  rw [mul_div_assoc, div_self hτ.ne', mul_one, Nat.ceil_natCast]

omit [PseudoMetricSpace X] in
/-- The piecewise-constant interpolant at a time `t ≤ 0` is the initial point. -/
theorem pcInterp_of_nonpos {τ : ℝ} (hτ : 0 < τ) (U : ℕ → X) {t : ℝ} (ht : t ≤ 0) :
    pcInterp τ U t = U 0 := by
  unfold pcInterp
  rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht hτ.le)]

/-- `φ` restricted to `K`: equal to `φ` on `K` and `+∞` outside. -/
noncomputable def restrictTop (φ : X → EReal) (K : Set X) : X → EReal := by
  classical
  exact fun y => if y ∈ K then φ y else ⊤

omit [PseudoMetricSpace X] in
theorem dom_restrictTop (φ : X → EReal) (K : Set X) : dom (restrictTop φ K) = dom φ ∩ K := by
  ext y
  simp only [dom, restrictTop, Set.mem_ofPred_eq, mem_inter_iff]
  split_ifs with h <;> simp [h]

omit [PseudoMetricSpace X] in
theorem restrictTop_of_mem {φ : X → EReal} {K : Set X} {y : X} (hy : y ∈ K) :
    restrictTop φ K y = φ y := by
  simp [restrictTop, hy]

/-- **The discrete EVI with errors** for the nodes `U 0, …, U N` of a scheme with step `τ`. -/
structure DiscreteEVI (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) (e : ℕ → ℝ) (β : ℝ) :
    Prop where
  tau_pos : 0 < τ
  ell_nonneg : 0 ≤ ℓ
  mem_dom : ∀ n : ℕ, n ≤ N → U n ∈ dom φ
  energy_anti : ∀ n : ℕ, n < N → φ (U (n + 1)) ≤ φ (U n)
  e_nonneg : ∀ n : ℕ, 0 ≤ e n
  beta_nonneg : 0 ≤ β
  ineq : ∀ v ∈ dom φ, ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ≤ N →
    Fsq v (U k) - Fsq v (U (j - 1))
      ≤ ∑ n ∈ Finset.Icc j k,
          (τ * ((φ v).toReal - (φ (U n)).toReal + ℓ / 2 * dist (U n) v ^ 2) + e n) + β

end MetricFlows
