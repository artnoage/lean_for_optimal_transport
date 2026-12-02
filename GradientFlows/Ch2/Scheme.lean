module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.MaximalSlope

/-!
# AGS Chapter 2: the minimizing movement scheme and the standing assumptions

The shared definitions of Chapters 2–3.

* `GradientFlows.Partition` — a partition of `(0, ∞)` with variable steps (2.0.1); its nodes
  `t n`, mesh `|τ|`, and the index `P.index t` of the interval `(t_{n-1}, t_n]` containing `t`.
* `GradientFlows.mmFunctionalP φ p τ U V = φ V + d(U, V)^p / (p τ^{p-1})` — the functional `Φ`
  of (2.0.3b) and (2.0.12); for `p = 2` it is `EVIPaper.Sec2.mmFunctional`.
* `GradientFlows.moreauYosidaP` — its infimum `φ_τ(u)` (2.1.2b), (3.1.1).
* `GradientFlows.resolvent` — the set `J_τ[U]` of minimisers (2.0.5).
* `GradientFlows.IsDiscreteSolution`, `GradientFlows.Partition.interp` — discrete solutions
  (2.0.4)/(2.0.6) and their piecewise constant interpolant (2.0.7).
* `GradientFlows.IsCompatibleTopology σ` — the weak topology of Section 2.1, (2.1.1).
* `GradientFlows.SeqLSCOnBounded`, `GradientFlows.IsCoercive`,
  `GradientFlows.SeqCompactBoundedSublevels` — Assumptions 2.1a, 2.1b, 2.1c.
* `GradientFlows.tauStar` — `τ*(φ)` (2.2.2).
* `GradientFlows.relaxedSlope` — the relaxed slope `|∂⁻φ|` (2.3.1).
* `GradientFlows.IsMM`, `GradientFlows.IsGMM` — (generalized) minimizing movements
  (Definition 2.0.6).

## Conventions

The weak topology `σ` is an explicit argument, never an instance: the metric topology stays the
instance, and `σ`-convergence of a sequence is `Tendsto u atTop (@nhds X σ x)`. The exponent is a
real `p`; the theorems assume `1 < p` where they need it.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-! ### Partitions -/

/-- **A partition of `(0, ∞)`** (AGS (2.0.1)): steps `τ_{n+1} = P.step n > 0`, bounded, with
divergent sum. The node `t_n` is `P.t n = ∑_{k<n} P.step k`; uniform partitions (2.0.8) are the
case of constant steps. -/
structure Partition where
  /-- `step n` is the length of the `(n+1)`-st interval `(t_n, t_{n+1}]`. -/
  step : ℕ → ℝ
  step_pos : ∀ n, 0 < step n
  bddAbove_step : BddAbove (range step)
  tendsto_t : Tendsto (fun n => ∑ k ∈ Finset.range n, step k) atTop atTop

namespace Partition

variable (P : Partition)

/-- The nodes `t_n = ∑_{k<n} τ_{k+1}`; `t 0 = 0`. -/
def t (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, P.step k

/-- The mesh `|τ| = sup_n τ_n`. -/
noncomputable def mesh : ℝ := ⨆ n, P.step n

@[simp] theorem t_zero : P.t 0 = 0 := by simp [t]

theorem t_succ (n : ℕ) : P.t (n + 1) = P.t n + P.step n := by
  simp [t, Finset.sum_range_succ]

theorem t_strictMono : StrictMono P.t :=
  strictMono_nat_of_lt_succ fun n => by rw [t_succ]; linarith [P.step_pos n]

theorem t_nonneg (n : ℕ) : 0 ≤ P.t n := by
  simpa using P.t_strictMono.monotone (Nat.zero_le n)

theorem step_le_mesh (n : ℕ) : P.step n ≤ P.mesh := le_ciSup P.bddAbove_step n

theorem mesh_pos : 0 < P.mesh := (P.step_pos 0).trans_le (P.step_le_mesh 0)

theorem tendsto_t_atTop : Tendsto P.t atTop atTop := P.tendsto_t

theorem exists_le_t (s : ℝ) : ∃ n, s ≤ P.t n :=
  (P.tendsto_t_atTop.eventually_ge_atTop s).exists

/-- The index of the interval containing `s`: the least `n` with `s ≤ t_n`. For `s ∈ (t_{n-1}, t_n]`
it is `n`; for `s ≤ 0` it is `0`. -/
noncomputable def index (s : ℝ) : ℕ := by
  classical
  exact Nat.find (P.exists_le_t s)

theorem le_t_index (s : ℝ) : s ≤ P.t (P.index s) := by
  classical
  exact Nat.find_spec (P.exists_le_t s)

theorem index_le_of_le_t {s : ℝ} {n : ℕ} (h : s ≤ P.t n) : P.index s ≤ n := by
  classical
  exact Nat.find_min' (P.exists_le_t s) h

theorem index_eq_iff {s : ℝ} {n : ℕ} (hn : 0 < n) :
    P.index s = n ↔ s ∈ Ioc (P.t (n - 1)) (P.t n) := by
  constructor
  · rintro rfl
    refine ⟨lt_of_not_ge fun h => ?_, P.le_t_index s⟩
    have := P.index_le_of_le_t h
    omega
  · rintro ⟨h1, h2⟩
    refine le_antisymm (P.index_le_of_le_t h2) ?_
    by_contra hlt
    push Not at hlt
    have hmono := P.t_strictMono.monotone (Nat.le_sub_one_of_lt hlt)
    linarith [P.le_t_index s]

theorem index_eq_zero_iff {s : ℝ} : P.index s = 0 ↔ s ≤ 0 := by
  constructor
  · intro h; simpa [h] using P.le_t_index s
  · intro h; exact Nat.le_zero.1 (P.index_le_of_le_t (by simpa using h))

@[simp] theorem index_t (n : ℕ) : P.index (P.t n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact P.index_eq_zero_iff.2 (by simp)
  · refine (P.index_eq_iff hn).2 ⟨P.t_strictMono (by omega), le_rfl⟩

/-- **The piecewise constant interpolant** (AGS (2.0.7)): `U_τ(s) = U^n` for `s ∈ (t_{n-1}, t_n]`,
`U_τ(s) = U^0` for `s ≤ 0`. -/
noncomputable def interp {X : Type*} (U : ℕ → X) (s : ℝ) : X := U (P.index s)

theorem interp_t {X : Type*} (U : ℕ → X) (n : ℕ) : P.interp U (P.t n) = U n := by
  simp [interp]

/-- **The uniform partition** with step `τ > 0` (AGS (2.0.8)). -/
def uniform (τ : ℝ) (hτ : 0 < τ) : Partition where
  step _ := τ
  step_pos _ := hτ
  bddAbove_step := ⟨τ, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  tendsto_t := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hτ

@[simp] theorem uniform_t (τ : ℝ) (hτ : 0 < τ) (n : ℕ) : (uniform τ hτ).t n = n * τ := by
  simp [t, uniform]

@[simp] theorem uniform_mesh (τ : ℝ) (hτ : 0 < τ) : (uniform τ hτ).mesh = τ := by
  simp [mesh, uniform]

end Partition

/-! ### The functional `Φ`, the Moreau–Yosida envelope, resolvents, discrete solutions -/

section Scheme

variable {X : Type*} [PseudoMetricSpace X]

/-- **The functional of the scheme** (AGS (2.0.3b), (2.0.12)):
`Φ(τ, U; V) = φ(V) + d(U, V)^p / (p τ^{p-1})`. -/
noncomputable def mmFunctionalP (φ : X → EReal) (p τ : ℝ) (U V : X) : EReal :=
  φ V + ((dist U V ^ p / (p * τ ^ (p - 1)) : ℝ) : EReal)

theorem mmFunctionalP_two (φ : X → EReal) (τ : ℝ) (U V : X) :
    mmFunctionalP φ 2 τ U V = mmFunctional φ τ U V := by
  simp only [mmFunctionalP, mmFunctional]
  norm_num [Real.rpow_two]

theorem mmFunctionalP_self (φ : X → EReal) {p : ℝ} (hp : 0 < p) (τ : ℝ) (U : X) :
    mmFunctionalP φ p τ U U = φ U := by
  simp [mmFunctionalP, Real.zero_rpow hp.ne']

/-- **The Moreau–Yosida envelope** `φ_τ(u) = inf_v Φ(τ, u; v)` (AGS (2.1.2b), (3.1.1)). -/
noncomputable def moreauYosidaP (φ : X → EReal) (p τ : ℝ) (u : X) : EReal :=
  ⨅ v, mmFunctionalP φ p τ u v

theorem moreauYosidaP_two {φ : X → EReal} {τ : ℝ} (hτ : τ ≠ 0) (u : X) :
    moreauYosidaP φ 2 τ u = moreauYosida φ τ u := by
  simp [moreauYosidaP, moreauYosida_of_ne_zero φ hτ, mmFunctionalP_two]

theorem moreauYosidaP_le (φ : X → EReal) {p : ℝ} (hp : 0 < p) (τ : ℝ) (u : X) :
    moreauYosidaP φ p τ u ≤ φ u :=
  (iInf_le _ u).trans_eq (mmFunctionalP_self φ hp τ u)

/-- **The resolvent** `J_τ[U] = argmin Φ(τ, U; ·)` (AGS (2.0.5)). -/
def resolvent (φ : X → EReal) (p τ : ℝ) (U : X) : Set X :=
  {V | ∀ W, mmFunctionalP φ p τ U V ≤ mmFunctionalP φ p τ U W}

theorem resolvent_two {φ : X → EReal} {τ : ℝ} {U V : X} :
    V ∈ resolvent φ 2 τ U ↔ IsMMStep φ τ U V := by
  simp [resolvent, IsMMStep, mmFunctionalP_two]

theorem mmFunctionalP_eq_moreauYosidaP {φ : X → EReal} {p τ : ℝ} {U V : X}
    (hV : V ∈ resolvent φ p τ U) : mmFunctionalP φ p τ U V = moreauYosidaP φ p τ U :=
  le_antisymm (le_iInf hV) (iInf_le _ V)

/-- **A discrete solution** for the partition `P` (AGS (2.0.4), (2.0.6)):
`U^{n+1} ∈ J_{τ_{n+1}}[U^n]` for every `n`. The initial value `U 0` is arbitrary. -/
def IsDiscreteSolution (φ : X → EReal) (p : ℝ) (P : Partition) (U : ℕ → X) : Prop :=
  ∀ n, U (n + 1) ∈ resolvent φ p (P.step n) (U n)

/-- With the uniform partition and `p = 2`, discrete solutions are `EVIPaper`'s schemes (up to
the initial condition `U 0 ∈ dom φ` that `IsMMScheme` adds). -/
theorem isDiscreteSolution_uniform_two {φ : X → EReal} {τ : ℝ} (hτ : 0 < τ) {U : ℕ → X} :
    IsDiscreteSolution φ 2 (Partition.uniform τ hτ) U ↔ ∀ n, IsMMStep φ τ (U n) (U (n + 1)) := by
  simp [IsDiscreteSolution, Partition.uniform, resolvent_two]

end Scheme

/-! ### The weak topology `σ` and Assumptions 2.1a–c -/

section Assumptions

variable {X : Type*} [MetricSpace X]

/-- **A topology compatible with the distance** (AGS Section 2.1, (2.1.1)): Hausdorff, weaker than
the metric topology, and `d` is sequentially `σ`-lower semicontinuous. -/
structure IsCompatibleTopology (σ : TopologicalSpace X) : Prop where
  t2 : @T2Space X σ
  /-- The metric topology is finer than `σ`. (The metric topology is written out: inside this
  structure `inferInstance` would find `σ` itself.) -/
  le : (PseudoMetricSpace.toUniformSpace (α := X)).toTopologicalSpace ≤ σ
  edist_le_liminf : ∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄, Tendsto u atTop (@nhds X σ x) →
    Tendsto v atTop (@nhds X σ y) → edist x y ≤ liminf (fun n => edist (u n) (v n)) atTop

/-- The metric topology is compatible with the distance (AGS Remark 2.1.1). -/
theorem isCompatibleTopology_self : IsCompatibleTopology (X := X) inferInstance where
  t2 := inferInstance
  le := le_rfl
  edist_le_liminf _ _ x y hu hv :=
    ((continuous_edist.tendsto (x, y)).comp (hu.prodMk_nhds hv)).liminf_eq.ge

/-- A sequence `u` is `d`-bounded: `sup_{n,m} d(u_n, u_m) < ∞`. -/
def SeqBounded (u : ℕ → X) : Prop := ∃ R : ℝ, ∀ n m, dist (u n) (u m) ≤ R

/-- **Assumption 2.1a** (AGS (2.1.2a)): `φ` is sequentially `σ`-lower semicontinuous on
`d`-bounded sets. -/
def SeqLSCOnBounded (σ : TopologicalSpace X) (φ : X → EReal) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, SeqBounded u → Tendsto u atTop (@nhds X σ x) →
    φ x ≤ liminf (fun n => φ (u n)) atTop

/-- **Assumption 2.1b** (AGS (2.1.2b)): some Moreau–Yosida value is finite from below. -/
def IsCoercive (φ : X → EReal) (p : ℝ) : Prop :=
  ∃ τ > 0, ∃ u, ⊥ < moreauYosidaP φ p τ u

/-- **Assumption 2.1c** (AGS (2.1.2c)): `d`-bounded sequences with bounded energy have
`σ`-convergent subsequences. -/
def SeqCompactBoundedSublevels (σ : TopologicalSpace X) (φ : X → EReal) : Prop :=
  ∀ ⦃u : ℕ → X⦄, SeqBounded u → (∃ c : ℝ, ∀ n, φ (u n) ≤ c) →
    ∃ x, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (@nhds X σ x)

/-- **`τ*(φ)`** (AGS (2.2.2)): the supremum of the `τ > 0` for which `φ_τ(u) > -∞` for some `u`,
in `[0, ∞]`. -/
noncomputable def tauStar (φ : X → EReal) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (τ : ℝ) (_ : 0 < τ) (_ : ∃ u, ⊥ < moreauYosidaP φ p τ u), ENNReal.ofReal τ

/-- **The relaxed slope** `|∂⁻φ|` (AGS (2.3.1)): the infimum of `liminf |∂φ|(u_n)` over sequences
`u_n → u` in `σ` along which distance to `u` and energy stay bounded. -/
noncomputable def relaxedSlope (σ : TopologicalSpace X) (φ : X → EReal) (u : X) : EReal :=
  ⨅ (v : ℕ → X) (_ : Tendsto v atTop (@nhds X σ u))
    (_ : ∃ C : ℝ, ∀ n, dist (v n) u ≤ C ∧ φ (v n) ≤ C), liminf (fun n => metricSlope φ (v n)) atTop

/-- `|∂⁻φ| ≤ |∂φ|` (the constant sequence). -/
theorem relaxedSlope_le_metricSlope (σ : TopologicalSpace X) (φ : X → EReal) {u : X}
    (hnb : φ u ≠ ⊥) : relaxedSlope σ φ u ≤ metricSlope φ u := by
  by_cases hu : u ∈ dom φ
  swap
  · simp [metricSlope, hu]
  have hC : ∃ C : ℝ, ∀ _ : ℕ, dist u u ≤ C ∧ φ u ≤ C := by
    refine ⟨max 0 (φ u).toReal, fun _ => ⟨by simp, ?_⟩⟩
    rw [← EReal.coe_toReal (mem_dom.1 hu).ne hnb]
    exact EReal.coe_le_coe_iff.2 (le_max_right _ _)
  calc relaxedSlope σ φ u ≤ liminf (fun _ : ℕ => metricSlope φ u) atTop :=
        iInf₂_le_of_le (fun _ => u) (letI := σ; tendsto_const_nhds) (iInf_le _ hC)
    _ = metricSlope φ u := liminf_const _

/-! ### Minimizing movements -/

/-- **Generalized minimizing movement** (AGS Definition 2.0.6, (2.0.11)): `u ∈ GMM(Φ; u₀)`.
There are partitions `P k` with mesh `→ 0` and discrete solutions `U k` such that
`φ(U_k^0) → φ(u₀)`, `d(U_k^0, u₀)` stays bounded, and `U_{τ_k}(t) → u(t)` in `σ` for all `t ≥ 0`. -/
def IsGMM (σ : TopologicalSpace X) (φ : X → EReal) (p : ℝ) (u₀ : X) (u : ℝ → X) : Prop :=
  ∃ (P : ℕ → Partition) (U : ℕ → ℕ → X),
    Tendsto (fun k => (P k).mesh) atTop (𝓝 0) ∧ (∀ k, IsDiscreteSolution φ p (P k) (U k)) ∧
    Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀)) ∧
    (∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C) ∧
    ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t))

/-- **Minimizing movement** (AGS Definition 2.0.6, (2.0.10)): `u ∈ MM(Φ; u₀)`. Every partition of
small mesh carries a discrete solution `U P` such that, along every sequence of partitions with
mesh `→ 0`, `φ(U^0) → φ(u₀)` and `U_τ(t) → u(t)` in `σ`; and `d(U^0, u₀)` stays bounded. -/
def IsMM (σ : TopologicalSpace X) (φ : X → EReal) (p : ℝ) (u₀ : X) (u : ℝ → X) : Prop :=
  ∃ δ > 0, ∃ U : Partition → ℕ → X,
    (∀ P : Partition, P.mesh < δ → IsDiscreteSolution φ p P (U P)) ∧
    (∃ C : ℝ, ∀ P : Partition, P.mesh < δ → dist (U P 0) u₀ ≤ C) ∧
    ∀ Ps : ℕ → Partition, Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
      Tendsto (fun k => φ (U (Ps k) 0)) atTop (𝓝 (φ u₀)) ∧
      ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (U (Ps k)) t) atTop (@nhds X σ (u t))

/-- Every minimizing movement is a generalized minimizing movement. -/
theorem IsMM.isGMM {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ} {u₀ : X} {u : ℝ → X}
    (h : IsMM σ φ p u₀ u) : IsGMM σ φ p u₀ u := by
  obtain ⟨δ, hδ, U, hU, ⟨C, hC⟩, hlim⟩ := h
  -- uniform partitions with steps `δ / (k + 2)`
  have hpos : ∀ k : ℕ, 0 < δ / (k + 2) := fun k => div_pos hδ (by positivity)
  set Ps : ℕ → Partition := fun k => Partition.uniform _ (hpos k) with hPs
  have hmesh : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) := by
    simp only [hPs, Partition.uniform_mesh]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsmall : ∀ k, (Ps k).mesh < δ := fun k => by
    simp only [hPs, Partition.uniform_mesh]
    exact div_lt_self hδ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  obtain ⟨h1, h2⟩ := hlim Ps hmesh
  exact ⟨Ps, fun k => U (Ps k), hmesh, fun k => hU _ (hsmall k), h1,
    ⟨C, fun k => hC _ (hsmall k)⟩, h2⟩

end Assumptions

end GradientFlows
