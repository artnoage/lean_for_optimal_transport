module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity

/-!
# Section 2.4: EVI solutions and minimizing movements — definitions

Paper: `sec-prelim.tex`, Section `prelim:ss-EVI`: Definition `prelim:EVI`, the integral
form `prelim:eq-intEVI` of Proposition `prelim:EVIprop`, Definition `prelim:MM`.

## Representation (design decisions, used by all later sections)

* Functionals are `φ : X → EReal` on a `PseudoMetricSpace X`, as in `Sec2/Convexity.lean`;
  "proper and lower semicontinuous" is the structure `IsProperLSC φ`.
* A curve is a total function `u : ℝ → X`; only its values on `(0,∞)` (or `[0,∞)`) matter.
* **EVI is defined in the integral form `prelim:eq-intEVI`.**  `EVIInequality φ lam u w s t`
  is the inequality for one observer `w` and one pair of times; it contains only real
  numbers (`(φ ·).toReal`, an interval integral).  `IsEVISolutionOn φ lam W u` asks it for
  all observers in a set `W` and all `0 < s < t`, together with `u t ∈ dom φ`, continuity
  on `(0,∞)` and local integrability of `t ↦ φ (u t)`.  `IsEVISolution φ lam u` is the case
  `W = dom φ`.  The set of observers is a parameter because Sections 6–8 test with
  restricted observers (truncated measures, sublevels).
* The differential form `prelim:eq-EVI` with the upper right Dini derivative is recorded as
  `IsEVISolutionDini`.  The equivalence of the two forms is \cite[Thm. 3.3]{MuS20}; it is
  proved for the continuous, domain-valued curves above in `Sec2/MS/Energy.lean`
  and `Sec2/MS/DiniToIntegral.lean` under lower semicontinuity and `NeverBot φ` (codex).
* Minimizing movements: `mmFunctional φ τ U V = φ V + d²(U,V)/(2τ)`,
  `IsMMStep φ τ U V` (`V` is a minimiser), `IsMMScheme φ τ U` for a sequence `U : ℕ → X`.
  The Moreau–Yosida envelope `moreauYosida φ σ x` is the infimum of `mmFunctional φ σ x`
  in `EReal` for nonzero `σ`; at `σ = 0` it is defined to equal `φ x`.
* `metricSlope φ x : EReal` is the `limsup` of Definition `prelim:MM`; meaningful for
  `x ∈ dom φ`.

## Proved here (elementary)

* `IsEVISolutionOn.mono_lam` : a solution satisfies EVI with every smaller constant
  (last sentence of Proposition `prelim:EVIprop`)
* `IsMMStep.energy_le`, `IsMMStep.dist_sq_le` : the one-step energy inequality
  `d²(U, V) ≤ 2τ (φ U - φ V)` from minimality
* `IsMMScheme.dist_sq_le_init` : `d²(Uⁿ, Uⁿ⁺¹) ≤ 2τ (φ U⁰ - φ Uⁿ⁺¹)` (the inequality used
  after Theorem `prelim:MS-error`), `IsMMScheme.sum_dist_sq_le` (telescoped form)
* `IsMMStep.moreauYosida_eq`, `moreauYosida_le`
* Lemma `prelim:envelope`: `prelim_envelope_lower` (finiteness), `moreauYosida_antitone`,
  `prelim_envelope_tendsto` (convergence to `φ(x)` as `σ ↓ 0`)

The theorems of Muratori–Savaré used downstream are proved in `Sec2/MS/` and
connected to the later interface names in `Sec5/MSDischarge.lean`.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

/-- The standing assumption of Section `prelim:ss-EVI`: `φ : X → (-∞, +∞]` is proper and
lower semicontinuous. -/
structure IsProperLSC (φ : X → EReal) : Prop where
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `dom φ ≠ ∅`. -/
  dom_nonempty : (dom φ).Nonempty
  /-- Lower semicontinuity. -/
  lsc : LowerSemicontinuous φ

/-! ### Evolution variational inequalities -/

/-- **The integrated inequality `prelim:eq-intEVI`** for the curve `u`, the observer `w` and
the times `s, t`:
`½ d²(u t, w) - ½ d²(u s, w) + ∫_s^t [φ(u r) + (λ/2) d²(u r, w)] dr ≤ (t - s) φ(w)`.
This is a real-valued formula; its EVI interpretation requires finite energies at the
observer and along the curve. `IsEVISolutionOn` supplies membership in `dom φ` and the
proper-energy results also assume `NeverBot φ`. No claim is made here about infinite
observers by interpreting `EReal.toReal ⊤` as an energy. -/
def EVIInequality (φ : X → EReal) (lam : ℝ) (u : ℝ → X) (w : X) (s t : ℝ) : Prop :=
  1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
    ≤ (t - s) * (φ w).toReal

/-- **`EVI_λ` solution with observers in `W`**, in the integral form `prelim:eq-intEVI`:
a continuous curve `u : (0,∞) → dom φ` with `t ↦ φ (u t)` locally integrable, satisfying
`EVIInequality` for all observers `w ∈ W ⊆ dom φ` and all `0 < s < t`.
The paper's exclusion of `-∞` is the separate hypothesis `NeverBot φ`. -/
structure IsEVISolutionOn (φ : X → EReal) (lam : ℝ) (W : Set X) (u : ℝ → X) : Prop where
  /-- The curve takes values in `dom φ`. -/
  mem_dom : ∀ t : ℝ, 0 < t → u t ∈ dom φ
  /-- The curve is continuous on `(0,∞)`. -/
  continuousOn : ContinuousOn u (Ioi (0 : ℝ))
  /-- `t ↦ φ (u t)` is locally integrable on `(0,∞)`. -/
  intervalIntegrable : ∀ s t : ℝ, 0 < s → s ≤ t →
    IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t
  /-- The integrated evolution variational inequality. -/
  evi : ∀ w ∈ W, ∀ s t : ℝ, 0 < s → s < t → EVIInequality φ lam u w s t
  /-- The real-valued observer energy is used only at finite-above energy points.
  Under the standing `NeverBot φ` assumption these are exactly finite energies. -/
  observer_mem_dom : W ⊆ dom φ

/-- **Definition `prelim:EVI`** (integral form, Proposition `prelim:EVIprop`): an `EVI_λ`
solution, with all points of `dom φ` as observers. -/
abbrev IsEVISolution (φ : X → EReal) (lam : ℝ) (u : ℝ → X) : Prop :=
  IsEVISolutionOn φ lam (dom φ) u

/-- The curve `u` starts at `u₀`: `u t → u₀` as `t ↓ 0`. -/
def StartsAt (u : ℝ → X) (u₀ : X) : Prop := Tendsto u (𝓝[>] 0) (𝓝 u₀)

/-- **EVI flow** (Definition `prelim:EVI`, last sentence) on a set `D`: a semigroup of
continuous maps `S t : D → D`, `t ≥ 0`, whose trajectories are `EVI_λ` solutions starting at
their initial points. -/
structure IsEVIFlow (φ : X → EReal) (lam : ℝ) (D : Set X) (S : ℝ → X → X) : Prop where
  /-- `S t` maps `D` into `D`. -/
  mapsTo : ∀ t : ℝ, 0 ≤ t → MapsTo (S t) D D
  /-- `S 0 = id`. -/
  map_zero : ∀ x ∈ D, S 0 x = x
  /-- Semigroup property. -/
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ D, S (s + t) x = S s (S t x)
  /-- Each `S t` is continuous on `D`. -/
  continuousOn : ∀ t : ℝ, 0 ≤ t → ContinuousOn (S t) D
  /-- Trajectories are `EVI_λ` solutions. -/
  solution : ∀ x ∈ D, IsEVISolution φ lam (fun t : ℝ => S t x)
  /-- Trajectories start at their initial point. -/
  startsAt : ∀ x ∈ D, StartsAt (fun t : ℝ => S t x) x

/-- The upper right Dini derivative `d⁺/dt f (t) = limsup_{h↓0} (f(t+h) - f(t))/h`, as an
extended real. -/
noncomputable def upperRightDini (f : ℝ → ℝ) (t : ℝ) : EReal :=
  Filter.limsup (fun h : ℝ => (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[>] 0)

/-- **Definition `prelim:EVI`, differential form `prelim:eq-EVI`**:
`½ d⁺/dt d²(u t, w) + (λ/2) d²(u t, w) ≤ φ(w) - φ(u t)` for all `w ∈ dom φ`, `t > 0`.
Under lower semicontinuity and `NeverBot φ`, `Sec2/MS/Energy.lean` proves the integral-to-Dini
implication and `Sec2/MS/DiniToIntegral.lean` proves the converse (codex). -/
structure IsEVISolutionDini (φ : X → EReal) (lam : ℝ) (u : ℝ → X) : Prop where
  /-- The curve takes values in `dom φ`. -/
  mem_dom : ∀ t : ℝ, 0 < t → u t ∈ dom φ
  /-- The curve is continuous on `(0,∞)`. -/
  continuousOn : ContinuousOn u (Ioi (0 : ℝ))
  /-- The differential evolution variational inequality. -/
  evi : ∀ w ∈ dom φ, ∀ t : ℝ, 0 < t →
    ((1 / 2 : ℝ) : EReal) * upperRightDini (fun r : ℝ => dist (u r) w ^ 2) t
        + ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal)
      ≤ (((φ w).toReal - (φ (u t)).toReal : ℝ) : EReal)

namespace IsEVISolutionOn

variable {φ : X → EReal} {lam lam' : ℝ} {W W' : Set X} {u : ℝ → X}

/-- Fewer observers. -/
theorem mono_set (h : IsEVISolutionOn φ lam W u) (hW : W' ⊆ W) :
    IsEVISolutionOn φ lam W' u :=
  ⟨h.mem_dom, h.continuousOn, h.intervalIntegrable, fun w hw => h.evi w (hW hw),
    hW.trans h.observer_mem_dom⟩

/-- For a solution, `r ↦ φ(u r) + (c/2) d²(u r, w)` is integrable on `[s,t] ⊂ (0,∞)`. -/
theorem intervalIntegrable_integrand (h : IsEVISolutionOn φ lam W u) (c : ℝ) (w : X)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal + c / 2 * dist (u r) w ^ 2)
      volume s t := by
  have hsub : uIcc s t ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hst]
    exact fun r hr => lt_of_lt_of_le hs hr.1
  have hd : ContinuousOn (fun r : ℝ => dist (u r) w) (uIcc s t) :=
    fun r hr => Filter.Tendsto.dist ((h.continuousOn.mono hsub) r hr) tendsto_const_nhds
  have hcont : ContinuousOn (fun r : ℝ => dist (u r) w ^ 2) (uIcc s t) := hd.pow 2
  exact (h.intervalIntegrable s t hs hst).add
    (continuousOn_const.mul hcont).intervalIntegrable

/-- **Proposition `prelim:EVIprop`, last sentence**: a solution also satisfies EVI with
every smaller constant. -/
theorem mono_lam (h : IsEVISolutionOn φ lam W u) (hle : lam' ≤ lam) :
    IsEVISolutionOn φ lam' W u := by
  refine ⟨h.mem_dom, h.continuousOn, h.intervalIntegrable, ?_, h.observer_mem_dom⟩
  intro w hw s t hs hst
  have key := h.evi w hw s t hs hst
  unfold EVIInequality at key ⊢
  have hmono : ∫ r in s..t, ((φ (u r)).toReal + lam' / 2 * dist (u r) w ^ 2)
      ≤ ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
    refine intervalIntegral.integral_mono_on hst.le
      (h.intervalIntegrable_integrand lam' w hs hst.le)
      (h.intervalIntegrable_integrand lam w hs hst.le) ?_
    intro r _
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg (dist (u r) w))
    linarith
  linarith

end IsEVISolutionOn

/-! ### Minimizing movements -/

section MM

variable {φ : X → EReal} {τ : ℝ} {U V : X}

/-- The functional minimised in one step of the scheme `prelim:eq-MM`:
`V ↦ φ(V) + d²(U,V)/(2τ)`. -/
noncomputable def mmFunctional (φ : X → EReal) (τ : ℝ) (U V : X) : EReal :=
  φ V + ((dist U V ^ 2 / (2 * τ) : ℝ) : EReal)

theorem mmFunctional_self (φ : X → EReal) (τ : ℝ) (U : X) : mmFunctional φ τ U U = φ U := by
  simp [mmFunctional]

/-- **One exact step of the scheme `prelim:eq-MM`**: `V ∈ argmin_W {d²(U,W)/(2τ) + φ(W)}`. -/
def IsMMStep (φ : X → EReal) (τ : ℝ) (U V : X) : Prop :=
  ∀ W : X, mmFunctional φ τ U V ≤ mmFunctional φ τ U W

/-- **Definition `prelim:MM`**: an exact minimizing movement scheme with step `τ`:
`U⁰ ∈ dom φ` and each `Uⁿ⁺¹` is an exact step from `Uⁿ`. -/
structure IsMMScheme (φ : X → EReal) (τ : ℝ) (U : ℕ → X) : Prop where
  /-- `U⁰ ∈ dom φ`. -/
  init_mem_dom : U 0 ∈ dom φ
  /-- Each node is a minimiser. -/
  step : ∀ n : ℕ, IsMMStep φ τ (U n) (U (n + 1))

/-- The piecewise constant interpolant `Ū_τ(t) = U^{⌈t/τ⌉}`. -/
noncomputable def piecewiseConstant (τ : ℝ) (U : ℕ → X) (t : ℝ) : X := U ⌈t / τ⌉₊

omit [PseudoMetricSpace X] in
theorem piecewiseConstant_node (hτ : 0 < τ) (U : ℕ → X) (n : ℕ) :
    piecewiseConstant τ U (n * τ) = U n := by
  unfold piecewiseConstant
  rw [mul_div_assoc, div_self hτ.ne', mul_one, Nat.ceil_natCast]

/-- `u` interpolates consecutive nodes of `U` by geodesics (the interpolant `u^τ` of
Definition `prelim:MM`): on `[nτ, (n+1)τ]` it runs along a geodesic from `Uⁿ` to `Uⁿ⁺¹`. -/
def IsGeodesicInterpolant (τ : ℝ) (U : ℕ → X) (u : ℝ → X) : Prop :=
  ∀ n : ℕ, ∃ γ : ℝ → X, IsGeodesicBetween γ (U n) (U (n + 1)) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, u ((n + θ) * τ) = γ θ

/-- **The Moreau–Yosida envelope** `φ_σ(x) = inf_y {φ(y) + d²(x,y)/(2σ)}` of Definition
`prelim:MM`, as an extended real for `σ > 0`, extended by `φ₀ = φ`.
The raw real quotient at `σ = 0` must not define the envelope there. -/
noncomputable def moreauYosida (φ : X → EReal) (σ : ℝ) (x : X) : EReal :=
  if σ = 0 then φ x else ⨅ y : X, mmFunctional φ σ x y

@[simp] theorem moreauYosida_zero (φ : X → EReal) (x : X) :
    moreauYosida φ 0 x = φ x := by simp [moreauYosida]

theorem moreauYosida_of_ne_zero (φ : X → EReal) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    moreauYosida φ σ x = ⨅ y : X, mmFunctional φ σ x y := by simp [moreauYosida, hσ]

/-- A zero-distance strict energy drop contributes infinite slope in a pseudometric space. -/
noncomputable def slopeQuotient (φ : X → EReal) (x y : X) : EReal :=
  if dist x y = 0 then (if φ y < φ x then ⊤ else 0)
  else max (φ x - φ y) 0 / ((dist x y : ℝ) : EReal)

/-- **The metric slope** `|∂φ|(x) = limsup_{y→x} (φ(x) - φ(y))⁺ / d(x,y)` of Definition
`prelim:MM`, as an extended real in `[0, +∞]`. Outside `dom φ` its value is `+∞`.
On a metric space the quotient is the usual one; the definition also detects
zero-distance strict energy drops in a pseudometric space. -/
noncomputable def metricSlope (φ : X → EReal) (x : X) : EReal := by
  classical
  exact if x ∈ dom φ then max 0 (Filter.limsup (slopeQuotient φ x) (𝓝[≠] x)) else ⊤

theorem metricSlope_nonneg (φ : X → EReal) (x : X) : 0 ≤ metricSlope φ x := by
  unfold metricSlope
  split_ifs
  · exact le_max_left _ _
  · exact le_top

theorem metricSlope_of_not_mem_dom (φ : X → EReal) {x : X} (hx : x ∉ dom φ) :
    metricSlope φ x = ⊤ := by simp [metricSlope, hx]

theorem mem_dom_of_metricSlope_lt_top {φ : X → EReal} {x : X}
    (h : metricSlope φ x < ⊤) : x ∈ dom φ := by
  by_contra hx
  rw [metricSlope_of_not_mem_dom φ hx] at h
  exact (lt_irrefl _) h

theorem metricSlope_eq_of_mem_dom {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {x : Y}
    (hx : x ∈ dom φ) : metricSlope φ x =
      max 0 (Filter.limsup
        (fun y : Y => max (φ x - φ y) 0 / ((dist x y : ℝ) : EReal)) (𝓝[≠] x)) := by
  simp only [metricSlope, hx, ite_true]
  congr 1
  apply Filter.limsup_congr
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : dist x y ≠ 0 := dist_ne_zero.mpr (Ne.symm hy)
  simp [slopeQuotient, hne]

theorem moreauYosida_le_mmFunctional (φ : X → EReal) (σ : ℝ) (x y : X) (hσ : σ ≠ 0) :
    moreauYosida φ σ x ≤ mmFunctional φ σ x y := by
  rw [moreauYosida_of_ne_zero φ hσ]
  exact iInf_le (fun y : X => mmFunctional φ σ x y) y

/-- `φ_σ ≤ φ`. -/
theorem moreauYosida_le (φ : X → EReal) (σ : ℝ) (x : X) : moreauYosida φ σ x ≤ φ x := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · exact (moreauYosida_le_mmFunctional φ σ x x hσ).trans_eq (mmFunctional_self φ σ x)

/-- The envelope is non-increasing in `σ` (Step 2 of Lemma `prelim:envelope`). -/
theorem moreauYosida_antitone (φ : X → EReal) (x : X) {σ σ' : ℝ} (hσ : 0 < σ) (h : σ ≤ σ') :
    moreauYosida φ σ' x ≤ moreauYosida φ σ x := by
  rw [moreauYosida_of_ne_zero φ hσ.ne']
  refine le_iInf fun y => (moreauYosida_le_mmFunctional φ σ' x y (ne_of_gt (hσ.trans_le h))).trans ?_
  unfold mmFunctional
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- **Lemma `prelim:envelope`, Step 1.**  If `φ(y) ≥ -a - b d²(x,y)` for all `y`, `b ≥ 0`,
then `φ_σ(x) ≥ -a` for `0 < σ` with `2bσ ≤ 1`; in particular the envelope is finite. -/
theorem prelim_envelope_lower {φ : X → EReal} {x : X} {a b σ : ℝ}
    (hq : ∀ y : X, ((-a - b * dist x y ^ 2 : ℝ) : EReal) ≤ φ y) (hσ : 0 < σ)
    (hσb : 2 * b * σ ≤ 1) : ((-a : ℝ) : EReal) ≤ moreauYosida φ σ x := by
  rw [moreauYosida_of_ne_zero φ hσ.ne']
  refine le_iInf fun y => ?_
  unfold mmFunctional
  refine le_trans ?_ (add_le_add (hq y) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h2 : b * dist x y ^ 2 ≤ dist x y ^ 2 / (2 * σ) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hσb (sq_nonneg (dist x y))
    linarith
  linarith

/-- **Lemma `prelim:envelope`, convergence.**  Let `φ` be lower semicontinuous, finite at
`x`, with the quadratic lower bound `φ(y) ≥ -a - b d²(x,y)`, `b ≥ 0`.  Then
`φ_σ(x) → φ(x)` as `σ ↓ 0` (and it increases, by `moreauYosida_antitone`). -/
theorem prelim_envelope_tendsto {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {x : X}
    {a b : ℝ} (hb : 0 ≤ b) (hq : ∀ y : X, ((-a - b * dist x y ^ 2 : ℝ) : EReal) ≤ φ y) :
    Tendsto (fun σ : ℝ => moreauYosida φ σ x) (𝓝[>] 0) (𝓝 (φ x)) := by
  rw [tendsto_order]
  constructor
  · intro c' hc'
    obtain ⟨m, hm1, hm2⟩ := exists_between hc'
    lift m to ℝ using ⟨ne_top_of_lt hm2, (lt_of_le_of_lt bot_le hm1).ne'⟩
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (hlsc x m hm2)
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |m + a| + 1 := ⟨_, rfl⟩
    have hK0 : 0 < K := by rw [hK]; positivity
    have hKm : m + a ≤ K := by rw [hK]; linarith [le_abs_self (m + a)]
    have hσ0 : 0 < min (1 / (4 * b + 1)) (r ^ 2 / (4 * K)) := lt_min (by positivity) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hσ0] with σ hσ
    have hσpos : 0 < σ := hσ.1
    rw [moreauYosida_of_ne_zero φ hσpos.ne']
    have h1 : 4 * b * σ ≤ 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * b + 1)).1
        (lt_of_lt_of_le hσ.2 (min_le_left _ _))
      linarith
    have h2 : 4 * K * σ ≤ r ^ 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K)).1
        (lt_of_lt_of_le hσ.2 (min_le_right _ _))
      linarith
    refine lt_of_lt_of_le hm1 (le_iInf fun y => ?_)
    unfold mmFunctional
    by_cases hy : dist y x < r
    · exact (H hy).le.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
    · have hfar : r ≤ dist x y := by rw [dist_comm]; exact not_lt.1 hy
      refine le_trans ?_ (add_le_add (hq y) le_rfl)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hD : r ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ hr.le hfar 2
      have hD0 : 0 ≤ dist x y ^ 2 := sq_nonneg _
      have e : dist x y ^ 2 / (2 * σ) * (2 * σ) = dist x y ^ 2 := by field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 hD0
      have h4 := mul_le_mul_of_nonneg_left hKm (by positivity : (0 : ℝ) ≤ 2 * σ)
      have h5 : (m + a + b * dist x y ^ 2) * (2 * σ) ≤ dist x y ^ 2 / (2 * σ) * (2 * σ) := by
        rw [e]
        nlinarith
      have h6 := le_of_mul_le_mul_right h5 (by positivity : (0 : ℝ) < 2 * σ)
      linarith
  · intro c' hc'
    filter_upwards [self_mem_nhdsWithin] with σ _
    exact lt_of_le_of_lt (moreauYosida_le φ σ x) hc'

namespace IsMMStep

/-- The value of the step functional at a minimiser is the Moreau–Yosida envelope. -/
theorem moreauYosida_eq (h : IsMMStep φ τ U V) (hτ : τ ≠ 0) :
    moreauYosida φ τ U = mmFunctional φ τ U V := by
  rw [moreauYosida_of_ne_zero φ hτ]
  exact le_antisymm (iInf_le _ V) (le_iInf h)

/-- Comparison with the competitor `W = U`. -/
theorem le_self (h : IsMMStep φ τ U V) : mmFunctional φ τ U V ≤ φ U :=
  (h U).trans_eq (mmFunctional_self φ τ U)

/-- The energy does not increase in a step. -/
theorem energy_le (h : IsMMStep φ τ U V) (hτ : 0 < τ) : φ V ≤ φ U := by
  refine le_trans ?_ h.le_self
  unfold mmFunctional
  exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))

/-- A step from a point of `dom φ` lands in `dom φ`. -/
theorem mem_dom (h : IsMMStep φ τ U V) (hτ : 0 < τ) (hU : U ∈ dom φ) : V ∈ dom φ :=
  lt_of_le_of_lt (h.energy_le hτ) hU

/-- **The one-step energy inequality from minimality**:
`d²(U, V) ≤ 2τ (φ(U) - φ(V))`. -/
theorem dist_sq_le (h : IsMMStep φ τ U V) (hτ : 0 < τ) (hU : U ∈ dom φ)
    (hVbot : φ V ≠ ⊥) : dist U V ^ 2 ≤ 2 * τ * ((φ U).toReal - (φ V).toReal) := by
  have hV : φ V ≠ ⊤ := ne_of_lt (h.mem_dom hτ hU)
  have hUbot : φ U ≠ ⊥ := by
    intro hb
    have hle := h.energy_le hτ
    rw [hb] at hle
    exact hVbot (le_bot_iff.1 hle)
  have hle := h.le_self
  unfold mmFunctional at hle
  rw [← EReal.coe_toReal hV hVbot, ← EReal.coe_toReal (ne_of_lt hU) hUbot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have h2 : dist U V ^ 2 / (2 * τ) ≤ (φ U).toReal - (φ V).toReal := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

end IsMMStep

namespace IsMMScheme

variable {U : ℕ → X}

/-- All nodes lie in `dom φ`. -/
theorem mem_dom (h : IsMMScheme φ τ U) (hτ : 0 < τ) (n : ℕ) : U n ∈ dom φ := by
  induction n with
  | zero => exact h.init_mem_dom
  | succ n ih => exact (h.step n).mem_dom hτ ih

/-- The energy is non-increasing along the scheme. -/
theorem energy_antitone (h : IsMMScheme φ τ U) (hτ : 0 < τ) :
    Antitone (fun n : ℕ => φ (U n)) :=
  antitone_nat_of_succ_le (fun n => (h.step n).energy_le hτ)

theorem energy_le_init (h : IsMMScheme φ τ U) (hτ : 0 < τ) (n : ℕ) : φ (U n) ≤ φ (U 0) :=
  h.energy_antitone hτ (Nat.zero_le n)

/-- **One-step energy inequality along the scheme**:
`d²(Uⁿ, Uⁿ⁺¹) ≤ 2τ (φ(Uⁿ) - φ(Uⁿ⁺¹))`. -/
theorem dist_sq_le (h : IsMMScheme φ τ U) (hτ : 0 < τ) (hbot : NeverBot φ) (n : ℕ) :
    dist (U n) (U (n + 1)) ^ 2
      ≤ 2 * τ * ((φ (U n)).toReal - (φ (U (n + 1))).toReal) :=
  (h.step n).dist_sq_le hτ (h.mem_dom hτ n) (hbot _)

/-- **The inequality quoted after Theorem `prelim:MS-error`**:
`d²(Uⁿ⁺¹, Uⁿ) ≤ 2τ (φ(U⁰) - φ(Uⁿ⁺¹))`. -/
theorem dist_sq_le_init (h : IsMMScheme φ τ U) (hτ : 0 < τ) (hbot : NeverBot φ) (n : ℕ) :
    dist (U n) (U (n + 1)) ^ 2
      ≤ 2 * τ * ((φ (U 0)).toReal - (φ (U (n + 1))).toReal) := by
  have h1 := h.dist_sq_le hτ hbot n
  have h2 : (φ (U n)).toReal ≤ (φ (U 0)).toReal :=
    EReal.toReal_le_toReal (h.energy_le_init hτ n) (hbot _) (ne_of_lt h.init_mem_dom)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * τ)
  linarith

/-- Telescoped energy inequality: `∑_{n<N} d²(Uⁿ, Uⁿ⁺¹) ≤ 2τ (φ(U⁰) - φ(U^N))`. -/
theorem sum_dist_sq_le (h : IsMMScheme φ τ U) (hτ : 0 < τ) (hbot : NeverBot φ) (N : ℕ) :
    ∑ n ∈ Finset.range N, dist (U n) (U (n + 1)) ^ 2
      ≤ 2 * τ * ((φ (U 0)).toReal - (φ (U N)).toReal) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have := h.dist_sq_le hτ hbot N
    linarith

end IsMMScheme

end MM

/-! ### The exponential form `prelim:eq-expEVI` of Proposition `prelim:EVIprop`

Added with the Section 6 layer (the paper's Section 2 states it; Lemma `hk:comparison` is
its first user).  `expWeight lam h` is `M_λ(h) = ∫_0^h e^{-λr} dr`, and
`ExpEVIInequality φ lam u w s t` is the inequality `prelim:eq-expEVI`.  The inequality is
**proved** from the integrated form `prelim:eq-intEVI` and monotonicity of the energy along
the curve (`expEVI_of_evi`: integrating factor, as the paper indicates after the
proposition); monotonicity of the energy itself is \cite[Thm. 3.5]{MuS20} and is not
proved in this development. -/

section ExpEVI

/-- `M_λ(h) = ∫_0^h e^{-λ r} dr` (Proposition `prelim:EVIprop`). -/
noncomputable def expWeight (lam h : ℝ) : ℝ := ∫ r in (0 : ℝ)..h, Real.exp (-lam * r)

theorem expWeight_zero (lam : ℝ) : expWeight lam 0 = 0 := by simp [expWeight]

theorem expWeight_nonneg (lam : ℝ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ expWeight lam h :=
  intervalIntegral.integral_nonneg hh fun _ _ => (Real.exp_pos _).le

theorem expWeight_pos (lam : ℝ) {h : ℝ} (hh : 0 < h) : 0 < expWeight lam h :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ => Real.exp_pos _) hh

/-- `e^{-λh} = 1 - λ M_λ(h)`. -/
theorem exp_eq_one_sub_mul_expWeight (lam h : ℝ) :
    Real.exp (-lam * h) = 1 - lam * expWeight lam h := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun r : ℝ => Real.exp (-lam * r)) (-lam * Real.exp (-lam * x)) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul (-lam)).exp
    have e : Real.exp (-lam * x) * (-lam * 1) = -lam * Real.exp (-lam * x) := by ring
    rw [e] at h1
    exact h1
  have hint : IntervalIntegrable (fun x : ℝ => -lam * Real.exp (-lam * x)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at key
  simp only [mul_zero, Real.exp_zero] at key
  unfold expWeight
  linarith

/-- `M_λ' (x) = e^{-λx}`. -/
theorem hasDerivAt_expWeight (lam x : ℝ) :
    HasDerivAt (expWeight lam) (Real.exp (-lam * x)) x := by
  have hc : Continuous fun r : ℝ => Real.exp (-lam * r) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem continuous_expWeight (lam : ℝ) : Continuous (expWeight lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_expWeight lam x).continuousAt

/-- `M_λ(h) ≤ h e^{|λ| h}` for `h ≥ 0`. -/
theorem expWeight_le (lam : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    expWeight lam h ≤ h * Real.exp (|lam| * h) := by
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (C := Real.exp (|lam| * h)) (f := fun r : ℝ => Real.exp (-lam * r)) (by
      intro x hx
      rw [uIoc_of_le hh] at hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h1 : -lam * x ≤ |lam| * x := by
        have := neg_le_abs lam
        exact mul_le_mul_of_nonneg_right this hx.1.le
      have h2 : |lam| * x ≤ |lam| * h := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      linarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at key
  have h3 := le_abs_self (expWeight lam h)
  unfold expWeight at h3 ⊢
  linarith

/-- **The exponential inequality `prelim:eq-expEVI`** for the curve `u`, the observer `w` and
the times `s, t`:
`½ d²(u t, w) ≤ ½ e^{-λ(t-s)} d²(u s, w) + M_λ(t-s) [φ(w) - φ(u t)]`. -/
def ExpEVIInequality (φ : X → EReal) (lam : ℝ) (u : ℝ → X) (w : X) (s t : ℝ) : Prop :=
  1 / 2 * dist (u t) w ^ 2 ≤ 1 / 2 * Real.exp (-lam * (t - s)) * dist (u s) w ^ 2
      + expWeight lam (t - s) * ((φ w).toReal - (φ (u t)).toReal)

/-- **`prelim:eq-intEVI` and energy monotonicity imply `prelim:eq-expEVI`** (integrating
factor).  Let `u` be continuous on `[s,t]` with `r ↦ φ(u r)` integrable there, let
`φ(u t) ≤ φ(u r)` for `r ∈ [s,t]`, and let the integrated inequality hold for the observer
`w` on every subinterval `[a,b]` of `[s,t]`.  Then the exponential inequality holds on
`[s,t]`. -/
theorem expEVI_of_evi {φ : X → EReal} {lam : ℝ} {u : ℝ → X} {w : X} {s t : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn u (Icc s t))
    (hint : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume s t)
    (hmono : ∀ r ∈ Icc s t, (φ (u t)).toReal ≤ (φ (u r)).toReal)
    (hevi : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → EVIInequality φ lam u w a b) :
    ExpEVIInequality φ lam u w s t := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun x => 1 / 2 * dist (u x) w ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (φ w).toReal - (φ (u t)).toReal := ⟨_, rfl⟩
  have hd : ContinuousOn (fun r : ℝ => dist (u r) w) (Icc s t) :=
    fun r hr => Filter.Tendsto.dist (hcont r hr) tendsto_const_nhds
  have hG : ContinuousOn G (Icc s t) := by
    rw [hGdef]
    exact continuousOn_const.mul (hd.pow 2)
  have hg : ContinuousOn (fun r : ℝ => c - lam * G r) (Icc s t) :=
    continuousOn_const.sub (continuousOn_const.mul hG)
  -- Step A: the increment of `G` is at most the integral of `c - λ G`
  have stepA : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t →
      G b - G a ≤ ∫ r in a..b, (c - lam * G r) := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc ha hb
    have hsubu : uIcc a b ⊆ uIcc s t := by
      rw [uIcc_of_le hab.le, uIcc_of_le hst]
      exact hsub
    have hφi : IntervalIntegrable (fun r : ℝ => (φ (u r)).toReal) volume a b :=
      hint.mono_set hsubu
    have hdi : IntervalIntegrable (fun r : ℝ => lam / 2 * dist (u r) w ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact continuousOn_const.mul ((hd.mono hsub).pow 2)
    have hsum : IntervalIntegrable
        (fun r : ℝ => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) volume a b := hφi.add hdi
    have hgi : IntervalIntegrable (fun r : ℝ => c - lam * G r) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact hg.mono hsub
    have key := hevi a b ha hab hb
    unfold EVIInequality at key
    have hfi : IntervalIntegrable (fun r : ℝ => (φ w).toReal
        - ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)) volume a b :=
      (intervalIntegrable_const).sub hsum
    have h1 : ∫ r in a..b, ((φ w).toReal - ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2))
        ≤ ∫ r in a..b, (c - lam * G r) := by
      refine intervalIntegral.integral_mono_on hab.le hfi hgi ?_
      intro r hr
      have h2 := hmono r (hsub hr)
      rw [hc, hGdef]
      show (φ w).toReal - ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
        ≤ (φ w).toReal - (φ (u t)).toReal - lam * (1 / 2 * dist (u r) w ^ 2)
      linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const hsum,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have e : G b - G a = 1 / 2 * dist (u b) w ^ 2 - 1 / 2 * dist (u a) w ^ 2 := by rw [hGdef]
    linarith
  -- Step B: the Dini derivative of `G` is at most `c - λ G`
  have stepB : ∀ x ∈ Ico s t, ∀ r : ℝ, c - lam * G x < r →
      ∃ᶠ z in 𝓝[>] x, slope G x z < r := by
    intro x hx r hr
    refine Filter.Eventually.frequently ?_
    obtain ⟨r', hr1, hr2⟩ := exists_between hr
    have hxmem : x ∈ Icc s t := ⟨hx.1, hx.2.le⟩
    have hev : ∀ᶠ ρ in 𝓝[Icc s t] x, c - lam * G ρ < r' :=
      (hg x hxmem).eventually (gt_mem_nhds hr1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hmem : Ioo x (min (x + δ) t) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (lt_min (by linarith) hx.2)
    filter_upwards [hmem] with z hz
    have hzx : x < z := hz.1
    have hzδ : z < x + δ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    have hzt : z ≤ t := (lt_of_lt_of_le hz.2 (min_le_right _ _)).le
    have h1 := stepA x z hx.1 hzx hzt
    have hsub : Icc x z ⊆ Icc s t := Icc_subset_Icc hx.1 hzt
    have hgi : IntervalIntegrable (fun r : ℝ => c - lam * G r) volume x z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hzx.le]
      exact hg.mono hsub
    have h2 : ∫ ρ in x..z, (c - lam * G ρ) ≤ ∫ _ρ in x..z, r' := by
      refine intervalIntegral.integral_mono_on hzx.le hgi intervalIntegrable_const ?_
      intro ρ hρ
      have hρmem : ρ ∈ Metric.ball x δ ∩ Icc s t := by
        refine ⟨?_, hsub hρ⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hρ.1, hρ.2]
      exact (hball hρmem).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    rw [slope_def_field]
    have hpos : 0 < z - x := by linarith
    have h3 : (G z - G x) / (z - x) ≤ r' := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith
  -- Step C: comparison with the solution of `B' = c - λ B`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |lam| + 1 := ⟨_, rfl⟩
  have hLlam : 0 < L + lam := by
    rw [hL]
    linarith [neg_abs_le lam]
  have main : ∀ η : ℝ, 0 < η → G t ≤ Real.exp (-lam * (t - s)) * G s
      + c * expWeight lam (t - s) + η * Real.exp (L * (t - s)) := by
    intro η hη
    have hB' : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ => Real.exp (-lam * (x - s)) * G s + c * expWeight lam (x - s)
          + η * Real.exp (L * (x - s)))
        (Real.exp (-lam * (x - s)) * (-lam * 1) * G s + c * (Real.exp (-lam * (x - s)) * 1)
          + η * (Real.exp (L * (x - s)) * (L * 1))) x := by
      intro x
      have hsub1 : HasDerivAt (fun y : ℝ => y - s) 1 x := (hasDerivAt_id' x).sub_const s
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-lam * (y - s)))
          (Real.exp (-lam * (x - s)) * (-lam * 1)) x := (hsub1.const_mul (-lam)).exp
      have h2 : HasDerivAt (fun y : ℝ => expWeight lam (y - s))
          (Real.exp (-lam * (x - s)) * 1) x := by
        have h2' := HasDerivAt.comp x (hasDerivAt_expWeight lam (x - s)) hsub1
        exact h2'
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (L * (y - s)))
          (Real.exp (L * (x - s)) * (L * 1)) x := (hsub1.const_mul L).exp
      exact ((h1.mul_const (G s)).add (h2.const_mul c)).add (h3.const_mul η)
    have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := G)
      (f' := fun x => c - lam * G x) hG stepB
      (B := fun x : ℝ => Real.exp (-lam * (x - s)) * G s + c * expWeight lam (x - s)
          + η * Real.exp (L * (x - s)))
      (B' := fun x : ℝ => Real.exp (-lam * (x - s)) * (-lam * 1) * G s
          + c * (Real.exp (-lam * (x - s)) * 1) + η * (Real.exp (L * (x - s)) * (L * 1)))
      (by
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul, expWeight_zero, add_zero, mul_one]
        linarith)
      (fun x _ => (hB' x).continuousAt.continuousWithinAt)
      (fun x _ => (hB' x).hasDerivWithinAt)
      (fun x _ hGB => by
        have hid := exp_eq_one_sub_mul_expWeight lam (x - s)
        have hpos : 0 < η * Real.exp (L * (x - s)) * (L + lam) :=
          mul_pos (mul_pos hη (Real.exp_pos _)) hLlam
        show c - lam * G x < _
        rw [hGB, hid]
        linarith [hpos])
      (right_mem_Icc.2 hst)
    exact key
  have fin : G t ≤ Real.exp (-lam * (t - s)) * G s + c * expWeight lam (t - s) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hE : 0 < Real.exp (L * (t - s)) := Real.exp_pos _
    have h1 := main (ε / Real.exp (L * (t - s))) (div_pos hε hE)
    rw [div_mul_cancel₀ ε hE.ne'] at h1
    exact h1
  unfold ExpEVIInequality
  rw [hGdef, hc] at fin
  have e : Real.exp (-lam * (t - s)) * (1 / 2 * dist (u s) w ^ 2)
      = 1 / 2 * Real.exp (-lam * (t - s)) * dist (u s) w ^ 2 := by ring
  simp only at fin
  linarith

/-- From the exponential inequality on `[s,t]`, `s < t`: the bound `hk:eq-regular`,
`φ(u t) ≤ φ(w) + e^{-λ(t-s)} d²(u s, w) / (2 M_λ(t-s))`. -/
theorem ExpEVIInequality.energy_le {φ : X → EReal} {lam : ℝ} {u : ℝ → X} {w : X} {s t : ℝ}
    (h : ExpEVIInequality φ lam u w s t) (hst : s < t) :
    (φ (u t)).toReal ≤ (φ w).toReal
      + Real.exp (-lam * (t - s)) * dist (u s) w ^ 2 / (2 * expWeight lam (t - s)) := by
  unfold ExpEVIInequality at h
  have hM : 0 < expWeight lam (t - s) := expWeight_pos lam (by linarith)
  have h0 : 0 ≤ 1 / 2 * dist (u t) w ^ 2 := by positivity
  have e : Real.exp (-lam * (t - s)) * dist (u s) w ^ 2 / (2 * expWeight lam (t - s))
      * expWeight lam (t - s) = 1 / 2 * Real.exp (-lam * (t - s)) * dist (u s) w ^ 2 := by
    field_simp
  have h2 : (φ (u t)).toReal * expWeight lam (t - s)
      ≤ ((φ w).toReal + Real.exp (-lam * (t - s)) * dist (u s) w ^ 2
        / (2 * expWeight lam (t - s))) * expWeight lam (t - s) := by
    rw [add_mul, e]
    nlinarith
  exact le_of_mul_le_mul_right h2 hM

namespace IsEVISolutionOn

variable {φ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}

/-- **`prelim:eq-expEVI` for positive times**, for a solution in the integral form whose
energy is non-increasing on `(0,∞)`. -/
theorem expEVI (h : IsEVISolutionOn φ lam W u)
    (hmono : ∀ a b : ℝ, 0 < a → a ≤ b → (φ (u b)).toReal ≤ (φ (u a)).toReal) {w : X}
    (hw : w ∈ W) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : ExpEVIInequality φ lam u w s t :=
  expEVI_of_evi hst
    (h.continuousOn.mono fun _ hr => lt_of_lt_of_le hs hr.1)
    (h.intervalIntegrable s t hs hst)
    (fun r hr => hmono r t (lt_of_lt_of_le hs hr.1) hr.2)
    (fun a b ha hab _ => h.evi w hw a b (lt_of_lt_of_le hs ha) hab)

/-- **`prelim:eq-expEVI` for `s = 0`**, for a solution that starts at `u 0`. -/
theorem expEVI_zero (h : IsEVISolutionOn φ lam W u)
    (hmono : ∀ a b : ℝ, 0 < a → a ≤ b → (φ (u b)).toReal ≤ (φ (u a)).toReal) {w : X}
    (hw : w ∈ W) (h0 : StartsAt u (u 0)) {t : ℝ} (ht : 0 < t) :
    ExpEVIInequality φ lam u w 0 t := by
  unfold ExpEVIInequality
  have hlim : Tendsto (fun s : ℝ => 1 / 2 * Real.exp (-lam * (t - s)) * dist (u s) w ^ 2
      + expWeight lam (t - s) * ((φ w).toReal - (φ (u t)).toReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / 2 * Real.exp (-lam * (t - 0)) * dist (u 0) w ^ 2
      + expWeight lam (t - 0) * ((φ w).toReal - (φ (u t)).toReal))) := by
    have h1 : Tendsto (fun s : ℝ => 1 / 2 * Real.exp (-lam * (t - s))) (𝓝[>] (0 : ℝ))
        (𝓝 (1 / 2 * Real.exp (-lam * (t - 0)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ =>
          1 / 2 * Real.exp (-lam * (t - s))) 0)
    have h2 : Tendsto (fun s : ℝ => dist (u s) w ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (dist (u 0) w ^ 2)) :=
      (h0.dist tendsto_const_nhds).pow 2
    have h3 : Tendsto (fun s : ℝ => expWeight lam (t - s)) (𝓝[>] (0 : ℝ))
        (𝓝 (expWeight lam (t - 0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto ((continuous_expWeight lam).comp (by fun_prop)) 0)
    exact (h1.mul h2).add (h3.mul_const _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact h.expEVI hmono hw hs.1 hs.2.le

/-- **Proposition `prelim:EVIprop`, "`φ(u(t)) ≤ φ(u₀)` if the solution starts at `u₀`"**, for
`u₀ = u 0` an admissible observer, given monotonicity of the energy at positive times. -/
theorem energy_le_start (h : IsEVISolutionOn φ lam W u)
    (hmono : ∀ a b : ℝ, 0 < a → a ≤ b → (φ (u b)).toReal ≤ (φ (u a)).toReal)
    (hw : u 0 ∈ W) (h0 : StartsAt u (u 0)) {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal ≤ (φ (u 0)).toReal := by
  have h1 := (h.expEVI_zero hmono hw h0 ht).energy_le ht
  rw [dist_self] at h1
  simpa using h1

end IsEVISolutionOn

end ExpEVI

end EVIPaper.Sec2
