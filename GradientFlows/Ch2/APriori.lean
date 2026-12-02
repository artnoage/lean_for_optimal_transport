module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.DeGiorgi

/-!
# AGS Section 3.2: De Giorgi's variational interpolation and the discrete energy identity

For every real `p > 1`:

* `GradientFlows.Partition.speed` — the discrete speed `|U_τ'|` (2.3.4);
* `GradientFlows.deGiorgiG` — the function `G_τ` (3.2.2);
* `GradientFlows.IsDeGiorgiInterp` — De Giorgi's variational interpolant `Ũ_τ` (Definition 3.2.1);
* `GradientFlows.metricSlope_le_deGiorgiG` — (3.2.3)/(3.2.16): `|∂φ|(Ũ_τ(t)) ≤ G_τ(t)^{p-1}`;
* `GradientFlows.step_energy_identity`, `GradientFlows.discrete_energy_identity` —
  **(3.2.4)**/(3.2.17):
  `(1/p)∫_{t_i}^{t_j} |U_τ'|^p + (1/q)∫_{t_i}^{t_j} G_τ^p + φ(U^j) = φ(U^i)`, with equality also for
  `p ≠ 2` (the book writes `≤` in (3.2.17)).

## Standing hypotheses

`DeGiorgiSetting φ p τs us m` collects: `φ` lower semicontinuous and `> -∞`, `1 < p`, a coercivity
witness `m ≤ φ_{τs}(us)` with `τs > 0`, and minimisers `J_τ[u] ≠ ∅` for all `u` and `τ ∈ (0, τs)`
((3.1.4); Corollary 2.2.2 supplies them under Assumptions 2.1a–c).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- The discrete speed (AGS (2.3.4)): `d(U^n, U^{n-1}) / τ_n` on `(t_{n-1}, t_n]`;
`0` for `t ≤ 0`. -/
noncomputable def Partition.speed (P : Partition) (U : ℕ → X) (t : ℝ) : ℝ :=
  if P.index t = 0 then 0
  else dist (U (P.index t)) (U (P.index t - 1)) / P.step (P.index t - 1)

/-- De Giorgi's function `G_τ` (AGS (3.2.2)): `d⁺_δ(U^{n-1})/δ` at
`t = t_{n-1} + δ ∈ (t_{n-1}, t_n]`;
`0` for `t ≤ 0`. -/
noncomputable def deGiorgiG (φ : X → EReal) (p : ℝ) (P : Partition) (U : ℕ → X) (t : ℝ) : ℝ :=
  if P.index t = 0 then 0
  else dPlus φ p (t - P.t (P.index t - 1)) (U (P.index t - 1)) / (t - P.t (P.index t - 1))

/-- **De Giorgi's variational interpolant** (AGS Definition 3.2.1, (3.2.1)): `Ũ(t) ∈ J_δ[U^{n-1}]`
for `t = t_{n-1} + δ ∈ (t_{n-1}, t_n]`. -/
def IsDeGiorgiInterp (φ : X → EReal) (p : ℝ) (P : Partition) (U : ℕ → X) (V : ℝ → X) : Prop :=
  ∀ t, 0 < t → V t ∈ resolvent φ p (t - P.t (P.index t - 1)) (U (P.index t - 1))

/-- The standing hypotheses of Sections 3.1–3.2. -/
structure DeGiorgiSetting (φ : X → EReal) (p τs : ℝ) (us : X) (m : ℝ) : Prop where
  lsc : LowerSemicontinuous φ
  nb : NeverBot φ
  one_lt : 1 < p
  pos : 0 < τs
  coercive : (m : EReal) ≤ moreauYosidaP φ p τs us
  nonempty : ∀ u, ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty

namespace DeGiorgiSetting

variable {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
include h

theorem bot_lt : ⊥ < moreauYosidaP φ p τs us := lt_of_lt_of_le (EReal.bot_lt_coe m) h.coercive

theorem p_pos : 0 < p := zero_lt_one.trans h.one_lt

end DeGiorgiSetting

/-- On `(t_n, t_{n+1}]` the index is `n + 1`. -/
theorem Partition.index_of_mem_Ioc (P : Partition) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) : P.index t = n + 1 :=
  (P.index_eq_iff (Nat.succ_pos n)).2 (by simpa using ht)

theorem Partition.speed_of_mem_Ioc (P : Partition) (U : ℕ → X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.speed U t = dist (U (n + 1)) (U n) / P.step n := by
  simp [Partition.speed, P.index_of_mem_Ioc ht]

theorem deGiorgiG_of_mem_Ioc (φ : X → EReal) (p : ℝ) (P : Partition) (U : ℕ → X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    deGiorgiG φ p P U t = dPlus φ p (t - P.t n) (U n) / (t - P.t n) := by
  simp [deGiorgiG, P.index_of_mem_Ioc ht]

/-- **AGS (3.2.3)/(3.2.16)**: `|∂φ|(Ũ(t)) ≤ G_τ(t)^{p-1}` for `t > 0`, when the mesh is `< τs`. -/
theorem metricSlope_le_deGiorgiG {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) (hD : (dom φ).Nonempty) {P : Partition}
    (hP : P.mesh < τs) {U : ℕ → X} {V : ℝ → X} (hV : IsDeGiorgiInterp φ p P U V) {t : ℝ}
    (ht : 0 < t) : metricSlope φ (V t) ≤ ((deGiorgiG φ p P U t ^ (p - 1) : ℝ) : EReal) := by
  set n := P.index t - 1 with hn
  have hidx : P.index t = n + 1 := by
    have : P.index t ≠ 0 := fun h0 => by
      have := P.index_eq_zero_iff.1 h0; linarith
    omega
  have hmem : t ∈ Ioc (P.t n) (P.t (n + 1)) := by
    have := (P.index_eq_iff (Nat.succ_pos n)).1 hidx; simpa using this
  have hδ : 0 < t - P.t n := sub_pos.2 hmem.1
  have hδs : t - P.t n < τs := by
    have : t - P.t n ≤ P.step n := by have := hmem.2; rw [P.t_succ] at this; linarith
    exact this.trans_lt ((P.step_le_mesh n).trans_lt hP)
  have hVt : V t ∈ resolvent φ p (t - P.t n) (U n) := by
    have := hV t ht; rwa [← hn] at this
  refine (metricSlope_le_of_mem_resolvent h.nb hD h.one_lt hδ hVt).trans
    (EReal.coe_le_coe_iff.2 ?_)
  rw [deGiorgiG_of_mem_Ioc φ p P U hmem]
  refine Real.rpow_le_rpow (div_nonneg dist_nonneg hδ.le) ?_ (by linarith [h.one_lt])
  exact div_le_div_of_nonneg_right
    (dist_le_dPlus h.nb hD h.one_lt hδ hδs h.bot_lt hVt) hδ.le

/-- `τ (d/τ)^p = τ^{1-p} d^p` for `τ > 0`, `d ≥ 0`. -/
theorem mul_div_rpow_eq {τ d p : ℝ} (hτ : 0 < τ) (hd : 0 ≤ d) :
    τ * (d / τ) ^ p = τ ^ (1 - p) * d ^ p := by
  rw [Real.div_rpow hd hτ.le, Real.rpow_sub hτ, Real.rpow_one]
  field_simp

/-- `(p-1)/p · (D/r)^p = deGiorgiIntegrand` at `r > 0`. -/
theorem deGiorgiIntegrand_eq {φ : X → EReal} {p : ℝ} {u : X} {r : ℝ} (hr : 0 < r) :
    deGiorgiIntegrand φ p u r = (p - 1) / p * (dPlus φ p r u / r) ^ p := by
  rw [deGiorgiIntegrand, Real.div_rpow (dPlus_nonneg _ _ _ _) hr.le, Real.rpow_neg hr.le]
  ring

/-- **AGS (3.2.4), one step**: on `[t_n, t_{n+1}]`,
`(1/p)∫|U_τ'|^p + (1/q)∫G_τ^p = φ(U^n) - φ(U^{n+1})`,
both integrands being integrable. -/
theorem step_energy_identity {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) {P : Partition} (hP : P.mesh < τs) {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (n : ℕ) (hUn : U n ∈ dom φ) :
    IntervalIntegrable (fun t => P.speed U t ^ p) volume (P.t n) (P.t (n + 1)) ∧
    IntervalIntegrable (fun t => deGiorgiG φ p P U t ^ p) volume (P.t n) (P.t (n + 1)) ∧
    1 / p * (∫ t in P.t n..P.t (n + 1), P.speed U t ^ p) +
      (p - 1) / p * (∫ t in P.t n..P.t (n + 1), deGiorgiG φ p P U t ^ p) =
        (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  have hp0 := h.p_pos
  have hp1 : 0 < p - 1 := sub_pos.2 h.one_lt
  set τ := P.step n with hτdef
  have hτ : 0 < τ := P.step_pos n
  have hτs : τ < τs := (P.step_le_mesh n).trans_lt hP
  have hsucc : P.t (n + 1) = P.t n + τ := P.t_succ n
  have hle : P.t n ≤ P.t (n + 1) := by rw [hsucc]; linarith
  obtain ⟨hInt, hId⟩ := deGiorgi_identity h.lsc h.nb h.one_lt h.pos h.coercive hUn
    (h.nonempty (U n)) ⟨hτ, hτs⟩ (hU n)
  set d := dist (U (n + 1)) (U n)
  set g := deGiorgiIntegrand φ p (U n)
  -- the speed part
  have hsp : EqOn (fun t => P.speed U t ^ p) (fun _ => (d / τ) ^ p) (Ioc (P.t n) (P.t (n + 1))) :=
    fun t ht => by simp only [P.speed_of_mem_Ioc U ht, d, τ]
  have hspI : IntervalIntegrable (fun t => P.speed U t ^ p) volume (P.t n) (P.t (n + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (integrableOn_const (C := (d / τ) ^ p) measure_Ioc_lt_top.ne).congr_fun hsp.symm
      measurableSet_Ioc
  have hspInt : ∫ t in P.t n..P.t (n + 1), P.speed U t ^ p = τ * (d / τ) ^ p := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (d / τ) ^ p)
      (Eventually.of_forall fun t ht => hsp (by rwa [uIoc_of_le hle] at ht)),
      intervalIntegral.integral_const, hsucc, smul_eq_mul]
    ring
  -- the `G` part
  have hG : EqOn (fun t => (p - 1) / p * deGiorgiG φ p P U t ^ p) (fun t => g (t - P.t n))
      (Ioc (P.t n) (P.t (n + 1))) := fun t ht => by
    simp only [deGiorgiG_of_mem_Ioc φ p P U ht, g]
    rw [deGiorgiIntegrand_eq (sub_pos.2 ht.1)]
  have hgI : IntervalIntegrable (fun t => g (t - P.t n)) volume (P.t n) (P.t (n + 1)) := by
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 hInt).comp_sub_right (P.t n)
    rwa [zero_add, add_comm, ← hsucc] at this
  have hGI :
      IntervalIntegrable (fun t => deGiorgiG φ p P U t ^ p) volume (P.t n) (P.t (n + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hgI ⊢
    refine IntegrableOn.congr_fun (f := fun t => p / (p - 1) * g (t - P.t n))
      (Integrable.const_mul hgI (p / (p - 1))) (fun t ht => ?_) measurableSet_Ioc
    have e : (p - 1) / p * deGiorgiG φ p P U t ^ p = g (t - P.t n) := hG ht
    show p / (p - 1) * g (t - P.t n) = deGiorgiG φ p P U t ^ p
    rw [← e]; field_simp
  have hGInt : (p - 1) / p * (∫ t in P.t n..P.t (n + 1), deGiorgiG φ p P U t ^ p) =
      ∫ r in (0 : ℝ)..τ, g r := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr_ae (g := fun t => g (t - P.t n))
        (Eventually.of_forall fun t ht => hG (by rwa [uIoc_of_le hle] at ht)),
      intervalIntegral.integral_comp_sub_right, sub_self, hsucc, add_sub_cancel_left]
  refine ⟨hspI, hGI, ?_⟩
  rw [hspInt, hGInt, mul_div_rpow_eq hτ dist_nonneg, ← hId, coeffP, dist_comm (U n)]
  ring

/-- A discrete solution starting in `D(φ)` stays in `D(φ)`. -/
theorem IsDiscreteSolution.mem_dom {φ : X → EReal} (hnb : NeverBot φ) {p : ℝ} {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) (n : ℕ) : U n ∈ dom φ := by
  induction n with
  | zero => exact h0
  | succ n _ => exact mem_dom_of_mem_resolvent hnb ⟨U 0, h0⟩ (hU n)

/-- **AGS Lemma 3.2.2, (3.2.4)** (and (3.2.17) with equality, every `p > 1`): for `i ≤ j`,
`(1/p)∫_{t_i}^{t_j} |U_τ'|^p + (1/q)∫_{t_i}^{t_j} G_τ^p = φ(U^i) - φ(U^j)`, with both integrands
integrable on `[t_i, t_j]`. -/
theorem discrete_energy_identity {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) {P : Partition} (hP : P.mesh < τs) {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) {i j : ℕ} (hij : i ≤ j) :
    IntervalIntegrable (fun t => P.speed U t ^ p) volume (P.t i) (P.t j) ∧
    IntervalIntegrable (fun t => deGiorgiG φ p P U t ^ p) volume (P.t i) (P.t j) ∧
    1 / p * (∫ t in P.t i..P.t j, P.speed U t ^ p) +
      (p - 1) / p * (∫ t in P.t i..P.t j, deGiorgiG φ p P U t ^ p) =
        (φ (U i)).toReal - (φ (U j)).toReal := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    obtain ⟨b1, b2, b3⟩ := step_energy_identity h hP hU j (hU.mem_dom h.nb h0 j)
    refine ⟨a1.trans b1, a2.trans b2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals a1 b1,
      ← intervalIntegral.integral_add_adjacent_intervals a2 b2]
    linarith

end GradientFlows
