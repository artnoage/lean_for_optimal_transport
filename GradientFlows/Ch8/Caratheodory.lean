module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# Carathéodory ODEs (towards AGS Lemma 8.1.4)

Time-dependent vector fields `v : ℝ → E → E` on a separable Banach space that are Borel, `ℓ(t)`-Lipschitz in
space with `ℓ` integrable, and with `t ↦ v_t(0)` integrable (`CaratheodoryOn v ℓ a b`). Mathlib's
Picard–Lindelöf theorem needs fields continuous in time with a constant Lipschitz bound, which the
characteristics of Chapter 8 do not have.

* `le_mul_exp_integral_of_le_add_integral`: Gronwall's inequality with an integrable coefficient.
* `integral_mul_pow_primitive`: `∫_a^t ℓ Λ^n = Λ(t)^(n+1)/(n+1)` for `Λ = ∫_a^· ℓ`.
* `CaratheodoryOn.exists_solution`: existence of `γ(t) = x + ∫_a^t v_τ(γ(τ)) dτ` on `[a, b]` (Picard iteration;
  the `n`-th iterate contracts with constant `Λ(b)^n / n!`).
* `CaratheodoryOn.eq_solution`: uniqueness; `CaratheodoryOn.dist_solution_le`: the flow is
  `exp(∫_a^t ℓ)`-Lipschitz in the initial value, the second bound of (8.1.11).
* `LocCaratheodoryOn v a b`: the local condition (8.1.8), with integrable majorants of `sup_{B_R} |v_t|`
  and `Lip(v_t, B_R)` for every `R`. The truncation `cutoffField R v = χ_R v` satisfies the global conditions
  (`exists_caratheodoryOn_cutoff`). Solutions on `[a, t]` (`IsODESolOn`) are unique (`LocCaratheodoryOn.unique`),
  and if all of them stay in a fixed ball, a solution exists on all of `[a, b]`
  (`LocCaratheodoryOn.exists_of_bound`, "bounded solutions are global").
* `LocCaratheodoryOn.exists_nhds_sol`: the initial points with a solution on `[a, t]` form an open set, on which
  the flow is locally Lipschitz; `LocCaratheodoryOn.exists_sol_gt`: the existence interval is relatively open
  in `[a, b]`; `IsODESolOn.norm_sub_le_integral`: the speed bound behind the first half of (8.1.11).
-/

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal NNReal

namespace GradientFlows

/-- **Gronwall's inequality with an integrable coefficient.** If `ℓ ≥ 0` is integrable on `[a, b]`, `u` is
continuous there and `u t ≤ c + ∫_a^t ℓ u`, then `u t ≤ c exp(∫_a^t ℓ)` on `[a, b]`. -/
theorem le_mul_exp_integral_of_le_add_integral {u ℓ : ℝ → ℝ} {a b c : ℝ}
    (hℓ : IntervalIntegrable ℓ volume a b) (hℓ0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ ℓ t)
    (hu : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Icc a b, u t ≤ c + ∫ τ in a..t, ℓ τ * u τ) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (∫ τ in a..t, ℓ τ) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  set Λ : ℝ → ℝ := fun s ↦ ∫ τ in a..s, ℓ τ with hΛ
  set F : ℝ → ℝ := fun s ↦ c + ∫ τ in a..s, ℓ τ * u τ with hF
  set G : ℝ → ℝ := fun s ↦ F s * Real.exp (-Λ s) with hG
  have hℓu : IntervalIntegrable (fun τ ↦ ℓ τ * u τ) volume a b :=
    hℓ.mul_continuousOn (by rwa [hIcc])
  -- absolute continuity of `G` on `[a, b]`
  have hΛac : AbsolutelyContinuousOnInterval Λ a b :=
    hℓ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hFac : AbsolutelyContinuousOnInterval F a b := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
      (LipschitzWith.const (α := ℝ) c).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h1.add (hℓu.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  obtain ⟨R, hR⟩ : ∃ R, ∀ s ∈ uIcc a b, |-Λ s| ≤ R := by
    obtain ⟨R, hR⟩ := hΛac.exists_bound
    exact ⟨R, fun s hs ↦ by rw [abs_neg, ← Real.norm_eq_abs]; exact hR s hs⟩
  have hexp : LipschitzOnWith (Real.exp R).toNNReal Real.exp (Icc (-R) R) := by
    refine (convex_Icc (-R) R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ ↦ Real.differentiableAt_exp) fun x hx ↦ ?_
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (Real.exp_pos R).le,
      Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.2 hx.2
  have hEac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (-Λ s)) a b :=
    hexp.comp_absolutelyContinuousOnInterval (g := fun s ↦ -Λ s)
      (fun s hs ↦ abs_le.1 (hR s hs)) hΛac.neg
  have hGac : AbsolutelyContinuousOnInterval G a b := hFac.mul hEac
  -- the derivative of `G` is `ℓ e^{-Λ} (u − F) ≤ 0` almost everywhere
  have hderiv : ∀ᵐ s, s ∈ Icc a b → deriv G s ≤ 0 := by
    filter_upwards [hℓ.ae_hasDerivAt_integral, hℓu.ae_hasDerivAt_integral, hℓ0] with s h1 h2 h3 hs
    have hs' : s ∈ uIcc a b := by rwa [hIcc]
    have dΛ : HasDerivAt Λ (ℓ s) s := h1 hs' a left_mem_uIcc
    have dF : HasDerivAt F (ℓ s * u s) s := (h2 hs' a left_mem_uIcc).const_add c
    have dG : HasDerivAt G (ℓ s * u s * Real.exp (-Λ s) + F s * (Real.exp (-Λ s) * -ℓ s)) s :=
      dF.mul (dΛ.neg.exp)
    rw [dG.deriv]
    have hle : u s ≤ F s := h s hs
    have := h3 hs
    have he := Real.exp_pos (-Λ s)
    nlinarith [mul_nonneg this he.le]
  have hGt : G t - G a ≤ 0 := by
    rw [← (hGac.mono (by rw [hIcc, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub]
    have hint : 0 ≤ ∫ s in a..t, -deriv G s := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hderiv] with s hs hs'
      simpa using hs ⟨hs'.1, hs'.2.trans ht.2⟩
    rw [intervalIntegral.integral_neg] at hint
    linarith
  have hGa : G a = c := by simp [hG, hF, hΛ]
  have hFt : F t ≤ c * Real.exp (Λ t) := by
    have he := Real.exp_pos (Λ t)
    have : F t * Real.exp (-Λ t) ≤ c := by linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he] at this
    exact this
  exact (h t ht).trans hFt

/-- `g ∘ Λ` is absolutely continuous when `Λ` is and `g` has a derivative bounded on bounded sets. -/
theorem AbsolutelyContinuousOnInterval.comp_of_hasDerivAt {Λ g g' : ℝ → ℝ} {a b : ℝ}
    (hΛ : AbsolutelyContinuousOnInterval Λ a b) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ R, ∃ C, ∀ x ∈ Icc (-R) R, |g' x| ≤ C) :
    AbsolutelyContinuousOnInterval (g ∘ Λ) a b := by
  obtain ⟨R, hR⟩ := hΛ.exists_bound
  obtain ⟨C, hC⟩ := hg' R
  have hlip : LipschitzOnWith C.toNNReal g (Icc (-R) R) := by
    refine (convex_Icc (-R) R).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ ↦ (hg x).differentiableAt) fun x hx ↦ ?_
    rw [(hg x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  exact hlip.comp_absolutelyContinuousOnInterval
    (fun s hs ↦ abs_le.1 (by rw [← Real.norm_eq_abs]; exact hR s hs)) hΛ

/-- `∫_a^t ℓ Λ^n = Λ(t)^(n+1) / (n+1)` for the primitive `Λ(s) = ∫_a^s ℓ` of an integrable `ℓ`. -/
theorem integral_mul_pow_primitive {ℓ : ℝ → ℝ} {a b : ℝ} (hℓ : IntervalIntegrable ℓ volume a b)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ τ in a..t, ℓ τ * (∫ σ in a..τ, ℓ σ) ^ n = (∫ σ in a..t, ℓ σ) ^ (n + 1) / (n + 1) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  set Λ : ℝ → ℝ := fun s ↦ ∫ σ in a..s, ℓ σ with hΛ
  have hΛac : AbsolutelyContinuousOnInterval Λ a b :=
    hℓ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  set g : ℝ → ℝ := fun x ↦ x ^ (n + 1) / (n + 1)
  have hg : ∀ x, HasDerivAt g (x ^ n) x := fun x ↦ by
    have := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    convert this using 1
    field_simp
    push_cast
    ring
  have hgac : AbsolutelyContinuousOnInterval (g ∘ Λ) a b :=
    AbsolutelyContinuousOnInterval.comp_of_hasDerivAt hΛac hg fun R ↦ ⟨|R| ^ n, fun x hx ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 ⟨by
        linarith [le_abs_self R, hx.1], hx.2.trans (le_abs_self R)⟩) n⟩
  have hsub := (hgac.mono (c := a) (d := t)
    (by rw [hIcc, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
  have hga : (g ∘ Λ) a = 0 := by simp [g, hΛ]
  rw [hga, sub_zero] at hsub
  rw [← show (g ∘ Λ) t = Λ t ^ (n + 1) / (n + 1) from rfl, ← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hℓ.ae_hasDerivAt_integral] with s h1 hs
  have hs' : s ∈ uIcc a b := by
    rw [uIoc_of_le ht.1] at hs
    rw [hIcc]
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have : HasDerivAt (g ∘ Λ) (Λ s ^ n * ℓ s) s := (hg (Λ s)).comp s (h1 hs' a left_mem_uIcc)
  rw [this.deriv, mul_comm]

/-! ### Carathéodory ODEs -/

section Caratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Carathéodory conditions** on `[a, b]`: `(t, x) ↦ v_t(x)` is Borel, `v_t` is `ℓ(t)`-Lipschitz for
`t ∈ [a, b]` with `ℓ ≥ 0` integrable, and `t ↦ v_t(0)` is integrable. This is the global bound (8.1.10)
with `sup |v_t|` replaced by the weaker `|v_t(0)|`. -/
structure CaratheodoryOn (v : ℝ → E → E) (ℓ : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable (Function.uncurry v)
  nonneg : ∀ t ∈ Icc a b, 0 ≤ ℓ t
  lip : ∀ t ∈ Icc a b, ∀ x y, ‖v t x - v t y‖ ≤ ℓ t * ‖x - y‖
  integrable_lip : IntervalIntegrable ℓ volume a b
  integrable_zero : IntervalIntegrable (fun t ↦ v t 0) volume a b

variable {v : ℝ → E → E} {ℓ : ℝ → ℝ} {a b : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem CaratheodoryOn.intervalIntegrable_comp (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : Continuous γ) : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a b := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hγ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  refine IntervalIntegrable.mono_fun' (g := fun τ ↦ ‖v τ 0‖ + ℓ τ * M)
    (h.integrable_zero.norm.add (h.integrable_lip.mul_const M))
    (h.measurable.comp (measurable_id.prodMk hγ.measurable)).aestronglyMeasurable ?_
  rw [uIoc_of_le hab, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
  calc ‖v τ (γ τ)‖ ≤ ‖v τ 0‖ + ‖v τ (γ τ) - v τ 0‖ := by
        simpa using norm_le_insert' (v τ (γ τ)) (v τ 0)
    _ ≤ ‖v τ 0‖ + ℓ τ * M := by
        gcongr
        calc ‖v τ (γ τ) - v τ 0‖ ≤ ℓ τ * ‖γ τ - 0‖ := h.lip τ hτ' _ _
          _ ≤ ℓ τ * M := by
            rw [sub_zero]
            exact mul_le_mul_of_nonneg_left (hM τ hτ') (h.nonneg τ hτ')

omit [CompleteSpace E] in
/-- **Stability and uniqueness.** Two solutions of `γ(t) = x + ∫_a^t v_τ(γ(τ)) dτ` on `[a, b]` with initial
values `x, y` satisfy `‖γ t − η t‖ ≤ ‖x − y‖ exp(∫_a^t ℓ)`. -/
theorem CaratheodoryOn.norm_sub_le (h : CaratheodoryOn v ℓ a b) {γ η : ℝ → E} {x y : E}
    (hγ : Continuous γ) (hη : Continuous η)
    (hγe : ∀ t ∈ Icc a b, γ t = x + ∫ τ in a..t, v τ (γ τ))
    (hηe : ∀ t ∈ Icc a b, η t = y + ∫ τ in a..t, v τ (η τ)) :
    ∀ t ∈ Icc a b, ‖γ t - η t‖ ≤ ‖x - y‖ * Real.exp (∫ τ in a..t, ℓ τ) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hℓ0 : ∀ᵐ τ, τ ∈ Icc a b → 0 ≤ ℓ τ := Eventually.of_forall h.nonneg
  refine le_mul_exp_integral_of_le_add_integral (u := fun s ↦ ‖γ s - η s‖) h.integrable_lip hℓ0
    (hγ.sub hη).norm.continuousOn (fun s hs ↦ ?_) t ht
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hss : uIcc a s ⊆ uIcc a b := by rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact hsub
  have hiγ : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a s :=
    (h.intervalIntegrable_comp hab hγ).mono_set hss
  have hiη : IntervalIntegrable (fun τ ↦ v τ (η τ)) volume a s :=
    (h.intervalIntegrable_comp hab hη).mono_set hss
  have hℓs : IntervalIntegrable ℓ volume a s := h.integrable_lip.mono_set hss
  rw [hγe s hs, hηe s hs, add_sub_add_comm, ← intervalIntegral.integral_sub hiγ hiη]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  refine intervalIntegral.integral_mono_on hs.1 (hiγ.sub hiη).norm
    (hℓs.mul_continuousOn (hγ.sub hη).norm.continuousOn) fun τ hτ ↦ ?_
  have := h.lip τ (hsub hτ) (γ τ) (η τ)
  exact this

/-! #### Existence: Picard iteration -/

omit [CompleteSpace E] in
theorem CaratheodoryOn.continuous_primitive (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : Continuous γ) (x : E) :
    Continuous fun t : Icc a b ↦ x + ∫ τ in a..(t : ℝ), v τ (γ τ) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.intervalIntegrable_comp hab hγ)
    left_mem_uIcc
  refine continuous_const.add (hc.comp_continuous continuous_subtype_val fun t ↦ ?_)
  rw [uIcc_of_le hab]
  exact t.2

/-- The Picard map `γ ↦ x + ∫_a^· v_τ(γ(τ)) dτ` on `C([a, b]; E)`. -/
noncomputable def CaratheodoryOn.picard (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E)
    (γ : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t ↦ x + ∫ τ in a..(t : ℝ), v τ (IccExtend hab γ τ),
    h.continuous_primitive hab γ.continuous.Icc_extend' x⟩

omit [CompleteSpace E] in
theorem CaratheodoryOn.picard_apply (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E)
    (γ : C(Icc a b, E)) (t : Icc a b) :
    h.picard hab x γ t = x + ∫ τ in a..(t : ℝ), v τ (IccExtend hab γ τ) := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem CaratheodoryOn.primitive_le (h : CaratheodoryOn v ℓ a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) : ∫ τ in a..s, ℓ τ ≤ ∫ τ in a..t, ℓ τ := by
  have hab : a ≤ b := hs.1.trans hs.2
  have h1 : IntervalIntegrable ℓ volume a s :=
    h.integrable_lip.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
  have h2 : IntervalIntegrable ℓ volume s t :=
    h.integrable_lip.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, le_add_iff_nonneg_right]
  exact intervalIntegral.integral_nonneg hst fun τ hτ ↦ h.nonneg τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩

omit [CompleteSpace E] in
/-- The `n`-th Picard iterates of two curves are `Λ(t)^n / n!`-close, `Λ(t) = ∫_a^t ℓ`. -/
theorem CaratheodoryOn.dist_picard_iterate_le (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E)
    (γ η : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    dist ((h.picard hab x)^[n] γ t) ((h.picard hab x)^[n] η t) ≤
      (∫ τ in a..(t : ℝ), ℓ τ) ^ n / n.factorial * dist γ η := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist t
  | succ n ih =>
    set γn := (h.picard hab x)^[n] γ
    set ηn := (h.picard hab x)^[n] η
    set D := dist γ η
    have ht := t.2
    have hss : uIcc a (t : ℝ) ⊆ uIcc a b := by
      rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hiγ : IntervalIntegrable (fun τ ↦ v τ (IccExtend hab γn τ)) volume a t :=
      (h.intervalIntegrable_comp hab γn.continuous.Icc_extend').mono_set hss
    have hiη : IntervalIntegrable (fun τ ↦ v τ (IccExtend hab ηn τ)) volume a t :=
      (h.intervalIntegrable_comp hab ηn.continuous.Icc_extend').mono_set hss
    have hℓt : IntervalIntegrable ℓ volume a t := h.integrable_lip.mono_set hss
    have hΛc : ContinuousOn (fun τ ↦ ∫ σ in a..τ, ℓ σ) (uIcc a (t : ℝ)) :=
      intervalIntegral.continuousOn_primitive_interval' hℓt left_mem_uIcc
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.picard_apply, h.picard_apply,
      dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiγ hiη]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    calc ∫ τ in a..(t : ℝ), ‖v τ (IccExtend hab γn τ) - v τ (IccExtend hab ηn τ)‖
        ≤ ∫ τ in a..(t : ℝ), ℓ τ * ((∫ σ in a..τ, ℓ σ) ^ n / n.factorial * D) := by
          refine intervalIntegral.integral_mono_on ht.1 (hiγ.sub hiη).norm
            (hℓt.mul_continuousOn ((hΛc.pow n).div_const _ |>.mul continuousOn_const)) fun τ hτ ↦ ?_
          have hτ' : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans ht.2⟩
          refine (h.lip τ hτ' _ _).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg τ hτ'))
          rw [IccExtend_of_mem hab _ hτ', IccExtend_of_mem hab _ hτ', ← dist_eq_norm]
          exact ih ⟨τ, hτ'⟩
      _ = (∫ τ in a..(t : ℝ), ℓ τ * (∫ σ in a..τ, ℓ σ) ^ n) / n.factorial * D := by
          rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_mul_const]
          congr 1
          ext τ
          ring
      _ = _ := by
          rw [integral_mul_pow_primitive h.integrable_lip n ht, Nat.factorial_succ]
          push_cast
          field_simp

/-- **Existence for Carathéodory ODEs**: there is a continuous `γ` with
`γ(t) = x + ∫_a^t v_τ(γ(τ)) dτ` for `t ∈ [a, b]`. -/
theorem CaratheodoryOn.exists_solution (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E) :
    ∃ γ : ℝ → E, Continuous γ ∧ ∀ t ∈ Icc a b, γ t = x + ∫ τ in a..t, v τ (γ τ) := by
  set P := h.picard hab x
  set Λb := ∫ τ in a..b, ℓ τ
  have hΛ : ∀ t : Icc a b, 0 ≤ ∫ τ in a..(t : ℝ), ℓ τ ∧ ∫ τ in a..(t : ℝ), ℓ τ ≤ Λb := fun t ↦
    ⟨by simpa using h.primitive_le ⟨le_rfl, hab⟩ t.2 t.2.1,
      h.primitive_le t.2 ⟨hab, le_rfl⟩ t.2.2⟩
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop Λb).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hK0 : 0 ≤ Λb ^ n / n.factorial :=
    div_nonneg (pow_nonneg (hΛ ⟨b, hab, le_rfl⟩).1 n) (Nat.cast_nonneg _)
  have hlip : LipschitzWith (Λb ^ n / n.factorial).toNNReal (P^[n]) := by
    refine LipschitzWith.of_dist_le_mul fun γ η ↦ ?_
    refine (ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun t ↦ ?_
    refine (h.dist_picard_iterate_le hab x γ η n t).trans ?_
    rw [Real.coe_toNNReal _ hK0]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hΛ t).1 (hΛ t).2 n) (Nat.cast_nonneg _)) dist_nonneg
  have hcon : ContractingWith (Λb ^ n / n.factorial).toNNReal (P^[n]) :=
    ⟨Real.toNNReal_lt_one.2 hn, hlip⟩
  set γ := ContractingWith.fixedPoint (P^[n]) hcon
  have hfix : P γ = γ := hcon.isFixedPt_fixedPoint_iterate
  refine ⟨IccExtend hab γ, γ.continuous.Icc_extend', fun t ht ↦ ?_⟩
  rw [IccExtend_of_mem hab _ ht]
  conv_lhs => rw [← hfix]
  rfl

/-- The unique solution, extended constantly outside `[a, b]`. -/
noncomputable def CaratheodoryOn.solution (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E) :
    ℝ → E :=
  (h.exists_solution hab x).choose

theorem CaratheodoryOn.continuous_solution (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E) :
    Continuous (h.solution hab x) :=
  (h.exists_solution hab x).choose_spec.1

theorem CaratheodoryOn.solution_eq (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x : E) :
    ∀ t ∈ Icc a b, h.solution hab x t = x + ∫ τ in a..t, v τ (h.solution hab x τ) :=
  (h.exists_solution hab x).choose_spec.2

/-- **Uniqueness**: every continuous solution agrees with `solution` on `[a, b]`. -/
theorem CaratheodoryOn.eq_solution (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) {x : E}
    {γ : ℝ → E} (hγ : Continuous γ) (hγe : ∀ t ∈ Icc a b, γ t = x + ∫ τ in a..t, v τ (γ τ)) :
    ∀ t ∈ Icc a b, γ t = h.solution hab x t := fun t ht ↦ by
  have := h.norm_sub_le hγ (h.continuous_solution hab x) hγe (h.solution_eq hab x) t ht
  rw [sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Lipschitz dependence on the initial value** (8.1.11): `x ↦ X_t(x)` is `exp(∫_a^t ℓ)`-Lipschitz. -/
theorem CaratheodoryOn.dist_solution_le (h : CaratheodoryOn v ℓ a b) (hab : a ≤ b) (x y : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (h.solution hab x t) (h.solution hab y t) ≤ Real.exp (∫ τ in a..t, ℓ τ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  exact h.norm_sub_le (h.continuous_solution hab x) (h.continuous_solution hab y)
    (h.solution_eq hab x) (h.solution_eq hab y) t ht

end Caratheodory

/-! ### The local condition (8.1.8): truncation, uniqueness, bounded solutions are global -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {v : ℝ → E → E} {ℓ : ℝ → ℝ} {a b : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem CaratheodoryOn.mono (h : CaratheodoryOn v ℓ a b) {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b)
    (hcd : c ≤ d) : CaratheodoryOn v ℓ c d where
  measurable := h.measurable
  nonneg t ht := h.nonneg t ⟨hc.trans ht.1, ht.2.trans hd⟩
  lip t ht := h.lip t ⟨hc.trans ht.1, ht.2.trans hd⟩
  integrable_lip := h.integrable_lip.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hc.trans (hcd.trans hd))]; exact Icc_subset_Icc hc hd)
  integrable_zero := h.integrable_zero.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hc.trans (hcd.trans hd))]; exact Icc_subset_Icc hc hd)

/-- `γ` solves `γ(u) = x + ∫_a^u v_τ(γ(τ)) dτ` on `[a, t]`. -/
def IsODESolOn (v : ℝ → E → E) (a t : ℝ) (x : E) (γ : ℝ → E) : Prop :=
  Continuous γ ∧ ∀ u ∈ Icc a t, γ u = x + ∫ τ in a..u, v τ (γ τ)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem IsODESolOn.mono {x : E} {γ : ℝ → E} {t t' : ℝ} (h : IsODESolOn v a t x γ) (ht : t' ≤ t) :
    IsODESolOn v a t' x γ :=
  ⟨h.1, fun u hu ↦ h.2 u ⟨hu.1, hu.2.trans ht⟩⟩

/-- **The local condition (8.1.8)**: `(t, x) ↦ v_t(x)` is Borel and on every ball `B_R` there are integrable
`m_R ≥ sup_{B_R} |v_t|` and `ℓ_R ≥ Lip(v_t, B_R)`. -/
structure LocCaratheodoryOn (v : ℝ → E → E) (a b : ℝ) : Prop where
  measurable : Measurable (Function.uncurry v)
  bound : ∀ R : ℝ, ∃ m ℓ : ℝ → ℝ, IntervalIntegrable m volume a b ∧
    IntervalIntegrable ℓ volume a b ∧ ∀ t ∈ Icc a b, 0 ≤ ℓ t ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ‖v t x‖ ≤ m t ∧
        ∀ y ∈ Metric.closedBall (0 : E) R, ‖v t x - v t y‖ ≤ ℓ t * ‖x - y‖

/-- The cut-off `χ_R(y) = clamp(R + 1 − ‖y‖, 0, 1)`: `1` on `B_R`, `0` outside `B_{R+1}`, 1-Lipschitz. -/
noncomputable def cutoffR (R : ℝ) (y : E) : ℝ := min 1 (max 0 (R + 1 - ‖y‖))

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem cutoffR_mem (R : ℝ) (y : E) : 0 ≤ cutoffR R y ∧ cutoffR R y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem cutoffR_eq_one {R : ℝ} {y : E} (hy : ‖y‖ ≤ R) : cutoffR R y = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem cutoffR_eq_zero {R : ℝ} {y : E} (hy : R + 1 ≤ ‖y‖) : cutoffR R y = 0 := by
  simp [cutoffR, max_eq_left (by linarith : R + 1 - ‖y‖ ≤ 0)]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem abs_cutoffR_sub_le (R : ℝ) (x y : E) : |cutoffR R x - cutoffR R y| ≤ ‖x - y‖ := by
  have h1 : |max 0 (R + 1 - ‖x‖) - max 0 (R + 1 - ‖y‖)| ≤ ‖x - y‖ := by
    have := abs_max_sub_max_le_max (0 : ℝ) (R + 1 - ‖x‖) 0 (R + 1 - ‖y‖)
    rw [sub_self, abs_zero, show R + 1 - ‖x‖ - (R + 1 - ‖y‖) = ‖y‖ - ‖x‖ by ring] at this
    exact this.trans (max_le (norm_nonneg _)
      ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)))
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) h1)

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem continuous_cutoffR (R : ℝ) : Continuous (cutoffR (E := E) R) := by
  unfold cutoffR
  fun_prop

/-- The truncated field `χ_R v`, equal to `v` on `B_R`. -/
noncomputable def cutoffField (R : ℝ) (v : ℝ → E → E) (t : ℝ) (y : E) : E := cutoffR R y • v t y

omit [CompleteSpace E] in
/-- On `[a, b]`, `χ_R v` satisfies the global Carathéodory conditions with `ℓ' = m_{R+1} + ℓ_{R+1}`. -/
theorem LocCaratheodoryOn.exists_caratheodoryOn_cutoff (h : LocCaratheodoryOn v a b)
    (hab : a ≤ b) {R : ℝ} (hR : 0 ≤ R) : ∃ ℓ', CaratheodoryOn (cutoffField R v) ℓ' a b := by
  obtain ⟨m, ℓ, hm, hℓ, hb⟩ := h.bound (R + 1)
  have hin : ∀ {y : E}, cutoffR R y ≠ 0 → y ∈ Metric.closedBall (0 : E) (R + 1) := fun {y} hy ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hc
    exact hy (cutoffR_eq_zero (le_of_lt (not_le.1 hc)))
  refine ⟨fun t ↦ m t + ℓ t, ?_⟩
  have hm0 : ∀ t ∈ Icc a b, 0 ≤ m t := fun t ht ↦
    (norm_nonneg _).trans ((hb t ht).2 0 (Metric.mem_closedBall_self (by linarith))).1
  refine
    { measurable := ((continuous_cutoffR R).measurable.comp measurable_snd).smul h.measurable
      nonneg := fun t ht ↦ add_nonneg (hm0 t ht) (hb t ht).1
      lip := fun t ht x y ↦ ?_
      integrable_lip := hm.add hℓ
      integrable_zero := ?_ }
  · -- the Lipschitz bound, by cases on the supports
    have key : ∀ x y : E, x ∈ Metric.closedBall (0 : E) (R + 1) →
        ‖cutoffField R v t x - cutoffField R v t y‖ ≤ (m t + ℓ t) * ‖x - y‖ := by
      intro x y hx
      by_cases hy : cutoffR R y = 0
      · simp only [cutoffField, hy, zero_smul, sub_zero, norm_smul]
        have h1 := (hb t ht).2 x hx
        calc ‖cutoffR R x‖ * ‖v t x‖ = |cutoffR R x - cutoffR R y| * ‖v t x‖ := by
              rw [hy, sub_zero, Real.norm_eq_abs]
          _ ≤ ‖x - y‖ * m t := mul_le_mul (abs_cutoffR_sub_le R x y) h1.1 (norm_nonneg _)
              (norm_nonneg _)
          _ ≤ (m t + ℓ t) * ‖x - y‖ := by nlinarith [(hb t ht).1, norm_nonneg (x - y)]
      · have hy' := hin hy
        have h1 := (hb t ht).2 x hx
        have hxy : cutoffField R v t x - cutoffField R v t y =
            (cutoffR R x - cutoffR R y) • v t x + cutoffR R y • (v t x - v t y) := by
          simp only [cutoffField, sub_smul, smul_sub]; abel
        rw [hxy]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (cutoffR_mem R y).1]
        have h2 := abs_cutoffR_sub_le R x y
        have h3 := h1.2 y hy'
        have h4 := cutoffR_mem R y
        calc |cutoffR R x - cutoffR R y| * ‖v t x‖ + cutoffR R y * ‖v t x - v t y‖
            ≤ ‖x - y‖ * m t + 1 * (ℓ t * ‖x - y‖) :=
              add_le_add (mul_le_mul h2 h1.1 (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul h4.2 h3 (norm_nonneg _) zero_le_one)
          _ = (m t + ℓ t) * ‖x - y‖ := by ring
    by_cases hx : cutoffR R x = 0
    · by_cases hy : cutoffR R y = 0
      · simp only [cutoffField, hx, hy, zero_smul, sub_self, norm_zero]
        exact mul_nonneg (add_nonneg (hm0 t ht) (hb t ht).1) (norm_nonneg _)
      · rw [← norm_neg, neg_sub, norm_sub_rev x y]
        exact key y x (hin hy)
    · exact key x y (hin hx)
  · refine (hm.norm).mono_fun' ?_ ?_
    · exact ((((continuous_cutoffR R).measurable.comp measurable_const).smul
        (h.measurable.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have ht' : t ∈ Icc a b := by
        rw [uIoc_of_le hab] at ht; exact Ioc_subset_Icc_self ht
      have h1 := ((hb t ht').2 0 (Metric.mem_closedBall_self (by linarith))).1
      simp only [cutoffField, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoffR_mem R (0 : E)).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffR_mem R 0).2).trans
        (h1.trans (le_abs_self _))

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- `{t | X([a, t]) ⊆ K}` is closed for continuous `X`, closed `K` and `X(a) ∈ K`. -/
theorem isClosed_setOf_forall_Icc {X : ℝ → E} (hX : Continuous X) {K : Set E} (hK : IsClosed K)
    (ha : X a ∈ K) : IsClosed {t | ∀ u ∈ Icc a t, X u ∈ K} := by
  rw [← closure_subset_iff_isClosed]
  intro t ht
  have hlt : ∀ u, a ≤ u → u < t → X u ∈ K := fun u hau hut ↦ by
    obtain ⟨t', ht'u, ht's⟩ := mem_closure_iff_nhds.1 ht (Ioi u) (Ioi_mem_nhds hut)
    exact ht's u ⟨hau, le_of_lt ht'u⟩
  intro u hu
  rcases hu.2.lt_or_eq with hut | rfl
  · exact hlt u hu.1 hut
  · rcases hu.1.lt_or_eq with hau | rfl
    · have hev : ∀ᶠ w in 𝓝[<] u, X w ∈ K := by
        filter_upwards [Ioo_mem_nhdsLT hau] with w hw
        exact hlt w hw.1.le hw.2
      exact hK.mem_of_tendsto ((hX.tendsto u).mono_left nhdsWithin_le_nhds) hev
    · exact ha

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A solution that stays in `B_R` solves the equation for the truncated field `χ_R v`. -/
theorem IsODESolOn.cutoff {x : E} {γ : ℝ → E} {t R : ℝ} (h : IsODESolOn v a t x γ)
    (hR : ∀ u ∈ Icc a t, ‖γ u‖ ≤ R) : IsODESolOn (cutoffField R v) a t x γ := by
  refine ⟨h.1, fun u hu ↦ ?_⟩
  rw [h.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hu.1] at hτ
  simp [cutoffField, cutoffR_eq_one (hR τ ⟨hτ.1, hτ.2.trans hu.2⟩)]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Conversely, a solution for `χ_R v` that stays in `B_R` solves the equation for `v`. -/
theorem IsODESolOn.of_cutoff {x : E} {γ : ℝ → E} {t R : ℝ}
    (h : IsODESolOn (cutoffField R v) a t x γ) (hR : ∀ u ∈ Icc a t, ‖γ u‖ ≤ R) :
    IsODESolOn v a t x γ := by
  refine ⟨h.1, fun u hu ↦ ?_⟩
  rw [h.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hu.1] at hτ
  simp [cutoffField, cutoffR_eq_one (hR τ ⟨hτ.1, hτ.2.trans hu.2⟩)]

omit [CompleteSpace E] in
/-- **Uniqueness under the local condition (8.1.8).** -/
theorem LocCaratheodoryOn.unique (h : LocCaratheodoryOn v a b) {t : ℝ} (ht : t ∈ Icc a b) {x : E}
    {γ η : ℝ → E} (hγ : IsODESolOn v a t x γ) (hη : IsODESolOn v a t x η) :
    ∀ u ∈ Icc a t, γ u = η u := by
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn
    hγ.1.continuousOn
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn
    hη.1.continuousOn
  set R := max (max R₁ R₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  obtain ⟨ℓ', hC⟩ := h.exists_caratheodoryOn_cutoff hab hR0
  have hC' := hC.mono le_rfl ht.2 ht.1
  have hγ' := hγ.cutoff (R := R) fun u hu ↦ (hR₁ u hu).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hη' := hη.cutoff (R := R) fun u hu ↦ (hR₂ u hu).trans ((le_max_right _ _).trans (le_max_left _ _))
  intro u hu
  have := hC'.norm_sub_le hγ'.1 hη'.1 hγ'.2 hη'.2 u hu
  rw [sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **Bounded solutions are global** (Lemma 8.1.4): under (8.1.8), if all solutions starting from `x` on
subintervals `[a, t] ⊆ [a, b]` stay in `B_R`, there is a solution on all of `[a, b]`. -/
theorem LocCaratheodoryOn.exists_of_bound (h : LocCaratheodoryOn v a b) (hab : a ≤ b) (x : E)
    {R : ℝ} (hR : ∀ t ∈ Icc a b, ∀ γ, IsODESolOn v a t x γ → ∀ u ∈ Icc a t, ‖γ u‖ ≤ R) :
    ∃ γ, IsODESolOn v a b x γ := by
  have hx : ‖x‖ ≤ R := hR a ⟨le_rfl, hab⟩ (fun _ ↦ x)
    ⟨continuous_const, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]; simp⟩ a ⟨le_rfl, le_rfl⟩
  have hR0 : 0 ≤ R + 1 := by linarith [norm_nonneg x]
  obtain ⟨ℓ', hC⟩ := h.exists_caratheodoryOn_cutoff hab hR0
  have hXc := hC.continuous_solution hab x
  have hXe := hC.solution_eq hab x
  set X := hC.solution hab x
  set s := {t | ∀ u ∈ Icc a t, X u ∈ Metric.closedBall (0 : E) (R + 1)}
  have hXa : X a = x := by rw [hXe a ⟨le_rfl, hab⟩]; simp
  have hsol : ∀ t ∈ s ∩ Icc a b, IsODESolOn v a t x X := fun t ht ↦
    IsODESolOn.of_cutoff (R := R + 1) ⟨hXc, fun u hu ↦ hXe u ⟨hu.1, hu.2.trans ht.2.2⟩⟩
      fun u hu ↦ mem_closedBall_zero_iff.1 (ht.1 u hu)
  have hclosed : IsClosed (s ∩ Icc a b) :=
    (isClosed_setOf_forall_Icc hXc Metric.isClosed_closedBall
      (by rw [hXa, mem_closedBall_zero_iff]; linarith)).inter isClosed_Icc
  have has : a ∈ s := fun u hu ↦ by
    rw [le_antisymm hu.2 hu.1, hXa, mem_closedBall_zero_iff]; linarith
  have hgt : ∀ t ∈ s ∩ Ico a b, s ∈ 𝓝[>] t := by
    intro t ht
    have htb : t ∈ s ∩ Icc a b := ⟨ht.1, Ico_subset_Icc_self ht.2⟩
    have hbd := hR t htb.2 X (hsol t htb)
    have hlt : ‖X t‖ < R + 1 := by linarith [hbd t ⟨ht.2.1, le_rfl⟩]
    have hev : ∀ᶠ u in 𝓝 t, ‖X u‖ < R + 1 :=
      (hXc.norm.tendsto t).eventually (gt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨t + ε, mem_Ioi.2 (by linarith), fun t' ht' u hu ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    rcases le_or_gt u t with hut | hut
    · linarith [hbd u ⟨hu.1, hut⟩]
    · refine (hball u ?_).le
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith [hu.2, ht'.2]⟩
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin has hgt
  exact ⟨X, hsol b ⟨hsub ⟨hab, le_rfl⟩, hab, le_rfl⟩⟩

end Local

/-! ### Dependence on the initial point and the existence interval -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {v : ℝ → E → E} {a b : ℝ}

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem IsODESolOn.exists_bound {x : E} {γ : ℝ → E} {t : ℝ} (hγ : IsODESolOn v a t x γ) :
    ∃ R, 0 ≤ R ∧ ∀ u ∈ Icc a t, ‖γ u‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn
    hγ.1.continuousOn
  exact ⟨max R 0, le_max_right _ _, fun u hu ↦ (hR u hu).trans (le_max_left _ _)⟩

/-- **Continuous dependence on the initial point.** Under (8.1.8), if `x` has a solution on `[a, t]`, then so
has every `y` close to `x`, and the solutions are uniformly Lipschitz-close: the set of initial points with a
solution on `[a, t]` is open and the flow `x ↦ X_u(x)` is locally Lipschitz on it. -/
theorem LocCaratheodoryOn.exists_nhds_sol (h : LocCaratheodoryOn v a b) {t : ℝ} (ht : t ∈ Icc a b)
    {x : E} {γ : ℝ → E} (hγ : IsODESolOn v a t x γ) :
    ∃ δ > 0, ∃ L > 0, ∀ y : E, ‖y - x‖ < δ → ∃ η, IsODESolOn v a t y η ∧
      ∀ u ∈ Icc a t, ‖η u - γ u‖ ≤ L * ‖y - x‖ := by
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨R, hR0, hR⟩ := hγ.exists_bound
  obtain ⟨ℓ', hC⟩ := h.exists_caratheodoryOn_cutoff hab (R := R + 1) (by linarith)
  have hCt := hC.mono le_rfl ht.2 ht.1
  set L := Real.exp (∫ τ in a..t, ℓ' τ)
  have hL : 0 < L := Real.exp_pos _
  have hγc := hγ.cutoff (R := R + 1) fun u hu ↦ (hR u hu).trans (by linarith)
  refine ⟨L⁻¹, inv_pos.2 hL, L, hL, fun y hy ↦ ?_⟩
  set Y := hCt.solution ht.1 y
  have hYc := hCt.continuous_solution ht.1 y
  have hYe := hCt.solution_eq ht.1 y
  have hdist : ∀ u ∈ Icc a t, ‖Y u - γ u‖ ≤ L * ‖y - x‖ := fun u hu ↦ by
    refine (hCt.norm_sub_le hYc hγc.1 hYe hγc.2 u hu).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hCt.primitive_le hu ⟨ht.1, le_rfl⟩ hu.2))
      (norm_nonneg _)
  have hsmall : L * ‖y - x‖ < 1 := by
    calc L * ‖y - x‖ < L * L⁻¹ := mul_lt_mul_of_pos_left hy hL
      _ = 1 := mul_inv_cancel₀ hL.ne'
  refine ⟨Y, IsODESolOn.of_cutoff (R := R + 1) ⟨hYc, hYe⟩ fun u hu ↦ ?_, hdist⟩
  calc ‖Y u‖ ≤ ‖γ u‖ + ‖Y u - γ u‖ := by simpa using norm_le_insert' (Y u) (γ u)
    _ ≤ R + 1 := by linarith [hR u hu, hdist u hu]

/-- **The existence interval is relatively open** (Lemma 8.1.4): a solution on `[a, t]` with `t < b`
extends to a solution on `[a, t']` for some `t' > t`. -/
theorem LocCaratheodoryOn.exists_sol_gt (h : LocCaratheodoryOn v a b) {t : ℝ} (ht : t ∈ Ico a b)
    {x : E} {γ : ℝ → E} (hγ : IsODESolOn v a t x γ) :
    ∃ t' ∈ Ioc t b, ∃ η, IsODESolOn v a t' x η := by
  have hab : a ≤ b := ht.1.trans ht.2.le
  obtain ⟨R, hR0, hR⟩ := hγ.exists_bound
  obtain ⟨ℓ', hC⟩ := h.exists_caratheodoryOn_cutoff hab (R := R + 1) (by linarith)
  have hXc := hC.continuous_solution hab x
  have hXe := hC.solution_eq hab x
  set X := hC.solution hab x
  have hγc := hγ.cutoff (R := R + 1) fun u hu ↦ (hR u hu).trans (by linarith)
  -- `X = γ` on `[a, t]`
  have hXγ : ∀ u ∈ Icc a t, X u = γ u := by
    have hCt := hC.mono le_rfl ht.2.le ht.1
    intro u hu
    have := hCt.norm_sub_le hXc hγc.1 (fun s hs ↦ hXe s ⟨hs.1, hs.2.trans ht.2.le⟩) hγc.2 u hu
    rw [sub_self, norm_zero, zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hlt : ‖X t‖ < R + 1 := by
    rw [hXγ t ⟨ht.1, le_rfl⟩]; linarith [hR t ⟨ht.1, le_rfl⟩]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hXc.norm.tendsto t).eventually (gt_mem_nhds hlt))
  set t' := min (t + ε / 2) b
  have ht't : t < t' := lt_min (by linarith) ht.2
  refine ⟨t', ⟨ht't, min_le_right _ _⟩, X, IsODESolOn.of_cutoff (R := R + 1)
    ⟨hXc, fun u hu ↦ hXe u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩⟩ fun u hu ↦ ?_⟩
  rcases le_or_gt u t with hut | hut
  · rw [hXγ u ⟨hu.1, hut⟩]; linarith [hR u ⟨hu.1, hut⟩]
  · refine (hball u ?_).le
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith [hu.2, min_le_left (t + ε / 2) b]⟩

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The speed bound behind the first half of (8.1.11): `‖γ(u) − γ(s)‖ ≤ ∫_s^u m` when `‖v_τ(γ τ)‖ ≤ m(τ)`. -/
theorem IsODESolOn.norm_sub_le_integral {x : E} {γ : ℝ → E} {t : ℝ} (hγ : IsODESolOn v a t x γ)
    {m : ℝ → ℝ} (hint : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a t)
    (hm : IntervalIntegrable m volume a t) (hle : ∀ τ ∈ Icc a t, ‖v τ (γ τ)‖ ≤ m τ)
    {s u : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hu : u ≤ t) :
    ‖γ u - γ s‖ ≤ ∫ τ in s..u, m τ := by
  have hss : uIcc s u ⊆ uIcc a t := by
    rw [uIcc_of_le hsu, uIcc_of_le (hs.trans (hsu.trans hu))]; exact Icc_subset_Icc hs hu
  have has : uIcc a s ⊆ uIcc a t := by
    rw [uIcc_of_le hs, uIcc_of_le (hs.trans (hsu.trans hu))]; exact Icc_subset_Icc le_rfl (hsu.trans hu)
  rw [hγ.2 u ⟨hs.trans hsu, hu⟩, hγ.2 s ⟨hs, hsu.trans hu⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint.mono_set (by
      rw [uIcc_of_le (hs.trans hsu), uIcc_of_le (hs.trans (hsu.trans hu))]
      exact Icc_subset_Icc le_rfl hu)) (hint.mono_set has)]
  refine (intervalIntegral.norm_integral_le_integral_norm hsu).trans ?_
  exact intervalIntegral.integral_mono_on hsu (hint.mono_set hss).norm (hm.mono_set hss)
    fun τ hτ ↦ hle τ ⟨hs.trans hτ.1, hτ.2.trans hu⟩

end Flow

end GradientFlows
