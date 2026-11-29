module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.G.Cone

/-!
# Section 3.1: the planar lemma (`tr:planar`)

Paper: `sec-transfer.tex`, Lemma `tr:planar` and the inequalities `tr:eq-chord`,
`tr:eq-support`, `tr:eq-midpoint`.

## Statement proved here (`tr_planar`)

The plane is `ℂ` with its Euclidean distance; `polar θ r = r e^{iθ}`
(`polar_eq_mul_exp`); `sector δ = {r e^{iθ} : r > 0, θ ∈ [0,δ]}` is the paper's `S_δ`.
For `0 < δ < π`, `Λ C : ℝ` and `Φ : ℂ → EReal`:

* `Φ ≠ -∞` on `S_δ` (the codomain `(-∞,+∞]`),
* `Φ` lower semicontinuous on `S_δ`,
* `Φ - (Λ/2)|x|²` convex on `S_δ`, in the form: for all `a b ∈ S_δ` the Sec2 inequality
  `EndpointInequality Φ Λ (seg a b)` holds along the segment `seg a b`
  (`endpointInequality_seg_iff` shows that this is literally
  `Φ((1-t)a+tb) - (Λ/2)|(1-t)a+tb|² ≤ (1-t)(Φ a - (Λ/2)|a|²) + t(Φ b - (Λ/2)|b|²)`
  whenever `Φ a, Φ b < ∞`; `endpointInequality_seg_of_convexOn` derives it from Mathlib's
  `ConvexOn` for a real-valued `Φ`),
* `Φ(e^{iθ}) < ∞` for `θ ∈ [0,δ]`,
* `rightDerivAtOne (r ↦ Φ(r e^{iθ})) ≤ C` for `θ ∈ [0,δ]`,

imply that `θ ↦ Φ(e^{iθ}) - ((Λ-C)/2) θ²` is `ConvexOn ℝ (Icc 0 δ)`.  Both signs of
`C - Λ` are covered, and `Φ` is extended-valued.

## Differences from the paper's statement

1. The radial derivative `∂_r⁺Φ(e^{iθ})` is `rightDerivAtOne`, the **lower limit**
   (`liminf`) as `h ↓ 0` of the difference quotient, computed in `EReal`.  When the limit of
   the paper exists it equals the `liminf`, so the hypothesis here is the paper's (and is
   formally weaker if the limit is not known to exist).
2. Convexity of `Φ - (Λ/2)|·|²` is stated as the three-point inequality along segments
   (see above), which is how the paper uses it and which makes sense for extended values.
3. Convexity of the set `S_δ` is not needed and not proved; the hypothesis `0 < δ` is not
   needed either.
4. Lower semicontinuity of `Φ` is used only along the unit arc.

## Contents

* scalar part (ported from `LscTransfer.lean` of an earlier development by codex, `Transfer.lean`):
  a lower semicontinuous real function with a vanishing quadratic midpoint error is convex;
  `semiconvexOn_of_cosine_midpoints`
* `radialQuot`, `rightDerivAtOne`; `radial_support`: the supporting-line inequality
  `tr:eq-support` from three-point convexity along a ray and `rightDerivAtOne ≤ C`
  (replaces `RadialSupport.lean` of an earlier development by codex, which assumed a finite real derivative)
* `polar`, `seg`, `sector`, `closedSector` and their elementary geometry; `chord_point`
* `tr_planar`
-/

@[expose] public section

namespace EVIPaper.Sec3

open Set Filter Topology
open EVIPaper.Sec2

/-! ### Scalar part: lower semicontinuity and midpoint inequalities -/

/-- A finite sequence with strict interior midpoint inequalities has no positive
maximum if its endpoint values are nonpositive. -/
theorem nonpos_of_discrete_strict_midpoints {F : ℕ → ℝ} {N : ℕ}
    (h₀ : F 0 ≤ 0) (hN : F N ≤ 0)
    (hstep : ∀ i, 0 < i → i < N → F i < (F (i - 1) + F (i + 1)) / 2) :
    ∀ i, i ≤ N → F i ≤ 0 := by
  intro i hi
  by_contra hnot
  obtain ⟨j, hj, hjmax⟩ := (Finset.range (N + 1)).exists_max_image F
    (by simp)
  have hjN : j ≤ N := by simpa using hj
  have hjpos : 0 < F j := lt_of_lt_of_le (lt_of_not_ge hnot) (hjmax i (by simp [hi]))
  have hj0 : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    subst j
    linarith
  have hjlt : j < N := by
    by_contra h
    have he : j = N := by omega
    subst j
    linarith
  have hl := hjmax (j - 1) (by simp; omega)
  have hr := hjmax (j + 1) (by simp; omega)
  have hm := hstep j hj0 hjlt
  linarith

/-- A sufficiently small midpoint error bounds every point of a finite uniform grid.
This step needs no continuity or semicontinuity of the function. -/
theorem grid_quadratic_bound {f e : ℝ → ℝ} {N : ℕ} {ε : ℝ}
    (hN : 0 < N) (herr : 4 * e (2 / (N : ℝ)) < ε)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f ((x + y) / 2) ≤ (f x + f y) / 2 + e (y - x) * (y - x) ^ 2)
    (h₀ : f 0 ≤ 0) (h₁ : f 1 ≤ 0) :
    ∀ i, i ≤ N → f ((i : ℝ) / N) ≤ ε * ((i : ℝ) / N) * (1 - (i : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let p : ℕ → ℝ := fun i ↦ (i : ℝ) / N
  let F : ℕ → ℝ := fun i ↦ f (p i) - ε * p i * (1 - p i)
  have hp (i : ℕ) (hi : i ≤ N) : p i ∈ Icc (0 : ℝ) 1 := by
    dsimp [p]
    refine ⟨by positivity, (div_le_one hn).2 ?_⟩
    exact_mod_cast hi
  have hF₀ : F 0 ≤ 0 := by simpa [F, p] using h₀
  have hFN : F N ≤ 0 := by simpa [F, p, hn.ne'] using h₁
  have hstep (i : ℕ) (hi0 : 0 < i) (hiN : i < N) :
      F i < (F (i - 1) + F (i + 1)) / 2 := by
    have hl : p (i - 1) = p i - 1 / (N : ℝ) := by
      dsimp [p]
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
      ring
    have hr : p (i + 1) = p i + 1 / (N : ℝ) := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      ring
    have hm := hmid (p (i - 1)) (hp _ (by omega)) (p (i + 1)) (hp _ (by omega))
    rw [hl, hr] at hm
    rw [show (p i - 1 / (N : ℝ) + (p i + 1 / (N : ℝ))) / 2 = p i by ring,
      show p i + 1 / (N : ℝ) - (p i - 1 / (N : ℝ)) = 2 / (N : ℝ) by ring] at hm
    have hstrict : 0 < (ε - 4 * e (2 / (N : ℝ))) * (1 / (N : ℝ)) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (by positivity))
    dsimp [F]
    rw [hl, hr]
    simp only [div_eq_mul_inv, one_mul] at hm hstrict ⊢
    nlinarith
  intro i hi
  exact sub_nonpos.mp (nonpos_of_discrete_strict_midpoints hF₀ hFN hstep i hi)

/-- Lower semicontinuity passes the finite-grid bounds to every point of the interval.
The coefficient of the quadratic midpoint error need only tend continuously to zero. -/
theorem nonpos_of_vanishing_midpoint_error {f e : ℝ → ℝ}
    (hf : LowerSemicontinuousOn f (Icc (0 : ℝ) 1))
    (he : ContinuousAt e 0) (he₀ : e 0 = 0)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f ((x + y) / 2) ≤ (f x + f y) / 2 + e (y - x) * (y - x) ^ 2)
    (h₀ : f 0 ≤ 0) (h₁ : f 1 ≤ 0) : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 0 := by
  intro t ht
  by_contra hnot
  have htpos : 0 < f t := lt_of_not_ge hnot
  let ε : ℝ := f t / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hfnear : ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) 1 → f t / 2 < f u :=
    eventually_nhdsWithin_iff.mp (hf t ht (f t / 2) (by linarith))
  obtain ⟨δf, hδf, hfδ⟩ := Metric.eventually_nhds_iff.mp hfnear
  have henear : ∀ᶠ u in 𝓝 (0 : ℝ), e u < ε / 4 :=
    Filter.Tendsto.eventually_lt_const (by rw [he₀]; positivity) he
  obtain ⟨δe, hδe, heδ⟩ := Metric.eventually_nhds_iff.mp henear
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (max (2 / δe) (1 / δf)))
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hn
  have hNe : 2 / δe < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNf : 1 / δf < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hmesh : 1 / (N : ℝ) < δf := by
    apply (div_lt_iff₀ hn).2
    have h := (div_lt_iff₀ hδf).1 hNf
    nlinarith
  have hstep : 2 / (N : ℝ) < δe := by
    apply (div_lt_iff₀ hn).2
    have h := (div_lt_iff₀ hδe).1 hNe
    nlinarith
  have herr : 4 * e (2 / (N : ℝ)) < ε := by
    have h := heδ (show dist (2 / (N : ℝ)) 0 < δe by
      simpa [Real.dist_eq, abs_of_pos (by positivity : 0 < 2 / (N : ℝ))] using hstep)
    linarith
  let m : ℕ := ⌊t * (N : ℝ)⌋₊
  let p : ℝ := (m : ℝ) / N
  have hmN : m ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith [ht.2]
  have hfloor : (m : ℝ) ≤ t * N := Nat.floor_le (mul_nonneg ht.1 hn.le)
  have hceil : t * (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hpt : p ≤ t := (div_le_iff₀ hn).2 hfloor
  have htclose : t < p + 1 / (N : ℝ) := by
    dsimp [p]
    rw [← add_div]
    exact (lt_div_iff₀ hn).2 hceil
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨hp0, hpt.trans ht.2⟩
  have hpdist : dist p t < δf := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpt)]
    linarith
  have hflower : f t / 2 < f p := hfδ hpdist hp
  have hgrid := grid_quadratic_bound hN0 herr hmid h₀ h₁ m hmN
  change f p ≤ ε * p * (1 - p) at hgrid
  have hprod : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg p]
  have hsmall := mul_le_mul_of_nonneg_left hprod hε.le
  dsimp [ε] at hgrid hsmall
  nlinarith

/-- A finite lower semicontinuous function with a vanishing quadratic midpoint error
is convex on any convex subset of the real line. -/
theorem convexOn_of_vanishing_midpoint_error {s : Set ℝ} {f e : ℝ → ℝ}
    (hs : Convex ℝ s) (hf : LowerSemicontinuousOn f s)
    (he : ContinuousAt e 0) (he₀ : e 0 = 0)
    (hmid : ∀ x ∈ s, ∀ y ∈ s,
      f ((x + y) / 2) ≤ (f x + f y) / 2 + e (y - x) * (y - x) ^ 2) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let p : ℝ → ℝ := fun t ↦ (1 - t) * x + t * y
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ s := by
    intro t ht
    exact hs hx hy (by linarith [ht.2]) ht.1 (by ring)
  let F : ℝ → ℝ := fun t ↦ f (p t) - ((1 - t) * f x + t * f y)
  let E : ℝ → ℝ := fun t ↦ e (t * (y - x)) * (y - x) ^ 2
  have hF : LowerSemicontinuousOn F (Icc (0 : ℝ) 1) := by
    have hpcont : ContinuousOn p (Icc (0 : ℝ) 1) := by dsimp [p]; fun_prop
    have hline : ContinuousOn (fun t : ℝ ↦ -((1 - t) * f x + t * f y))
        (Icc (0 : ℝ) 1) := by fun_prop
    simpa only [F, Function.comp_def, sub_eq_add_neg] using
      (hf.comp hpcont hp).add hline.lowerSemicontinuousOn
  have hE : ContinuousAt E 0 := by
    have hc : ContinuousAt (fun t : ℝ ↦ e (t * (y - x))) 0 := by
      apply he.comp_of_eq (by fun_prop)
      simp
    exact hc.mul continuousAt_const
  have hE₀ : E 0 = 0 := by simp [E, he₀]
  have hFmid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      F ((u + v) / 2) ≤ (F u + F v) / 2 + E (v - u) * (v - u) ^ 2 := by
    intro u hu v hv
    have h := hmid (p u) (hp u hu) (p v) (hp v hv)
    have heq : p ((u + v) / 2) = (p u + p v) / 2 := by dsimp [p]; ring
    have hdiff : p v - p u = (v - u) * (y - x) := by dsimp [p]; ring
    rw [hdiff] at h
    dsimp [F, E]
    rw [heq]
    nlinarith
  have hF₀ : F 0 ≤ 0 := by simp [F, p]
  have hF₁ : F 1 ≤ 0 := by simp [F, p]
  have hbound := nonpos_of_vanishing_midpoint_error hF hE hE₀ hFmid hF₀ hF₁
    b ⟨hb, by linarith⟩
  have ha' : 1 - b = a := by linarith
  dsimp [F, p] at hbound
  rw [ha'] at hbound
  linarith

/-- Lower semicontinuous midpoint convexity implies full convexity, without a
continuity assumption or an interval-closedness assumption. -/
theorem convexOn_of_lsc_midpoint {s : Set ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hf : LowerSemicontinuousOn f s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ s f := by
  apply convexOn_of_vanishing_midpoint_error (e := fun _ ↦ 0) hs hf
    continuousAt_const rfl
  simpa using hmid

/-- The cosine defect in terms of the continuous `sinc` function. -/
theorem cosine_defect_eq_sinc (δ : ℝ) :
    1 - Real.cos (δ / 2) = δ ^ 2 / 8 * Real.sinc (δ / 4) ^ 2 := by
  by_cases hδ : δ = 0
  · simp [hδ]
  have hne : δ / 4 ≠ 0 := div_ne_zero hδ (by norm_num)
  rw [Real.sinc_of_ne_zero hne]
  have htrig := Real.sin_sq_eq_half_sub (δ / 4)
  rw [show 2 * (δ / 4) = δ / 2 by ring] at htrig
  field_simp
  nlinarith

/-- **Scalar transfer** (inequality `tr:eq-midpoint` ⇒ conclusion of `tr:planar`), for a
finite lower semicontinuous `g` and either sign of `K`: if
`g((x+y)/2) ≤ (g x + g y)/2 + K (1 - cos((y-x)/2))` on a convex set, then
`g + (K/2) x²` is convex there. -/
theorem semiconvexOn_of_cosine_midpoints {s : Set ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hs : Convex ℝ s) (hg : LowerSemicontinuousOn g s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s,
      g ((x + y) / 2) ≤ (g x + g y) / 2 + K * (1 - Real.cos ((y - x) / 2))) :
    ConvexOn ℝ s (fun x ↦ g x + K / 2 * x ^ 2) := by
  let e : ℝ → ℝ := fun δ ↦ K / 8 * (Real.sinc (δ / 4) ^ 2 - 1)
  have he : ContinuousAt e 0 := by dsimp [e]; fun_prop
  have he₀ : e 0 = 0 := by simp [e]
  have hquad : ContinuousOn (fun x : ℝ ↦ K / 2 * x ^ 2) s := by fun_prop
  apply convexOn_of_vanishing_midpoint_error hs (hg.add hquad.lowerSemicontinuousOn) he he₀
  intro x hx y hy
  have h := hmid x hx y hy
  rw [cosine_defect_eq_sinc] at h
  dsimp [e]
  nlinarith

/-- The real-valued trace of an extended-valued lower semicontinuous function that is finite
on `s` is lower semicontinuous on `s`. -/
theorem lowerSemicontinuousOn_toReal {α : Type*} [TopologicalSpace α] {f : α → EReal}
    {s : Set α} (hf : LowerSemicontinuousOn f s) (hfin : ∀ x ∈ s, f x ≠ ⊤ ∧ f x ≠ ⊥) :
    LowerSemicontinuousOn (fun x => (f x).toReal) s := by
  intro x hx y hy
  have hy' : (y : EReal) < f x := by
    rw [← EReal.coe_toReal (hfin x hx).1 (hfin x hx).2]
    exact EReal.coe_lt_coe_iff.2 hy
  filter_upwards [hf x hx y hy', self_mem_nhdsWithin] with x' h1 h2
  rw [← EReal.coe_toReal (hfin x' h2).1 (hfin x' h2).2] at h1
  exact EReal.coe_lt_coe_iff.1 h1

/-! ### The one-sided radial derivative and the supporting-line inequality -/

/-- The difference quotient `(ψ(1+h) - ψ(1))/h` of an extended-valued radial profile, in
`EReal`.  Meaningful for `h > 0` and `ψ 1` finite. -/
noncomputable def radialQuot (ψ : ℝ → EReal) (h : ℝ) : EReal :=
  ((h⁻¹ : ℝ) : EReal) * (ψ (1 + h) - ψ 1)

/-- **The one-sided derivative at radius one** of an extended-valued radial profile `ψ`:
the lower limit of `(ψ(1+h) - ψ(1))/h` as `h ↓ 0`, in `EReal`.  This is the paper's
`∂_r⁺` (`tr:eq-radial-planar`) and `D_r` (`tr:eq-Dr`) whenever the limit exists. -/
noncomputable def rightDerivAtOne (ψ : ℝ → EReal) : EReal :=
  Filter.liminf (radialQuot ψ) (𝓝[>] 0)

/-- The one-sided derivative at one depends only on the values at positive radii. -/
theorem rightDerivAtOne_congr {ψ ψ' : ℝ → EReal} (h : ∀ r : ℝ, 0 < r → ψ r = ψ' r) :
    rightDerivAtOne ψ = rightDerivAtOne ψ' := by
  refine Filter.liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0 : ℝ) < u := hu
  unfold radialQuot
  rw [h (1 + u) (by linarith), h 1 one_pos]

/-- If the quotient at `h > 0` is below a real number, the value at `1 + h` is finite and
the real difference quotient is below that number. -/
theorem radialQuot_lt_coe {ψ : ℝ → EReal} {h a c : ℝ} (hh : 0 < h) (h1 : ψ 1 = (a : EReal))
    (hbot : ψ (1 + h) ≠ ⊥) (hlt : radialQuot ψ h < (c : EReal)) :
    ∃ b : ℝ, ψ (1 + h) = (b : EReal) ∧ b - a < c * h := by
  unfold radialQuot at hlt
  rw [h1] at hlt
  generalize ψ (1 + h) = x at hlt hbot ⊢
  induction x with
  | bot => exact absurd rfl hbot
  | coe b =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
    have h2 := mul_lt_mul_of_pos_left hlt hh
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at h2
    exact ⟨b, rfl, by linarith⟩
  | top =>
    rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hh)] at hlt
    exact absurd hlt (not_lt.2 le_top)

/-- If `ψ(1+h) ≤ ψ(1) + c h` then the quotient at `h > 0` is at most `c`. -/
theorem radialQuot_le_coe {ψ : ℝ → EReal} {h a c : ℝ} (hh : 0 < h) (h1 : ψ 1 = (a : EReal))
    (hle : ψ (1 + h) ≤ ((a + c * h : ℝ) : EReal)) : radialQuot ψ h ≤ (c : EReal) := by
  unfold radialQuot
  rw [h1]
  generalize ψ (1 + h) = x at hle ⊢
  induction x with
  | bot =>
    rw [EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 hh)]
    exact bot_le
  | coe b =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hb : b - a ≤ c * h := by
      have := EReal.coe_le_coe_iff.1 hle
      linarith
    have h2 := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hh.le)
    have e : h⁻¹ * (c * h) = c := by field_simp
    linarith
  | top => exact absurd hle (not_le.2 (EReal.coe_lt_top _))

/-- An upper bound for the one-sided derivative: if `ψ(1+h) ≤ ψ(1) + c(h) h` for `h > 0`
and `c(h) → c₀` as `h ↓ 0`, then `rightDerivAtOne ψ ≤ c₀`. -/
theorem rightDerivAtOne_le_of_tendsto {ψ : ℝ → EReal} {a c0 : ℝ} {c : ℝ → ℝ}
    (h1 : ψ 1 = (a : EReal))
    (hle : ∀ h : ℝ, 0 < h → ψ (1 + h) ≤ ((a + c h * h : ℝ) : EReal))
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c0)) : rightDerivAtOne ψ ≤ (c0 : EReal) := by
  have hev : radialQuot ψ ≤ᶠ[𝓝[>] 0] fun h : ℝ => ((c h : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact radialQuot_le_coe hh h1 (hle h hh)
  have hlim : Tendsto (fun h : ℝ => ((c h : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (c0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto c0).comp hc
  calc rightDerivAtOne ψ
      ≤ Filter.liminf (fun h : ℝ => ((c h : ℝ) : EReal)) (𝓝[>] 0) := Filter.liminf_le_liminf hev
    _ = (c0 : EReal) := hlim.liminf_eq

/-- **The supporting-line inequality `tr:eq-support`.**  Let `ψ` be an extended-valued
radial profile on `(0,∞)`, never `-∞`, such that `ψ(a) - (Λ/2)a²` is convex in the
three-point form, finite at `r ∈ (0,1]` and at `1`, with one-sided derivative at one at
most `C`.  Then `ψ(1) ≤ ψ(r) + C (1-r) - (Λ/2)(1-r)²`. -/
theorem radial_support {ψ : ℝ → EReal} {Λ C r : ℝ}
    (hconv : ∀ a b : ℝ, 0 < a → a < b → ψ a < ⊤ → ψ b < ⊤ → ∀ t ∈ Icc (0 : ℝ) 1,
      ψ ((1 - t) * a + t * b) ≤
        (((1 - t) * (ψ a).toReal + t * (ψ b).toReal
          - Λ / 2 * t * (1 - t) * (b - a) ^ 2 : ℝ) : EReal))
    (hbot : ∀ a : ℝ, 0 < a → ψ a ≠ ⊥)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hr : ψ r < ⊤) (h1 : ψ 1 < ⊤)
    (hD : rightDerivAtOne ψ ≤ (C : EReal)) :
    (ψ 1).toReal ≤ (ψ r).toReal + C * (1 - r) - Λ / 2 * (1 - r) ^ 2 := by
  rcases hr1.eq_or_lt with rfl | hlt
  · simp
  have hA' : ψ 1 = (((ψ 1).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_of_lt h1) (hbot 1 one_pos)).symm
  generalize (ψ 1).toReal = A at hA' ⊢
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (|Λ| + 1) := by positivity
  have hfreq : ∃ᶠ h in 𝓝[>] (0 : ℝ), radialQuot ψ h < ((C + ε / 2 : ℝ) : EReal) :=
    Filter.frequently_lt_of_liminf_lt
      (h := lt_of_le_of_lt hD (EReal.coe_lt_coe_iff.2 (by linarith)))
  obtain ⟨h, hq, hh⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hη)).exists
  have hh0 : 0 < h := hh.1
  obtain ⟨B, hB, hBA⟩ := radialQuot_lt_coe hh0 hA' (hbot _ (by linarith)) hq
  have hL : 0 < 1 + h - r := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - r) / (1 + h - r) := ⟨_, rfl⟩
  have htL : t * (1 + h - r) = 1 - r := by
    rw [ht]
    field_simp
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hL.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hL]
    linarith
  have hpt : (1 - t) * r + t * (1 + h) = 1 := by linear_combination htL
  have key := hconv r (1 + h) hr0 (by linarith) hr (by rw [hB]; exact EReal.coe_lt_top _) t
    ⟨ht0, ht1⟩
  rw [hpt, hA', hB, EReal.toReal_coe, EReal.coe_le_coe_iff] at key
  have hmul := mul_le_mul_of_nonneg_left key hL.le
  have h1t : (1 - t) * (1 + h - r) = h := by linear_combination -htL
  have e : (1 + h - r) * ((1 - t) * (ψ r).toReal + t * B
        - Λ / 2 * t * (1 - t) * (1 + h - r) ^ 2)
      = h * (ψ r).toReal + (1 - r) * B - Λ / 2 * (1 - r) * h * (1 + h - r) := by
    linear_combination ((ψ r).toReal - Λ / 2 * (1 - r) * (1 + h - r)) * h1t
      + (B - Λ / 2 * (1 + h - r) * ((1 - t) * (1 + h - r))) * htL
  rw [e] at hmul
  have hB' : (1 - r) * B ≤ (1 - r) * (A + (C + ε / 2) * h) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hmain : h * A ≤
      h * ((ψ r).toReal + (1 - r) * (C + ε / 2) - Λ / 2 * (1 - r) * (1 + h - r)) := by
    linarith
  have hA2 := le_of_mul_le_mul_left hmain hh0
  have hrh : 0 ≤ r * h := mul_nonneg hr0.le hh0.le
  have hs0 : 0 ≤ (1 - r) * h := mul_nonneg (by linarith) hh0.le
  have hs1 : (1 - r) * h ≤ ε / (|Λ| + 1) := by linarith [hh.2]
  have hΛ1 : -Λ * ((1 - r) * h) ≤ |Λ| * ((1 - r) * h) :=
    mul_le_mul_of_nonneg_right (neg_le_abs Λ) hs0
  have hΛ2 : |Λ| * ((1 - r) * h) ≤ |Λ| * (ε / (|Λ| + 1)) :=
    mul_le_mul_of_nonneg_left hs1 (abs_nonneg Λ)
  have hΛ3 : |Λ| * (ε / (|Λ| + 1)) ≤ ε := by
    have e3 : (|Λ| + 1) * (ε / (|Λ| + 1)) = ε := by field_simp
    linarith [hη.le]
  have hε2 : (1 - r) * (ε / 2) ≤ ε / 2 := by
    have := mul_nonneg hr0.le hε.le
    linarith
  linarith

/-! ### The plane: polar coordinates, segments, sectors -/

/-- Polar coordinates in the plane `ℂ`: `polar θ r = r e^{iθ}` (angle first). -/
noncomputable def polar (θ r : ℝ) : ℂ := ⟨r * Real.cos θ, r * Real.sin θ⟩

@[simp] theorem polar_re (θ r : ℝ) : (polar θ r).re = r * Real.cos θ := rfl

@[simp] theorem polar_im (θ r : ℝ) : (polar θ r).im = r * Real.sin θ := rfl

/-- `polar θ r` is the complex number `r e^{iθ}`. -/
theorem polar_eq_mul_exp (θ r : ℝ) :
    polar θ r = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im]

/-- Law of cosines in polar coordinates. -/
theorem dist_polar_sq (θ η r s : ℝ) :
    dist (polar θ r) (polar η s) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - η) := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im, polar_re, polar_im]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq η
  linear_combination r ^ 2 * h1 + s ^ 2 * h2

/-- Distance along a ray. -/
theorem dist_polar_same_sq (θ a b : ℝ) : dist (polar θ a) (polar θ b) ^ 2 = (b - a) ^ 2 := by
  rw [dist_polar_sq, sub_self, Real.cos_zero]
  ring

theorem norm_polar (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖polar θ r‖ = r := by
  refine eq_of_sq_eq_sq (norm_nonneg _) hr ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [polar_re, polar_im]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Every complex number is given by its polar coordinates `(arg z, ‖z‖)`. -/
theorem eq_polar_arg_norm (z : ℂ) : z = polar (Complex.arg z) ‖z‖ := by
  apply Complex.ext
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm

/-- The argument of `r e^{iθ}` is `θ` for `r > 0`, `θ ∈ [0, π]`. -/
theorem arg_polar {θ r : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Complex.arg (polar θ r) = θ := by
  have h0 : 0 ≤ Complex.arg (polar θ r) :=
    Complex.arg_nonneg_iff.2 (mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ))
  have hπ := Complex.arg_le_pi (polar θ r)
  have hcos := Complex.norm_mul_cos_arg (polar θ r)
  rw [norm_polar θ hr.le, polar_re] at hcos
  exact Real.injOn_cos ⟨h0, hπ⟩ ⟨hθ0, hθπ⟩ (mul_left_cancel₀ hr.ne' hcos)

theorem continuous_polar_angle (r : ℝ) : Continuous (fun θ : ℝ => polar θ r) := by
  have e : (fun θ : ℝ => polar θ r)
      = fun θ : ℝ => ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    funext θ
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

/-- The segment from `a` to `b`, parametrised on `[0,1]`. -/
def seg {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) : E :=
  (1 - t) • a + t • b

section Seg

variable {E : Type*}

@[simp] theorem seg_zero [AddCommGroup E] [Module ℝ E] (a b : E) : seg a b 0 = a := by
  simp [seg]

@[simp] theorem seg_one [AddCommGroup E] [Module ℝ E] (a b : E) : seg a b 1 = b := by
  simp [seg]

/-- Segments of a normed space are geodesics in the sense of Section 2. -/
theorem isGeodesic_seg [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    IsGeodesic (seg a b) := by
  refine ⟨fun s _ t _ => ?_⟩
  rw [seg_zero, seg_one, dist_eq_norm, dist_eq_norm]
  have e : seg a b s - seg a b t = (t - s) • (a - b) := by
    unfold seg
    module
  rw [e, norm_smul, Real.norm_eq_abs]

end Seg

/-- A segment of a ray is the ray over the interpolated radii. -/
theorem seg_polar_ray (θ a b t : ℝ) :
    seg (polar θ a) (polar θ b) t = polar θ ((1 - t) * a + t * b) := by
  apply Complex.ext
  · simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re]
    ring
  · simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im]
    ring

/-- The midpoint of the chord between two points of the unit circle lies on the bisecting
ray at radius `cos((y-x)/2)`. -/
theorem seg_polar_midpoint (x y : ℝ) :
    seg (polar x 1) (polar y 1) (1 / 2) = polar ((x + y) / 2) (Real.cos ((y - x) / 2)) := by
  have hc : Real.cos ((x - y) / 2) = Real.cos ((y - x) / 2) := by
    rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.cos_neg]
  have hcos := Real.cos_add_cos x y
  have hsin := Real.sin_add_sin x y
  rw [hc] at hcos hsin
  apply Complex.ext
  · simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re]
    linarith
  · simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im]
    linarith

/-- `|(1-t)a + tb|² = (1-t)|a|² + t|b|² - t(1-t)|a-b|²`. -/
theorem norm_seg_sq (a b : ℂ) (t : ℝ) :
    ‖seg a b t‖ ^ 2 = (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, seg, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul]
  ring

/-- The planar sector `S_δ = {r e^{iθ} : r > 0, θ ∈ [0,δ]}` of Lemma `tr:planar`. -/
def sector (δ : ℝ) : Set ℂ := {z | ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Icc (0 : ℝ) δ, z = polar θ r}

/-- The closed sector of opening `δ` (with the apex), as an intersection of two half-planes:
`Im z ≥ 0` and `Im (z e^{-iδ}) ≤ 0`. -/
def closedSector (δ : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ 0 ≤ Real.sin δ * z.re - Real.cos δ * z.im}

theorem polar_mem_sector {δ θ r : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) δ) :
    polar θ r ∈ sector δ :=
  ⟨r, hr, θ, hθ, rfl⟩

theorem polar_mem_closedSector {δ θ r : ℝ} (hδπ : δ ≤ Real.pi) (hr : 0 ≤ r)
    (hθ : θ ∈ Icc (0 : ℝ) δ) : polar θ r ∈ closedSector δ := by
  constructor
  · exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hδπ))
  · have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.2) (by linarith [hθ.1])
    rw [Real.sin_sub] at h
    have h2 := mul_nonneg hr h
    show 0 ≤ Real.sin δ * (r * Real.cos θ) - Real.cos δ * (r * Real.sin θ)
    linarith

theorem sector_subset_closedSector {δ : ℝ} (hδπ : δ ≤ Real.pi) :
    sector δ ⊆ closedSector δ := by
  rintro z ⟨r, hr, θ, hθ, rfl⟩
  exact polar_mem_closedSector hδπ hr.le hθ

/-- The closed sector is convex. -/
theorem convex_closedSector (δ : ℝ) : Convex ℝ (closedSector δ) := by
  intro z hz w hw a b ha hb _
  constructor
  · show 0 ≤ (a • z + b • w).im
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1)
  · show 0 ≤ Real.sin δ * (a • z + b • w).re - Real.cos δ * (a • z + b • w).im
    simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    have h1 := mul_nonneg ha hz.2
    have h2 := mul_nonneg hb hw.2
    linarith

/-- In the closed sector of opening `δ > 0` the argument lies in `[0,δ]`. -/
theorem arg_mem_of_mem_closedSector {δ : ℝ} (hδ0 : 0 < δ) {z : ℂ}
    (hz : z ∈ closedSector δ) : 0 ≤ Complex.arg z ∧ Complex.arg z ≤ δ := by
  have h0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz.1
  refine ⟨h0, ?_⟩
  by_contra hgt
  have hgt' : δ < Complex.arg z := lt_of_not_ge hgt
  have hπ := Complex.arg_le_pi z
  have hneg : Real.sin (δ - Complex.arg z) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [Real.sin_sub] at hneg
  have h2 := hz.2
  rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z] at h2
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz0 : ‖z‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z‖ := lt_of_le_of_ne hn (Ne.symm hne)
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  have hzz : z = 0 := norm_eq_zero.1 hz0
  rw [hzz, Complex.arg_zero] at hgt'
  linarith

/-- **Convexity of `Φ - (Λ/2)|·|²` along a segment, literal form.**  The Sec2 inequality
`EndpointInequality Φ Λ (seg a b)` is the inequality
`Φ(p_t) ≤ (1-t)(Φ a - (Λ/2)|a|²) + t(Φ b - (Λ/2)|b|²) + (Λ/2)|p_t|²`, `p_t = (1-t)a + tb`,
asked when `Φ a, Φ b < ∞`. -/
theorem endpointInequality_seg_iff {Φ : ℂ → EReal} {Λ : ℝ} {a b : ℂ} :
    EndpointInequality Φ Λ (seg a b) ↔
      (Φ a < ⊤ → Φ b < ⊤ → ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (seg a b t) ≤
          (((1 - t) * ((Φ a).toReal - Λ / 2 * ‖a‖ ^ 2)
            + t * ((Φ b).toReal - Λ / 2 * ‖b‖ ^ 2) + Λ / 2 * ‖seg a b t‖ ^ 2 : ℝ) : EReal)) := by
  unfold EndpointInequality
  rw [seg_zero, seg_one]
  have e : ∀ t : ℝ, (1 - t) * ((Φ a).toReal - Λ / 2 * ‖a‖ ^ 2)
        + t * ((Φ b).toReal - Λ / 2 * ‖b‖ ^ 2) + Λ / 2 * ‖seg a b t‖ ^ 2
      = (1 - t) * (Φ a).toReal + t * (Φ b).toReal - Λ / 2 * t * (1 - t) * dist a b ^ 2 := by
    intro t
    rw [norm_seg_sq, Complex.dist_eq]
    ring
  constructor
  · intro h ha hb t ht
    rw [e t]
    exact h ha hb t ht
  · intro h ha hb t ht
    rw [← e t]
    exact h ha hb t ht

/-- For a real-valued `F`, Mathlib's `ConvexOn ℝ S (F - (Λ/2)|·|²)` gives the segment
inequality used in `tr_planar`. -/
theorem endpointInequality_seg_of_convexOn {F : ℂ → ℝ} {Λ : ℝ} {S : Set ℂ}
    (hF : ConvexOn ℝ S (fun z => F z - Λ / 2 * ‖z‖ ^ 2)) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    EndpointInequality (fun z => (F z : EReal)) Λ (seg a b) := by
  rw [endpointInequality_seg_iff]
  intro _ _ t ht
  have h := hF.2 ha hb (sub_nonneg.2 ht.2) ht.1 (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, EReal.toReal_coe] at h ⊢
  rw [EReal.coe_le_coe_iff]
  have h' : F (seg a b t) - Λ / 2 * ‖seg a b t‖ ^ 2
      ≤ (1 - t) * (F a - Λ / 2 * ‖a‖ ^ 2) + t * (F b - Λ / 2 * ‖b‖ ^ 2) := h
  linarith

/-- **Chord points** (the radius `r = cos(δ/2)/cos(θ - δ/2)` in the proof of `tr:powers`).
For `0 < δ < π` and `θ ∈ [0,δ]`, the chord between `e^{i0}` and `e^{iδ}` meets the ray of
angle `θ` at a radius `ρ ∈ [cos(δ/2), 1]`.  Explicitly the point is
`seg (polar 0 1) (polar δ 1) u` with `u = sin θ / (sin θ + sin(δ - θ))` and
`ρ = sin δ / (sin θ + sin(δ - θ)) = cos(δ/2)/cos(θ - δ/2)`. -/
theorem chord_point {δ θ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi) (hθ : θ ∈ Icc (0 : ℝ) δ) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, Real.cos (δ / 2) ≤ ρ ∧ ρ ≤ 1 ∧
      seg (polar 0 1) (polar δ 1) u = polar θ ρ := by
  have hπ := Real.pi_pos
  have hsd : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcd : 0 < Real.cos (δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hct : 0 < Real.cos (θ - δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hct1 : Real.cos (θ - δ / 2) ≤ 1 := Real.cos_le_one _
  have hctd : Real.cos (δ / 2) ≤ Real.cos (θ - δ / 2) := by
    rw [← Real.cos_abs (θ - δ / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sin θ + Real.sin (δ - θ) := ⟨_, rfl⟩
  have hSprod : S = 2 * Real.sin (δ / 2) * Real.cos (θ - δ / 2) := by
    have e1 : (θ + (δ - θ)) / 2 = δ / 2 := by ring
    have e2 : (θ - (δ - θ)) / 2 = θ - δ / 2 := by ring
    rw [hS, Real.sin_add_sin, e1, e2]
  have hS0 : 0 < S := by
    rw [hSprod]
    positivity
  have hsδ : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h2s : 0 ≤ 2 * Real.sin (δ / 2) := (mul_pos two_pos hsd).le
  have hu : Real.sin θ / S * S = Real.sin θ := by field_simp
  have hρ : Real.sin δ / S * S = Real.sin δ := by field_simp
  have hS' : S = Real.sin θ + (Real.sin δ * Real.cos θ - Real.cos δ * Real.sin θ) := by
    rw [hS, Real.sin_sub]
  refine ⟨Real.sin θ / S, ⟨?_, ?_⟩, Real.sin δ / S, ?_, ?_, ?_⟩
  · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])) hS0.le
  · rw [div_le_one hS0, hS]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.2) (by linarith [hθ.1])]
  · rw [le_div_iff₀ hS0, hSprod, hsδ]
    have := mul_le_mul_of_nonneg_left hct1 (mul_nonneg h2s hcd.le)
    linarith
  · rw [div_le_one hS0, hSprod, hsδ]
    exact mul_le_mul_of_nonneg_left hctd h2s
  · apply Complex.ext
    · simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re, Real.cos_zero]
      apply mul_right_cancel₀ hS0.ne'
      linear_combination (Real.cos δ - 1) * hu - Real.cos θ * hρ + hS'
    · simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im, Real.sin_zero]
      apply mul_right_cancel₀ hS0.ne'
      linear_combination Real.sin δ * hu - Real.sin θ * hρ

/-- **Points of a general segment of the sector** (Lemma `tr:lift`: the polar angle along
the segment from `r₀ e^{i0}` to `r₁ e^{iδ}` takes every value in `[0,δ]`).  For
`0 < δ < π`, `r₀, r₁ > 0` and `θ ∈ [0,δ]` the segment meets the ray of angle `θ` at a point
of positive radius: `u = r₀ sin θ / S`, `ρ = r₀ r₁ sin δ / S`,
`S = r₀ sin θ + r₁ sin(δ - θ)`. -/
theorem segment_point {δ θ r0 r1 : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi) (hr0 : 0 < r0)
    (hr1 : 0 < r1) (hθ : θ ∈ Icc (0 : ℝ) δ) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ seg (polar 0 r0) (polar δ r1) u = polar θ ρ := by
  have hπ := Real.pi_pos
  have hs1 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have hs2 : 0 ≤ Real.sin (δ - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.2) (by linarith [hθ.1])
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = r0 * Real.sin θ + r1 * Real.sin (δ - θ) := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rcases hθ.1.eq_or_lt with h | h
    · rw [hS, ← h, Real.sin_zero, sub_zero]
      have := mul_pos hr1 hsδ
      linarith
    · have h3 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h (by linarith [hθ.2])
      rw [hS]
      have := mul_pos hr0 h3
      have := mul_nonneg hr1.le hs2
      linarith
  have hu : r0 * Real.sin θ / S * S = r0 * Real.sin θ := by field_simp
  have hρ : r0 * r1 * Real.sin δ / S * S = r0 * r1 * Real.sin δ := by field_simp
  have hS' : S = r0 * Real.sin θ
      + r1 * (Real.sin δ * Real.cos θ - Real.cos δ * Real.sin θ) := by
    rw [hS, Real.sin_sub]
  refine ⟨r0 * Real.sin θ / S, ⟨div_nonneg (mul_nonneg hr0.le hs1) hS0.le, ?_⟩,
    r0 * r1 * Real.sin δ / S, div_pos (mul_pos (mul_pos hr0 hr1) hsδ) hS0, ?_⟩
  · rw [div_le_one hS0, hS]
    have := mul_nonneg hr1.le hs2
    linarith
  · apply Complex.ext
    · simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re, Real.cos_zero]
      apply mul_right_cancel₀ hS0.ne'
      linear_combination (r1 * Real.cos δ - r0) * hu - Real.cos θ * hρ + r0 * hS'
    · simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im, Real.sin_zero]
      apply mul_right_cancel₀ hS0.ne'
      linear_combination r1 * Real.sin δ * hu - Real.sin θ * hρ

/-! ### The planar lemma -/

/-- **Lemma `tr:planar` (planar sector).**  Let `δ < π` (the paper has `0 < δ < π`; for
`δ ≤ 0` the statement is void or trivial) and let `Φ : ℂ → (-∞,+∞]` be
lower semicontinuous on the sector `S_δ`, with `Φ - (Λ/2)|x|²` convex on `S_δ` (in the
three-point form along segments), finite on the unit arc, and with one-sided radial
derivative at most `C` on the unit arc.  Then
`θ ↦ Φ(e^{iθ}) - ((Λ - C)/2) θ²` is convex on `[0,δ]`.  Either sign of `C - Λ`. -/
theorem tr_planar {δ Λ C : ℝ} (hδπ : δ < Real.pi) {Φ : ℂ → EReal}
    (hbot : ∀ z ∈ sector δ, Φ z ≠ ⊥)
    (hlsc : LowerSemicontinuousOn Φ (sector δ))
    (hconv : ∀ a ∈ sector δ, ∀ b ∈ sector δ, EndpointInequality Φ Λ (seg a b))
    (hfin : ∀ θ ∈ Icc (0 : ℝ) δ, Φ (polar θ 1) < ⊤)
    (hrad : ∀ θ ∈ Icc (0 : ℝ) δ, rightDerivAtOne (fun r : ℝ => Φ (polar θ r)) ≤ (C : EReal)) :
    ConvexOn ℝ (Icc (0 : ℝ) δ) (fun θ : ℝ => (Φ (polar θ 1)).toReal - (Λ - C) / 2 * θ ^ 2) := by
  have hmem1 : ∀ θ ∈ Icc (0 : ℝ) δ, polar θ 1 ∈ sector δ :=
    fun θ hθ => polar_mem_sector one_pos hθ
  have hgE : ∀ θ ∈ Icc (0 : ℝ) δ, Φ (polar θ 1) = (((Φ (polar θ 1)).toReal : ℝ) : EReal) :=
    fun θ hθ => (EReal.coe_toReal (ne_of_lt (hfin θ hθ)) (hbot _ (hmem1 θ hθ))).symm
  have hglsc : LowerSemicontinuousOn (fun θ : ℝ => (Φ (polar θ 1)).toReal) (Icc (0 : ℝ) δ) := by
    have h1 : LowerSemicontinuousOn (Φ ∘ fun θ : ℝ => polar θ 1) (Icc (0 : ℝ) δ) :=
      hlsc.comp (continuous_polar_angle 1).continuousOn hmem1
    exact lowerSemicontinuousOn_toReal h1
      (fun θ hθ => ⟨ne_of_lt (hfin θ hθ), hbot _ (hmem1 θ hθ)⟩)
  have key := semiconvexOn_of_cosine_midpoints (K := C - Λ) (convex_Icc 0 δ) hglsc ?_
  · refine key.congr fun θ _ => ?_
    ring
  intro x hx y hy
  have hπ := Real.pi_pos
  have hm : (x + y) / 2 ∈ Icc (0 : ℝ) δ :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hρ0 : 0 < Real.cos ((y - x) / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  have hρ1 : Real.cos ((y - x) / 2) ≤ 1 := Real.cos_le_one _
  have hmρ : polar ((x + y) / 2) (Real.cos ((y - x) / 2)) ∈ sector δ :=
    polar_mem_sector hρ0 hm
  -- the chord inequality `tr:eq-chord`
  have hch := hconv _ (hmem1 x hx) _ (hmem1 y hy) (by rw [seg_zero]; exact hfin x hx)
    (by rw [seg_one]; exact hfin y hy) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hcos : Real.cos (x - y) = 2 * Real.cos ((y - x) / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, ← Real.cos_neg]
    congr 1
    ring
  rw [seg_zero, seg_one, seg_polar_midpoint, dist_polar_sq, hcos] at hch
  have hfinm : Φ (polar ((x + y) / 2) (Real.cos ((y - x) / 2))) < ⊤ :=
    lt_of_le_of_lt hch (EReal.coe_lt_top _)
  have hchR := EReal.toReal_le_toReal hch (hbot _ hmρ) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hchR
  -- the supporting-line inequality `tr:eq-support` along the bisecting ray
  have hsup := radial_support (ψ := fun r : ℝ => Φ (polar ((x + y) / 2) r)) (Λ := Λ) (C := C)
    (r := Real.cos ((y - x) / 2)) ?_ (fun a ha => hbot _ (polar_mem_sector ha hm)) hρ0 hρ1
    hfinm (hfin _ hm) (hrad _ hm)
  · -- `tr:eq-midpoint`
    have hsup' : (Φ (polar ((x + y) / 2) 1)).toReal
        ≤ (Φ (polar ((x + y) / 2) (Real.cos ((y - x) / 2)))).toReal
          + C * (1 - Real.cos ((y - x) / 2)) - Λ / 2 * (1 - Real.cos ((y - x) / 2)) ^ 2 := hsup
    show (Φ (polar ((x + y) / 2) 1)).toReal
        ≤ ((Φ (polar x 1)).toReal + (Φ (polar y 1)).toReal) / 2
          + (C - Λ) * (1 - Real.cos ((y - x) / 2))
    nlinarith
  · intro a b ha hab hfa hfb t ht
    have hb : 0 < b := lt_trans ha hab
    have h := hconv _ (polar_mem_sector ha hm) _ (polar_mem_sector hb hm)
      (by rw [seg_zero]; exact hfa) (by rw [seg_one]; exact hfb) t ht
    rw [seg_zero, seg_one, seg_polar_ray, dist_polar_same_sq] at h
    exact h

end EVIPaper.Sec3
