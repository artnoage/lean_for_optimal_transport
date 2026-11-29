module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.ErrorIntegral
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Comparison
public import EVIPaper.Sec5.Cauchy

/-!
# Section 5.5, Steps 1 and 2 of Theorem `cp:abstract` on one time horizon

Paper: `sec-compact.tex`, proof of Theorem `cp:abstract`, Step 1 (after `cp:eq-cauchy`) and
Step 2 for regular observers.

* `IsData φ K ℓ A x₀ T τ U fwd u`: `U` is an exact scheme started at `x₀` with step `τ` up to
  the index `⌈T/τ⌉`, satisfying the standing assumptions, with nodes in `A`, and `u` is an
  admissible interpolant.
* `Family φ K ℓ A x₀ T st U fwd v u`: a sequence of such data with steps `st i → 0` whose
  interpolants converge pointwise on `[0,T]` to a curve `u`.
* `Family.dist_sq_le`: every admissible interpolant with step `τ` (same `x₀`, `A`, `T`) is
  within `(Q τ)^{1/2}` of `u` on `[0,T]`, `Q = cauchyConst` (the limit is independent of the
  choices, with the rate of `cp:eq-cauchy`).
* `Family.lipschitz`, `Family.init`, `Family.energy_le`, `Family.lower`.
* `Family.evi_regular`: **Step 2 for regular observers** — the integrated `EVI_{λ̂}`
  (Sec2 `EVIInequality` with constant `-2(ℓ+1)`) for observers `v ∈ A^g ∩ dom φ` and
  `0 ≤ s ≤ t < T`.  The passage to the limit in the energy term is Fatou's lemma
  (`fatou_intervalIntegral`) with the lower bound `cp:eq-lowerphi`.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- `M = e^{2ℓ(T+1)} ς`: the Lipschitz constant of the interpolants on `[0,T]`. -/
noncomputable def lipConst (ℓ T ς : ℝ) : ℝ := Real.exp (2 * ℓ * (T + 1)) * ς

/-- `2 e^{-2λ̂T} C ς²`, `C = e^{4ℓ(T+1)} [4 + T(1 + 4ℓ + κ)]`: the constant of
`cp:eq-cauchy`. -/
noncomputable def cauchyConst (ℓ κ T ς : ℝ) : ℝ :=
  2 * Real.exp (4 * (ℓ + 1) * T)
    * (Real.exp (4 * ℓ * (T + 1)) * (4 + T * (1 + 4 * ℓ + κ)) * ς ^ 2)

theorem cauchyConst_nonneg {ℓ κ T ς : ℝ} (hℓ : 0 ≤ ℓ) (hκ : 0 ≤ κ) (hT : 0 ≤ T) :
    0 ≤ cauchyConst ℓ κ T ς := by
  unfold cauchyConst
  positivity

/-- The constant in the lower bound `cp:eq-lowerphi` on the ball of radius `MT`. -/
noncomputable def lowConst (φ : X → EReal) (ℓ : ℝ) (x₀ : X) (T : ℝ) : ℝ :=
  -(φ x₀).toReal + slopeR φ x₀ * (lipConst ℓ T (slopeR φ x₀) * T)
    + ℓ / 2 * (lipConst ℓ T (slopeR φ x₀) * T) ^ 2

/-- **`cp:eq-lowerphi`**: `φ(y) ≥ φ(x₀) - |∂φ|(x₀) D - (ℓ/2) D²` for `d(x₀,y) ≤ D`, for
`x₀, y` in a set `K ⊆ dom φ` between whose points `φ` is weakly `(-ℓ)`-convex. -/
theorem slope_lower {φ : X → EReal} {K : Set X} {ℓ : ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hK : K ⊆ dom φ) (hw : WeaklyConvexOn φ (-ℓ) K) {x₀ y : X} (hx₀ : x₀ ∈ K)
    (hfin : metricSlope φ x₀ < ⊤) (hy : y ∈ K) {D : ℝ} (hD : dist x₀ y ≤ D) :
    (φ x₀).toReal - slopeR φ x₀ * D - ℓ / 2 * D ^ 2 ≤ (φ y).toReal := by
  have h := cp_euler_slope_on hbot hℓ hK hw hx₀ hfin hy
  have hd0 : 0 ≤ dist x₀ y := dist_nonneg
  have hς := slopeR_nonneg φ x₀
  have h1 := mul_le_mul_of_nonneg_left hD hς
  have h2 : dist x₀ y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 hD 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ℓ / 2)
  linarith

/-- **Scheme data on a time horizon.**  `U` is an exact scheme started at `x₀` with step `τ`
up to the index `⌈T/τ⌉` satisfying the standing assumptions with the convexity set `K`
(`StandingOn`; `K = dom φ` in Section 5), its nodes lie in `A`, and `u` is an admissible
geodesic interpolant with the geodesics `fwd`. -/
structure IsData (φ : X → EReal) (K : Set X) (ℓ : ℝ) (A : Set X) (x₀ : X) (T τ : ℝ)
    (U : ℕ → X) (fwd : ℕ → ℝ → X) (u : ℝ → X) : Prop where
  /-- The scheme starts at `x₀`. -/
  init : U 0 = x₀
  /-- The standing assumptions. -/
  standing : StandingOn φ K ℓ τ ⌈T / τ⌉₊ U
  /-- The admissible interpolant. -/
  interp : IsAdmInterp φ ℓ τ ⌈T / τ⌉₊ U fwd u
  /-- The nodes lie in `A`. -/
  mem : ∀ n : ℕ, n ≤ ⌈T / τ⌉₊ → U n ∈ A

namespace IsData

variable {φ : X → EReal} {K : Set X} {ℓ : ℝ} {A : Set X} {x₀ : X} {T τ : ℝ} {U : ℕ → X}
  {fwd : ℕ → ℝ → X} {u : ℝ → X}

theorem tau_pos (h : IsData φ K ℓ A x₀ T τ U fwd u) : 0 < τ := h.standing.tau_pos

theorem N_pos (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT : 0 < T) : 0 < ⌈T / τ⌉₊ :=
  Nat.ceil_pos.2 (div_pos hT h.tau_pos)

theorem eq_zero (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT : 0 < T) : u 0 = x₀ := by
  rw [h.interp.eq_zero (h.N_pos hT), h.init]

theorem mem_dom (h : IsData φ K ℓ A x₀ T τ U fwd u) : x₀ ∈ dom φ := by
  have := h.standing.mem_dom (Nat.zero_le _)
  rwa [h.init] at this

theorem slope_fin (h : IsData φ K ℓ A x₀ T τ U fwd u) : metricSlope φ x₀ < ⊤ := by
  have := h.standing.slope_fin
  rwa [h.init] at this

/-- The convexity set contains the sublevel of the initial point. -/
theorem sub (h : IsData φ K ℓ A x₀ T τ U fwd u) {y : X} (hy : φ y ≤ φ x₀) : y ∈ K :=
  h.standing.cset.sub y (by rw [h.init]; exact hy)

theorem mem_K (h : IsData φ K ℓ A x₀ T τ U fwd u) : x₀ ∈ K := h.sub le_rfl

theorem mono_A {B : Set X} (h : IsData φ K ℓ A x₀ T τ U fwd u) (hAB : A ⊆ B) :
    IsData φ K ℓ B x₀ T τ U fwd u :=
  ⟨h.init, h.standing, h.interp, fun n hn => hAB (h.mem n hn)⟩

theorem mono_T {T' : ℝ} (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT' : T' ≤ T) :
    IsData φ K ℓ A x₀ T' τ U fwd u := by
  have hle : ⌈T' / τ⌉₊ ≤ ⌈T / τ⌉₊ :=
    Nat.ceil_le_ceil (div_le_div_of_nonneg_right hT' h.tau_pos.le)
  exact ⟨h.init, h.standing.mono hle, h.interp.mono hle, fun n hn => h.mem n (hn.trans hle)⟩

theorem lipschitz (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT : 0 ≤ T) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) :
    dist (u s) (u t) ≤ lipConst ℓ T (slopeR φ x₀) * (t - s) := by
  have h1 := h.standing.lipschitz h.interp hT rfl hs hst htT
  rw [h.init] at h1
  exact h1

theorem continuousOn (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT : 0 ≤ T) :
    ContinuousOn u (Icc 0 T) :=
  h.standing.continuousOn_interp h.interp hT rfl

/-- `cp:eq-cauchy` for two data. -/
theorem dist_sq_le {σ : ℝ} {V : ℕ → X} {fwd' : ℕ → ℝ → X} {w : ℝ → X} {κ : ℝ}
    (h : IsData φ K ℓ A x₀ T τ U fwd u) (h' : IsData φ K ℓ A x₀ T σ V fwd' w)
    (hG : DerivGeomHyp κ A)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (u t) (w t) ^ 2 ≤ cauchyConst ℓ κ T (slopeR φ x₀) * (τ + σ) := by
  have h1 := cauchy_estimate h.standing h'.standing h.interp h'.interp
    (by rw [h.init, h'.init]) hG h.mem h'.mem hT rfl rfl ht
  rw [h.init] at h1
  refine h1.trans_eq ?_
  unfold cauchyConst
  ring

/-- The cell of a time `r ∈ [0,T)`: the node, its energy and its distance to `u r`. -/
theorem cell (h : IsData φ K ℓ A x₀ T τ U fwd u) (hT : 0 < T) {r : ℝ} (hr0 : 0 ≤ r)
    (hrT : r < T) :
    ∃ n : ℕ, n < ⌈T / τ⌉₊ ∧ nodeEnergy φ τ T U r = (φ (U n)).toReal ∧ U n ∈ dom φ ∧
      dist x₀ (U n) ≤ lipConst ℓ T (slopeR φ x₀) * T ∧
      dist (U n) (u r) ≤ lipConst ℓ T (slopeR φ x₀) * τ ∧
      (φ (u r)).toReal ≤ (φ x₀).toReal + ℓ / 8 * (τ * lipConst ℓ T (slopeR φ x₀)) ^ 2 ∧
      u r ∈ dom φ := by
  have hτ := h.tau_pos
  obtain ⟨n, hn, h1, h2⟩ := exists_cell_index hτ hr0 hrT
  have h2c : r < ((n : ℝ) + 1) * τ := by push_cast at h2; exact h2
  have hnode : u ((n : ℝ) * τ) = U n := h.interp.eq_node hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have hM : 0 ≤ lipConst ℓ T (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  refine ⟨n, hn, cellStep_eq_on_cell τ T _ _ n hτ hn r h1 h2 hrT, h.standing.mem_dom hn.le,
    ?_, ?_, ?_, ?_⟩
  · have h3 := h.lipschitz hT.le le_rfl hn0 (h1.trans hrT.le)
    rw [h.eq_zero hT, hnode] at h3
    have h4 := mul_le_mul_of_nonneg_left (h1.trans hrT.le) hM
    linarith
  · have h3 := h.lipschitz hT.le hn0 h1 hrT.le
    rw [hnode] at h3
    have h4 := mul_le_mul_of_nonneg_left (by linarith : r - (n : ℝ) * τ ≤ τ) hM
    linarith
  · have h3 := (h.standing.phiu_cell h.interp hn h1 h2c.le).2
    have h4 := h.standing.step_le hT.le rfl hn
    rw [h.init] at h4
    have h5 : (φ (U n)).toReal ≤ (φ x₀).toReal := by
      have := EReal.toReal_le_toReal (h.standing.scheme.energy_le_init hτ n hn.le)
        (h.standing.neverBot _) (ne_of_lt (h.standing.mem_dom (Nat.zero_le _)))
      rwa [h.init] at this
    have h6 : dist (U n) (U (n + 1)) ^ 2 ≤ (τ * lipConst ℓ T (slopeR φ x₀)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h4 2
    have h7 := mul_le_mul_of_nonneg_left h6
      (by linarith [h.standing.ell_nonneg] : (0 : ℝ) ≤ ℓ / 8)
    linarith
  · exact (h.standing.phiu_cell h.interp hn h1 h2c.le).1

end IsData

/-- **A family of scheme data with steps tending to zero whose interpolants converge
pointwise on `[0,T]`** to the curve `u`. -/
structure Family (φ : X → EReal) (K : Set X) (ℓ : ℝ) (A : Set X) (x₀ : X) (T : ℝ)
    (st : ℕ → ℝ) (U : ℕ → ℕ → X) (fwd : ℕ → ℕ → ℝ → X) (v : ℕ → ℝ → X) (u : ℝ → X) :
    Prop where
  /-- Scheme data for every index. -/
  data : ∀ i : ℕ, IsData φ K ℓ A x₀ T (st i) (U i) (fwd i) (v i)
  /-- The steps tend to zero. -/
  st_tendsto : Tendsto st atTop (𝓝 0)
  /-- Pointwise convergence on `[0,T]`. -/
  tendsto : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun i => v i t) atTop (𝓝 (u t))

namespace Family

variable {φ : X → EReal} {K : Set X} {ℓ : ℝ} {A : Set X} {x₀ : X} {T : ℝ} {st : ℕ → ℝ}
  {U : ℕ → ℕ → X} {fwd : ℕ → ℕ → ℝ → X} {v : ℕ → ℝ → X} {u : ℝ → X}

theorem mono_A {B : Set X} (hF : Family φ K ℓ A x₀ T st U fwd v u) (hAB : A ⊆ B) :
    Family φ K ℓ B x₀ T st U fwd v u :=
  ⟨fun i => (hF.data i).mono_A hAB, hF.st_tendsto, hF.tendsto⟩

theorem mono_T {T' : ℝ} (hF : Family φ K ℓ A x₀ T st U fwd v u) (hT' : T' ≤ T) :
    Family φ K ℓ A x₀ T' st U fwd v u :=
  ⟨fun i => (hF.data i).mono_T hT', hF.st_tendsto,
    fun t ht => hF.tendsto t ⟨ht.1, ht.2.trans hT'⟩⟩

/-- **Independence of the choices, with rate**: every admissible interpolant of a scheme
with step `τ` is within `(Q τ)^{1/2}` of the limit on `[0,T]`. -/
theorem dist_sq_le (hF : Family φ K ℓ A x₀ T st U fwd v u) {κ : ℝ} (hG : DerivGeomHyp κ A)
    (hT : 0 < T) {τ : ℝ} {U' : ℕ → X} {fwd' : ℕ → ℝ → X} {w : ℝ → X}
    (hd : IsData φ K ℓ A x₀ T τ U' fwd' w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (w t) (u t) ^ 2 ≤ cauchyConst ℓ κ T (slopeR φ x₀) * τ := by
  have hlim : Tendsto (fun i => dist (w t) (v i t) ^ 2) atTop (𝓝 (dist (w t) (u t) ^ 2)) :=
    ((tendsto_const_nhds (x := w t)).dist (hF.tendsto t ht)).pow 2
  have hbd : Tendsto (fun i => cauchyConst ℓ κ T (slopeR φ x₀) * (τ + st i)) atTop
      (𝓝 (cauchyConst ℓ κ T (slopeR φ x₀) * (τ + 0))) :=
    (tendsto_const_nhds.add hF.st_tendsto).const_mul _
  have h := le_of_tendsto_of_tendsto' hlim hbd (fun i => hd.dist_sq_le (hF.data i) hG hT ht)
  rwa [add_zero] at h

theorem lipschitz (hF : Family φ K ℓ A x₀ T st U fwd v u) (hT : 0 ≤ T) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htT : t ≤ T) :
    dist (u s) (u t) ≤ lipConst ℓ T (slopeR φ x₀) * (t - s) :=
  le_of_tendsto' ((hF.tendsto s ⟨hs, hst.trans htT⟩).dist (hF.tendsto t ⟨hs.trans hst, htT⟩))
    (fun i => (hF.data i).lipschitz hT hs hst htT)

theorem continuousOn (hF : Family φ K ℓ A x₀ T st U fwd v u) (hT : 0 ≤ T) :
    ContinuousOn u (Icc 0 T) := by
  have hM : 0 ≤ lipConst ℓ T (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hlip : LipschitzOnWith (Real.toNNReal (lipConst ℓ T (slopeR φ x₀))) u (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hM, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have h1 := hF.lipschitz hT hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
    · have h1 := hF.lipschitz hT hy.1 hxy hx.2
      rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
  exact hlip.continuousOn

theorem init (hF : Family φ K ℓ A x₀ T st U fwd v u) (hT : 0 < T) : u 0 = x₀ :=
  tendsto_nhds_unique (hF.tendsto 0 ⟨le_rfl, hT.le⟩)
    (tendsto_const_nhds.congr (fun i => ((hF.data i).eq_zero hT).symm))

/-- The energy along the limit curve is at most the initial energy. -/
theorem energy_le (hF : Family φ K ℓ A x₀ T st U fwd v u) (hlsc : LowerSemicontinuous φ)
    (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) : φ (u t) ≤ φ x₀ := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
  have hx₀ := (hF.data 0).mem_dom
  have hbot := (hF.data 0).standing.neverBot
  have hc1' : (φ x₀).toReal < c := by
    rw [← EReal.coe_toReal (ne_of_lt hx₀) (hbot x₀)] at hc1
    exact EReal.coe_lt_coe_iff.1 hc1
  have h1 : ∀ᶠ i in atTop, (c : EReal) < φ (v i t) :=
    (hF.tendsto t ⟨ht0, htT.le⟩).eventually (hlsc (u t) c hc2)
  have hlim : Tendsto (fun i => (φ x₀).toReal
      + ℓ / 8 * (st i * lipConst ℓ T (slopeR φ x₀)) ^ 2) atTop
      (𝓝 ((φ x₀).toReal + ℓ / 8 * (0 * lipConst ℓ T (slopeR φ x₀)) ^ 2)) :=
    (((hF.st_tendsto.mul_const _).pow 2).const_mul _).const_add _
  have h2 : ∀ᶠ i in atTop, (φ x₀).toReal
      + ℓ / 8 * (st i * lipConst ℓ T (slopeR φ x₀)) ^ 2 < c :=
    (tendsto_order.1 hlim).2 c (by simpa using hc1')
  obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
  obtain ⟨n, -, -, -, -, -, hphi, hdom⟩ := (hF.data i).cell hT ht0 htT
  rw [← EReal.coe_toReal (ne_of_lt hdom) (hbot _), EReal.coe_lt_coe_iff] at hi1
  linarith

theorem mem_dom (hF : Family φ K ℓ A x₀ T st U fwd v u) (hlsc : LowerSemicontinuous φ)
    (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) : u t ∈ dom φ :=
  lt_of_le_of_lt (hF.energy_le hlsc hT ht0 htT) (hF.data 0).mem_dom

/-- The limit curve stays in the convexity set (it stays in the sublevel of `x₀`). -/
theorem mem_K (hF : Family φ K ℓ A x₀ T st U fwd v u) (hlsc : LowerSemicontinuous φ)
    (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) : u t ∈ K :=
  (hF.data 0).sub (hF.energy_le hlsc hT ht0 htT)

/-- The energy along the limit curve is bounded below on `[0,T)` (`cp:eq-lowerphi`). -/
theorem lower (hF : Family φ K ℓ A x₀ T st U fwd v u) (hlsc : LowerSemicontinuous φ)
    (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    -lowConst φ ℓ x₀ T ≤ (φ (u t)).toReal := by
  have hS := (hF.data 0).standing
  have hM : 0 ≤ lipConst ℓ T (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hD : dist x₀ (u t) ≤ lipConst ℓ T (slopeR φ x₀) * T := by
    have h1 := hF.lipschitz hT.le le_rfl ht0 htT.le
    rw [hF.init hT] at h1
    have h2 := mul_le_mul_of_nonneg_left htT.le hM
    linarith
  have h := slope_lower hS.neverBot hS.ell_nonneg hS.cset.subset_dom hS.cset.weak
    (hF.data 0).mem_K (hF.data 0).slope_fin (hF.mem_K hlsc hT ht0 htT) hD
  unfold lowConst
  linarith

/-- **Step 2 of Theorem `cp:abstract` for regular observers.**  The limit curve satisfies
the integrated `EVI_{λ̂}`, `λ̂ = -2(ℓ+1)`, for every observer `v₀ ∈ A^g` in the convexity set
`K` (for `K = dom φ`: of finite energy) and all `0 ≤ s ≤ t < T`. -/
theorem evi_regular (hF : Family φ K ℓ A x₀ T st U fwd v u) (hlsc : LowerSemicontinuous φ)
    {κ : ℝ} (hG : DerivGeomHyp κ A) (hT : 0 < T) {v₀ : X} (hvA : v₀ ∈ geodCover A)
    (hv : v₀ ∈ K) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t < T)
    (hint : IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t) :
    EVIInequality φ (-2 * (ℓ + 1)) u v₀ s t := by
  have hS := (hF.data 0).standing
  have hℓ := hS.ell_nonneg
  have hκ := hG.nonneg
  have hbot := hS.neverBot
  have hx₀ := (hF.data 0).mem_dom
  have hfin := (hF.data 0).slope_fin
  have hsub : uIcc s t ⊆ Icc 0 T := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs htT.le
  have hM : 0 ≤ lipConst ℓ T (slopeR φ x₀) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hQ : 0 ≤ cauchyConst ℓ κ T (slopeR φ x₀) := cauchyConst_nonneg hℓ hκ hT.le
  -- abbreviations
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = lipConst ℓ T (slopeR φ x₀) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = cauchyConst ℓ κ T (slopeR φ x₀) := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = Real.exp (4 * ℓ * (T + 1)) * slopeR φ x₀ ^ 2
      * (4 + T * (1 + 4 * ℓ + κ)) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  rw [← hQdef] at hQ
  have hcu : ContinuousOn u (Icc 0 T) := hF.continuousOn hT.le
  have hcv : ∀ i, ContinuousOn (v i) (Icc 0 T) := fun i => (hF.data i).continuousOn hT.le
  have hdu : IntervalIntegrable (fun r => dist (u r) v₀ ^ 2) volume s t :=
    (((continuousOn_dist_curves hcu continuousOn_const).pow 2).mono hsub).intervalIntegrable
  have hdv : ∀ i, IntervalIntegrable (fun r => dist (v i r) v₀ ^ 2) volume s t := fun i =>
    (((continuousOn_dist_curves (hcv i) continuousOn_const).pow 2).mono hsub).intervalIntegrable
  -- the approximate inequality for every `i`
  have happrox : ∀ i, ∫ r in s..t, nodeEnergy φ (st i) T (U i) r
      ≤ (t - s) * (φ v₀).toReal + (ℓ + 1) * (∫ r in s..t, dist (v i r) v₀ ^ 2) + st i * C'
        - 1 / 2 * dist (v i t) v₀ ^ 2 + 1 / 2 * dist (v i s) v₀ ^ 2 := by
    intro i
    have hd := hF.data i
    have hB := hd.interp.backChoice
    have h1 := integrated_approxEVI hd.standing hd.interp hB hG hd.mem hvA hv rfl hs hst htT
    have iNE : IntervalIntegrable (nodeEnergy φ (st i) T (U i)) volume s t :=
      (integrable_cellStep _ _ _ _).intervalIntegrable
    have iEr : Integrable (schemeError φ ℓ κ (st i) T (U i) (fwd i)
        (fun n t => fwd i (n - 1) (1 - t))) := integrable_errorFunction _ _ _ _ _ _ _ _
    have iD : IntervalIntegrable (fun r => (ℓ + 1) * dist (v i r) v₀ ^ 2) volume s t :=
      (hdv i).const_mul _
    have e1 : ∫ r in s..t, ((φ v₀).toReal - nodeEnergy φ (st i) T (U i) r
        + (ℓ + 1) * dist (v i r) v₀ ^ 2
        + schemeError φ ℓ κ (st i) T (U i) (fwd i) (fun n t => fwd i (n - 1) (1 - t)) r)
        = (t - s) * (φ v₀).toReal - (∫ r in s..t, nodeEnergy φ (st i) T (U i) r)
          + (ℓ + 1) * (∫ r in s..t, dist (v i r) v₀ ^ 2)
          + ∫ r in s..t, schemeError φ ℓ κ (st i) T (U i) (fwd i)
              (fun n t => fwd i (n - 1) (1 - t)) r := by
      rw [intervalIntegral.integral_add ((intervalIntegrable_const.sub iNE).add iD)
          iEr.intervalIntegrable,
        intervalIntegral.integral_add (intervalIntegrable_const.sub iNE) iD,
        intervalIntegral.integral_sub intervalIntegrable_const iNE,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hEr0 : ∀ x, 0 ≤ schemeError φ ℓ κ (st i) T (U i) (fwd i)
        (fun n t => fwd i (n - 1) (1 - t)) x := fun x =>
      errorFunction_nonneg _ _ _ _ _ _ _ _ hd.tau_pos hℓ hκ hd.standing.small (fun n hn => by
        have hn' : n + 1 < ⌈T / st i⌉₊ := by omega
        exact DeltaSq_nonneg (hB n hn').1 (hd.interp.between (n + 1) hn').1
          (by rw [(hB n hn').2.1, (hd.interp.between (n + 1) hn').2.1])) x
    have h2 := intervalIntegral_le_of_nonneg hEr0 iEr (a := 0) (b := T) hs htT.le
    have h3 := (hd.standing.cp_error hd.interp hB hT hκ le_rfl).1
    rw [hd.init] at h3
    rw [e1] at h1
    have e2 : st i * Real.exp (4 * ℓ * (T + 1)) * slopeR φ x₀ ^ 2 * (4 + T * (1 + 4 * ℓ + κ))
        = st i * C' := by rw [hC']; ring
    linarith
  -- uniform convergence of the interpolants
  have hunif : ∀ i, ∀ r ∈ Icc s t, dist (v i r) (u r) ≤ Real.sqrt (Q * st i) := by
    intro i r hr
    have h1 := hF.dist_sq_le hG hT (hF.data i) (t := r) ⟨hs.trans hr.1, hr.2.trans htT.le⟩
    rw [← hQdef] at h1
    have h2 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg dist_nonneg] at h2
  have he : Tendsto (fun i => Real.sqrt (Q * st i)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => Q * st i) atTop (𝓝 (Q * 0)) := hF.st_tendsto.const_mul Q
    have h2 : Tendsto (fun i => Real.sqrt (Q * st i)) atTop (𝓝 (Real.sqrt (Q * 0))) :=
      (Real.continuous_sqrt.tendsto (Q * 0)).comp h1
    rw [mul_zero, Real.sqrt_zero] at h2
    exact h2
  have hDv : ∀ r ∈ Icc s t, dist (u r) v₀ ≤ dist x₀ v₀ + M * T := by
    intro r hr
    have h1 := hF.lipschitz hT.le le_rfl (hs.trans hr.1) (hr.2.trans htT.le)
    rw [hF.init hT, ← hMdef] at h1
    have h2 := dist_triangle (u r) x₀ v₀
    rw [dist_comm (u r) x₀] at h2
    have h3 := mul_le_mul_of_nonneg_left (hr.2.trans htT.le) hM
    linarith
  have hT1 : Tendsto (fun i => ∫ r in s..t, dist (v i r) v₀ ^ 2) atTop
      (𝓝 (∫ r in s..t, dist (u r) v₀ ^ 2)) := by
    refine tendsto_intervalIntegral_of_dist_le hst (δ := fun i => Real.sqrt (Q * st i)
      * (2 * (dist x₀ v₀ + M * T) + Real.sqrt (Q * st i))) hdv hdu ?_ ?_
    · have h1 := he.mul ((he.const_add (2 * (dist x₀ v₀ + M * T))))
      simpa using h1
    · intro i r hr
      have h1 := hunif i r hr
      have h2 := hDv r hr
      have h3 := dist_triangle (v i r) (u r) v₀
      have h4 := dist_triangle (u r) (v i r) v₀
      rw [dist_comm (u r) (v i r)] at h4
      have ha : 0 ≤ dist (v i r) v₀ := dist_nonneg
      have hb : 0 ≤ dist (u r) v₀ := dist_nonneg
      have he0 : 0 ≤ Real.sqrt (Q * st i) := Real.sqrt_nonneg _
      generalize Real.sqrt (Q * st i) = e at *
      generalize dist (v i r) v₀ = a at *
      generalize dist (u r) v₀ = b at *
      generalize dist (v i r) (u r) = d at *
      rw [abs_le]
      constructor <;> nlinarith
  have hR : Tendsto (fun i => (t - s) * (φ v₀).toReal
      + (ℓ + 1) * (∫ r in s..t, dist (v i r) v₀ ^ 2) + st i * C'
      - 1 / 2 * dist (v i t) v₀ ^ 2 + 1 / 2 * dist (v i s) v₀ ^ 2) atTop
      (𝓝 ((t - s) * (φ v₀).toReal + (ℓ + 1) * (∫ r in s..t, dist (u r) v₀ ^ 2) + 0 * C'
      - 1 / 2 * dist (u t) v₀ ^ 2 + 1 / 2 * dist (u s) v₀ ^ 2)) := by
    have ht' := ((hF.tendsto t ⟨hs.trans hst, htT.le⟩).dist
      (tendsto_const_nhds (x := v₀))).pow 2
    have hs' := ((hF.tendsto s ⟨hs, hst.trans htT.le⟩).dist
      (tendsto_const_nhds (x := v₀))).pow 2
    exact ((((hT1.const_mul (ℓ + 1)).const_add _).add (hF.st_tendsto.mul_const C')).sub
      (ht'.const_mul (1 / 2))).add (hs'.const_mul (1 / 2))
  -- Fatou's lemma for the node energies
  have hfatou := fatou_intervalIntegral (f := fun i => nodeEnergy φ (st i) T (U i))
    (g := fun r => (φ (u r)).toReal) (c₀ := lowConst φ ℓ x₀ T) hst
    (fun i => (integrable_cellStep _ _ _ _).intervalIntegrable) hint
    (fun i r hr => by
      obtain ⟨n, hn, hNE, -, hD, -, -, -⟩ :=
        (hF.data i).cell hT (hs.trans hr.1.le) (hr.2.trans_lt htT)
      rw [hNE]
      have h := slope_lower hbot hℓ hS.cset.subset_dom hS.cset.weak (hF.data 0).mem_K hfin
        ((hF.data i).standing.mem hn.le) hD
      unfold lowConst
      linarith)
    (fun r hr => hF.lower hlsc hT (hs.trans hr.1.le) (hr.2.trans_lt htT))
    (fun r hr y hy => by
      have hr0 : 0 ≤ r := hs.trans hr.1.le
      have hrT : r < T := hr.2.trans_lt htT
      have hdomu := hF.mem_dom hlsc hT hr0 hrT
      have hy' : (y : EReal) < φ (u r) := by
        rw [← EReal.coe_toReal (ne_of_lt hdomu) (hbot _)]
        exact EReal.coe_lt_coe_iff.2 hy
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc (u r) y hy')
      have h1 : ∀ᶠ i in atTop, dist (v i r) (u r) < ρ / 2 :=
        (Metric.tendsto_nhds.1 (hF.tendsto r ⟨hr0, hrT.le⟩)) (ρ / 2) (by positivity)
      have h2 : ∀ᶠ i in atTop, M * st i < ρ / 2 := by
        have hlim : Tendsto (fun i => M * st i) atTop (𝓝 (M * 0)) :=
          hF.st_tendsto.const_mul M
        exact (tendsto_order.1 hlim).2 (ρ / 2) (by simpa using (by positivity : 0 < ρ / 2))
      filter_upwards [h1, h2] with i hi1 hi2
      obtain ⟨n, -, hNE, hdom, -, hnear, -, -⟩ := (hF.data i).cell hT hr0 hrT
      rw [← hMdef] at hnear
      have h3 : dist (U i n) (u r) < ρ := by
        have := dist_triangle (U i n) (v i r) (u r)
        linarith
      have h4 : (y : EReal) < φ (U i n) := hball h3
      rw [hNE]
      rw [← EReal.coe_toReal (ne_of_lt hdom) (hbot _)] at h4
      exact EReal.coe_lt_coe_iff.1 h4)
    hR (Filter.Eventually.of_forall happrox)
  -- conclusion
  unfold EVIInequality
  have e3 : ∫ r in s..t, ((φ (u r)).toReal + -2 * (ℓ + 1) / 2 * dist (u r) v₀ ^ 2)
      = (∫ r in s..t, (φ (u r)).toReal)
        + -2 * (ℓ + 1) / 2 * ∫ r in s..t, dist (u r) v₀ ^ 2 := by
    rw [intervalIntegral.integral_add hint (hdu.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [e3]
  linarith

end Family

end EVIPaper.Sec5
