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

/-!
# Section 5.5, Step 1 of Theorem `cp:abstract`: the Cauchy estimate for two interpolants

Paper: `sec-compact.tex`, proof of Theorem `cp:abstract`, Step 1 (`cp:eq-cauchy`), and the
integrated approximate EVI `cp:eq-intapprox` of Step 2.

* `Standing.lipschitz`, `Standing.continuousOn_interp`: an admissible interpolant is
  `M`-Lipschitz on `[0,T]`, `M = e^{2ℓ(T+1)} |∂φ|(x₀)`.
* `pair_dini`: for two admissible interpolants `u`, `w` (steps `τ`, `σ`) with nodes in a set
  `A` on which `(G_κ)` holds, the function `G(t) = ½ d²(u(t), w(t))` satisfies
  `D⁺G(t) ≤ -2λ̂ G(t) + Er^τ(t) + Er^σ(t)` at **every** `t ∈ [0,T)` (`-2λ̂ = 4(ℓ+1)`).
  The proof uses each interpolant as observer for the other, as in the paper.
* `cauchy_estimate`: `cp:eq-cauchy`,
  `sup_{t ≤ T} d²(u(t), w(t)) ≤ 2 e^{-2λ̂T} C (τ + σ) |∂φ|²(x₀)`,
  `C = e^{4ℓ(T+1)} [4 + T(1 + 4ℓ + κ)]`.
* `nodeEnergy`, `integrated_approxEVI`: `cp:eq-intapprox` with the energy at the left node
  in place of `φ(u^τ(r))` (the node energy is a step function, so no regularity of
  `r ↦ φ(u^τ(r))` is needed; by `cp:eq-phiu` the difference is at most `(ℓ/8) d_{n+1}²`).
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

theorem IsAdmInterp.mono {φ : X → EReal} {ℓ τ : ℝ} {N M : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X}
    {u : ℝ → X} (hI : IsAdmInterp φ ℓ τ N U fwd u) (hM : M ≤ N) :
    IsAdmInterp φ ℓ τ M U fwd u :=
  ⟨fun n hn => hI.between n (lt_of_lt_of_le hn hM),
    fun n hn => hI.convex n (lt_of_lt_of_le hn hM),
    fun n hn => hI.eq n (lt_of_lt_of_le hn hM)⟩

theorem IsBackChoice.mono {N M : ℕ} {U : ℕ → X} {back : ℕ → ℝ → X} (hB : IsBackChoice N U back)
    (hM : M ≤ N) : IsBackChoice M U back :=
  fun n hn => hB n (lt_of_lt_of_le hn hM)

/-- The interpolant starts at the first node. -/
theorem IsAdmInterp.eq_zero {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X}
    {u : ℝ → X} (hI : IsAdmInterp φ ℓ τ N U fwd u) (hN : 0 < N) : u 0 = U 0 := by
  have := hI.eq_node hN
  simpa using this

/-- The distance of two continuous curves is continuous (Sec2 `continuousOn_dist`). -/
theorem continuousOn_dist_curves {u w : ℝ → X} {s : Set ℝ} (hu : ContinuousOn u s)
    (hw : ContinuousOn w s) : ContinuousOn (fun x => dist (u x) (w x)) s :=
  continuousOn_dist hu hw

/-- Right-continuity from continuity on `[0,T]`. -/
theorem tendsto_right_of_continuousOn {Y : Type*} [TopologicalSpace Y] {u : ℝ → Y} {T x : ℝ}
    (hc : ContinuousOn u (Icc 0 T)) (hx : x ∈ Ico 0 T) : Tendsto u (𝓝[>] x) (𝓝 (u x)) :=
  Filter.Tendsto.mono_left (hc x ⟨hx.1, hx.2.le⟩)
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hx))

namespace StandingOn

variable {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X}
  {u : ℝ → X}

/-- Up to the index `⌈T/τ⌉` every step is at most `τ M`, `M = e^{2ℓ(T+1)} ς₀`. -/
theorem step_le (h : StandingOn φ K ℓ τ N U) {T : ℝ} (hT : 0 ≤ T) (hN : N = ⌈T / τ⌉₊) {n : ℕ}
    (hn : n < N) :
    dist (U n) (U (n + 1)) ≤ τ * (Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0)) := by
  have hτ := h.tau_pos
  refine h.dist_le_M hn ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_right h1 hτ.le
  have h3 := ceil_mul_le hτ h.tau_le_one hT
  rw [← hN] at h3
  linarith

/-- An admissible interpolant is `M`-Lipschitz on `[0,T]`, `M = e^{2ℓ(T+1)} ς₀`. -/
theorem lipschitz (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {T : ℝ}
    (hT : 0 ≤ T) (hN : N = ⌈T / τ⌉₊) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    dist (u s) (u t) ≤ Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0) * (t - s) := by
  have hτ := h.tau_pos
  refine hI.dist_le hτ (fun n hn => h.step_le hT hN hn) N le_rfl s t hs hst ?_
  have h4 := le_ceil_mul (T := T) hτ
  rw [← hN] at h4
  linarith

theorem continuousOn_interp (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    {T : ℝ} (hT : 0 ≤ T) (hN : N = ⌈T / τ⌉₊) : ContinuousOn u (Icc 0 T) := by
  have hM : 0 ≤ Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0) :=
    mul_nonneg (Real.exp_pos _).le (slopeR_nonneg _ _)
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0))) u
      (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hM, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have h1 := h.lipschitz hI hT hN hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
    · have h1 := h.lipschitz hI hT hN hy.1 hxy hx.2
      rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h1
  exact hlip.continuousOn

end StandingOn

/-- **Step 1 of Theorem `cp:abstract`, differential inequality.**  Two admissible
interpolants `u` (step `τ`) and `w` (step `σ`) whose nodes lie in a set `A` with `(G_κ)`:
at every `x ∈ [0,T)` the lower right Dini derivative of `G(t) = ½ d²(u(t), w(t))` is at most
`4(ℓ+1) G(x) + Er^τ(x) + Er^σ(x)`. -/
theorem pair_dini {φ : X → EReal} {K : Set X} {ℓ τ σ : ℝ} {N M : ℕ} {U V : ℕ → X}
    {fwd fwd' back back' : ℕ → ℝ → X} {u w : ℝ → X} (hS : StandingOn φ K ℓ τ N U)
    (hS' : StandingOn φ K ℓ σ M V) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hI' : IsAdmInterp φ ℓ σ M V fwd' w) (hB : IsBackChoice N U back)
    (hB' : IsBackChoice M V back') {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) (hA' : ∀ n : ℕ, n ≤ M → V n ∈ A) {T : ℝ}
    (hN : N = ⌈T / τ⌉₊) (hM : M = ⌈T / σ⌉₊) {x : ℝ} (hx : x ∈ Ico 0 T) {r : ℝ}
    (hr : 4 * (ℓ + 1) * (1 / 2 * dist (u x) (w x) ^ 2)
        + (schemeError φ ℓ κ τ T U fwd back x + schemeError φ ℓ κ σ T V fwd' back' x) < r) :
    ∃ᶠ z in 𝓝[>] x, slope (fun t => 1 / 2 * dist (u t) (w t) ^ 2) x z < r := by
  have hτ := hS.tau_pos
  have hσ := hS'.tau_pos
  have hT : 0 ≤ T := hx.1.trans hx.2.le
  obtain ⟨n, hnT, h1, h2⟩ := exists_cell_index hτ hx.1 hx.2
  obtain ⟨m, hmT, h1', h2'⟩ := exists_cell_index hσ hx.1 hx.2
  have hn : n < N := by rw [hN]; exact hnT
  have hm : m < M := by rw [hM]; exact hmT
  have h2c : x < ((n : ℝ) + 1) * τ := by push_cast at h2; exact h2
  have h2c' : x < ((m : ℝ) + 1) * σ := by push_cast at h2'; exact h2'
  have hE1 : schemeError φ ℓ κ τ T U fwd back x
      = errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n :=
    errorFunction_eq_on_cell τ T ℓ κ _ _ _ _ n hτ hnT x h1 h2 hx.2
  have hE2 : schemeError φ ℓ κ σ T V fwd' back' x
      = errorValue σ ℓ κ (slopeR φ (V 0)) (dseq V) (Dseq fwd' back') m :=
    errorFunction_eq_on_cell σ T ℓ κ _ _ _ _ m hσ hmT x h1' h2' hx.2
  rw [hE1, hE2] at hr
  have hcu := tendsto_right_of_continuousOn (hS.continuousOn_interp hI hT hN) hx
  have hcw := tendsto_right_of_continuousOn (hS'.continuousOn_interp hI' hT hM) hx
  -- the comparison function `H`
  have hH : Tendsto (fun z => (ℓ + 1) * (dist (u z) (w z) ^ 2 + dist (w z) (u x) ^ 2)
      + (errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
        + errorValue σ ℓ κ (slopeR φ (V 0)) (dseq V) (Dseq fwd' back') m)) (𝓝[>] x)
      (𝓝 ((ℓ + 1) * (dist (u x) (w x) ^ 2 + dist (w x) (u x) ^ 2)
      + (errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
        + errorValue σ ℓ κ (slopeR φ (V 0)) (dseq V) (Dseq fwd' back') m))) :=
    ((((hcu.dist hcw).pow 2).add ((hcw.dist tendsto_const_nhds).pow 2)).const_mul
      (ℓ + 1)).add_const _
  have hlt : (ℓ + 1) * (dist (u x) (w x) ^ 2 + dist (w x) (u x) ^ 2)
      + (errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
        + errorValue σ ℓ κ (slopeR φ (V 0)) (dseq V) (Dseq fwd' back') m) < r := by
    rw [dist_comm (w x) (u x)]
    linarith
  have hev := (tendsto_order.1 hH).2 r hlt
  have hI1 : Ioo x (((n : ℝ) + 1) * τ) ∈ 𝓝[>] x := Ioo_mem_nhdsGT h2c
  have hI2 : Ioo x (((m : ℝ) + 1) * σ) ∈ 𝓝[>] x := Ioo_mem_nhdsGT h2c'
  refine Filter.Eventually.frequently ?_
  filter_upwards [hev, hI1, hI2] with z hz hz1 hz2
  refine lt_of_le_of_lt ?_ hz
  have hxz : x ≤ z := hz1.1.le
  -- `w z` is an observer for `u`, `u x` is an observer for `w`
  obtain ⟨hθw, hwz⟩ := hI'.eq_cell hσ hm (h1'.trans hxz) hz2.2.le
  obtain ⟨hθu, hux⟩ := hI.eq_cell hτ hn h1 h2c.le
  have hfb := hI.between n hn
  have hfb' := hI'.between m hm
  have hwA : w z ∈ geodCover A := by
    rw [hwz]
    exact mem_geodCover hfb'.1 (by rw [hfb'.2.1]; exact hA' m hm.le)
      (by rw [hfb'.2.2]; exact hA' (m + 1) hm) hθw
  have huA : u x ∈ geodCover A := by
    rw [hux]
    exact mem_geodCover hfb.1 (by rw [hfb.2.1]; exact hA n hn.le)
      (by rw [hfb.2.2]; exact hA (n + 1) hn) hθu
  obtain ⟨-, hwphi⟩ := hS'.phiu_cell hI' hm (h1'.trans hxz) hz2.2.le
  obtain ⟨-, huphi⟩ := hS.phiu_cell hI hn h1 h2c.le
  -- the points of the interpolants lie in the convexity set, so they are admissible observers
  have hwK : w z ∈ K := by rw [hwz]; exact hS'.interp_mem hI' hm hθw
  have huK : u x ∈ K := by rw [hux]; exact hS.interp_mem hI hn hθu
  have F1 := hS.cp_approxEVI_cell hI hB hG hA hwA hwK hn h1 hxz hz1.2.le
  have F2 := hS'.cp_approxEVI_cell hI' hB' hG hA' huA huK hm h1' hxz hz2.2.le
  rw [dist_comm (u x) (w z)] at F1
  have hpos : 0 < z - x := sub_pos.2 hz1.1
  rw [slope_def_field, div_le_iff₀ hpos, dist_comm (u x) (w x)]
  have e1 := mul_le_mul_of_nonneg_left hwphi hpos.le
  have e2 := mul_le_mul_of_nonneg_left huphi hpos.le
  nlinarith

/-- **Step 1 of Theorem `cp:abstract`, `cp:eq-cauchy`.**  Two admissible interpolants of
schemes started at the same point, with nodes in a set `A` on which `(G_κ)` holds, satisfy
`d²(u(t), w(t)) ≤ 2 e^{4(ℓ+1)T} · e^{4ℓ(T+1)} [4 + T(1+4ℓ+κ)] |∂φ|²(x₀) (τ + σ)` on `[0,T]`. -/
theorem cauchy_estimate {φ : X → EReal} {K : Set X} {ℓ τ σ : ℝ} {N M : ℕ} {U V : ℕ → X}
    {fwd fwd' : ℕ → ℝ → X} {u w : ℝ → X} (hS : StandingOn φ K ℓ τ N U)
    (hS' : StandingOn φ K ℓ σ M V) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hI' : IsAdmInterp φ ℓ σ M V fwd' w) (h0 : U 0 = V 0) {κ : ℝ} {A : Set X}
    (hG : DerivGeomHyp κ A) (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) (hA' : ∀ n : ℕ, n ≤ M → V n ∈ A)
    {T : ℝ} (hT : 0 < T) (hN : N = ⌈T / τ⌉₊) (hM : M = ⌈T / σ⌉₊) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    dist (u t) (w t) ^ 2 ≤ 2 * Real.exp (4 * (ℓ + 1) * T)
      * (Real.exp (4 * ℓ * (T + 1)) * (4 + T * (1 + 4 * ℓ + κ)) * slopeR φ (U 0) ^ 2
        * (τ + σ)) := by
  have hτ := hS.tau_pos
  have hσ := hS'.tau_pos
  have hℓ := hS.ell_nonneg
  have hκ := hG.nonneg
  have hB := hI.backChoice
  have hB' := hI'.backChoice
  have hNpos : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 (div_pos hT hτ)
  have hMpos : 0 < M := by rw [hM]; exact Nat.ceil_pos.2 (div_pos hT hσ)
  have hcu := hS.continuousOn_interp hI hT.le hN
  have hcw := hS'.continuousOn_interp hI' hT.le hM
  -- the two error functions
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ → ℝ,
      E₁ = schemeError φ ℓ κ τ T U fwd (fun n t => fwd (n - 1) (1 - t)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ → ℝ,
      E₂ = schemeError φ ℓ κ σ T V fwd' (fun n t => fwd' (n - 1) (1 - t)) := ⟨_, rfl⟩
  have hE₁0 : ∀ x, 0 ≤ E₁ x := fun x => by
    rw [hE₁]
    exact errorFunction_nonneg _ _ _ _ _ _ _ _ hτ hℓ hκ hS.small (fun n hn => by
      have hn' : n + 1 < N := by rw [hN]; omega
      exact DeltaSq_nonneg (hB n hn').1 (hI.between (n + 1) hn').1
        (by rw [(hB n hn').2.1, (hI.between (n + 1) hn').2.1])) x
  have hE₂0 : ∀ x, 0 ≤ E₂ x := fun x => by
    rw [hE₂]
    exact errorFunction_nonneg _ _ _ _ _ _ _ _ hσ hℓ hκ hS'.small (fun n hn => by
      have hn' : n + 1 < M := by rw [hM]; omega
      exact DeltaSq_nonneg (hB' n hn').1 (hI'.between (n + 1) hn').1
        (by rw [(hB' n hn').2.1, (hI'.between (n + 1) hn').2.1])) x
  have hi₁ : Integrable E₁ := by rw [hE₁]; exact integrable_errorFunction _ _ _ _ _ _ _ _
  have hi₂ : Integrable E₂ := by rw [hE₂]; exact integrable_errorFunction _ _ _ _ _ _ _ _
  have hi12 : Integrable (fun r => E₁ r + E₂ r) := hi₁.add hi₂
  have hG0 : 1 / 2 * dist (u 0) (w 0) ^ 2 ≤ 0 := by
    rw [hI.eq_zero hNpos, hI'.eq_zero hMpos, h0, dist_self]
    simp
  have key := gronwall_integral (G := fun t => 1 / 2 * dist (u t) (w t) ^ 2)
    (E := fun x => E₁ x + E₂ x) (c := 4 * (ℓ + 1)) (T := T) (by linarith)
    (continuousOn_const.mul ((continuousOn_dist_curves hcu hcw).pow 2))
    hG0 (fun x => add_nonneg (hE₁0 x) (hE₂0 x)) hi12.integrableOn
    (fun x hx => by
      have c1 : ContinuousWithinAt E₁ (Ioi x) x := by
        rw [hE₁]
        exact errorFunction_continuousWithinAt _ _ _ _ _ _ _ hτ hx.1 hx.2
      have c2 : ContinuousWithinAt E₂ (Ioi x) x := by
        rw [hE₂]
        exact errorFunction_continuousWithinAt _ _ _ _ _ _ _ hσ hx.1 hx.2
      exact c1.add c2)
    (fun x hx r hr => by
      rw [hE₁, hE₂] at hr
      exact pair_dini hS hS' hI hI' hB hB' hG hA hA' hN hM hx hr) t ht
  -- the integral of the error functions
  have hint₁ := (hS.cp_error hI hB hT hκ (le_of_eq hN.symm)).1
  have hint₂ := (hS'.cp_error hI' hB' hT hκ (le_of_eq hM.symm)).1
  rw [← hE₁] at hint₁
  rw [← hE₂, ← h0] at hint₂
  have hsplit : ∫ r in (0 : ℝ)..T, (E₁ r + E₂ r)
      = (∫ r in (0 : ℝ)..T, E₁ r) + ∫ r in (0 : ℝ)..T, E₂ r :=
    intervalIntegral.integral_add hi₁.intervalIntegrable hi₂.intervalIntegrable
  have hmono : ∫ r in (0 : ℝ)..t, (E₁ r + E₂ r) ≤ ∫ r in (0 : ℝ)..T, (E₁ r + E₂ r) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hi12.intervalIntegrable (a := 0) (b := t)) (hi12.intervalIntegrable (a := t) (b := T))
    have hnn : 0 ≤ ∫ r in t..T, (E₁ r + E₂ r) :=
      intervalIntegral.integral_nonneg ht.2 fun r _ => add_nonneg (hE₁0 r) (hE₂0 r)
    linarith
  have hnn0 : 0 ≤ ∫ r in (0 : ℝ)..t, (E₁ r + E₂ r) :=
    intervalIntegral.integral_nonneg ht.1 fun r _ => add_nonneg (hE₁0 r) (hE₂0 r)
  have hexp : Real.exp (4 * (ℓ + 1) * t) ≤ Real.exp (4 * (ℓ + 1) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  have hexp0 : 0 ≤ Real.exp (4 * (ℓ + 1) * T) := (Real.exp_pos _).le
  have k1 : Real.exp (4 * (ℓ + 1) * t) * ∫ r in (0 : ℝ)..t, (E₁ r + E₂ r)
      ≤ Real.exp (4 * (ℓ + 1) * T) * ∫ r in (0 : ℝ)..T, (E₁ r + E₂ r) :=
    mul_le_mul hexp hmono hnn0 hexp0
  have k2 : (∫ r in (0 : ℝ)..T, (E₁ r + E₂ r))
      ≤ Real.exp (4 * ℓ * (T + 1)) * (4 + T * (1 + 4 * ℓ + κ)) * slopeR φ (U 0) ^ 2
        * (τ + σ) := by
    rw [hsplit]
    nlinarith
  have k3 := mul_le_mul_of_nonneg_left k2 hexp0
  have key' : 1 / 2 * dist (u t) (w t) ^ 2
      ≤ Real.exp (4 * (ℓ + 1) * t) * ∫ r in (0 : ℝ)..t, (E₁ r + E₂ r) := key
  nlinarith

/-- The energy at the left node of the cell containing `r`, as a step function on `[0,T)`
(zero outside). -/
noncomputable def nodeEnergy (φ : X → EReal) (τ T : ℝ) (U : ℕ → X) : ℝ → ℝ :=
  cellStep τ T (fun n => (φ (U n)).toReal) ⌈T / τ⌉₊

/-- **`cp:eq-intapprox`** with the node energy: for an observer `v ∈ A^g` in the convexity
set `K` (for `K = dom φ`: of finite energy) and `0 ≤ s ≤ t < T`,
`½d²(u(t),v) - ½d²(u(s),v)
  ≤ ∫_s^t [φ(v) - φ(x_{n(r)}) + (ℓ+1) d²(u(r),v) + Er(r)] dr`. -/
theorem integrated_approxEVI {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    {fwd back : ℕ → ℝ → X} {u : ℝ → X} (hS : StandingOn φ K ℓ τ N U)
    (hI : IsAdmInterp φ ℓ τ N U fwd u) (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X}
    (hG : DerivGeomHyp κ A) (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A)
    (hv : v ∈ K) {T : ℝ} (hN : N = ⌈T / τ⌉₊) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t < T) :
    1 / 2 * dist (u t) v ^ 2 - 1 / 2 * dist (u s) v ^ 2
      ≤ ∫ r in s..t, ((φ v).toReal - nodeEnergy φ τ T U r + (ℓ + 1) * dist (u r) v ^ 2
          + schemeError φ ℓ κ τ T U fwd back r) := by
  have hτ := hS.tau_pos
  have hT : 0 ≤ T := (hs.trans hst).trans htT.le
  have hcu := hS.continuousOn_interp hI hT hN
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT.le
  have hcd : ContinuousOn (fun r => (ℓ + 1) * dist (u r) v ^ 2) (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_dist_curves hcu continuousOn_const).pow 2)
  have hf : ContinuousOn (fun r => 1 / 2 * dist (u r) v ^ 2) (Icc s t) :=
    (continuousOn_const.mul ((continuousOn_dist_curves hcu continuousOn_const).pow 2)).mono hsub
  have hint : IntegrableOn (fun r => (φ v).toReal - nodeEnergy φ τ T U r
      + (ℓ + 1) * dist (u r) v ^ 2 + schemeError φ ℓ κ τ T U fwd back r) (Icc s t) := by
    have i1 : IntegrableOn (fun _ : ℝ => (φ v).toReal) (Icc s t) :=
      integrableOn_const (by simp)
    have i2 : IntegrableOn (nodeEnergy φ τ T U) (Icc s t) :=
      (integrable_cellStep _ _ _ _).integrableOn
    have i3 : IntegrableOn (fun r => (ℓ + 1) * dist (u r) v ^ 2) (Icc s t) :=
      (hcd.mono hsub).integrableOn_Icc
    have i4 : IntegrableOn (schemeError φ ℓ κ τ T U fwd back) (Icc s t) :=
      (integrable_errorFunction _ _ _ _ _ _ _ _).integrableOn
    exact ((i1.sub i2).add i3).add i4
  have key := le_add_integral_of_dini hf hint
    (fun x hx => by
      have hx' : x ∈ Ico 0 T := ⟨hs.trans hx.1, hx.2.trans htT⟩
      have c2 : ContinuousWithinAt (nodeEnergy φ τ T U) (Ioi x) x :=
        cellStep_continuousWithinAt _ _ _ hτ hx'.1 hx'.2
      have c3 : ContinuousWithinAt (fun r => (ℓ + 1) * dist (u r) v ^ 2) (Ioi x) x :=
        tendsto_right_of_continuousOn hcd hx'
      have c4 : ContinuousWithinAt (schemeError φ ℓ κ τ T U fwd back) (Ioi x) x :=
        errorFunction_continuousWithinAt _ _ _ _ _ _ _ hτ hx'.1 hx'.2
      exact ((continuousWithinAt_const.sub c2).add c3).add c4)
    (fun x hx r hr => by
      have hx' : x ∈ Ico 0 T := ⟨hs.trans hx.1, hx.2.trans htT⟩
      obtain ⟨n, hnT, h1, h2⟩ := exists_cell_index hτ hx'.1 hx'.2
      have hn : n < N := by rw [hN]; exact hnT
      have h2c : x < ((n : ℝ) + 1) * τ := by push_cast at h2; exact h2
      have hE : schemeError φ ℓ κ τ T U fwd back x
          = errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n :=
        errorFunction_eq_on_cell τ T ℓ κ _ _ _ _ n hτ hnT x h1 h2 hx'.2
      have hNE : nodeEnergy φ τ T U x = (φ (U n)).toReal :=
        cellStep_eq_on_cell τ T _ _ n hτ hnT x h1 h2 hx'.2
      rw [hE, hNE] at hr
      have hH : Tendsto (fun z => (φ v).toReal - (φ (U n)).toReal
          + (ℓ + 1) * dist (u z) v ^ 2
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n) (𝓝[>] x)
          (𝓝 ((φ v).toReal - (φ (U n)).toReal + (ℓ + 1) * dist (u x) v ^ 2
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n)) :=
        ((tendsto_right_of_continuousOn hcd hx').const_add _).add_const _
      have hev := (tendsto_order.1 hH).2 r hr
      refine Filter.Eventually.frequently ?_
      filter_upwards [hev, Ioo_mem_nhdsGT h2c] with z hz hz1
      refine lt_of_le_of_lt ?_ hz
      have F := hS.cp_approxEVI_cell hI hB hG hA hvA hv hn h1 hz1.1.le hz1.2.le
      have hpos : 0 < z - x := sub_pos.2 hz1.1
      have hq : 0 ≤ ℓ / 8 * dist (U n) (U (n + 1)) ^ 2 :=
        mul_nonneg (by linarith [hS.ell_nonneg]) (sq_nonneg _)
      rw [slope_def_field, div_le_iff₀ hpos]
      nlinarith [mul_nonneg hpos.le hq]) t ⟨hst, le_rfl⟩
  linarith

end EVIPaper.Sec5
