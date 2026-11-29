module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy

/-!
# Section 2.4: EVI and geodesic convexity

Paper: `sec-prelim.tex`, Theorem `prelim:MS-convex` and the use of
\cite[Cor. 3.12]{MuS20} in the proof of Theorem `cp:abstract`.
Source: Muratori–Savaré, arXiv:1810.03939v1, Corollary 3.12 (`cor:trivial`), with
Proposition 3.11 and Lemma 3.13, and Theorem 3.10(4) (`thm:Daneri`).

`φ : X → EReal` is lower semicontinuous with `φ > -∞` (`NeverBot φ`); solutions are in the
integral form (Sec2 `IsEVISolution`).

* `ms_cor_3_12_observer`: Corollary 3.12 for one observer `w`, with the convexity hypothesis
  only along geodesics from the points of the curve to `w` (added for Section 8).
* `ms_cor_3_12` (**Corollary 3.12**): if any two points of `dom φ` are joined by a geodesic
  along which the endpoint inequality `prelim:eq-convex` holds with the constant `λ₂`
  (the `λ₂`-convexity of \cite[Def. 2.5]{MuS20}), then every `EVI_{λ₁}` solution is an
  `EVI_{λ₂}` solution.  The hypothesis `λ₁ < λ₂` of the source is not used.
* `prelim_MS_convex` (**Theorem 3.10(4)**, Theorem `prelim:MS-convex`): an `EVI_λ` flow in a
  set `D` implies the endpoint inequality `prelim:eq-convex` along every geodesic contained
  in `D`.  The hypothesis `D ⊆ closure (dom φ)` is not used.

## Proof of `ms_cor_3_12`

The source goes through the local characterisation (Proposition 3.11): the Dini derivative
of `d²(u_t, 𝗏_s)` along a geodesic `𝗏` from `u_t` to `v`, divided by `s`, is monotone in `s`
(Lemma 3.13).  Here the same triangle-inequality argument is carried out on a time interval
`[x, x+h]`: with `p = γ θ` on the geodesic from `u x` to `w`,
`θ (d²(u(x+h), w) - d²(u x, w)) ≤ d²(u(x+h), p) - d²(u x, p)`
(`sq_sub_le_of_intermediate`), the right-hand side is estimated by the `EVI_{λ₁}` inequality
with observer `p` and the convexity inequality at `p`, and `h ↓ 0`, then `θ ↓ 0`, gives the
one-sided differential inequality with the constant `λ₂` at every time.  It is integrated
with `le_add_integral_of_dini`; the right continuity of the energy is used there.

## Proof of `prelim_MS_convex`

As in the source: the exponential estimate from the initial point `γ θ`
(`prelim_eq_expEVI_start`) with the observers `γ 0` and `γ 1`, combined with the weights
`1 - θ` and `θ`, gives the convexity inequality for `φ(S_t γ_θ)`, and lower semicontinuity
gives it for `φ(γ_θ)` as `t ↓ 0`.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

/-- If `b ≤ a + (1-θ) D` with `0 < θ ≤ 1`, then `θ (b² - D²) ≤ a² - θ² D²`.  (Triangle
inequality through a point at distance `θ D` from one end and `(1-θ) D` from the other.) -/
theorem sq_sub_le_of_intermediate {a b D θ : ℝ} (hb : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hab : b ≤ a + (1 - θ) * D) :
    θ * (b ^ 2 - D ^ 2) ≤ a ^ 2 - θ ^ 2 * D ^ 2 := by
  have h1 : b ^ 2 ≤ (a + (1 - θ) * D) ^ 2 := pow_le_pow_left₀ hb hab 2
  have h2 : θ * b ^ 2 ≤ θ * (a + (1 - θ) * D) ^ 2 := mul_le_mul_of_nonneg_left h1 hθ0
  have h3 : 0 ≤ (1 - θ) * (a - θ * D) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e : a ^ 2 - θ ^ 2 * D ^ 2 - (θ * (a + (1 - θ) * D) ^ 2 - θ * D ^ 2)
      = (1 - θ) * (a - θ * D) ^ 2 := by ring
  linarith

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {u : ℝ → X}

/-- **\cite[Cor. 3.12]{MuS20} for one observer** (the argument of \cite[Lemma 3.13]{MuS20}
on a time interval).  Let `u` be an `EVI_{λ₁}` solution and `w ∈ dom φ` an observer such that
every point `u x`, `x > 0`, of the curve is joined to `w` by a geodesic along which the
endpoint inequality `prelim:eq-convex` holds with the constant `λ₂`.  Then `u` satisfies the
integrated `EVI_{λ₂}` inequality for the observer `w`.

Convexity is used only along geodesics from the points of the curve to the observer; this is
the form needed for the step "restoring the constant" in the proof of Theorem `sub:abstract`
(Section 8), where the constant depends on the energy level of the observer. -/
theorem ms_cor_3_12_observer (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {lam₁ lam₂ : ℝ} (hu : IsEVISolution φ lam₁ u) {w : X} (hw : w ∈ dom φ)
    (hconv : ∀ x : ℝ, 0 < x →
      ∃ γ : ℝ → X, IsGeodesicBetween γ (u x) w ∧ EndpointInequality φ lam₂ γ)
    {s T : ℝ} (hs : 0 < s) (hsT : s < T) : EVIInequality φ lam₂ u w s T := by
  have hsub : Icc s T ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hs hx.1
  have hgc : ContinuousOn (fun x : ℝ => dist (u x) w ^ 2) (Icc s T) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hG : ContinuousOn (fun x : ℝ => 1 / 2 * dist (u x) w ^ 2) (Icc s T) :=
    continuousOn_const.mul hgc
  have hgi : IntervalIntegrable (fun x : ℝ => dist (u x) w ^ 2) volume s T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsT.le]
    exact hgc
  have hii : IntervalIntegrable
      (fun x : ℝ => (φ w).toReal - (φ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) volume s T :=
    (intervalIntegrable_const.sub (hu.intervalIntegrable s T hs hsT.le)).sub (hgi.const_mul _)
  have hint : IntegrableOn
      (fun x : ℝ => (φ w).toReal - (φ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) (Icc s T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsT.le).1 hii
  have hrc : ∀ x ∈ Ico s T, ContinuousWithinAt
      (fun x : ℝ => (φ w).toReal - (φ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2)
      (Ioi x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx.1
    have h1 := hu.continuousWithinAt_energy hbot hlsc hx0
    have hc : ContinuousAt u x := hu.continuousOn.continuousAt (Ioi_mem_nhds hx0)
    have h2 : ContinuousWithinAt (fun x : ℝ => dist (u x) w ^ 2) (Ioi x) x :=
      (((hc.tendsto.mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds).pow 2)
    exact (continuousWithinAt_const.sub h1).sub (continuousWithinAt_const.mul h2)
  have hdini : ∀ x ∈ Ico s T, ∀ r₀ : ℝ,
      (φ w).toReal - (φ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2 < r₀ →
      ∃ᶠ z in 𝓝[>] x, slope (fun x : ℝ => 1 / 2 * dist (u x) w ^ 2) x z < r₀ := by
    intro x hx r₀ hr₀
    refine Filter.Eventually.frequently ?_
    have hx0 : 0 < x := lt_of_lt_of_le hs hx.1
    obtain ⟨γ, hγ, hend⟩ := hconv x hx0
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = dist (u x) w := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact dist_nonneg
    have hγD : dist (γ 0) (γ 1) = D := by rw [hγ.2.1, hγ.2.2, hD]
    obtain ⟨fx, hfx⟩ : ∃ fx : ℝ, fx = (φ (u x)).toReal := ⟨_, rfl⟩
    obtain ⟨fw, hfw⟩ : ∃ fw : ℝ, fw = (φ w).toReal := ⟨_, rfl⟩
    rw [← hfx, ← hfw, ← hD] at hr₀
    -- choice of `θ`
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |lam₂ - lam₁| * D ^ 2 / 2 + 1 := ⟨_, rfl⟩
    have hA0 : 0 < A := by
      rw [hA]
      positivity
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min 1 ((r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A)) :=
      ⟨_, rfl⟩
    have hθ0 : 0 < θ := by
      rw [hθ]
      exact lt_min one_pos (div_pos (by linarith) (by positivity))
    have hθ1 : θ ≤ 1 := by
      rw [hθ]
      exact min_le_left _ _
    have hθA : θ * A ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by
      have h1 : θ ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) := by
        rw [hθ]
        exact min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hA0.le
      have e : (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) * A
          = (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by
        field_simp
      rw [e] at h2
      exact h2
    have hθmem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1⟩
    obtain ⟨Rθ, hRθ⟩ : ∃ Rθ : ℝ,
        Rθ = fw - fx - lam₂ / 2 * (1 - θ) * D ^ 2 - lam₁ / 2 * θ * D ^ 2 := ⟨_, rfl⟩
    have hRθlt : Rθ < r₀ := by
      have h1 : (lam₂ - lam₁) * (D ^ 2 / 2) ≤ |lam₂ - lam₁| * (D ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h2 : θ * ((lam₂ - lam₁) * (D ^ 2 / 2)) ≤ θ * (|lam₂ - lam₁| * (D ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h1 hθ0.le
      have h3 : θ * A = θ * (|lam₂ - lam₁| * (D ^ 2 / 2)) + θ := by
        rw [hA]
        ring
      rw [hRθ]
      linarith
    -- the intermediate point
    obtain ⟨p, hp⟩ : ∃ p : X, p = γ θ := ⟨_, rfl⟩
    have hend' := hend (by rw [hγ.2.1]; exact hu.mem_dom x hx0) (by rw [hγ.2.2]; exact hw)
      θ hθmem
    rw [hγD, hγ.2.1, hγ.2.2, ← hp, ← hfx, ← hfw] at hend'
    have hpdom : p ∈ dom φ := lt_of_le_of_lt hend' (EReal.coe_lt_top _)
    have hpreal : (φ p).toReal ≤ (1 - θ) * fx + θ * fw - lam₂ / 2 * θ * (1 - θ) * D ^ 2 := by
      rw [← coe_toReal_of_mem_dom hbot hpdom] at hend'
      exact EReal.coe_le_coe_iff.1 hend'
    have hdp : dist (u x) p = θ * D := by
      have h1 := hγ.1.dist_zero_left hθmem
      rw [hγD, hγ.2.1, ← hp] at h1
      exact h1
    have hpw : dist p w = (1 - θ) * D := by
      have h1 := hγ.1.dist_one_right hθmem
      rw [hγD, hγ.2.2, ← hp] at h1
      exact h1
    -- the small parameters
    obtain ⟨ε, hε, hεeq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (1 + |lam₁| / 2) = θ * (r₀ - Rθ) / 2 := by
      have hpos : 0 < 1 + |lam₁| / 2 := by positivity
      refine ⟨θ * (r₀ - Rθ) / 2 / (1 + |lam₁| / 2), div_pos ?_ hpos,
        div_mul_cancel₀ _ hpos.ne'⟩
      have : 0 < θ * (r₀ - Rθ) := mul_pos hθ0 (by linarith)
      linarith
    obtain ⟨δ1, hδ1, H1⟩ := hu.exists_delta_right hbot hlsc hx0 hε
    have hsubT : Icc x (x + 1) ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le hx0 hy.1
    have hpc : ContinuousOn (fun r : ℝ => dist (u r) p ^ 2) (Icc x (x + 1)) :=
      (continuousOn_dist (hu.continuousOn.mono hsubT) continuousOn_const).pow 2
    obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hpc hε
    have hδ : x < x + min δ1 (min δ2 1) := by
      have := lt_min hδ1 (lt_min hδ2 one_pos)
      linarith
    filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = z - x := ⟨_, rfl⟩
    have hz' : x + h = z := by
      rw [hh]
      ring
    have hh0 : 0 < h := by
      rw [hh]
      linarith [hz.1]
    have hhm : h < min δ1 (min δ2 1) := by
      rw [hh]
      linarith [hz.2]
    have hhδ1 : h < δ1 := lt_of_lt_of_le hhm (min_le_left _ _)
    have hhδ2 : h < δ2 := lt_of_lt_of_le hhm ((min_le_right _ _).trans (min_le_left _ _))
    have hh1 : h < 1 := lt_of_lt_of_le hhm ((min_le_right _ _).trans (min_le_right _ _))
    have hxh : x < x + h := by linarith
    have a1 := (H1 h hh0 hhδ1).1
    have a2 := abs_le.1 (H2 x ⟨le_rfl, by linarith⟩ h hh0 hhδ2 (by linarith))
    have e1 := hu.evi p hpdom x (x + h) hx0 hxh
    unfold EVIInequality at e1
    have hsubI : uIcc x (x + h) ⊆ Icc x (x + 1) := by
      rw [uIcc_of_le hxh.le]
      exact Icc_subset_Icc le_rfl (by linarith)
    have j1 : IntervalIntegrable (fun ρ : ℝ => lam₁ / 2 * dist (u ρ) p ^ 2) volume x (x + h) :=
      (hpc.mono hsubI).intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_add (hu.intervalIntegrable x (x + h) hx0 hxh.le) j1,
      intervalIntegral.integral_const_mul, add_sub_cancel_left, hdp] at e1
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in x..x + h, dist (u r) p ^ 2 := ⟨_, rfl⟩
    rw [← hJ] at e1 a2
    rw [hdp] at a2
    rw [← hfx] at a1
    rw [hz'] at e1 a1
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist (u z) p := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = dist (u z) w := ⟨_, rfl⟩
    rw [← ha] at e1
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact dist_nonneg
    have hb0 : 0 ≤ b := by
      rw [hb]
      exact dist_nonneg
    have hab : b ≤ a + (1 - θ) * D := by
      rw [hb, ha, ← hpw]
      exact dist_triangle _ _ _
    have key := sq_sub_le_of_intermediate hb0 hθ0.le hθ1 hab
    have h3 : |lam₁ / 2 * (J - h * (θ * D) ^ 2)| ≤ |lam₁| / 2 * (ε * h) := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 a2) (by positivity)
    have h4 := neg_abs_le (lam₁ / 2 * (J - h * (θ * D) ^ 2))
    have h5 := mul_le_mul_of_nonneg_left hpreal hh0.le
    -- `θ (½b² - ½D²) ≤ h [θ Rθ + ε (1 + |λ₁|/2)]`
    have h6 : θ * (1 / 2 * b ^ 2 - 1 / 2 * D ^ 2) ≤ h * (θ * Rθ + ε * (1 + |lam₁| / 2)) := by
      rw [hRθ]
      linarith
    rw [hεeq] at h6
    have h7 : θ * (1 / 2 * b ^ 2 - 1 / 2 * D ^ 2) < θ * (r₀ * h) := by
      have h8 : 0 < h * θ * (r₀ - Rθ) := mul_pos (mul_pos hh0 hθ0) (by linarith)
      linarith
    have h9 := lt_of_mul_lt_mul_left h7 hθ0.le
    rw [slope_def_field]
    show (1 / 2 * dist (u z) w ^ 2 - 1 / 2 * dist (u x) w ^ 2) / (z - x) < r₀
    rw [← hb, ← hD, ← hh, div_lt_iff₀ hh0]
    exact h9
  have key := le_add_integral_of_dini hG hint hrc hdini T (right_mem_Icc.2 hsT.le)
  unfold EVIInequality
  have hu' : IsEVISolutionOn φ lam₁ (dom φ) u := hu
  have e : ∫ r in s..T, ((φ w).toReal - (φ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
      = (T - s) * (φ w).toReal
        - ∫ r in s..T, ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2) := by
    have e1 : (fun r : ℝ => (φ w).toReal - (φ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
        = fun r : ℝ => (φ w).toReal - ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2) := by
      funext r
      ring
    rw [e1, intervalIntegral.integral_sub intervalIntegrable_const
      (hu'.intervalIntegrable_integrand lam₂ w hs hsT.le), intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e] at key
  linarith

/-- **\cite[Cor. 3.12]{MuS20}** ("`EVI_λ` with different `λ`"), for the integral form of EVI.
If any two points of `dom φ` are joined by a geodesic along which the endpoint inequality
`prelim:eq-convex` holds with the constant `λ₂`, then every `EVI_{λ₁}` solution is an
`EVI_{λ₂}` solution. -/
theorem ms_cor_3_12 (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {lam₁ lam₂ : ℝ}
    (hconv : ∀ x ∈ dom φ, ∀ y ∈ dom φ,
      ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧ EndpointInequality φ lam₂ γ)
    (hu : IsEVISolution φ lam₁ u) : IsEVISolution φ lam₂ u :=
  ⟨hu.mem_dom, hu.continuousOn, hu.intervalIntegrable, fun w hw _ _ hs hsT =>
    ms_cor_3_12_observer hbot hlsc hu hw
      (fun x hx => hconv (u x) (hu.mem_dom x hx) w hw) hs hsT, hu.observer_mem_dom⟩

/-- **Theorem `prelim:MS-convex`** (\cite[Thm. 3.10(4)]{MuS20}): an `EVI_λ` flow `S` in a set
`D` implies the endpoint inequality `prelim:eq-convex` along every geodesic contained in `D`
(with endpoints of finite energy; otherwise the inequality is void). -/
theorem prelim_MS_convex (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {lam : ℝ}
    {D : Set X} {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) : EndpointInequality φ lam γ := by
  intro h0 h1 θ hθ
  have hxD : γ θ ∈ D := hin θ hθ
  have hu := hS.solution (γ θ) hxD
  have hst := hS.startsAt (γ θ) hxD
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = dist (γ 0) (γ 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - θ) * (φ (γ 0)).toReal + θ * (φ (γ 1)).toReal
      - lam / 2 * θ * (1 - θ) * L ^ 2 := ⟨_, rfl⟩
  rw [← hL, ← hc]
  have hx0 : dist (γ θ) (γ 0) = θ * L := by
    rw [dist_comm, hγ.dist_zero_left hθ, hL]
  have hx1 : dist (γ θ) (γ 1) = (1 - θ) * L := by
    rw [hγ.dist_one_right hθ, hL]
  -- the inequality along the flow
  have hflow : ∀ t : ℝ, 0 < t → (φ (S t (γ θ))).toReal ≤ c := by
    intro t ht
    have E0 := prelim_eq_expEVI_start hbot hlsc hu hst h0 ht
    have E1 := prelim_eq_expEVI_start hbot hlsc hu hst h1 ht
    rw [hx0] at E0
    rw [hx1] at E1
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist (S t (γ θ)) (γ 0) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = dist (S t (γ θ)) (γ 1) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = expWeight lam t := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (φ (S t (γ θ))).toReal := ⟨_, rfl⟩
    have hexp := exp_eq_one_sub_mul_expWeight lam t
    rw [← ha, ← hM, ← hf, hexp, ← hM] at E0
    rw [← hb, ← hM, ← hf, hexp, ← hM] at E1
    have hMpos : 0 < M := by
      rw [hM]
      exact expWeight_pos lam ht
    have hLab : L ≤ a + b := by
      rw [hL, ha, hb, dist_comm (S t (γ θ)) (γ 0)]
      exact dist_triangle _ _ _
    have hL0 : 0 ≤ L := by
      rw [hL]
      exact dist_nonneg
    have hA := mul_le_mul_of_nonneg_left E0 (sub_nonneg.2 hθ.2)
    have hB := mul_le_mul_of_nonneg_left E1 hθ.1
    have h2 : L ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hL0 hLab 2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hθ.1 (sub_nonneg.2 hθ.2))
    have hid : (1 - θ) * a ^ 2 + θ * b ^ 2
        = θ * (1 - θ) * (a + b) ^ 2 + ((1 - θ) * a - θ * b) ^ 2 := by ring
    have h4 := sq_nonneg ((1 - θ) * a - θ * b)
    have h5 : M * f ≤ M * c := by
      rw [hc]
      nlinarith
    rw [← hf]
    exact le_of_mul_le_mul_left h5 hMpos
  -- lower semicontinuity at `γ θ`
  by_contra hcon
  have hlt : ((c : ℝ) : EReal) < φ (γ θ) := not_le.1 hcon
  have hev : ∀ᶠ y in 𝓝 (γ θ), ((c : ℝ) : EReal) < φ y := hlsc (γ θ) _ hlt
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((c : ℝ) : EReal) < φ (S t (γ θ)) := hst.eventually hev
  obtain ⟨t, ht1, ht2⟩ := (hev2.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht2
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom t ht0)] at ht1
  exact absurd (hflow t ht0) (not_le.2 (EReal.coe_lt_coe_iff.1 ht1))

end EVIPaper.Sec2
