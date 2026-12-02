module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   Observer shortening for a solution of the restricted functional while it stays in the interior
   of the restriction set.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import MetricFlows.LocalUpTo

/-!
# Observer shortening

Tools for the locality theorem `evi_flow_of_local`.

`eviInequality_of_restrictTop`: let `φ` be lower semicontinuous and never `-∞`, `K` closed and
`u` an `EVI_{λ₁}` solution of `restrictTop φ K` (the flow of `φ|_K`, tested only with observers
in `dom φ ∩ K`). If on the time interval `[s, T)`, `0 < s < T`, the curve stays in the interior
of `K`, and its points are joined to an observer `w ∈ dom φ` by geodesics along which `φ`
satisfies the `λ₂`-convexity inequality, then `u` satisfies the integrated `EVI_{λ₂}` inequality
of `φ` for `w` on `[s, T]`.

The argument is that of `EVIPaper.Sec2.ms_cor_3_12_observer` (Muratori–Savaré, Cor. 3.12 and
Lemma 3.13): at a time `x`, the observer `w` is replaced by the point `p = γ θ` of the geodesic
from `u x` to `w`; the triangle inequality through `p` gives
`θ (d²(u(x+h), w) - d²(u x, w)) ≤ d²(u(x+h), p) - d²(u x, p)`, and the EVI of the restricted
functional for `p` together with the convexity inequality at `p` gives the one-sided Dini
estimate. The only change is that `θ` is also taken so small that `p` lies in `K`, which is
possible because `u x` is an interior point of `K`; then `p` is an admissible observer of the
restricted functional.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal}

/-- **Observer shortening.** A solution of `restrictTop φ K` satisfies the EVI of `φ` for an
observer `w ∈ dom φ` on a time interval during which it stays in the interior of `K`. -/
theorem eviInequality_of_restrictTop (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {K : Set X} (hK : IsClosed K) {lam₁ lam₂ : ℝ} {u : ℝ → X}
    (hu : IsEVISolution (restrictTop φ K) lam₁ u) {w : X} (hw : w ∈ dom φ) {s T : ℝ}
    (hs : 0 < s) (hsT : s < T) (hin : ∀ x ∈ Ico s T, u x ∈ interior K)
    (hconv : ∀ x ∈ Ico s T,
      ∃ γ : ℝ → X, IsGeodesicBetween γ (u x) w ∧ EndpointInequality φ lam₂ γ) :
    EVIInequality φ lam₂ u w s T := by
  set ψ : X → EReal := restrictTop φ K with hψdef
  have hbotψ : NeverBot ψ := neverBot_restrictTop hbot K
  have hlscψ : LowerSemicontinuous ψ := lowerSemicontinuous_restrictTop hlsc hK
  have hmemK : ∀ r : ℝ, 0 < r → u r ∈ K := fun r hr => by
    have := hu.mem_dom r hr
    rw [hψdef, dom_restrictTop] at this
    exact this.2
  have hEq : ∀ r : ℝ, 0 < r → ψ (u r) = φ (u r) := fun r hr => restrictTop_of_mem (hmemK r hr)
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
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) volume s T :=
    (intervalIntegrable_const.sub (hu.intervalIntegrable s T hs hsT.le)).sub (hgi.const_mul _)
  have hint : IntegrableOn
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) (Icc s T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsT.le).1 hii
  have hrc : ∀ x ∈ Ico s T, ContinuousWithinAt
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2)
      (Ioi x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx.1
    have h1 := hu.continuousWithinAt_energy hbotψ hlscψ hx0
    have hc : ContinuousAt u x := hu.continuousOn.continuousAt (Ioi_mem_nhds hx0)
    have h2 : ContinuousWithinAt (fun x : ℝ => dist (u x) w ^ 2) (Ioi x) x :=
      (((hc.tendsto.mono_left nhdsWithin_le_nhds).dist tendsto_const_nhds).pow 2)
    exact (continuousWithinAt_const.sub h1).sub (continuousWithinAt_const.mul h2)
  have hdini : ∀ x ∈ Ico s T, ∀ r₀ : ℝ,
      (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2 < r₀ →
      ∃ᶠ z in 𝓝[>] x, slope (fun x : ℝ => 1 / 2 * dist (u x) w ^ 2) x z < r₀ := by
    intro x hx r₀ hr₀
    refine Filter.Eventually.frequently ?_
    have hx0 : 0 < x := lt_of_lt_of_le hs hx.1
    obtain ⟨γ, hγ, hend⟩ := hconv x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (hin x hx))
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = dist (u x) w := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact dist_nonneg
    have hγD : dist (γ 0) (γ 1) = D := by rw [hγ.2.1, hγ.2.2, hD]
    obtain ⟨fx, hfx⟩ : ∃ fx : ℝ, fx = (ψ (u x)).toReal := ⟨_, rfl⟩
    obtain ⟨fw, hfw⟩ : ∃ fw : ℝ, fw = (φ w).toReal := ⟨_, rfl⟩
    rw [← hfx, ← hfw, ← hD] at hr₀
    -- choice of `θ`
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |lam₂ - lam₁| * D ^ 2 / 2 + 1 := ⟨_, rfl⟩
    have hA0 : 0 < A := by
      rw [hA]
      positivity
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (min 1 ((r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A)))
        (ρ / (D + 1)) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by
      rw [hθ]
      exact lt_min (lt_min one_pos (div_pos (by linarith) (by positivity)))
        (div_pos hρ (by linarith))
    have hθ1 : θ ≤ 1 := by
      rw [hθ]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have hθρ : θ ≤ ρ / (D + 1) := by
      rw [hθ]
      exact min_le_right _ _
    have hθA : θ * A ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by
      have h1 : θ ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) := by
        rw [hθ]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hA0.le
      have e : (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) * A
          = (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by
        field_simp
      rw [e] at h2
      exact h2
    have hθD : θ * D < ρ := by
      have h1 := mul_le_mul_of_nonneg_right hθρ hD0
      have h2 : ρ / (D + 1) * D < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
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
    have hux : u x ∈ dom φ := by
      have := hu.mem_dom x hx0
      rw [hψdef, dom_restrictTop] at this
      exact this.1
    have hend' := hend (by rw [hγ.2.1]; exact hux) (by rw [hγ.2.2]; exact hw) θ hθmem
    rw [hγD, hγ.2.1, hγ.2.2, ← hp, ← hEq x hx0, ← hfx, ← hfw] at hend'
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
    have hpK : p ∈ K := by
      have h1 : p ∈ Metric.ball (u x) ρ := by
        rw [Metric.mem_ball, dist_comm, hdp]
        exact hθD
      exact interior_subset (hball h1)
    have hpdomψ : p ∈ dom ψ := by
      rw [hψdef, dom_restrictTop]
      exact ⟨hpdom, hpK⟩
    have hψp : ψ p = φ p := restrictTop_of_mem hpK
    -- the small parameters
    obtain ⟨ε, hε, hεeq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (1 + |lam₁| / 2) = θ * (r₀ - Rθ) / 2 := by
      have hpos : 0 < 1 + |lam₁| / 2 := by positivity
      refine ⟨θ * (r₀ - Rθ) / 2 / (1 + |lam₁| / 2), div_pos ?_ hpos,
        div_mul_cancel₀ _ hpos.ne'⟩
      have : 0 < θ * (r₀ - Rθ) := mul_pos hθ0 (by linarith)
      linarith
    obtain ⟨δ1, hδ1, H1⟩ := hu.exists_delta_right hbotψ hlscψ hx0 hε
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
    have e1 := hu.evi p hpdomψ x (x + h) hx0 hxh
    unfold EVIInequality at e1
    have hsubI : uIcc x (x + h) ⊆ Icc x (x + 1) := by
      rw [uIcc_of_le hxh.le]
      exact Icc_subset_Icc le_rfl (by linarith)
    have j1 : IntervalIntegrable (fun ρ : ℝ => lam₁ / 2 * dist (u ρ) p ^ 2) volume x (x + h) :=
      (hpc.mono hsubI).intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_add (hu.intervalIntegrable x (x + h) hx0 hxh.le) j1,
      intervalIntegral.integral_const_mul, add_sub_cancel_left, hdp, hψp] at e1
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
  have hiψ := hu.intervalIntegrable s T hs hsT.le
  have hiφ : IntervalIntegrable (fun r => (φ (u r)).toReal) volume s T := by
    refine (intervalIntegrable_congr ?_).1 hiψ
    intro r hr
    rw [uIoc_of_le hsT.le] at hr
    show (ψ (u r)).toReal = (φ (u r)).toReal
    rw [hEq r (lt_trans hs hr.1)]
  have e : ∫ r in s..T, ((φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
      = (T - s) * (φ w).toReal
        - ∫ r in s..T, ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2) := by
    have e0 : ∫ r in s..T, ((φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
        = ∫ r in s..T, ((φ w).toReal - ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hsT.le] at hr
      show (φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2
        = (φ w).toReal - ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2)
      rw [hEq r (lt_of_lt_of_le hs hr.1)]
      ring
    rw [e0, intervalIntegral.integral_sub intervalIntegrable_const
      (hiφ.add (hgi.const_mul _)), intervalIntegral.integral_const, smul_eq_mul]
  rw [e] at key
  unfold EVIInequality
  linarith

end MetricFlows
