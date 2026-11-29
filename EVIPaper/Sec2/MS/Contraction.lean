module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools

/-!
# Section 2.4: `λ`-contraction and uniqueness of EVI solutions

Paper: `sec-prelim.tex`, Proposition `prelim:EVIprop`, estimate `prelim:eq-contraction` and
"They are unique for prescribed initial data".
Source: M. Muratori, G. Savaré, *Gradient flows and Evolution Variational Inequalities in
metric spaces. I: structural properties*, arXiv:1810.03939v1, Theorem 3.5
("`λ`-contraction and uniqueness").

## What is proved

For two `EVI_λ` solutions `u, v` in the integral form `prelim:eq-intEVI` (Sec2
`IsEVISolution`) of an **arbitrary** functional `φ : X → EReal` on a pseudometric space:

* `evi_pair_integral_le`:
  `½d²(u t, v t) - ½d²(u s, v s) + 2λ ∫_s^t ½d²(u r, v r) dr ≤ 0` for `0 < s < t`;
* `evi_contraction` (`prelim:eq-contraction`):
  `d(u t, v t) ≤ e^{-λ(t-s)} d(u s, v s)` for `0 < s ≤ t`;
* `evi_contraction_of_startsAt`: the same for `s = 0` when the solutions start at `x`, `y`;
* `evi_unique`: uniqueness for prescribed initial data (in a metric space).

Also: `IsEVISolutionOn.congr` (only the values at positive times matter) and
`IsEVISolutionOn.shift` (time shifts of solutions are solutions).

## How the proof differs from the source

The source proves the contraction from the exponential form `(EVI_λ'')` and the lower
semicontinuity of `t ↦ φ(u t)`: it obtains a pointwise inequality for the upper right Dini
derivative of `e^{2λt} d²(u t, v t)`.  That argument needs `φ` lower semicontinuous and the
monotonicity of the energy.

Here the two integral inequalities on `[r, r+h]` (observer `v r` for `u`, observer `u (r+h)`
for `v`) are added and then **integrated over `r ∈ [s,t]`**.  The energy terms become
`∫_s^t [F(r+h) - F(r)] dr` with `F` a primitive of the energy along the curve, on the left,
and `h [F(t) - F(s)]` (resp. the same shifted by `h`) on the right; both are
`h [F(t) - F(s)] + o(h)` because `F` is continuous.  Dividing by `h` and letting `h ↓ 0`
gives `evi_pair_integral_le`, and Gronwall's inequality in integral form
(`le_exp_mul_of_integral_le`) gives the contraction.  No lower semicontinuity, no
monotonicity of the energy and no hypothesis `φ > -∞` is used: only that `t ↦ φ(u t)` is
locally integrable, which is part of the integral formulation.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

variable {X : Type*} [PseudoMetricSpace X]

namespace IsEVISolutionOn

variable {φ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}

/-- Only the values of the curve at positive times matter. -/
theorem congr (h : IsEVISolutionOn φ lam W u) {u' : ℝ → X}
    (heq : ∀ t : ℝ, 0 < t → u' t = u t) : IsEVISolutionOn φ lam W u' := by
  refine ⟨fun t ht => by rw [heq t ht]; exact h.mem_dom t ht,
    h.continuousOn.congr (fun t ht => heq t ht), ?_, ?_, h.observer_mem_dom⟩
  · intro s t hs hst
    refine (intervalIntegrable_congr ?_).1 (h.intervalIntegrable s t hs hst)
    intro r hr
    rw [uIoc_of_le hst] at hr
    show (φ (u r)).toReal = (φ (u' r)).toReal
    rw [heq r (lt_trans hs hr.1)]
  · intro w hw s t hs hst
    have key := h.evi w hw s t hs hst
    unfold EVIInequality at key ⊢
    rw [heq t (hs.trans hst), heq s hs]
    have e : ∫ r in s..t, ((φ (u' r)).toReal + lam / 2 * dist (u' r) w ^ 2)
        = ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hst.le] at hr
      show (φ (u' r)).toReal + lam / 2 * dist (u' r) w ^ 2
        = (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2
      rw [heq r (lt_of_lt_of_le hs hr.1)]
    rw [e]
    exact key

/-- A time shift of a solution is a solution. -/
theorem shift (h : IsEVISolutionOn φ lam W u) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsEVISolutionOn φ lam W (fun t : ℝ => u (t + δ)) := by
  refine ⟨fun t ht => h.mem_dom (t + δ) (by linarith), ?_, ?_, ?_, h.observer_mem_dom⟩
  · have hc : ContinuousOn (fun t : ℝ => t + δ) (Ioi (0 : ℝ)) :=
      (by fun_prop : Continuous fun t : ℝ => t + δ).continuousOn
    exact h.continuousOn.comp hc (fun t ht => by
      show (0 : ℝ) < t + δ
      linarith [mem_Ioi.1 ht])
  · intro s t hs hst
    have h1 := (h.intervalIntegrable (s + δ) (t + δ) (by linarith) (by linarith)).comp_add_right δ
    simpa using h1
  · intro w hw s t hs hst
    have key := h.evi w hw (s + δ) (t + δ) (by linarith) (by linarith)
    unfold EVIInequality at key ⊢
    have e : ∫ r in s..t, ((φ (u (r + δ))).toReal + lam / 2 * dist (u (r + δ)) w ^ 2)
        = ∫ r in s + δ..t + δ, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) :=
      intervalIntegral.integral_comp_add_right
        (fun r : ℝ => (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) δ
    rw [e]
    have e2 : t + δ - (s + δ) = t - s := by ring
    rw [e2] at key
    exact key

/-- A time shift of a solution starts at the point reached at that time. -/
theorem startsAt_shift (h : IsEVISolutionOn φ lam W u) {δ : ℝ} (hδ : 0 < δ) :
    StartsAt (fun t : ℝ => u (t + δ)) (u δ) := by
  have hc : ContinuousAt u δ := h.continuousOn.continuousAt (Ioi_mem_nhds hδ)
  have h1 : Tendsto (fun t : ℝ => t + δ) (𝓝[>] (0 : ℝ)) (𝓝 δ) := by
    have h2 : Tendsto (fun t : ℝ => t + δ) (𝓝 (0 : ℝ)) (𝓝 (0 + δ)) :=
      (by fun_prop : Continuous fun t : ℝ => t + δ).tendsto 0
    rw [zero_add] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  exact hc.tendsto.comp h1

end IsEVISolutionOn

/-- The distance of two continuous maps is continuous. -/
theorem continuousOn_dist {α : Type*} [TopologicalSpace α] {f g : α → X} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => dist (f x) (g x)) s :=
  fun x hx => Filter.Tendsto.dist (hf x hx) (hg x hx)

variable {φ : X → EReal} {lam : ℝ} {u v : ℝ → X}

/-- **Doubling of variables on `[r, r+h]`.**  The integral inequality for `u` with the
observer `v r` and the one for `v` with the observer `u (r+h)`, added. -/
theorem evi_pair_step (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v) {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) :
    1 / 2 * dist (u (r + h)) (v (r + h)) ^ 2 - 1 / 2 * dist (u r) (v r) ^ 2
        + (∫ ρ in r..r + h, (φ (u ρ)).toReal) + (∫ ρ in r..r + h, (φ (v ρ)).toReal)
        + lam / 2 * ∫ ρ in r..r + h, (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
      ≤ h * (φ (v r)).toReal + h * (φ (u (r + h))).toReal := by
  have hrh : r < r + h := by linarith
  have e1 := hu.evi (v r) (hv.mem_dom r hr) r (r + h) hr hrh
  have e2 := hv.evi (u (r + h)) (hu.mem_dom (r + h) (by linarith)) r (r + h) hr hrh
  unfold EVIInequality at e1 e2
  have hsub : uIcc r (r + h) ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hrh.le]
    exact fun x hx => lt_of_lt_of_le hr hx.1
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (v r) ^ 2) (uIcc r (r + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have c2 : ContinuousOn (fun ρ : ℝ => dist (u (r + h)) (v ρ) ^ 2) (uIcc r (r + h)) :=
    (continuousOn_dist continuousOn_const (hv.continuousOn.mono hsub)).pow 2
  have e3 : (fun ρ : ℝ => dist (v ρ) (u (r + h)) ^ 2)
      = fun ρ : ℝ => dist (u (r + h)) (v ρ) ^ 2 := funext fun ρ => by rw [dist_comm]
  have c2' : ContinuousOn (fun ρ : ℝ => dist (v ρ) (u (r + h)) ^ 2) (uIcc r (r + h)) := by
    rw [e3]
    exact c2
  have i1 := hu.intervalIntegrable r (r + h) hr hrh.le
  have i2 := hv.intervalIntegrable r (r + h) hr hrh.le
  have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) (v r) ^ 2) volume r (r + h) :=
    c1.intervalIntegrable.const_mul _
  have j2 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (v ρ) (u (r + h)) ^ 2) volume r
      (r + h) := c2'.intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_add i1 j1, intervalIntegral.integral_const_mul] at e1
  rw [intervalIntegral.integral_add i2 j2, intervalIntegral.integral_const_mul, e3] at e2
  rw [intervalIntegral.integral_add c1.intervalIntegrable c2.intervalIntegrable]
  have e4 : dist (v r) (u (r + h)) = dist (u (r + h)) (v r) := dist_comm _ _
  have e5 : dist (v (r + h)) (u (r + h)) = dist (u (r + h)) (v (r + h)) := dist_comm _ _
  have e0 : r + h - r = h := by ring
  rw [e4, e5, e0] at e2
  rw [e0] at e1
  linarith

/-- **The integrated differential inequality for the squared distance of two solutions.**
`½d²(u t, v t) - ½d²(u s, v s) + 2λ ∫_s^t ½d²(u r, v r) dr ≤ 0` for `0 < s < t`. -/
theorem evi_pair_integral_le (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    1 / 2 * dist (u t) (v t) ^ 2 - 1 / 2 * dist (u s) (v s) ^ 2
      + 2 * lam * ∫ r in s..t, 1 / 2 * dist (u r) (v r) ^ 2 ≤ 0 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = t + 1 := ⟨_, rfl⟩
  have hsT : s ≤ T := by linarith
  have hst' : s ≤ t := hst.le
  have hKsub : Icc s T ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hs hx.1
  have hcu : ContinuousOn u (Icc s T) := hu.continuousOn.mono hKsub
  have hcv : ContinuousOn v (Icc s T) := hv.continuousOn.mono hKsub
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun r => 1 / 2 * dist (u r) (v r) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Fu, hFu⟩ : ∃ Fu : ℝ → ℝ, Fu = fun x => ∫ ρ in s..x, (φ (u ρ)).toReal := ⟨_, rfl⟩
  obtain ⟨Fv, hFv⟩ : ∃ Fv : ℝ → ℝ, Fv = fun x => ∫ ρ in s..x, (φ (v ρ)).toReal := ⟨_, rfl⟩
  have hGr : ∀ r : ℝ, G r = 1 / 2 * dist (u r) (v r) ^ 2 := fun r => by rw [hGdef]
  have hG : ContinuousOn G (Icc s T) := by
    rw [hGdef]
    exact continuousOn_const.mul ((continuousOn_dist hcu hcv).pow 2)
  have hprim : ∀ w : ℝ → X, IsEVISolution φ lam w →
      ContinuousOn (fun x => ∫ ρ in s..x, (φ (w ρ)).toReal) (Icc s T) := by
    intro w hw
    have hi := hw.intervalIntegrable s T hs hsT
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun ρ => (φ (w ρ)).toReal) (a := s) (b := T) (by
        rw [uIcc_of_le hsT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsT).1 hi)
    rwa [uIcc_of_le hsT] at h1
  have hFuc : ContinuousOn Fu (Icc s T) := by
    rw [hFu]
    exact hprim u hu
  have hFvc : ContinuousOn Fv (Icc s T) := by
    rw [hFv]
    exact hprim v hv
  have hFus : Fu s = 0 := by
    rw [hFu]
    exact intervalIntegral.integral_same
  have hFvs : Fv s = 0 := by
    rw [hFv]
    exact intervalIntegral.integral_same
  have hincr : ∀ w : ℝ → X, IsEVISolution φ lam w → ∀ a b : ℝ, s ≤ a → a ≤ b →
      (∫ ρ in s..b, (φ (w ρ)).toReal) - (∫ ρ in s..a, (φ (w ρ)).toReal)
        = ∫ ρ in a..b, (φ (w ρ)).toReal := by
    intro w hw a b ha hab
    exact intervalIntegral.integral_interval_sub_left
      (hw.intervalIntegrable s b hs (ha.trans hab)) (hw.intervalIntegrable s a hs ha)
  have hFuincr : ∀ a b : ℝ, s ≤ a → a ≤ b → Fu b - Fu a = ∫ ρ in a..b, (φ (u ρ)).toReal := by
    intro a b ha hab
    rw [hFu]
    exact hincr u hu a b ha hab
  have hFvincr : ∀ a b : ℝ, s ≤ a → a ≤ b → Fv b - Fv a = ∫ ρ in a..b, (φ (v ρ)).toReal := by
    intro a b ha hab
    rw [hFv]
    exact hincr v hv a b ha hab
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ → ℝ, K1 = fun r => G r + Fu r + Fv r := ⟨_, rfl⟩
  have hK1r : ∀ r : ℝ, K1 r = G r + Fu r + Fv r := fun r => by rw [hK1]
  have hK1c : ContinuousOn K1 (Icc s T) := by
    rw [hK1]
    exact (hG.add hFuc).add hFvc
  -- uniform continuity of `(ρ, r) ↦ d²(u ρ, v r)`
  have hΨ : ContinuousOn (fun p : ℝ × ℝ => dist (u p.1) (v p.2) ^ 2) (Icc s T ×ˢ Icc s T) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => u p.1) (Icc s T ×ˢ Icc s T) :=
      hcu.comp continuousOn_fst (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℝ × ℝ => v p.2) (Icc s T ×ˢ Icc s T) :=
      hcv.comp continuousOn_snd (fun p hp => hp.2)
    exact (continuousOn_dist h1 h2).pow 2
  have hΨu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΨ
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (4 + |lam| * (t - s)) = η := by
    have hpos : 0 < 4 + |lam| * (t - s) := by
      have h1 : 0 ≤ |lam| * (t - s) := mul_nonneg (abs_nonneg _) (by linarith)
      linarith
    exact ⟨η / (4 + |lam| * (t - s)), div_pos hη hpos, div_mul_cancel₀ η hpos.ne'⟩
  obtain ⟨δ1, hδ1, H1⟩ := Metric.uniformContinuousOn_iff.1 hΨu ε hε
  obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hK1c hε
  obtain ⟨δ3, hδ3, H3⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFuc) ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (min δ1 (min δ2 δ3)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (lt_min hδ1 (lt_min hδ2 hδ3))
  have hm1 : m ≤ 1 := by
    rw [hm]
    exact min_le_left _ _
  have hmδ1 : m ≤ δ1 := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmδ2 : m ≤ δ2 := by
    rw [hm]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmδ3 : m ≤ δ3 := by
    rw [hm]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h, hh, hh1, hhδ1, hhδ2, hhδ3⟩ :
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h < δ1 ∧ h < δ2 ∧ h < δ3 :=
    ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have htT : t + h ≤ T := by
    rw [hT]
    linarith
  -- the pointwise inequality
  have hpt : ∀ r ∈ Icc s t, K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h
      ≤ h * ((φ (v r)).toReal + (φ (u (r + h))).toReal) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
    have hrh : r ≤ r + h := by linarith
    have hrT : r + h ≤ T := by linarith [hr.2]
    have hrK : r ∈ Icc s T := ⟨hr.1, by linarith⟩
    have hrhK : r + h ∈ Icc s T := ⟨by linarith [hr.1], hrT⟩
    have step := evi_pair_step hu hv hr0 hh
    obtain ⟨I, hIdef⟩ : ∃ I : ℝ,
        I = ∫ ρ in r..r + h, (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2) := ⟨_, rfl⟩
    rw [← hIdef] at step
    have hI : |I - h * (2 * dist (u r) (v r) ^ 2)| ≤ 2 * ε * h := by
      have hsubK : uIcc r (r + h) ⊆ Icc s T := by
        rw [uIcc_of_le hrh]
        exact Icc_subset_Icc hr.1 hrT
      have c1 : ContinuousOn
          (fun ρ : ℝ => dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2) (uIcc r (r + h)) :=
        ((continuousOn_dist (hcu.mono hsubK) continuousOn_const).pow 2).add
          ((continuousOn_dist continuousOn_const (hcv.mono hsubK)).pow 2)
      have e : I - h * (2 * dist (u r) (v r) ^ 2)
          = ∫ ρ in r..r + h, ((dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
              - 2 * dist (u r) (v r) ^ 2) := by
        rw [intervalIntegral.integral_sub c1.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, hIdef]
        ring
      rw [e]
      have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r + h)
        (C := 2 * ε)
        (f := fun ρ => (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
              - 2 * dist (u r) (v r) ^ 2) (by
          intro ρ hρ
          rw [uIoc_of_le hrh] at hρ
          have hρK : ρ ∈ Icc s T := hsubK (by rw [uIcc_of_le hrh]; exact ⟨hρ.1.le, hρ.2⟩)
          have a1 := H1 (ρ, r) ⟨hρK, hrK⟩ (r, r) ⟨hrK, hrK⟩ (by
            rw [Prod.dist_eq]
            dsimp only
            rw [max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
            constructor <;> constructor <;> linarith [hρ.1, hρ.2])
          have a2 := H1 (r + h, ρ) ⟨hrhK, hρK⟩ (r, r) ⟨hrK, hrK⟩ (by
            rw [Prod.dist_eq]
            dsimp only
            rw [max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
            constructor <;> constructor <;> linarith [hρ.1, hρ.2])
          rw [Real.dist_eq] at a1 a2
          dsimp only at a1 a2
          have b1 := abs_lt.1 a1
          have b2 := abs_lt.1 a2
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
      rw [Real.norm_eq_abs] at key
      calc _ ≤ 2 * ε * |r + h - r| := key
        _ = 2 * ε * h := by rw [add_sub_cancel_left, abs_of_pos hh]
    have hlam : 2 * lam * h * G r - |lam| * ε * h ≤ lam / 2 * I := by
      rw [hGr r]
      have h1 : |lam / 2 * (I - h * (2 * dist (u r) (v r) ^ 2))| ≤ |lam| / 2 * (2 * ε * h) := by
        rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
      have h2 := neg_abs_le (lam / 2 * (I - h * (2 * dist (u r) (v r) ^ 2)))
      linarith
    have a := hFuincr r (r + h) hr.1 hrh
    have b := hFvincr r (r + h) hr.1 hrh
    rw [hK1r (r + h), hK1r r, hGr (r + h)]
    have hgr := hGr r
    linarith
  -- integrate over `r ∈ [s,t]`
  have hshiftc : ∀ {K : ℝ → ℝ}, ContinuousOn K (Icc s T) →
      ContinuousOn (fun r => K (r + h)) (Icc s t) := by
    intro K hK
    exact hK.comp (by fun_prop : Continuous fun r : ℝ => r + h).continuousOn
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hsubst : Icc s t ⊆ Icc s T := Icc_subset_Icc le_rfl (by linarith)
  have ia : IntervalIntegrable (fun r => K1 (r + h)) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst']
    exact hshiftc hK1c
  have ib : IntervalIntegrable (fun r => K1 r) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst']
    exact hK1c.mono hsubst
  have iG : IntervalIntegrable (fun r => G r) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst']
    exact hG.mono hsubst
  have ifv : IntervalIntegrable (fun r => (φ (v r)).toReal) volume s t :=
    hv.intervalIntegrable s t hs hst'
  have ifu : IntervalIntegrable (fun r => (φ (u (r + h))).toReal) volume s t := by
    have h1 := (hu.intervalIntegrable (s + h) (t + h) (by linarith) (by linarith)).comp_add_right h
    simpa using h1
  have iab : IntervalIntegrable (fun r => K1 (r + h) - K1 r) volume s t := ia.sub ib
  have iG' : IntervalIntegrable (fun r => 2 * lam * h * G r) volume s t := iG.const_mul _
  have iabG : IntervalIntegrable (fun r => K1 (r + h) - K1 r + 2 * lam * h * G r) volume s t :=
    iab.add iG'
  have iL : IntervalIntegrable
      (fun r => K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h) volume s t :=
    iabG.sub intervalIntegrable_const
  have ifvu : IntervalIntegrable
      (fun r => (φ (v r)).toReal + (φ (u (r + h))).toReal) volume s t := ifv.add ifu
  have iR : IntervalIntegrable
      (fun r => h * ((φ (v r)).toReal + (φ (u (r + h))).toReal)) volume s t := ifvu.const_mul h
  have hint : ∫ r in s..t, (K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h)
      ≤ ∫ r in s..t, h * ((φ (v r)).toReal + (φ (u (r + h))).toReal) :=
    intervalIntegral.integral_mono_on hst' iL iR hpt
  have eL : ∫ r in s..t, (K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h)
      = ((∫ r in s..t, K1 (r + h)) - ∫ r in s..t, K1 r) + 2 * lam * h * (∫ r in s..t, G r)
        - |lam| * ε * h * (t - s) := by
    rw [intervalIntegral.integral_sub iabG intervalIntegrable_const,
      intervalIntegral.integral_add iab iG', intervalIntegral.integral_sub ia ib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have eR : ∫ r in s..t, h * ((φ (v r)).toReal + (φ (u (r + h))).toReal)
      = h * (Fv t + (Fu (t + h) - Fu (s + h))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ifv ifu]
    have e1 : ∫ r in s..t, (φ (u (r + h))).toReal = ∫ r in s + h..t + h, (φ (u r)).toReal :=
      intervalIntegral.integral_comp_add_right (fun r => (φ (u r)).toReal) h
    have e2 := hFuincr (s + h) (t + h) (by linarith) (by linarith)
    have e3 := hFvincr s t le_rfl hst'
    rw [hFvs] at e3
    rw [e1, e2, ← e3]
    ring
  have eS := integral_shift_sub (K := K1) hst' hh.le (by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact hK1c.mono (Icc_subset_Icc le_rfl htT))
  have A1 := abs_le.1 (H2 t ⟨hst', by linarith⟩ h hh hhδ2 htT)
  have A2 := abs_le.1 (H2 s ⟨le_rfl, hsT⟩ h hh hhδ2 (by linarith))
  have B1 := H3 (t + h) ⟨by linarith, htT⟩ t ⟨hst', by linarith⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
    exact hhδ3)
  have B2 := H3 (s + h) ⟨by linarith, by linarith⟩ s ⟨le_rfl, hsT⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
    exact hhδ3)
  rw [Real.dist_eq] at B1 B2
  have b1 := abs_lt.1 B1
  have b2 := abs_lt.1 B2
  rw [hFus] at b2
  rw [hK1r t] at A1
  rw [hK1r s, hFus, hFvs] at A2
  rw [eL, eR, eS] at hint
  have hb : h * (Fv t + (Fu (t + h) - Fu (s + h))) ≤ h * (Fv t + (Fu t + 2 * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith [b1.2, b2.1]) hh.le
  have main : h * (G t - G s + 2 * lam * ∫ r in s..t, G r)
      ≤ h * (ε * (4 + |lam| * (t - s))) := by
    linarith [A1.1, A2.2]
  have fin := le_of_mul_le_mul_left main hh
  rw [hεη, hGr t, hGr s] at fin
  have eI : ∫ r in s..t, G r = ∫ r in s..t, 1 / 2 * dist (u r) (v r) ^ 2 := by rw [hGdef]
  rw [eI] at fin
  linarith

/-- **The contraction estimate `prelim:eq-contraction`**
(\cite[Thm. 3.5]{MuS20}): for two `EVI_λ` solutions and `0 < s ≤ t`,
`d(u t, v t) ≤ e^{-λ(t-s)} d(u s, v s)`. -/
theorem evi_contraction (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    dist (u t) (v t) ≤ Real.exp (-lam * (t - s)) * dist (u s) (v s) := by
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hs hx.1
  have hG : ContinuousOn (fun r : ℝ => 1 / 2 * dist (u r) (v r) ^ 2) (Icc s t) :=
    continuousOn_const.mul
      ((continuousOn_dist (hu.continuousOn.mono hsub) (hv.continuousOn.mono hsub)).pow 2)
  have key := le_exp_mul_of_integral_le (G := fun r : ℝ => 1 / 2 * dist (u r) (v r) ^ 2)
    (c := 2 * lam) hst hG
    (fun a b ha hab _ => evi_pair_integral_le hu hv (lt_of_lt_of_le hs ha) hab)
  have e : Real.exp (-(2 * lam) * (t - s)) = Real.exp (-lam * (t - s)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [e] at key
  have h2 : dist (u t) (v t) ^ 2 ≤ (Real.exp (-lam * (t - s)) * dist (u s) (v s)) ^ 2 := by
    rw [mul_pow]
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.exp_pos _).le dist_nonneg)
    two_ne_zero).1 h2

/-- **The contraction estimate for `s = 0`**, for solutions starting at `x` and `y`. -/
theorem evi_contraction_of_startsAt (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v)
    {x y : X} (hux : StartsAt u x) (hvy : StartsAt v y) {t : ℝ} (ht : 0 < t) :
    dist (u t) (v t) ≤ Real.exp (-lam * t) * dist x y := by
  have hlim : Tendsto (fun s : ℝ => Real.exp (-lam * (t - s)) * dist (u s) (v s))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-lam * (t - 0)) * dist x y)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => Real.exp (-lam * (t - s)))
        0)).mul (hux.dist hvy)
  rw [sub_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact evi_contraction hu hv hs.1 hs.2.le

/-- **Uniqueness for prescribed initial data** (Proposition `prelim:EVIprop`,
\cite[Thm. 3.5]{MuS20}): two `EVI_λ` solutions starting at the same point are at distance
zero at every positive time. -/
theorem evi_dist_eq_zero (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v) {x : X}
    (hux : StartsAt u x) (hvx : StartsAt v x) {t : ℝ} (ht : 0 < t) : dist (u t) (v t) = 0 := by
  have h1 := evi_contraction_of_startsAt hu hv hux hvx ht
  rw [dist_self, mul_zero] at h1
  exact le_antisymm h1 dist_nonneg

/-- **Uniqueness for prescribed initial data**, in a metric space. -/
theorem evi_unique {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ} {u v : ℝ → Y}
    (hu : IsEVISolution φ lam u) (hv : IsEVISolution φ lam v) {x : Y} (hux : StartsAt u x)
    (hvx : StartsAt v x) {t : ℝ} (ht : 0 < t) : u t = v t :=
  dist_eq_zero.1 (evi_dist_eq_zero hu hv hux hvx ht)

/-- **An `EVI_λ` flow is `λ`-contractive** (the sentence after Proposition `prelim:EVIprop`):
`d(S_t x, S_t y) ≤ e^{-λt} d(x, y)` for `x, y` in the set of the flow and `t ≥ 0`. -/
theorem evi_flow_contraction {D : Set X} {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) {x y : X}
    (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0, hS.map_zero x hx, hS.map_zero y hy]
    simp
  · exact evi_contraction_of_startsAt (hS.solution x hx) (hS.solution y hy) (hS.startsAt x hx)
      (hS.startsAt y hy) hpos

end EVIPaper.Sec2
