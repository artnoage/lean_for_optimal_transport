module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.MaximalSlope
public import GradientFlows.Ch4.EVIUniqueness
public import GradientFlows.Ch4.EVISlopeDissipation
public import GradientFlows.Ch4.ErrorEstimates
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Topology.MetricSpace.Contracting
import EVIPaper.Sec2.MS.Slope

/-!
# AGS Theorem 4.0.4 and Remark 4.0.5: generation and main properties of the evolution semigroup

Assembles the main theorem of Chapter 4 (`AGS-4.0.4`, pp. 77–79) from its constituent sections:

* **Section 1 (Regularizing effect for all `λ ∈ ℝ`, Theorem 4.0.4(ii)):** every `EVI_λ` solution
  satisfies `metricSlope φ (u t) < ⊤` for all `t > 0`, is locally Lipschitz on `(0, ∞)`, and is
  a `2`-curve of maximal slope for `φ` with respect to `metricSlope φ` on `(0, ∞)` — with no
  compactness assumption.
* **Section 2 (Exponential formula `(4.0.11)`, Theorem 4.0.4(i)):** uniform-step iterated
  resolvents converge to `S[u₀](t)` for every `u₀ ∈ cl D(φ)`.
* **Section 3 (Remark 4.0.5(d), `(4.0.17)`):** for `λ > 0`, `φ` admits a unique global minimizer
  `ū ∈ D(φ)` (fixed by `S`) with quadratic growth and exponential decay
  `d(S[u₀](t), ū) ≤ e^{-λt} d(u₀, ū)`.
* **Section 4 (`theorem_4_0_4`):** unified statement combining parts (i)–(v) of Theorem 4.0.4.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2 MeasureTheory intervalIntegral
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-! ### Section 1: Regularizing effect for every `EVI_λ` solution (`λ ∈ ℝ`) -/

section EVIRegularity

variable {φ : X → EReal} {lam : ℝ} {u : ℝ → X}

/-- `expWeight lam h / h → 1` as `h → 0`. -/
private theorem tendsto_expWeight_div_self (lam : ℝ) :
    Tendsto (fun h : ℝ => expWeight lam h / h) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (expWeight lam) 1 0 := by
    have hc : Continuous (fun r : ℝ => Real.exp (-lam * r)) := by fun_prop
    have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      (hc.stronglyMeasurableAtFilter volume (𝓝 0)) hc.continuousAt
    have heq : (fun u : ℝ => ∫ x in (0 : ℝ)..u, Real.exp (-lam * x)) = expWeight lam := rfl
    rw [heq] at h
    simpa only [mul_zero, Real.exp_zero] using h
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [expWeight_zero, smul_eq_mul, div_eq_inv_mul]

/-- Forward increment bound for any `λ ≤ 0` and any `0 < s < T`, `h > 0`:
`(T − s) e^{2 λ (T − s)} d²(u(T + h), u(T)) ≤ 2 expWeight(λ, h) h (φ(u(s)) − φ(u(T + h)))`. -/
private theorem increment_sq_le_of_nonpos (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hu : IsEVISolution φ lam u) {s T h : ℝ} (hs : 0 < s) (hst : s ≤ T)
    (hh : 0 < h) :
    (T - s) * Real.exp (2 * lam * (T - s)) * dist (u (T + h)) (u T) ^ 2 ≤
      2 * expWeight lam h * h * ((φ (u s)).toReal - (φ (u (T + h))).toReal) := by
  let E : ℝ → ℝ := fun r => (φ (u r)).toReal
  let D : ℝ := dist (u (T + h)) (u T)
  have hE_st : IntervalIntegrable E volume s T := hu.intervalIntegrable s T hs hst
  have hE_sh : IntervalIntegrable (fun r => E (r + h)) volume s T := by
    simpa using (hu.intervalIntegrable (s + h) (T + h) (by linarith) (by linarith)).comp_add_right h
  have hpt : ∀ r ∈ Icc s T,
      Real.exp (2 * lam * (T - s)) * D ^ 2 ≤ 2 * expWeight lam h * (E r - E (r + h)) := by
    intro r hr
    have hrpos : 0 < r := hs.trans_le hr.1
    have hcontr : D ≤ Real.exp (-lam * (T - r)) * dist (u (r + h)) (u r) := by
      have hc := evi_contraction (hu.shift hh.le) hu hrpos hr.2
      simpa [D] using hc
    have hexp_le : Real.exp (-lam * (T - r)) ≤ Real.exp (-lam * (T - s)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by linarith))
    have hD_le : D ≤ Real.exp (-lam * (T - s)) * dist (u (r + h)) (u r) :=
      hcontr.trans (mul_le_mul_of_nonneg_right hexp_le dist_nonneg)
    have hD_sq : Real.exp (2 * lam * (T - s)) * D ^ 2 ≤ dist (u (r + h)) (u r) ^ 2 := by
      have hsq := pow_le_pow_left₀ dist_nonneg hD_le 2
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (2 * lam * (T - s))).le
      have hcancel : Real.exp (2 * lam * (T - s)) *
          (Real.exp (2 * (-lam * (T - s))) * dist (u (r + h)) (u r) ^ 2) =
          dist (u (r + h)) (u r) ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add]
        have : 2 * lam * (T - s) + 2 * (-lam * (T - s)) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    have hexpEVI := prelim_eq_expEVI hnb hlsc hu (hu.mem_dom r hrpos) hrpos (by linarith : r ≤ r + h)
    unfold ExpEVIInequality at hexpEVI
    simp only [dist_self, sq, mul_zero, zero_add, add_sub_cancel_left] at hexpEVI
    have hstep : dist (u (r + h)) (u r) ^ 2 ≤ 2 * expWeight lam h * (E r - E (r + h)) := by
      dsimp only [E]; rw [← sq] at hexpEVI; linarith
    exact hD_sq.trans hstep
  have hint := intervalIntegral.integral_mono_on hst intervalIntegrable_const
    ((hE_st.sub hE_sh).const_mul (2 * expWeight lam h)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hE_st hE_sh] at hint
  have hshift := integral_shift_sub hst hh.le (hu.intervalIntegrable s (T + h) hs (by linarith))
  have hsub_eq : (∫ r in s..T, E r) - (∫ r in s..T, E (r + h)) =
      (∫ r in s..s + h, E r) - (∫ r in T..T + h, E r) := by linarith
  rw [hsub_eq] at hint
  have hupper : ∫ r in s..s + h, E r ≤ h * E s := by
    have h1 := intervalIntegral.integral_mono_on (a := s) (b := s + h) (by linarith)
      (hu.intervalIntegrable s (s + h) hs (by linarith)) intervalIntegrable_const
      fun r hr => hu.energy_antitone hnb hlsc hs hr.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hlower : h * E (T + h) ≤ ∫ r in T..T + h, E r := by
    have h1 := intervalIntegral.integral_mono_on (a := T) (b := T + h) (by linarith)
      intervalIntegrable_const (hu.intervalIntegrable T (T + h) (hs.trans_le hst) (by linarith))
      fun r hr => hu.energy_antitone hnb hlsc ((hs.trans_le hst).trans_le hr.1) hr.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hW_nn : 0 ≤ 2 * expWeight lam h := mul_nonneg (by norm_num) (expWeight_pos lam hh).le
  have hdrop : (∫ r in s..s + h, E r) - (∫ r in T..T + h, E r) ≤ h * (E s - E (T + h)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdrop hW_nn
  calc (T - s) * Real.exp (2 * lam * (T - s)) * D ^ 2
      = (T - s) * (Real.exp (2 * lam * (T - s)) * D ^ 2) := by ring
    _ ≤ 2 * expWeight lam h * (h * (E s - E (T + h))) := hint.trans hmul
    _ = 2 * expWeight lam h * h * (E s - E (T + h)) := by ring

/-- **Regularizing effect (`u(T) ∈ D(|∂φ|)`) for every `λ ∈ ℝ`**: every `EVI_λ` solution has
finite metric slope at every positive time `T > 0`. -/
theorem IsEVISolution.metricSlope_lt_top (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {T : ℝ} (hT : 0 < T) :
    metricSlope φ (u T) < ⊤ := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right lam 0
  have hu' : IsEVISolution φ l u := hu.mono_lam (min_le_left lam 0)
  set s := T / 2
  have hs : 0 < s := half_pos hT
  have hst : s < T := half_lt_self hT
  have hdiff : 0 < T - s := sub_pos.2 hst
  let E : ℝ → ℝ := fun r => (φ (u r)).toReal
  let K : ℝ := Real.sqrt (2 / ((T - s) * Real.exp (2 * l * (T - s))) * (E s - E T))
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hslope_le : metricSlope φ (u T) ≤ (K : EReal) := by
    apply metricSlope_le_of_eventually_le hnb (hu.mem_dom T hT) hK_nn
    intro ε hε
    have hC_pos : 0 < (T - s) * Real.exp (2 * l * (T - s)) :=
      mul_pos hdiff (Real.exp_pos _)
    have hlim_speed : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        dist (u (T + h)) (u T) / h ≤ K + ε / 2 := by
      let M : ℝ → ℝ := fun h =>
        Real.sqrt (2 * (expWeight l h / h) / ((T - s) * Real.exp (2 * l * (T - s))) *
          (E s - E (T + h)))
      have hEt : Tendsto (fun h => E (T + h)) (𝓝[>] 0) (𝓝 (E T)) := by
        have h1 := (hu'.continuousWithinAt_energy hnb hlsc hT).tendsto
        have h2 : Tendsto (fun h : ℝ => T + h) (𝓝[>] 0) (𝓝[>] T) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc : Continuous (fun h : ℝ => T + h) := continuous_const.add continuous_id
            simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
          · filter_upwards [self_mem_nhdsWithin] with h hh
            show T < T + h; linarith [mem_Ioi.1 hh]
        exact h1.comp h2
      have hM : Tendsto M (𝓝[>] 0) (𝓝 K) := by
        have h1 := ((((tendsto_expWeight_div_self l).const_mul 2).div_const
          ((T - s) * Real.exp (2 * l * (T - s)))).mul (tendsto_const_nhds (x := E s) |>.sub hEt)).sqrt
        simpa [M, K] using h1
      filter_upwards [self_mem_nhdsWithin, hM.eventually (eventually_lt_nhds (by linarith : K < K + ε / 2))]
        with h hh hMlt
      have hh0 : 0 < h := hh
      have hinc := increment_sq_le_of_nonpos hnb hlsc hl hu' hs hst.le hh0
      have hsq : (dist (u (T + h)) (u T) / h) ^ 2 ≤
          2 * (expWeight l h / h) / ((T - s) * Real.exp (2 * l * (T - s))) *
            (E s - E (T + h)) := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hh0)]
        have hdiv := (le_div_iff₀ hC_pos).2 (by linarith [hinc] :
          dist (u (T + h)) (u T) ^ 2 * ((T - s) * Real.exp (2 * l * (T - s))) ≤
            2 * expWeight l h * h * (E s - E (T + h)))
        calc dist (u (T + h)) (u T) ^ 2
            ≤ 2 * expWeight l h * h * (E s - E (T + h)) /
                ((T - s) * Real.exp (2 * l * (T - s))) := hdiv
          _ = 2 * (expWeight l h / h) / ((T - s) * Real.exp (2 * l * (T - s))) *
                (E s - E (T + h)) * h ^ 2 := by field_simp [hh0.ne', hC_pos.ne']
      exact (Real.le_sqrt_of_sq_le hsq).trans hMlt.le
    -- For every `v` near `u T`, pass `h ↓ 0` in `prelim_eq_expEVI` to bound `E T - φ v`.
    have hball : ∀ᶠ v in 𝓝 (u T), (-l / 2) * dist (u T) v ≤ ε / 2 := by
      have hcont : Continuous (fun v => (-l / 2) * dist (u T) v) := by fun_prop
      have h0 : (-l / 2) * dist (u T) (u T) < ε / 2 := by simp; linarith
      filter_upwards [hcont.tendsto (u T) |>.eventually (eventually_lt_nhds h0)] with v hv
      exact hv.le
    filter_upwards [nhdsWithin_le_nhds hball] with v hv hvdom
    have hobs : E T - (φ v).toReal ≤ (K + ε / 2) * dist (u T) v - l / 2 * dist (u T) v ^ 2 := by
      have hEt : Tendsto (fun h => E (T + h)) (𝓝[>] 0) (𝓝 (E T)) := by
        have h1 := (hu'.continuousWithinAt_energy hnb hlsc hT).tendsto
        have h2 : Tendsto (fun h : ℝ => T + h) (𝓝[>] 0) (𝓝[>] T) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc : Continuous (fun h : ℝ => T + h) := continuous_const.add continuous_id
            simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
          · filter_upwards [self_mem_nhdsWithin] with h hh
            show T < T + h; linarith [mem_Ioi.1 hh]
        exact h1.comp h2
      have hLHS : Tendsto (fun h => (expWeight l h / h) * (E (T + h) - (φ v).toReal)) (𝓝[>] 0)
          (𝓝 (E T - (φ v).toReal)) := by
        simpa using (tendsto_expWeight_div_self l).mul (hEt.sub_const (φ v).toReal)
      have hderiv_exp : Tendsto (fun h : ℝ => (Real.exp (-l * h) - 1) / h) (𝓝[>] 0) (𝓝 (-l)) := by
        have hd : HasDerivAt (fun h : ℝ => Real.exp (-l * h)) (-l) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul (-l)).exp
          simpa using this
        refine hd.tendsto_slope_zero_right.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        simp [smul_eq_mul, div_eq_inv_mul]
      have hRHS : Tendsto (fun h => (K + ε / 2) * dist (u T) v +
            ((Real.exp (-l * h) - 1) / h) * (dist (u T) v ^ 2 / 2)) (𝓝[>] 0)
          (𝓝 ((K + ε / 2) * dist (u T) v - l / 2 * dist (u T) v ^ 2)) := by
        have h1 := (tendsto_const_nhds (x := (K + ε / 2) * dist (u T) v)).add
          (hderiv_exp.mul_const (dist (u T) v ^ 2 / 2))
        convert h1 using 2; ring
      refine le_of_tendsto_of_tendsto hLHS hRHS ?_
      filter_upwards [self_mem_nhdsWithin, hlim_speed] with h hh hspd
      have hh0 : 0 < h := hh
      have hE := prelim_eq_expEVI hnb hlsc hu' hvdom hT (by linarith : T ≤ T + h)
      unfold ExpEVIInequality at hE
      rw [add_sub_cancel_left] at hE
      have htri := dist_triangle (u T) (u (T + h)) v
      rw [dist_comm (u T) (u (T + h))] at htri
      have hsq : dist (u T) v ^ 2 - dist (u (T + h)) v ^ 2 ≤
          2 * dist (u (T + h)) (u T) * dist (u T) v := by
        nlinarith [mul_le_mul_of_nonneg_right htri (dist_nonneg : 0 ≤ dist (u T) v),
          sq_nonneg (dist (u T) v - dist (u (T + h)) v)]
      have h1 : expWeight l h * (E (T + h) - (φ v).toReal) ≤
          dist (u (T + h)) (u T) * dist (u T) v +
            (Real.exp (-l * h) - 1) * (dist (u T) v ^ 2 / 2) := by
        dsimp only [E]; linarith
      have h2 := div_le_div_of_nonneg_right h1 hh0.le
      have h3 : dist (u (T + h)) (u T) / h * dist (u T) v ≤ (K + ε / 2) * dist (u T) v :=
        mul_le_mul_of_nonneg_right hspd dist_nonneg
      have hlhs : expWeight l h * (E (T + h) - (φ v).toReal) / h =
          expWeight l h / h * (E (T + h) - (φ v).toReal) := by ring
      have hrhs : (dist (u (T + h)) (u T) * dist (u T) v +
          (Real.exp (-l * h) - 1) * (dist (u T) v ^ 2 / 2)) / h =
          dist (u (T + h)) (u T) / h * dist (u T) v +
          (Real.exp (-l * h) - 1) / h * (dist (u T) v ^ 2 / 2) := by ring
      linarith
    have hquad : -l / 2 * dist (u T) v ^ 2 ≤ ε / 2 * dist (u T) v := by
      have := mul_le_mul_of_nonneg_right hv (dist_nonneg (x := u T) (y := v))
      linarith
    dsimp only [E] at hobs
    linarith
  exact hslope_le.trans_lt (EReal.coe_lt_top K)

/-- **Local Lipschitz continuity of every `EVI_λ` solution (`λ ∈ ℝ`) on `(0, ∞)`**
(Theorem 4.0.4(ii)): on every `[a, b] ⊂ (0, ∞)`, `u` is Lipschitz with constant
`e^{−min(λ,0)(b − a)} |∂φ|(u(a))`. -/
theorem IsEVISolution.lipschitzOnWith_Icc (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {a b : ℝ} (ha : 0 < a) :
    ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b) := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right lam 0
  have hu' : IsEVISolution φ l u := hu.mono_lam (min_le_left lam 0)
  have hfin : metricSlope φ (u a) < ⊤ := IsEVISolution.metricSlope_lt_top hnb hlsc hu ha
  set ς : ℝ := (metricSlope φ (u a)).toReal
  have hς_nn : 0 ≤ ς := EReal.toReal_nonneg (metricSlope_nonneg φ (u a))
  have hς_le : metricSlope φ (u a) ≤ (ς : EReal) := EReal.le_coe_toReal hfin.ne
  set C : ℝ := Real.exp (-l * (b - a)) * ς
  have hC_nn : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hς_nn
  refine ⟨⟨C, hC_nn⟩, lipschitzOnWith_iff_dist_le_mul.2 fun r hr t ht => ?_⟩
  have hshift : IsEVISolution φ l (fun z => u (z + a)) := hu'.shift ha.le
  have hstart : StartsAt (fun z => u (z + a)) (u (0 + a)) := by
    simpa only [zero_add] using hu'.startsAt_shift ha
  have hu0 : u (0 + a) ∈ dom φ := by simpa only [zero_add] using hu.mem_dom a ha
  have hς0 : metricSlope φ (u (0 + a)) ≤ (ς : EReal) := by simpa only [zero_add] using hς_le
  have hbound : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → dist (u y) (u x) ≤ C * (y - x) := by
    intro x y hax hxy hyb
    have h1 := hshift.dist_le_of_slope hnb hl hstart hu0 hς0 (s := x - a) (t := y - a)
      (by linarith) (by linarith)
    simp only [sub_add_cancel, sub_sub_sub_cancel_right] at h1
    have hexp : Real.exp (-l * (y - a)) ≤ Real.exp (-l * (b - a)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 : (y - x) * Real.exp (-l * (y - a)) * ς ≤ (y - x) * C := by
      dsimp only [C]
      have := mul_le_mul_of_nonneg_right hexp hς_nn
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ y - x)
      linarith
    linarith
  change dist (u r) (u t) ≤ C * dist r t
  rcases le_total r t with hrt | htr
  · rw [dist_comm, Real.dist_eq, abs_of_nonpos (by linarith : r - t ≤ 0)]
    simpa [neg_sub] using hbound r t hr.1 hrt ht.2
  · rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ r - t)]
    exact hbound t r ht.1 htr hr.2

/-- Every `EVI_λ` solution is locally absolutely continuous on `(0, ∞)` in the
`AbsolutelyContinuousOnInterval` sense. -/
theorem IsEVISolution.absolutelyContinuousOnInterval_Icc (hnb : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hu : IsEVISolution φ lam u) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : AbsolutelyContinuousOnInterval u a b := by
  obtain ⟨K, hK⟩ := IsEVISolution.lipschitzOnWith_Icc hnb hlsc hu ha (b := b)
  rw [← uIcc_of_le hab] at hK
  exact hK.absolutelyContinuousOnInterval

/-- Every `EVI_λ` solution is `AC¹` on every closed interval `[a, b] ⊂ (0, ∞)`. -/
theorem IsEVISolution.isACp_Icc (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {a b : ℝ} (ha : 0 < a) :
    IsACp 1 u (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨K, hK⟩ := IsEVISolution.lipschitzOnWith_Icc hnb hlsc hu ha
    refine ⟨fun _ => (K : ℝ), ?_, fun s hs t ht hst => ?_⟩
    · have : IntegrableOn (fun _ : ℝ => (K : ℝ)) (Icc a b) volume := continuous_const.integrableOn_Icc
      exact (memLp_one_iff_integrable.2 this)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      have h1 := hK.dist_le_mul s hs t ht
      rw [Real.dist_eq, abs_of_nonpos (by linarith : s - t ≤ 0), neg_sub] at h1
      linarith
  · refine ⟨fun _ => 0, MemLp.zero, fun s hs _ _ _ => ?_⟩
    exact absurd (hs.1.trans hs.2) (not_le.2 hba)

/-- **AGS Theorem 4.0.4(ii):** every `EVI_λ` solution (`λ ∈ ℝ`) is a `2`-curve of maximal slope
for `φ` with respect to its local metric slope on `(0, ∞)`. -/
theorem IsEVISolution.isCurveOfMaximalSlope (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) :
    IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) := by
  refine ⟨fun s hs t _ => IsEVISolution.isACp_Icc hnb hlsc hu hs,
    fun t => (φ (u t)).toReal, fun a ha b hb hab => hu.energy_antitone hnb hlsc ha hab, ?_, ?_⟩
  · refine Eventually.of_forall fun t ht => ?_
    exact (EReal.coe_toReal (hu.mem_dom t ht).ne (hnb _)).symm
  -- Show a.e. on `(0, ∞)` that `|u'|²/2 + |∂φ|²/2 ≤ -(φ ∘ u)'`.
  let E : ℝ → ℝ := fun t => (φ (u t)).toReal
  have hmono_neg : MonotoneOn (fun t => -E t) (Ioi 0) :=
    fun a ha b hb hab => neg_le_neg (hu.energy_antitone hnb hlsc ha hab)
  have hae_diff : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ E t := by
    filter_upwards [hmono_neg.ae_differentiableWithinAt_of_mem] with t ht htI
    have h1 : DifferentiableAt ℝ (fun r => -E r) t :=
      (ht htI).differentiableAt (isOpen_Ioi.mem_nhds htI)
    simpa using h1.neg
  -- Cover `(0, ∞)` by countably many compact intervals `[1/(k+1), k+1]` to get a.e. `metricDeriv`
  -- and local Lipschitz bounds on each.
  have hae_md : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) →
      metricDeriv u t < ⊤ ∧
        Tendsto (fun s => dist (u s) (u t) / |s - t|) (𝓝[≠] t)
          (𝓝 (metricDeriv u t).toReal) := by
    have hcount : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) →
        metricDeriv u t < ⊤ ∧
          Tendsto (fun s => dist (u s) (u t) / |s - t|) (𝓝[≠] t)
            (𝓝 (metricDeriv u t).toReal) := fun k => by
      have ha : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hac := IsEVISolution.isACp_Icc hnb hlsc hu ha (b := (k : ℝ) + 1)
      filter_upwards [hac.ae_tendsto_metricDeriv ordConnected_Icc le_rfl,
        hac.ae_tendsto_dist_div ordConnected_Icc le_rfl] with t h1 h2 ht
      exact ⟨(h1 ht).1, h2 ht⟩
    have hcount' := ae_all_iff.2 hcount
    filter_upwards [hcount'] with t ht htpos
    obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / t)
    obtain ⟨k2, hk2⟩ := exists_nat_gt t
    let k := max k1 k2
    have hmem : t ∈ Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := by
      constructor
      · rw [div_le_iff₀ (by positivity)]
        have h1 : 1 / t < (k : ℝ) + 1 := by
          have : (k1 : ℝ) ≤ k := by exact_mod_cast le_max_left k1 k2
          linarith
        rw [div_lt_iff₀ htpos] at h1
        linarith
      · have : (k2 : ℝ) ≤ k := by exact_mod_cast le_max_right k1 k2
        linarith
    exact ht k hmem
  filter_upwards [hae_diff, hae_md] with t hdiff hmd ht
  have htpos : 0 < t := ht
  have hEdiff : DifferentiableAt ℝ E t := hdiff htpos
  obtain ⟨hmd_fin, hmd_lim⟩ := hmd htpos
  set v : ℝ := (metricDeriv u t).toReal
  have hv_nn : 0 ≤ v := ENNReal.toReal_nonneg
  have hmd_right : Tendsto (fun h : ℝ => dist (u (t + h)) (u t) / h) (𝓝[>] 0) (𝓝 v) := by
    have hcomp : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
      · filter_upwards [self_mem_nhdsWithin] with h hh
        show t + h ≠ t; linarith [mem_Ioi.1 hh]
    refine (hmd_lim.comp hcomp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 < h := hh
    simp only [Function.comp_apply, add_sub_cancel_left, abs_of_pos hh0]
  -- (a) `metricSlope φ (u t) ≤ (v : EReal)` via `prelim_eq_expEVI`.
  have hslope_le_v : metricSlope φ (u t) ≤ (v : EReal) := by
    set l := min lam 0
    have hu' : IsEVISolution φ l u := hu.mono_lam (min_le_left lam 0)
    apply metricSlope_le_of_eventually_le hnb (hu.mem_dom t htpos) hv_nn
    intro ε hε
    have hball : ∀ᶠ w in 𝓝 (u t), (-l / 2) * dist (u t) w ≤ ε / 2 := by
      have hcont : Continuous (fun w => (-l / 2) * dist (u t) w) := by fun_prop
      have h0 : (-l / 2) * dist (u t) (u t) < ε / 2 := by simp; linarith
      filter_upwards [(hcont.tendsto (u t)).eventually (eventually_lt_nhds h0)] with w hw
      exact hw.le
    filter_upwards [nhdsWithin_le_nhds hball] with w hw hwdom
    have hobs : E t - (φ w).toReal ≤ (v + ε / 2) * dist (u t) w - l / 2 * dist (u t) w ^ 2 := by
      have hEt : Tendsto (fun h => E (t + h)) (𝓝[>] 0) (𝓝 (E t)) := by
        have h1 := (hu'.continuousWithinAt_energy hnb hlsc htpos).tendsto
        have h2 : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[>] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
            simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
          · filter_upwards [self_mem_nhdsWithin] with h hh
            show t < t + h; linarith [mem_Ioi.1 hh]
        exact h1.comp h2
      have hLHS : Tendsto (fun h => (expWeight l h / h) * (E (t + h) - (φ w).toReal)) (𝓝[>] 0)
          (𝓝 (E t - (φ w).toReal)) := by
        simpa using (tendsto_expWeight_div_self l).mul (hEt.sub_const (φ w).toReal)
      have hderiv_exp : Tendsto (fun h : ℝ => (Real.exp (-l * h) - 1) / h) (𝓝[>] 0) (𝓝 (-l)) := by
        have hd : HasDerivAt (fun h : ℝ => Real.exp (-l * h)) (-l) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul (-l)).exp
          simpa using this
        refine hd.tendsto_slope_zero_right.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        simp [smul_eq_mul, div_eq_inv_mul]
      have hRHS : Tendsto (fun h => (v + ε / 2) * dist (u t) w +
            ((Real.exp (-l * h) - 1) / h) * (dist (u t) w ^ 2 / 2)) (𝓝[>] 0)
          (𝓝 ((v + ε / 2) * dist (u t) w - l / 2 * dist (u t) w ^ 2)) := by
        have h1 := (tendsto_const_nhds (x := (v + ε / 2) * dist (u t) w)).add
          (hderiv_exp.mul_const (dist (u t) w ^ 2 / 2))
        convert h1 using 2; ring
      refine le_of_tendsto_of_tendsto hLHS hRHS ?_
      filter_upwards [self_mem_nhdsWithin,
        hmd_right.eventually (eventually_lt_nhds (by linarith : v < v + ε / 2))] with h hh hspd
      have hh0 : 0 < h := hh
      have hE := prelim_eq_expEVI hnb hlsc hu' hwdom htpos (by linarith : t ≤ t + h)
      unfold ExpEVIInequality at hE
      rw [add_sub_cancel_left] at hE
      have htri := dist_triangle (u t) (u (t + h)) w
      rw [dist_comm (u t) (u (t + h))] at htri
      have hsq : dist (u t) w ^ 2 - dist (u (t + h)) w ^ 2 ≤
          2 * dist (u (t + h)) (u t) * dist (u t) w := by
        nlinarith [mul_le_mul_of_nonneg_right htri (dist_nonneg : 0 ≤ dist (u t) w),
          sq_nonneg (dist (u t) w - dist (u (t + h)) w)]
      have h1 : expWeight l h * (E (t + h) - (φ w).toReal) ≤
          dist (u (t + h)) (u t) * dist (u t) w +
            (Real.exp (-l * h) - 1) * (dist (u t) w ^ 2 / 2) := by
        dsimp only [E]; linarith
      have h2 := div_le_div_of_nonneg_right h1 hh0.le
      have h3 : dist (u (t + h)) (u t) / h * dist (u t) w ≤ (v + ε / 2) * dist (u t) w :=
        mul_le_mul_of_nonneg_right hspd.le dist_nonneg
      have hlhs : expWeight l h * (E (t + h) - (φ w).toReal) / h =
          expWeight l h / h * (E (t + h) - (φ w).toReal) := by ring
      have hrhs : (dist (u (t + h)) (u t) * dist (u t) w +
          (Real.exp (-l * h) - 1) * (dist (u t) w ^ 2 / 2)) / h =
          dist (u (t + h)) (u t) / h * dist (u t) w +
          (Real.exp (-l * h) - 1) / h * (dist (u t) w ^ 2 / 2) := by ring
      linarith
    have hquad : -l / 2 * dist (u t) w ^ 2 ≤ ε / 2 * dist (u t) w := by
      have := mul_le_mul_of_nonneg_right hw (dist_nonneg (x := u t) (y := w))
      linarith
    dsimp only [E] at hobs
    linarith
  -- (b) `v ^ 2 ≤ -deriv E t` via `hu.evi (u t)` divided by `h² / 2`.
  have hv_sq_le : v ^ 2 ≤ -deriv E t := by
    obtain ⟨L, hL⟩ := IsEVISolution.lipschitzOnWith_Icc hnb hlsc hu htpos (b := t + 1)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hEd := hEdiff.hasDerivAt.tendsto_slope_zero_right
    have hE_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (E (t + h) - E t) / h > deriv E t - ε / 2 := by
      filter_upwards [hEd.eventually (eventually_gt_nhds (by linarith : deriv E t - ε / 2 < deriv E t)),
        self_mem_nhdsWithin] with h hh _
      simpa [smul_eq_mul, div_eq_inv_mul] using hh
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hE_ev
    have hLHS : Tendsto (fun h : ℝ => (dist (u (t + h)) (u t) / h) ^ 2) (𝓝[>] 0) (𝓝 (v ^ 2)) :=
      hmd_right.pow 2
    have hRHS : Tendsto (fun h : ℝ => (-deriv E t + ε / 2) + |lam| * (L : ℝ) ^ 2 * h) (𝓝[>] 0)
        (𝓝 (-deriv E t + ε / 2)) := by
      have h1 : Tendsto (fun h : ℝ => |lam| * (L : ℝ) ^ 2 * h) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul
          (|lam| * (L : ℝ) ^ 2)
      simpa using tendsto_const_nhds.add h1
    have hlim_le : v ^ 2 ≤ -deriv E t + ε / 2 := by
      refine le_of_tendsto_of_tendsto hLHS hRHS ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos one_pos)] with h hh
      have hh0 : 0 < h := hh.1
      have hhδ : h < δ := hh.2.trans_le (min_le_left _ _)
      have hh1 : h < 1 := hh.2.trans_le (min_le_right _ _)
      have hevi := hu.evi (u t) (hu.mem_dom t htpos) t (t + h) htpos (by linarith)
      unfold EVIInequality at hevi
      simp only [dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_sub_cancel_left] at hevi
      have hsub : Icc t (t + h) ⊆ Icc t (t + 1) := Icc_subset_Icc_right (by linarith)
      have hth_le : t ≤ t + h := by linarith
      have hiE : IntervalIntegrable E volume t (t + h) := hu.intervalIntegrable t (t + h) htpos hth_le
      have hiD : IntervalIntegrable (fun r => lam / 2 * dist (u r) (u t) ^ 2) volume t (t + h) := by
        have hc : ContinuousOn (fun r => lam / 2 * dist (u r) (u t) ^ 2) (Icc t (t + h)) :=
          continuousOn_const.mul ((continuousOn_dist (hu.continuousOn.mono
            (fun r hr => htpos.trans_le hr.1)) continuousOn_const).pow 2)
        exact hc.intervalIntegrable_of_Icc hth_le
      rw [intervalIntegral.integral_add hiE hiD] at hevi
      -- Bound `∫_t^{t+h} (E t - E r) dr ≤ (-deriv E t + ε / 2) * h² / 2`.
      have hintE : ∫ r in t..t + h, (E t - E r) ≤ (-deriv E t + ε / 2) * (h ^ 2 / 2) := by
        have hlin : IntervalIntegrable (fun r => (-deriv E t + ε / 2) * (r - t)) volume t (t + h) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have hmono := intervalIntegral.integral_mono_on hth_le
          ((intervalIntegrable_const (c := E t)).sub hiE) hlin
          fun r hr => by
            rcases eq_or_lt_of_le hr.1 with rfl | htr
            · simp
            · have hrt_pos : 0 < r - t := sub_pos.2 htr
              have hrt_mem : r - t ∈ Metric.ball 0 δ ∩ Ioi 0 := by
                refine ⟨?_, hrt_pos⟩
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrt_pos]
                linarith [hr.2]
              have hq : (E (t + (r - t)) - E t) / (r - t) > deriv E t - ε / 2 := hδ hrt_mem
              rw [add_sub_cancel] at hq
              have hq' := (lt_div_iff₀ hrt_pos).1 hq
              linarith
        have heval : ∫ r in t..t + h, (-deriv E t + ε / 2) * (r - t) =
            (-deriv E t + ε / 2) * (h ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
              intervalIntegrable_const,
            integral_id, intervalIntegral.integral_const, smul_eq_mul]
          ring
        linarith
      -- Bound `-(λ/2) ∫_t^{t+h} d²(u r, u t) dr ≤ |λ|/2 * L² * h³`.
      have hintD : -(∫ r in t..t + h, lam / 2 * dist (u r) (u t) ^ 2) ≤
          |lam| / 2 * (L : ℝ) ^ 2 * h ^ 3 := by
        have h1 : (∫ r in t..t + h, -(lam / 2 * dist (u r) (u t) ^ 2)) ≤
            ∫ _ in t..t + h, |lam| / 2 * (L : ℝ) ^ 2 * h ^ 2 := by
          refine intervalIntegral.integral_mono_on hth_le hiD.neg intervalIntegrable_const fun r hr => ?_
          have hLip := hL.dist_le_mul r (hsub hr) t ⟨le_rfl, by linarith⟩
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])] at hLip
          have hd_le : dist (u r) (u t) ≤ (L : ℝ) * h :=
            hLip.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) L.coe_nonneg)
          have hd_sq : dist (u r) (u t) ^ 2 ≤ (L : ℝ) ^ 2 * h ^ 2 := by
            have := pow_le_pow_left₀ dist_nonneg hd_le 2
            rwa [mul_pow] at this
          have hlam_le : -(lam / 2) ≤ |lam| / 2 := by linarith [neg_le_abs lam]
          calc -(lam / 2 * dist (u r) (u t) ^ 2)
              = -(lam / 2) * dist (u r) (u t) ^ 2 := by ring
            _ ≤ |lam| / 2 * dist (u r) (u t) ^ 2 :=
                mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
            _ ≤ |lam| / 2 * ((L : ℝ) ^ 2 * h ^ 2) :=
                mul_le_mul_of_nonneg_left hd_sq (by positivity)
            _ = |lam| / 2 * (L : ℝ) ^ 2 * h ^ 2 := by ring
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, add_sub_cancel_left,
          smul_eq_mul] at h1
        linarith
      have hE_sub : ∫ r in t..t + h, (E t - E r) = h * E t - ∫ r in t..t + h, E r := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hiE,
          intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      have hcomb : 1 / 2 * dist (u (t + h)) (u t) ^ 2 ≤
          (-deriv E t + ε / 2) * (h ^ 2 / 2) + |lam| / 2 * (L : ℝ) ^ 2 * h ^ 3 := by
        dsimp only [E] at hevi hE_sub hintE
        linarith
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hh0)]
      nlinarith
    linarith
  -- (c) Combine `(a)` and `(b)` into the `ℝ≥0∞` inequality for `p = 2`.
  have hconj : (2 : ℝ).conjExponent = 2 := by norm_num [Real.conjExponent]
  rw [hconj]
  have hmd_eq : metricDeriv u t = ENNReal.ofReal v := (ENNReal.ofReal_toReal hmd_fin.ne).symm
  have hsl_le : (metricSlope φ (u t)).toENNReal ≤ ENNReal.ofReal v := by
    have h1 := EReal.toENNReal_le_toENNReal hslope_le_v
    simpa [EReal.toENNReal_coe] using h1
  have hpow2 : (ENNReal.ofReal v) ^ (2 : ℝ) = ENNReal.ofReal (v ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hv_nn (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  have hdiv2 : ENNReal.ofReal (v ^ 2) / ENNReal.ofReal 2 = ENNReal.ofReal (v ^ 2 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc metricDeriv u t ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u t)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2
      ≤ ENNReal.ofReal v ^ (2 : ℝ) / ENNReal.ofReal 2 +
          ENNReal.ofReal v ^ (2 : ℝ) / ENNReal.ofReal 2 := by
        rw [hmd_eq]
        gcongr
    _ = ENNReal.ofReal (v ^ 2 / 2) + ENNReal.ofReal (v ^ 2 / 2) := by rw [hpow2, hdiv2]
    _ = ENNReal.ofReal (v ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal (-deriv E t) := ENNReal.ofReal_le_ofReal hv_sq_le

end EVIRegularity

/-! ### Section 2: Exponential formula `(4.0.11)` (Theorem 4.0.4(i)) -/

section ExponentialFormula

variable {φ : X → EReal}

/-- **AGS Theorem 4.0.4(i), exponential formula `(4.0.11)`:** for any `u₀ ∈ cl D(φ)`, `t > 0`,
and any sequence of discrete solutions `Us k` on uniform step `t / (k + 1)` starting at `u₀`
(which uniquely equal `(J_{t/(k+1)})^{k+1}[u₀]` for large `k`), `Us k (k + 1) → S[u₀](t)`. -/
theorem IsEVIFlow.tendsto_iter_resolvent [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ))
    {t : ℝ} (ht : 0 < t) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ (k : ℕ) in atTop,
      IsDiscreteSolution φ 2 (Partition.uniform (t / ((k : ℝ) + 1)) (by positivity)) (Us k) ∧
        Us k 0 = u₀) :
    Tendsto (fun k => Us k (k + 1)) atTop (𝓝 (S t u₀)) := by
  let Ps : ℕ → Partition := fun k => Partition.uniform (t / ((k : ℝ) + 1)) (by positivity)
  have hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) := by
    have h1 : (fun k : ℕ => (Ps k).mesh) = fun k : ℕ => t * (1 / ((k : ℝ) + 1)) := by
      ext k; simp [Ps, div_eq_mul_inv]
    rw [h1]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  have hUs' : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ) :=
    hUs.mono fun k hk => ⟨hk.1, hk.2 ▸ hu₀⟩
  have hstart : Tendsto (fun k => Us k 0) atTop (𝓝 u₀) :=
    tendsto_const_nhds.congr' (hUs.mono fun k hk => hk.2.symm)
  have hunif := IsEVIFlow.tendstoUniformlyOn_interp hlsc hnb hconv hS hPs hUs' hstart t
  have hpt := hunif.tendsto_at ⟨ht.le, le_rfl⟩
  refine hpt.congr fun k => ?_
  have ht_eq : (Ps k).t (k + 1) = t := by
    simp only [Ps, Partition.uniform_t]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  rw [← ht_eq, Partition.interp_t]

/-- Existence of uniform-step iterated resolvent sequences converging to `S[u₀](t)`
(Theorem 4.0.4(i), `(4.0.11)`). -/
theorem IsEVIFlow.exists_iter_resolvent_tendsto [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ))
    {t : ℝ} (ht : 0 < t) :
    ∃ Us : ℕ → ℕ → X,
      (∀ᶠ (k : ℕ) in atTop,
        IsDiscreteSolution φ 2 (Partition.uniform (t / ((k : ℝ) + 1)) (by positivity)) (Us k) ∧
          Us k 0 = u₀) ∧
      Tendsto (fun k => Us k (k + 1)) atTop (𝓝 (S t u₀)) := by
  classical
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right lam 0
  have hconv0 : HasConvexMMFunctionalAllBases φ l := hconv.mono (min_le_left lam 0)
  let Ps : ℕ → Partition := fun k => Partition.uniform (t / ((k : ℝ) + 1)) (by positivity)
  have hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) := by
    have h1 : (fun k : ℕ => (Ps k).mesh) = fun k : ℕ => t * (1 / ((k : ℝ) + 1)) := by
      ext k; simp [Ps, div_eq_mul_inv]
    rw [h1]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  set δ := 1 / (1 - l)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hex : ∀ k, (Ps k).mesh < δ →
      ∃ V : ℕ → X, V 0 = u₀ ∧ IsDiscreteSolution φ 2 (Ps k) V := fun k hk =>
    exists_isDiscreteSolution_of_convex hlsc hnb hconv0 ((Ps k).admissible_of_mesh_lt hl hk) hu₀
  let Us : ℕ → ℕ → X := fun k => if h : (Ps k).mesh < δ then (hex k h).choose else fun _ => u₀
  have hUs : ∀ᶠ k in atTop,
      IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 = u₀ := by
    filter_upwards [hPs.eventually (eventually_lt_nhds hδ)] with k hk
    have hspec := (hex k hk).choose_spec
    simp only [Us, hk, ↓reduceDIte]
    exact ⟨hspec.2, hspec.1⟩
  exact ⟨Us, hUs, IsEVIFlow.tendsto_iter_resolvent hlsc hnb hconv hS hu₀ ht hUs⟩

end ExponentialFormula

/-! ### Section 3: Unique minimizer and exponential decay for `λ > 0` (Remark 4.0.5(d), `(4.0.17)`) -/

section PositiveLambdaDecay

variable {φ : X → EReal}

/-- **AGS Remark 4.0.5(d), `(4.0.17)`:** for `λ > 0` and a nonempty effective domain, the
contraction semigroup `S` on `cl D(φ)` has a unique fixed point `ū ∈ D(φ)`, which is the unique
global minimizer of `φ`, satisfies the quadratic growth bound
`φ(ū) + (λ/2) d²(ū, w) ≤ φ(w)` for all `w ∈ D(φ)`, and attracts every trajectory exponentially:
`d(S[u₀](t), ū) ≤ e^{-λt} d(u₀, ū)` for all `u₀ ∈ cl D(φ)` and `t ≥ 0`. -/
theorem IsEVIFlow.existsUnique_minimizer_of_pos [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) (hnb : NeverBot φ) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) (hD : (dom φ).Nonempty) :
    ∃! uBar : X, uBar ∈ dom φ ∧ (∀ w : X, φ uBar ≤ φ w) ∧
      (∀ w ∈ dom φ, (φ uBar).toReal + lam / 2 * dist uBar w ^ 2 ≤ (φ w).toReal) ∧
      (∀ t : ℝ, 0 ≤ t → S t uBar = uBar) ∧
      (∀ u₀ ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
        dist (S t u₀) uBar ≤ Real.exp (-lam * t) * dist u₀ uBar) := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hx₀c : x₀ ∈ closure (dom φ) := subset_closure hx₀
  -- `S 1` is a strict contraction on the closed (hence complete) set `closure (dom φ)`.
  have hmaps : MapsTo (S 1) (closure (dom φ)) (closure (dom φ)) := hS.mapsTo 1 zero_le_one
  set K : ℝ≥0 := ⟨Real.exp (-lam), (Real.exp_pos _).le⟩
  have hK_lt : K < 1 := by
    change Real.exp (-lam) < 1
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
  have hcontr : ContractingWith K (hmaps.restrict (S 1) (closure (dom φ)) (closure (dom φ))) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have hc := evi_contraction_of_startsAt (hS.solution a.1 a.2) (hS.solution b.1 b.2)
      (hS.startsAt a.1 a.2) (hS.startsAt b.1 b.2) zero_lt_one
    change dist (S 1 a.1) (S 1 b.1) ≤ Real.exp (-lam) * dist a.1 b.1
    simpa only [mul_one] using hc
  obtain ⟨uBar, huBar_cl, huBar_fix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closure.isComplete hmaps hcontr hx₀c
      (edist_ne_top _ _)
  -- Every `S t uBar` is also a fixed point of `S 1`, hence `S t uBar = uBar`.
  have hfix_all : ∀ t : ℝ, 0 ≤ t → S t uBar = uBar := by
    intro t ht
    have hmem : S t uBar ∈ closure (dom φ) := hS.mapsTo t ht huBar_cl
    have h1 : S 1 (S t uBar) = S t uBar := by
      rw [← hS.semigroup 1 t zero_le_one ht uBar huBar_cl, add_comm,
        hS.semigroup t 1 ht zero_le_one uBar huBar_cl, huBar_fix]
    have hc := evi_contraction_of_startsAt (hS.solution (S t uBar) hmem)
      (hS.solution uBar huBar_cl) (hS.startsAt (S t uBar) hmem)
      (hS.startsAt uBar huBar_cl) zero_lt_one
    rw [h1, huBar_fix, mul_one] at hc
    have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
    have hd0 : dist (S t uBar) uBar = 0 := by nlinarith [dist_nonneg (x := S t uBar) (y := uBar)]
    exact dist_eq_zero.1 hd0
  have huBar_dom : uBar ∈ dom φ := by
    have h1 := (hS.solution uBar huBar_cl).mem_dom 1 zero_lt_one
    rwa [hfix_all 1 zero_le_one] at h1
  -- Quadratic growth from the integrated EVI on `[1, 2]`.
  have hquad : ∀ w ∈ dom φ, (φ uBar).toReal + lam / 2 * dist uBar w ^ 2 ≤ (φ w).toReal := by
    intro w hw
    have hevi := (hS.solution uBar huBar_cl).evi w hw 1 2 zero_lt_one one_lt_two
    unfold EVIInequality at hevi
    dsimp only at hevi
    have hcongr : ∫ r in (1 : ℝ)..2, ((φ (S r uBar)).toReal + lam / 2 * dist (S r uBar) w ^ 2) =
        ∫ _ in (1 : ℝ)..2, ((φ uBar).toReal + lam / 2 * dist uBar w ^ 2) :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le one_le_two] at hr
        rw [hfix_all r (zero_le_one.trans hr.1)]
    rw [hfix_all 2 (by norm_num), hfix_all 1 zero_le_one, sub_self, zero_add, hcongr,
      intervalIntegral.integral_const, smul_eq_mul] at hevi
    linarith
  have hmin : ∀ w : X, φ uBar ≤ φ w := fun w => by
    by_cases hw : w ∈ dom φ
    · rw [← EReal.coe_toReal huBar_dom.ne (hnb uBar), ← EReal.coe_toReal hw.ne (hnb w),
        EReal.coe_le_coe_iff]
      have hq := hquad w hw
      have : 0 ≤ lam / 2 * dist uBar w ^ 2 := by positivity
      linarith
    · have htop : φ w = ⊤ := not_lt_top_iff.1 hw
      rw [htop]; exact le_top
  have hdecay : ∀ u₀ ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
      dist (S t u₀) uBar ≤ Real.exp (-lam * t) * dist u₀ uBar := by
    intro u₀ hu₀ t ht
    rcases ht.eq_or_lt with rfl | htpos
    · rw [hS.map_zero u₀ hu₀, mul_zero, Real.exp_zero, one_mul]
    · have hc := evi_contraction_of_startsAt (hS.solution u₀ hu₀) (hS.solution uBar huBar_cl)
        (hS.startsAt u₀ hu₀) (hS.startsAt uBar huBar_cl) htpos
      rwa [hfix_all t ht] at hc
  refine ⟨uBar, ⟨huBar_dom, hmin, hquad, hfix_all, hdecay⟩, ?_⟩
  rintro v ⟨hv_dom, hv_min, -, -, -⟩
  have h1 := hquad v hv_dom
  have h2 : (φ v).toReal ≤ (φ uBar).toReal :=
    EReal.toReal_le_toReal (hv_min uBar) (hnb v) huBar_dom.ne
  have hd0 : dist uBar v ^ 2 ≤ 0 := by nlinarith
  have hd_eq : dist uBar v = 0 := by nlinarith [sq_nonneg (dist uBar v), dist_nonneg (x := uBar) (y := v)]
  exact (dist_eq_zero.1 hd_eq).symm

end PositiveLambdaDecay

/-! ### Section 4: Master assembly of AGS Theorem 4.0.4 (pp. 77–78) -/

section MainTheorem

variable {φ : X → EReal}

/-- **AGS Theorem 4.0.4 (Generation and main properties of the evolution semigroup, pp. 77–78).**
Under lower semicontinuity, `NeverBot φ`, and the convexity Assumption 4.0.1 for `λ ∈ ℝ` on a
complete metric space, there exists a `λ`-contracting EVI semigroup `S : ℝ → X → X` on `cl D(φ)`
satisfying all five parts of Theorem 4.0.4:
1. **(i) Convergence and exponential formula `(4.0.11)`:** every trajectory `S · u₀` belongs to
   `MM(Φ; u₀)`, every discrete family with `U_k⁰ ∈ cl D(φ)`, `U_k⁰ → u₀`, and `|τ_k| → 0` converges
   uniformly on bounded intervals to `S · u₀`, and uniform-step iterated resolvents converge to
   `S t u₀`.
2. **(ii) Regularizing effect `(4.0.12)`:** every trajectory `S · u₀` is locally Lipschitz on
   `(0, ∞)`, is a `2`-curve of maximal slope for `φ` with respect to `metricSlope φ` on `(0, ∞)`,
   satisfies `S t u₀ ∈ D(|∂φ|) ⊂ D(φ)` for all `t > 0`, and when `λ ≥ 0` satisfies both a priori
   bounds of `(4.0.12)`.
3. **(iii) EVI and uniqueness `(4.0.13)`/`(4.0.16)`:** `S · u₀` is the unique `EVI_λ` solution on
   `(0, ∞)` with initial limit `u₀` (in integrated form `(4.0.16)`/`(4.3.5)`, and equivalently in
   a.e. differential form `(4.0.13)` via `isEVISolution_of_ae_deriv_dist_sq`).
4. **(iv) Contraction semigroup `(4.0.14)`:** `S` satisfies the semigroup law on `cl D(φ)` and
   `d(S t u₀, S t v₀) ≤ e^{-λt} d(u₀, v₀)` for all `u₀, v₀ ∈ cl D(φ)` and `t ≥ 0`.
5. **(v) Optimal a priori estimate `(4.0.15)`:** when `λ ≥ 0` and `u₀ ∈ D(φ)`, any discrete
   solution `U` on `Partition.uniform (t / N)` starting at `u₀` satisfies `(4.0.15)`. -/
theorem theorem_4_0_4 [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) :
    ∃ S : ℝ → X → X,
      IsEVIFlow φ lam (closure (dom φ)) S ∧
      -- (i) Existence, uniqueness in `MM(Φ; u₀)` with `v 0 = u₀`, and exponential formula (4.0.11)
      (∀ u₀ ∈ closure (dom φ),
        IsMM inferInstance φ 2 u₀ (fun t => S t u₀) ∧
        (∀ v : ℝ → X, IsMM inferInstance φ 2 u₀ v → v 0 = u₀ → ∀ t ≥ 0, v t = S t u₀) ∧
        (∀ (t : ℝ) (_ht : 0 < t), ∀ {Us : ℕ → ℕ → X},
          (∀ᶠ (k : ℕ) in atTop,
            IsDiscreteSolution φ 2 (Partition.uniform (t / ((k : ℝ) + 1)) (by positivity)) (Us k) ∧
              Us k 0 = u₀) →
          Tendsto (fun k => Us k (k + 1)) atTop (𝓝 (S t u₀)))) ∧
      -- (ii) Regularizing effect: local Lipschitz, curve of maximal slope, finite slope, (4.0.12)
      (∀ u₀ ∈ closure (dom φ),
        (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K (fun t => S t u₀) (Icc a b)) ∧
        IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) (fun t => S t u₀) (Ioi 0) ∧
        (∀ t > 0, S t u₀ ∈ dom φ ∧ metricSlope φ (S t u₀) < ⊤) ∧
        (0 ≤ lam → ∀ t > 0,
          φ (S t u₀) ≤ moreauYosidaP φ 2 t u₀ ∧
          (∀ v ∈ dom φ, moreauYosidaP φ 2 t u₀ ≤ φ v + ((dist v u₀ ^ 2 / (2 * t) : ℝ) : EReal)) ∧
          (∀ v ∈ dom φ, (φ (S t u₀)).toReal ≤ (φ v).toReal + dist v u₀ ^ 2 / (2 * t)) ∧
          (∀ v ∈ dom φ, metricSlope φ v ≠ ⊤ →
            (metricSlope φ (S t u₀)).toReal ^ 2 ≤
              (metricSlope φ v).toReal ^ 2 + dist v u₀ ^ 2 / t ^ 2))) ∧
      -- (iii) Differential EVI (4.0.13) and uniqueness among locally AC (4.0.13) and integrated (4.0.16) solutions
      (∀ u₀ ∈ closure (dom φ),
        (∀ v ∈ dom φ, ∀ᵐ r : ℝ, 0 < r →
          ((1 / 2 * deriv (fun s => dist (S s u₀) v ^ 2) r +
              lam / 2 * dist (S r u₀) v ^ 2 : ℝ) : EReal) + φ (S r u₀) ≤ φ v) ∧
        (∀ v : ℝ → X,
          (∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval v a b) →
          (∀ w ∈ dom φ, ∀ᵐ r : ℝ, 0 < r →
            ((1 / 2 * deriv (fun s => dist (v s) w ^ 2) r +
                lam / 2 * dist (v r) w ^ 2 : ℝ) : EReal) + φ (v r) ≤ φ w) →
          StartsAt v u₀ → EqOn v (fun t => S t u₀) (Ioi 0)) ∧
        (∀ v : ℝ → X,
          IsEVISolution φ lam v → StartsAt v u₀ → EqOn v (fun t => S t u₀) (Ioi 0))) ∧
      -- (iv) `λ`-contraction (4.0.14)
      (∀ u₀ ∈ closure (dom φ), ∀ v₀ ∈ closure (dom φ), ∀ t ≥ 0,
        dist (S t u₀) (S t v₀) ≤ Real.exp (-lam * t) * dist u₀ v₀) ∧
      -- (v) Optimal a priori estimate (4.0.15) for `λ ≥ 0` and `u₀ ∈ D(φ)`
      (0 ≤ lam → ∀ u₀ ∈ dom φ, ∀ {t : ℝ} (ht : 0 < t), ∀ {N : ℕ} (hN : 0 < N),
        ∀ {U : ℕ → X},
          IsDiscreteSolution φ 2 (Partition.uniform (t / N) (by positivity)) U → U 0 = u₀ →
          dist (U N) (S t u₀) ^ 2 ≤
            (t / N) * ((φ u₀).toReal - (moreauYosidaP φ 2 (t / N) u₀).toReal) ∧
          (metricSlope φ u₀ ≠ ⊤ →
            (t / N) * ((φ u₀).toReal - (moreauYosidaP φ 2 (t / N) u₀).toReal) ≤
              t ^ 2 / (2 * (N : ℝ) ^ 2) * (metricSlope φ u₀).toReal ^ 2)) := by
  obtain ⟨S, hS, hMMuniq⟩ := exists_minimizingMovement_eviFlow hlsc hnb hconv
  refine ⟨S, hS, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    intro u₀ hu₀
    refine ⟨(hMMuniq u₀ hu₀).1, fun v hv hv0 t ht => ?_, fun t ht _ hUs =>
      IsEVIFlow.tendsto_iter_resolvent hlsc hnb hconv hS hu₀ ht hUs⟩
    exact hv.eq_of_isMM_of_closure hlsc hnb hconv hu₀ (hMMuniq u₀ hu₀).1 hv0
      (hS.map_zero u₀ hu₀) ht
  · -- (ii)
    intro u₀ hu₀
    have hsol := hS.solution u₀ hu₀
    have hst := hS.startsAt u₀ hu₀
    refine ⟨fun a b ha _ => IsEVISolution.lipschitzOnWith_Icc hnb hlsc hsol ha,
      IsEVISolution.isCurveOfMaximalSlope hnb hlsc hsol,
      fun t ht => ⟨hsol.mem_dom t ht, IsEVISolution.metricSlope_lt_top hnb hlsc hsol ht⟩, ?_⟩
    intro hlam t ht
    have hsol0 : IsEVISolution φ 0 (fun r => S r u₀) := hsol.mono_lam hlam
    have hiota0 : iota 0 t = t := by simp [iota]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := energy_le_moreauYosida_iota hnb hlsc hsol0 hst ht
      rwa [hiota0] at h1
    · intro v hv
      calc moreauYosidaP φ 2 t u₀ ≤ mmFunctionalP φ 2 t u₀ v := iInf_le _ v
        _ = φ v + ((dist v u₀ ^ 2 / (2 * t) : ℝ) : EReal) := by
          rw [mmFunctionalP_two, mmFunctional, dist_comm u₀ v]
    · intro v hv
      have h1 := IsEVISolution.energy_sub_le_div_two_mul hnb hlsc hsol0 hst hv ht
      rw [dist_comm u₀ v] at h1
      linarith
    · intro v hv hfin
      have h1 := IsEVISolution.metricSlope_sq_le_of_convex hnb hlsc hlam
        hconv.hasConvexMMFunctional hsol hst ht hv hfin
      rwa [dist_comm u₀ v] at h1
  · -- (iii)
    intro u₀ hu₀
    have hD : (dom φ).Nonempty := closure_nonempty_iff.1 ⟨u₀, hu₀⟩
    have hsol := hS.solution u₀ hu₀
    have hacS : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (fun t => S t u₀) a b :=
      fun a b ha hab => IsEVISolution.absolutelyContinuousOnInterval_Icc hnb hlsc hsol ha hab
    refine ⟨(isEVISolution_iff_ae_deriv_dist_sq_ereal hnb hlsc hD hacS).1 hsol,
      fun v hvac hvevi hvst => ?_, fun v hv hst => (hMMuniq u₀ hu₀).2 v hv hst⟩
    have hvsol : IsEVISolution φ lam v :=
      (isEVISolution_iff_ae_deriv_dist_sq_ereal hnb hlsc hD hvac).2 hvevi
    exact (hMMuniq u₀ hu₀).2 v hvsol hvst
  · -- (iv)
    intro u₀ hu₀ v₀ hv₀ t ht
    rcases ht.eq_or_lt with rfl | htpos
    · rw [hS.map_zero u₀ hu₀, hS.map_zero v₀ hv₀, mul_zero, Real.exp_zero, one_mul]
    · exact evi_contraction_of_startsAt (hS.solution u₀ hu₀) (hS.solution v₀ hv₀)
        (hS.startsAt u₀ hu₀) (hS.startsAt v₀ hv₀) htpos
  · -- (v)
    intro hlam u₀ hu₀ t ht N hN U hU hU0
    exact hU.dist_sq_le_div_of_uniform hlam hlsc hnb hconv ht hN hu₀
      (hMMuniq u₀ (subset_closure hu₀)).1 (hS.map_zero u₀ (subset_closure hu₀)) hU0

end MainTheorem

end GradientFlows
