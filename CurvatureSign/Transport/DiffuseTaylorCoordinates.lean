module

public import CurvatureSign.Transport.DiffuseTaylorLaws
public import CurvatureSign.GraphCones.TaylorDepartureMinimizer

/-!
# Global terminal coordinates and unfolded Wasserstein geodesics on the Taylor cone

Projecting onto the terminal ray via the 1-Lipschitz map into the theta book
defines globally 1-Lipschitz tangential and normal coordinates `termU` and `termV`.
On the two cycle sectors near the terminal ray, linear interpolation in unfolded
coordinates gives explicit measurable constant-speed geodesics that lift optimal
couplings to Wasserstein geodesics.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec3
open EVIPaper.PhysicalCone GraphCone GraphCone.TetrahedralCycle
open scoped NNReal unitInterval

variable (E : TaylorPotential)

/-- Global tangential coordinate along the terminal ray, via the nonexpansive
retraction onto the theta book. -/
noncomputable def termU (p : E.Cone) : ℝ :=
  let q := E.intoTheta p
  radius q * cos (dist (.vertex true : E.book.graph.Point) (baseWithDefault (.vertex true) q))

/-- Global inward normal coordinate from the terminal ray, via the nonexpansive
retraction onto the theta book. -/
noncomputable def termV (p : E.Cone) : ℝ :=
  let q := E.intoTheta p
  radius q * sin (dist (.vertex true : E.book.graph.Point) (baseWithDefault (.vertex true) q))

theorem termUV_sq_le (p₁ p₂ : E.Cone) :
    (termU E p₁ - termU E p₂) ^ 2 + (termV E p₁ - termV E p₂) ^ 2 ≤ dist p₁ p₂ ^ 2 := by
  let o : E.book.graph.Point := .vertex true
  let q₁ := E.intoTheta p₁
  let q₂ := E.intoTheta p₂
  let r₁ := radius q₁
  let r₂ := radius q₂
  let u₁ := baseWithDefault o q₁
  let u₂ := baseWithDefault o q₂
  let α₁ := dist o u₁
  let α₂ := dist o u₂
  have h12 : dist u₁ u₂ ≤ π := (E.book.angular_bound u₁ u₂).trans E.book.short.le
  have hdiff : |α₁ - α₂| ≤ dist u₁ u₂ :=
    abs_le.mpr ⟨by linarith [dist_triangle o u₁ u₂],
      by linarith [dist_triangle o u₂ u₁, dist_comm u₁ u₂]⟩
  have hcos : cos (dist u₁ u₂) ≤ cos (α₁ - α₂) := by
    rw [← cos_abs (α₁ - α₂)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h12 hdiff
  have hq : dist q₁ q₂ ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos (dist u₁ u₂) := by
    have H := dist_sq_baseWithDefault o q₁ q₂
    rw [min_eq_left h12] at H
    exact H
  have expand : (r₁ * cos α₁ - r₂ * cos α₂) ^ 2 + (r₁ * sin α₁ - r₂ * sin α₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cos (α₁ - α₂) := by
    rw [cos_sub]
    linear_combination r₁ ^ 2 * sin_sq_add_cos_sq α₁ + r₂ ^ 2 * sin_sq_add_cos_sq α₂
  have hle : dist q₁ q₂ ^ 2 ≤ dist p₁ p₂ ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (E.intoTheta_dist p₁ p₂) 2
  have hr : 0 ≤ 2 * r₁ * r₂ := by
    have := radius_nonneg q₁
    have := radius_nonneg q₂
    positivity
  change (r₁ * cos α₁ - r₂ * cos α₂) ^ 2 + (r₁ * sin α₁ - r₂ * sin α₂) ^ 2 ≤ dist p₁ p₂ ^ 2
  rw [expand]
  nlinarith only [hq, hle, mul_le_mul_of_nonneg_left hcos hr]

theorem termU_lipschitz : LipschitzWith 1 (termU E) := by
  apply LipschitzWith.of_dist_le_mul
  intro p₁ p₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs]
  linarith only [termUV_sq_le E p₁ p₂, sq_nonneg (termV E p₁ - termV E p₂)]

theorem termV_lipschitz : LipschitzWith 1 (termV E) := by
  apply LipschitzWith.of_dist_le_mul
  intro p₁ p₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs]
  linarith only [termUV_sq_le E p₁ p₂, sq_nonneg (termU E p₁ - termU E p₂)]

theorem termUV_cycleChart (side : Bool) {z : ℂ} (hz : z ∈ closedSector E.book.β) :
    termU E (E.cycleChart side z) = component E.book.β z ∧
    termV E (E.cycleChart side z) = E.book.inward z := by
  let pg : Fin E.book.m := if side then E.book.firstPage else E.book.observerPage
  have hq : E.intoTheta (E.cycleChart side z) = (E.book.edge pg).chart z := E.intoTheta_chart side hz
  have ht := arg_mem_of_mem_closedSector E.book.positive hz
  have hrad : radius ((E.book.edge pg).chart z) = ‖z‖ := E.book.radius_chart pg z
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · have hz0 : z = 0 := norm_eq_zero.mp h0.symm
    subst hz0
    simp only [termU, termV, hq, hrad, norm_zero, zero_mul, component, ThetaBook.inward,
      Complex.zero_re, Complex.zero_im, mul_zero, add_zero, sub_zero, and_self]
  · have hbase : baseWithDefault (.vertex true : E.book.graph.Point) ((E.book.edge pg).chart z) =
        E.book.graph.site pg z.arg := by
      simp only [LinkEdge.chart, rayPoint, baseWithDefault, unitLift, scale_positive hpos]
      change baseWithDefault _ (positive (E.book.graph.site pg z.arg, ⟨‖z‖ * 1, mul_pos hpos one_pos⟩)) = _
      rfl
    have hdist : dist (.vertex true : E.book.graph.Point) (E.book.graph.site pg z.arg) =
        E.book.β - z.arg := by
      rw [dist_comm]
      exact (E.book.graph.dist_to_vertex (E.book.graph.site pg z.arg) true).trans
        (E.book.graph.toVertex_site_right pg ht)
    simp only [termU, termV, hq, hrad, hbase, hdist]
    exact E.book.polar_components z

theorem termUV_terminal (side : Bool) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    termU E (E.cycleChart side (E.book.terminalVector u v)) = u ∧
    termV E (E.cycleChart side (E.book.terminalVector u v)) = v := by
  have h := termUV_cycleChart E side (E.book.terminal_mem hu hv)
  rwa [(E.book.terminal_components u v).1, (E.book.terminal_components u v).2] at h

theorem termUV_vector (side : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    termU E (E.cycleChart side (E.book.vector a b)) = a * cos E.book.β + b ∧
    termV E (E.cycleChart side (E.book.vector a b)) = a * sin E.book.β := by
  have h := termUV_cycleChart E side (E.book.vector_mem ha hb)
  rwa [E.book.component_vector, E.book.inward_vector] at h

theorem termUV_foot {d : ℝ} (hd : 0 ≤ d) :
    termU E (E.foot d) = d ∧ termV E (E.foot d) = 0 := by
  have hq : E.intoTheta (E.foot d) = E.book.foot d := E.intoTheta_foot hd
  have hmem : E.book.terminalVector d 0 ∈ closedSector E.book.β := E.book.terminal_mem hd le_rfl
  have hch : E.intoTheta (E.cycleChart true (E.book.terminalVector d 0)) = E.book.foot d := by
    rw [E.intoTheta_chart true hmem]
    exact E.book.foot_on_page E.book.firstPage hd
  have h := termUV_terminal E true hd le_rfl
  simpa only [termU, termV, hq, ← hch] using h

/-- Globally continuous clamped terminal chart on either cycle sector. -/
noncomputable def terminalChart (side : Bool) (p : ℝ × ℝ) : E.Cone :=
  E.cycleChart side (E.book.terminalVector (max 0 p.1) (max 0 p.2))

theorem terminalChart_eq (side : Bool) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    terminalChart E side (u, v) = E.cycleChart side (E.book.terminalVector u v) := by
  simp only [terminalChart, max_eq_right hu, max_eq_right hv]

theorem terminalChart_dist_sq (side : Bool) (p q : ℝ × ℝ) :
    dist (terminalChart E side p) (terminalChart E side q) ^ 2 =
      (max 0 p.1 - max 0 q.1) ^ 2 + (max 0 p.2 - max 0 q.2) ^ 2 := by
  unfold terminalChart
  rw [E.dist_onCycle (E.cycleChart_mem _ _) (E.cycleChart_mem _ _),
    E.intoTheta_chart side (E.book.terminal_mem (le_max_left _ _) (le_max_left _ _)),
    E.intoTheta_chart side (E.book.terminal_mem (le_max_left _ _) (le_max_left _ _)),
    E.book.dist_sq_same _ (E.book.terminal_mem (le_max_left _ _) (le_max_left _ _))
      (E.book.terminal_mem (le_max_left _ _) (le_max_left _ _)),
    (E.book.terminal_components _ _).1, (E.book.terminal_components _ _).1,
    (E.book.terminal_components _ _).2, (E.book.terminal_components _ _).2]

theorem continuous_terminalChart (side : Bool) : Continuous (terminalChart E side) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (Real.sqrt 2))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [Real.coe_toNNReal _ hr]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg)).mp
  rw [terminalChart_dist_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Prod.dist_eq]
  have h1 : |max (0 : ℝ) p.1 - max 0 q.1| ≤ dist p.1 q.1 := by
    rw [Real.dist_eq, max_comm 0 p.1, max_comm 0 q.1]
    exact abs_max_sub_max_le_abs p.1 q.1 0
  have h2 : |max (0 : ℝ) p.2 - max 0 q.2| ≤ dist p.2 q.2 := by
    rw [Real.dist_eq, max_comm 0 p.2, max_comm 0 q.2]
    exact abs_max_sub_max_le_abs p.2 q.2 0
  have s1 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_max_left (dist p.1 q.1) (dist p.2 q.2))) 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) (h2.trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))) 2
  rw [sq_abs] at s1 s2
  linarith only [s1, s2]

theorem dist_terminal_across {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hu₁ : v₁ < u₁)
    (hv₂ : 0 ≤ v₂) (hu₂ : v₂ < u₂) :
    dist (E.cycleChart true (E.book.terminalVector u₁ v₁))
      (E.cycleChart false (E.book.terminalVector u₂ v₂)) ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ + v₂) ^ 2 := by
  have hm₁ := E.book.terminal_mem (hv₁.trans hu₁.le) hv₁
  have hm₂ := E.book.terminal_mem (hv₂.trans hu₂.le) hv₂
  have ha₁ := E.book.terminal_half hv₁ hu₁
  have ha₂ := E.book.terminal_half hv₂ hu₂
  rw [E.dist_onCycle (E.cycleChart_mem _ _) (E.cycleChart_mem _ _),
    E.intoTheta_chart true hm₁, E.intoTheta_chart false hm₂,
    E.book.dist_sq_across_terminal (fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)) hm₁ hm₂
      (by linarith only [ha₁, ha₂]),
    (E.book.terminal_components _ _).1, (E.book.terminal_components _ _).1,
    (E.book.terminal_components _ _).2, (E.book.terminal_components _ _).2]

theorem dist_terminal_same (side : Bool) {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    dist (E.cycleChart side (E.book.terminalVector u₁ v₁))
      (E.cycleChart side (E.book.terminalVector u₂ v₂)) ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
  rw [← terminalChart_eq E side hu₁ hv₁, ← terminalChart_eq E side hu₂ hv₂,
    terminalChart_dist_sq, max_eq_right hu₁, max_eq_right hu₂, max_eq_right hv₁, max_eq_right hv₂]

theorem cycleChart_terminal_zero (side : Bool) {u : ℝ} (hu : 0 ≤ u) :
    E.cycleChart side (E.book.terminalVector u 0) = E.foot u := by
  apply dist_eq_zero.mp
  rw [E.dist_onCycle (E.cycleChart_mem _ _) (E.foot_on_cycle hu),
    E.intoTheta_chart side (E.book.terminal_mem hu le_rfl), E.intoTheta_foot hu]
  rw [show (E.book.edge (if side then E.book.firstPage else E.book.observerPage)).chart
      (E.book.terminalVector u 0) = E.book.foot u from E.book.foot_on_page _ hu, dist_self]

/-- Explicit unfolded geodesic between a point in wedge 1 (`side = true`) and a point
in wedge 2 (`side = false`), defined globally via `termU`, `termV` and `terminalChart`. -/
noncomputable def unfoldedChord (t : ℝ) (p : E.Cone × E.Cone) : E.Cone :=
  let u := (1 - t) * termU E p.1 + t * termU E p.2
  let y := t * termV E p.2 - (1 - t) * termV E p.1
  if y ≤ 0 then terminalChart E true (u, -y) else terminalChart E false (u, y)

theorem measurable_unfoldedChord (t : ℝ) : Measurable (unfoldedChord E t) := by
  let hu : Measurable (fun p : E.Cone × E.Cone ↦ (1 - t) * termU E p.1 + t * termU E p.2) :=
    (measurable_const.mul ((termU_lipschitz E).continuous.measurable.comp measurable_fst)).add
      (measurable_const.mul ((termU_lipschitz E).continuous.measurable.comp measurable_snd))
  let hy : Measurable (fun p : E.Cone × E.Cone ↦ t * termV E p.2 - (1 - t) * termV E p.1) :=
    (measurable_const.mul ((termV_lipschitz E).continuous.measurable.comp measurable_snd)).sub
      (measurable_const.mul ((termV_lipschitz E).continuous.measurable.comp measurable_fst))
  exact Measurable.ite (measurableSet_Iic.preimage hy)
    ((continuous_terminalChart E true).measurable.comp (hu.prodMk hy.neg))
    ((continuous_terminalChart E false).measurable.comp (hu.prodMk hy))

theorem unfoldedChord_isGeodesic {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hu₁ : v₁ < u₁)
    (hv₂ : 0 ≤ v₂) (hu₂ : v₂ < u₂) :
    let x := E.cycleChart true (E.book.terminalVector u₁ v₁)
    let w := E.cycleChart false (E.book.terminalVector u₂ v₂)
    IsGeodesicBetween (fun t ↦ unfoldedChord E t (x, w)) x w := by
  intro x w
  have hm₁ := hv₁.trans hu₁.le
  have hm₂ := hv₂.trans hu₂.le
  have htx := termUV_terminal E true hm₁ hv₁
  have htw := termUV_terminal E false hm₂ hv₂
  have u_at (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      let u := (1 - t) * u₁ + t * u₂
      let y := t * v₂ - (1 - t) * v₁
      0 ≤ |y| ∧ |y| < u := by
    dsimp only
    refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · have h1 := mul_le_mul_of_nonneg_left hu₁.le (sub_nonneg.mpr ht.2)
        have h2 := mul_lt_mul_of_pos_left hu₂ ht0
        linarith only [h1, h2, mul_nonneg ht.1 hv₂, mul_nonneg (sub_nonneg.mpr ht.2) hv₁]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · linarith
      · have h1 := mul_lt_mul_of_pos_left hu₁ (sub_pos.mpr ht1)
        have h2 := mul_le_mul_of_nonneg_left hu₂.le ht.1
        linarith only [h1, h2, mul_nonneg ht.1 hv₂, mul_nonneg (sub_nonneg.mpr ht.2) hv₁]
  have h0 : unfoldedChord E 0 (x, w) = x := by
    dsimp only [unfoldedChord, x, w]
    rw [htx.1, htx.2, htw.1, htw.2]
    simp only [sub_zero, one_mul, zero_mul, add_zero, zero_sub, neg_nonpos.mpr hv₁, ↓reduceIte,
      neg_neg, terminalChart_eq E true hm₁ hv₁]
  have h1 : unfoldedChord E 1 (x, w) = w := by
    dsimp only [unfoldedChord, x, w]
    rw [htx.1, htx.2, htw.1, htw.2]
    simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero]
    by_cases hv : v₂ ≤ 0
    · have hv0 : v₂ = 0 := le_antisymm hv hv₂
      subst hv0
      simp only [le_refl, ↓reduceIte, neg_zero, terminalChart_eq E true hm₂ le_rfl]
      exact (cycleChart_terminal_zero E true hm₂).trans (cycleChart_terminal_zero E false hm₂).symm
    · simp only [hv, ↓reduceIte, terminalChart_eq E false hm₂ hv₂]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h0, h1⟩
  rw [h0, h1]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs, dist_terminal_across E hv₁ hu₁ hv₂ hu₂]
  let us := (1 - s) * u₁ + s * u₂
  let ut := (1 - t) * u₁ + t * u₂
  let ys := s * v₂ - (1 - s) * v₁
  let yt := t * v₂ - (1 - t) * v₁
  have bs := u_at s hs
  have bt := u_at t ht
  have eq_dist : dist (unfoldedChord E s (x, w)) (unfoldedChord E t (x, w)) ^ 2 =
      (us - ut) ^ 2 + (ys - yt) ^ 2 := by
    dsimp only [unfoldedChord, x, w]
    rw [htx.1, htx.2, htw.1, htw.2]
    change dist (if ys ≤ 0 then terminalChart E true (us, -ys) else terminalChart E false (us, ys))
      (if yt ≤ 0 then terminalChart E true (ut, -yt) else terminalChart E false (ut, yt)) ^ 2 = _
    by_cases hys : ys ≤ 0 <;> by_cases hyt : yt ≤ 0
    · have hny : 0 ≤ -ys := neg_nonneg.mpr hys
      have hnt : 0 ≤ -yt := neg_nonneg.mpr hyt
      have hus : -ys < us := by rw [← abs_of_nonpos hys]; exact bs.2
      have hut : -yt < ut := by rw [← abs_of_nonpos hyt]; exact bt.2
      simp only [hys, hyt, ↓reduceIte]
      rw [terminalChart_eq E true (hny.trans hus.le) hny,
        terminalChart_eq E true (hnt.trans hut.le) hnt,
        dist_terminal_same E true (hny.trans hus.le) hny (hnt.trans hut.le) hnt]
      ring
    · have hny : 0 ≤ -ys := neg_nonneg.mpr hys
      have hpt : 0 < yt := lt_of_not_ge hyt
      have hus : -ys < us := by rw [← abs_of_nonpos hys]; exact bs.2
      have hut : yt < ut := by rw [← abs_of_pos hpt]; exact bt.2
      simp only [hys, hyt, ↓reduceIte]
      rw [terminalChart_eq E true (hny.trans hus.le) hny,
        terminalChart_eq E false (hpt.le.trans hut.le) hpt.le,
        dist_terminal_across E hny hus hpt.le hut]
      ring
    · have hps : 0 < ys := lt_of_not_ge hys
      have hnt : 0 ≤ -yt := neg_nonneg.mpr hyt
      have hus : ys < us := by rw [← abs_of_pos hps]; exact bs.2
      have hut : -yt < ut := by rw [← abs_of_nonpos hyt]; exact bt.2
      simp only [hys, hyt, ↓reduceIte]
      rw [terminalChart_eq E false (hps.le.trans hus.le) hps.le,
        terminalChart_eq E true (hnt.trans hut.le) hnt, dist_comm,
        dist_terminal_across E hnt hut hps.le hus]
      ring
    · have hps : 0 < ys := lt_of_not_ge hys
      have hpt : 0 < yt := lt_of_not_ge hyt
      have hus : ys < us := by rw [← abs_of_pos hps]; exact bs.2
      have hut : yt < ut := by rw [← abs_of_pos hpt]; exact bt.2
      simp only [hys, hyt, ↓reduceIte]
      rw [terminalChart_eq E false (hps.le.trans hus.le) hps.le,
        terminalChart_eq E false (hpt.le.trans hut.le) hpt.le,
        dist_terminal_same E false (hps.le.trans hus.le) hps.le (hpt.le.trans hut.le) hpt.le]
  rw [eq_dist]
  dsimp [us, ut, ys, yt]
  ring

/-- Lifting an optimal coupling along any measurable particle chord map gives a
constant-speed Wasserstein geodesic. -/
theorem exists_wasserstein_geodesic_of_chord {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [TopologicalSpace.SeparableSpace Y] [CompleteSpace Y]
    {μ ν : Wasserstein Y 2} {ch : ℝ → Y × Y → Y} (hmeas : ∀ t, Measurable (ch t))
    (hgeo : ∀ plan ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure,
      ∀ᵐ p ∂plan.toMeasure, IsGeodesicBetween (fun t ↦ ch t p) p.1 p.2) :
    ∃ γ : ℝ → Wasserstein Y 2, IsGeodesicBetween γ μ ν := by
  have radon := (inferInstance : Fact (RadonSpace Y)).out
  obtain ⟨plan, opt⟩ := exists_mem_optimalPlans radon radon
    (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    μ.toProbabilityMeasure ν.toProbabilityMeasure
  have ae_geo := hgeo plan opt
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  have hμ_m : plan.map Prod.fst = μ.toProbabilityMeasure := Subtype.ext opt.1.1
  have hν_m : plan.map Prod.snd = ν.toProbabilityMeasure := Subtype.ext opt.1.2
  have I₀ := integrable_mapped_radius plan measurable_fst (hμ_m.symm ▸ μ.hasFiniteMoment) o
  have I₁ := integrable_mapped_radius plan measurable_snd (hν_m.symm ▸ ν.hasFiniteMoment) o
  have ID := integrable_mapped_distance plan measurable_fst measurable_snd
    (hμ_m.symm ▸ μ.hasFiniteMoment) (hν_m.symm ▸ ν.hasFiniteMoment)
  have hmom (t : unitInterval) :
      HasFiniteMoment 2 ((plan.map (ch t) : ProbabilityMeasure Y) : Measure Y) := by
    apply hasFiniteMoment_of_mapped_radius plan (hmeas t) o
    apply ((I₀.const_mul 2).add (ID.const_mul 2)).mono'
      (((hmeas t).dist measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
    filter_upwards [ae_geo] with p hp
    have hd : dist (ch t p) p.1 ≤ dist p.1 p.2 := by
      have h' := hp.1.dist_zero_left t.2
      have h0p : ch 0 p = p.1 := hp.2.1
      have h1p : ch 1 p = p.2 := hp.2.2
      rw [h0p, h1p, dist_comm] at h'
      rw [h']
      exact mul_le_of_le_one_left dist_nonneg t.2.2
    have tri : dist (ch t p) o ≤ dist p.1 o + dist p.1 p.2 := by
      linarith only [dist_triangle (ch t p) p.1 o, hd]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_sq]
    nlinarith only [sq_nonneg (dist p.1 o - dist p.1 p.2), pow_le_pow_left₀ dist_nonneg tri 2]
  let law (t : unitInterval) : Wasserstein Y 2 := ⟨plan.map (ch t), hmom t⟩
  let γ (t : ℝ) : Wasserstein Y 2 := law (projIcc 0 1 zero_le_one t)
  have h0 : γ 0 = μ := by
    apply Wasserstein.ext'
    apply Subtype.ext
    change (plan.toMeasure).map (ch (projIcc 0 1 zero_le_one (0 : ℝ))) = μ.toProbabilityMeasure.toMeasure
    rw [projIcc_of_mem zero_le_one zero_mem_unit, ← opt.1.1]
    exact Measure.map_congr (ae_geo.mono fun p hp ↦ hp.2.1)
  have h1 : γ 1 = ν := by
    apply Wasserstein.ext'
    apply Subtype.ext
    change (plan.toMeasure).map (ch (projIcc 0 1 zero_le_one (1 : ℝ))) = ν.toProbabilityMeasure.toMeasure
    rw [projIcc_of_mem zero_le_one one_mem_unit, ← opt.1.2]
    exact Measure.map_congr (ae_geo.mono fun p hp ↦ hp.2.2)
  refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
  intro s hs t ht
  rw [h0, h1]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs, ← (optimal_iff_coupling_cost_eq opt.1).mp opt]
  have hs' : projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := projIcc_of_mem zero_le_one hs
  have ht' : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem zero_le_one ht
  have bound := wasserstein_sq_le_particle_cost plan (hmeas s) (hmeas t)
    (μ := γ s) (ν := γ t) (by simp only [γ, hs', law])
    (by simp only [γ, ht', law])
  refine bound.trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_geo] with p hp
  have hd := hp.1.dist_sq hs ht
  have h0p : ch 0 p = p.1 := hp.2.1
  have h1p : ch 1 p = p.2 := hp.2.2
  rwa [h0p, h1p] at hd

end CurvatureSign.Transport
