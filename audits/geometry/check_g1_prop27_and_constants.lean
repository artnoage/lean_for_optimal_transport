/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv

open Real Set

namespace G1Audit

/-- Auxiliary: `0 ≤ sin y - y cos y` on `[0, π]` (`G1-general-LaM19-section4.md:283`). -/
theorem sin_sub_mul_cos_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ π) :
    0 ≤ sin y - y * cos y := by
  let f : ℝ → ℝ := fun t => sin t - t * cos t
  have hD : ∀ t, HasDerivAt f (t * sin t) t := by
    intro t
    have h1 : HasDerivAt (fun s => sin s) (cos t) t := hasDerivAt_sin t
    have h2 : HasDerivAt (fun s => s * cos s) (1 * cos t + t * (-sin t)) t :=
      (hasDerivAt_id t).mul (hasDerivAt_cos t)
    have hsub := h1.sub h2
    have heq : cos t - (1 * cos t + t * (-sin t)) = t * sin t := by ring
    rwa [heq] at hsub
  have hmono : MonotoneOn f (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
      (fun t _ => (hD t).continuousAt.continuousWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hInt : t ∈ Ioo 0 π := by rwa [interior_Icc] at ht
    rw [(hD t).deriv]
    exact mul_nonneg hInt.1.le (sin_pos_of_pos_of_lt_pi hInt.1 hInt.2).le
  have h0 : f 0 ≤ f y := hmono ⟨le_rfl, pi_pos.le⟩ ⟨hy0, hypi⟩ hy0
  simpa [f] using h0

/-- Auxiliary: `x ↦ x / sin x` is monotone on `(0, π)` (`G1-general-LaM19-section4.md:401`). -/
theorem div_sin_le_div_sin {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    x / sin x ≤ y / sin y := by
  let g : ℝ → ℝ := fun t => t / sin t
  have hmono : MonotoneOn g (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · refine continuous_id'.continuousOn.div continuous_sin.continuousOn ?_
      intro t ht
      exact (sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (ht.2.trans_lt hy)).ne'
    · intro t ht
      have hInt : t ∈ Ioo x y := by rwa [interior_Icc] at ht
      have hsin : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi (hx.trans hInt.1) (hInt.2.trans hy)).ne'
      exact (differentiableAt_id.div differentiableAt_sin hsin).differentiableWithinAt
    · intro t ht
      have hInt : t ∈ Ioo x y := by rwa [interior_Icc] at ht
      have ht0 : 0 < t := hx.trans hInt.1
      have htpi : t < π := hInt.2.trans hy
      have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 htpi
      have hd : HasDerivAt g ((sin t - t * cos t) / sin t ^ 2) t := by
        have h1 : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
        have h2 : HasDerivAt (fun s => sin s) (cos t) t := hasDerivAt_sin t
        have hdiv := h1.div h2 hsin.ne'
        have heq : (1 * sin t - t * cos t) / sin t ^ 2 = (sin t - t * cos t) / sin t ^ 2 := by ring
        rwa [heq] at hdiv
      rw [hd.deriv]
      exact div_nonneg (sin_sub_mul_cos_nonneg ht0.le htpi.le) (sq_nonneg _)
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- `Lemma 2.6` of the project's note G1 (see `audits/G1.md`):
if `u ↦ v(u)^2 - K c u^2` is concave on `[0, 1]` (`v ≥ 0, K ≥ 0, c ≥ 0`), then
`u ↦ (1 - cos(min(v(u), π))) - (K / 2) c u^2` is concave on `[0, 1]`. -/
theorem lemma26_concave_one_sub_cos_min_pi {v : ℝ → ℝ} {K c : ℝ}
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ v u)
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u => v u ^ 2 - K * c * u ^ 2)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u => (1 - cos (min (v u) π)) - (K / 2) * c * u ^ 2) := by
  let G : ℝ → ℝ := fun q => 1 - cos (Real.sqrt q)
  have hG_cont : ContinuousOn G (Icc 0 (π ^ 2)) :=
    (continuous_const.sub (continuous_cos.comp continuous_sqrt)).continuousOn
  have hG_deriv : ∀ q ∈ Ioo (0 : ℝ) (π ^ 2),
      HasDerivAt G (sin (Real.sqrt q) / (2 * Real.sqrt q)) q := by
    intro q hq
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq.1).ne'
    have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q := Real.hasDerivAt_sqrt hq.1.ne'
    have hd2 : HasDerivAt (fun s => cos (Real.sqrt s)) (-sin (Real.sqrt q) * (1 / (2 * Real.sqrt q))) q :=
      (hasDerivAt_cos (Real.sqrt q)).comp q hd1
    have hd3 : HasDerivAt G (0 - (-sin (Real.sqrt q) * (1 / (2 * Real.sqrt q)))) q :=
      (hasDerivAt_const q 1).sub hd2
    have heq : 0 - (-sin (Real.sqrt q) * (1 / (2 * Real.sqrt q))) =
        sin (Real.sqrt q) / (2 * Real.sqrt q) := by ring
    rwa [heq] at hd3
  have hG_mono : MonotoneOn G (Icc 0 (π ^ 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π ^ 2)) hG_cont ?_ ?_
    · intro q hq
      have hInt : q ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq
      exact (hG_deriv q hInt).differentiableAt.differentiableWithinAt
    · intro q hq
      have hInt : q ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq
      rw [(hG_deriv q hInt).deriv]
      have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hInt.1
      have hsq_lt : Real.sqrt q < π := by
        calc Real.sqrt q < Real.sqrt (π ^ 2) := Real.sqrt_lt_sqrt hInt.1.le hInt.2
          _ = π := Real.sqrt_sq pi_pos.le
      exact div_nonneg (sin_pos_of_pos_of_lt_pi hsq_pos hsq_lt).le (by positivity)
  have hG_lip : ∀ a ∈ Icc (0 : ℝ) (π ^ 2), ∀ b ∈ Icc (0 : ℝ) (π ^ 2), a ≤ b →
      G b - G a ≤ (b - a) / 2 := by
    let H : ℝ → ℝ := fun q => q / 2 - G q
    have hH_deriv : ∀ q ∈ Ioo (0 : ℝ) (π ^ 2),
        HasDerivAt H (1 / 2 - sin (Real.sqrt q) / (2 * Real.sqrt q)) q := by
      intro q hq
      have hd1 : HasDerivAt (fun s => s / 2) (1 / 2) q := (hasDerivAt_id q).div_const 2
      exact hd1.sub (hG_deriv q hq)
    have hH_mono : MonotoneOn H (Icc 0 (π ^ 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π ^ 2))
        ((continuous_id'.div_const 2).continuousOn.sub hG_cont) ?_ ?_
      · intro q hq
        have hInt : q ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq
        exact (hH_deriv q hInt).differentiableAt.differentiableWithinAt
      · intro q hq
        have hInt : q ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq
        rw [(hH_deriv q hInt).deriv]
        have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hInt.1
        have hsin_le : sin (Real.sqrt q) ≤ Real.sqrt q := Real.sin_le hsq_pos.le
        have hdiv_le : sin (Real.sqrt q) / (2 * Real.sqrt q) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
    intro a ha b hb hab
    have := hH_mono ha hb hab
    dsimp [H] at this
    linarith
  have hG_conc : ConcaveOn ℝ (Icc 0 (π ^ 2)) G := by
    rw [← neg_convexOn_iff]
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 (π ^ 2)) hG_cont.neg ?_ ?_
    · intro q hq
      have hInt : q ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq
      exact (hG_deriv q hInt).neg.differentiableAt.differentiableWithinAt
    · intro q₁ hq₁ q₂ hq₂ h12
      have hI1 : q₁ ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq₁
      have hI2 : q₂ ∈ Ioo 0 (π ^ 2) := by rwa [interior_Icc] at hq₂
      rw [(hG_deriv q₁ hI1).neg.deriv, (hG_deriv q₂ hI2).neg.deriv, neg_le_neg_iff]
      have hs1 : 0 < Real.sqrt q₁ := Real.sqrt_pos.mpr hI1.1
      have hs2 : 0 < Real.sqrt q₂ := Real.sqrt_pos.mpr hI2.1
      have hs2_lt : Real.sqrt q₂ < π := by
        calc Real.sqrt q₂ < Real.sqrt (π ^ 2) := Real.sqrt_lt_sqrt hI2.1.le hI2.2
          _ = π := Real.sqrt_sq pi_pos.le
      have h12s : Real.sqrt q₁ ≤ Real.sqrt q₂ := Real.sqrt_le_sqrt h12
      have hdiv := div_sin_le_div_sin hs1 h12s hs2_lt
      have hsin1 : 0 < sin (Real.sqrt q₁) := sin_pos_of_pos_of_lt_pi hs1 (h12s.trans_lt hs2_lt)
      have hsin2 : 0 < sin (Real.sqrt q₂) := sin_pos_of_pos_of_lt_pi hs2 hs2_lt
      rw [div_le_div_iff₀ hsin1 hsin2] at hdiv
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  let F : ℝ → ℝ := fun u => min (v u ^ 2) (π ^ 2)
  have hF_mem : ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ Icc 0 (π ^ 2) := by
    intro u _
    exact ⟨le_min (sq_nonneg _) (sq_nonneg _), min_le_right _ _⟩
  have hUG : ∀ u ∈ Icc (0 : ℝ) 1, 1 - cos (min (v u) π) = G (F u) := by
    intro u hu
    dsimp [G, F]
    congr 2
    have hvu : 0 ≤ v u := hv u hu
    by_cases hle : v u ≤ π
    · rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ hvu hle 2), Real.sqrt_sq hvu]
    · have hlt : π < v u := lt_of_not_ge hle
      rw [min_eq_right hlt.le, min_eq_right (pow_le_pow_left₀ pi_pos.le hlt.le 2), Real.sqrt_sq pi_pos.le]
  refine ⟨convex_Icc 0 1, ?_⟩
  intro u0 hu0 u1 hu1 a b ha hb hab
  simp only [smul_eq_mul]
  have hul : a * u0 + b * u1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hu0.1, hu1.1], by nlinarith [hu0.2, hu1.2]⟩
  rw [hUG u0 hu0, hUG u1 hu1, hUG (a * u0 + b * u1) hul]
  have hquad_id : a * u0 ^ 2 + b * u1 ^ 2 - (a * u0 + b * u1) ^ 2 = a * b * (u1 - u0) ^ 2 := by
    have ha' : a = 1 - b := by linarith
    subst ha'; ring
  set bar_a := a * F u0 + b * F u1
  set err := K * c * a * b * (u1 - u0) ^ 2
  have hbar_mem : bar_a ∈ Icc (0 : ℝ) (π ^ 2) := by
    have hf0 := hF_mem u0 hu0
    have hf1 := hF_mem u1 hu1
    exact ⟨by dsimp [bar_a]; nlinarith [hf0.1, hf1.1], by dsimp [bar_a]; nlinarith [hf0.2, hf1.2]⟩
  have herr_nn : 0 ≤ err := by
    dsimp [err]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hc) ha) hb) (sq_nonneg _)
  have hF_low : bar_a - err ≤ F (a * u0 + b * u1) := by
    dsimp [F]
    refine le_min ?_ ?_
    · have hF_ineq := hconc.2 hu0 hu1 ha hb hab
      simp only [smul_eq_mul] at hF_ineq
      have hfu0 : F u0 ≤ v u0 ^ 2 := min_le_left _ _
      have hfu1 : F u1 ≤ v u1 ^ 2 := min_le_left _ _
      have hcomb : bar_a ≤ a * v u0 ^ 2 + b * v u1 ^ 2 := by
        dsimp [bar_a]; nlinarith
      have hKc_id : K * c * (a * u0 ^ 2 + b * u1 ^ 2 - (a * u0 + b * u1) ^ 2) =
          K * c * a * b * (u1 - u0) ^ 2 := by rw [hquad_id]; ring
      dsimp [err]
      linarith
    · have hfu0 : F u0 ≤ π ^ 2 := min_le_right _ _
      have hfu1 : F u1 ≤ π ^ 2 := min_le_right _ _
      have hcomb : bar_a ≤ π ^ 2 := by dsimp [bar_a]; nlinarith
      linarith
  have hG_step : G bar_a - err / 2 ≤ G (F (a * u0 + b * u1)) := by
    by_cases hpos : 0 ≤ bar_a - err
    · have hmem' : bar_a - err ∈ Icc (0 : ℝ) (π ^ 2) := ⟨hpos, by linarith [hbar_mem.2]⟩
      have h1 : G (bar_a - err) ≤ G (F (a * u0 + b * u1)) :=
        hG_mono hmem' (hF_mem _ hul) hF_low
      have h2 : G bar_a - G (bar_a - err) ≤ (bar_a - (bar_a - err)) / 2 :=
        hG_lip (bar_a - err) hmem' bar_a hbar_mem (by linarith)
      linarith
    · have hlt : bar_a - err < 0 := lt_of_not_ge hpos
      have hG0 : G 0 = 0 := by simp [G]
      have h1 : 0 ≤ G (F (a * u0 + b * u1)) := by
        have := hG_mono ⟨le_rfl, sq_nonneg _⟩ (hF_mem _ hul) (hF_mem _ hul).1
        linarith
      have h2 : G bar_a - G 0 ≤ (bar_a - 0) / 2 :=
        hG_lip 0 ⟨le_rfl, sq_nonneg _⟩ bar_a hbar_mem hbar_mem.1
      linarith
  have hG_jensen : a * G (F u0) + b * G (F u1) ≤ G bar_a := by
    simpa [bar_a, smul_eq_mul] using hG_conc.2 (hF_mem u0 hu0) (hF_mem u1 hu1) ha hb hab
  have hKc2 : (K / 2) * c * (a * u0 ^ 2 + b * u1 ^ 2 - (a * u0 + b * u1) ^ 2) =
      K * c * a * b * (u1 - u0) ^ 2 / 2 := by rw [hquad_id]; ring
  dsimp [err] at hG_step
  linarith

/-- Planar sine-weight identities `(2.4)` in Proposition 2.7 (`G1-general-LaM19-section4.md:380-384`). -/
theorem prop27_planar_weights {lam R0 R1 Rlam a b : ℝ}
    (hcos : Rlam = (1 - lam) * R0 * cos a + lam * R1 * cos b)
    (hsin : (1 - lam) * R0 * sin a = lam * R1 * sin b) :
    (1 - lam) * R0 * sin (a + b) = Rlam * sin b ∧
      lam * R1 * sin (a + b) = Rlam * sin a := by
  constructor
  · rw [sin_add, hcos]
    linear_combination cos b * hsin
  · rw [sin_add, hcos]
    linear_combination -cos a * hsin

/-- Sine-defect inequality `0 ≤ sin(τ Δ) - τ sin Δ ≤ (Δ^3 / 2) τ (1 - τ)` on `[0, 1]` for `Δ ∈ (0, π)`
(`G1-general-LaM19-section4.md:395-397`). -/
theorem prop27_sin_defect {τ Δ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hΔ0 : 0 < Δ) (hΔpi : Δ < π) :
    0 ≤ sin (τ * Δ) - τ * sin Δ ∧
      sin (τ * Δ) - τ * sin Δ ≤ Δ ^ 3 / 2 * τ * (1 - τ) := by
  constructor
  · have hconc : ConcaveOn ℝ (Icc 0 π) sin := strictConcaveOn_sin_Icc.concaveOn
    have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
    have hΔ : Δ ∈ Icc 0 π := ⟨hΔ0.le, hΔpi.le⟩
    have hcomb := hconc.2 h0 hΔ (sub_nonneg.mpr hτ1) hτ0 (sub_add_cancel 1 τ)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hcomb
    linarith
  · let φ : ℝ → ℝ := fun t => (sin (t * Δ) - t * sin Δ) - Δ ^ 3 / 2 * t * (1 - t)
    let φ' : ℝ → ℝ := fun t => Δ * cos (t * Δ) - sin Δ - Δ ^ 3 / 2 * (1 - 2 * t)
    have hD1 : ∀ t, HasDerivAt φ (φ' t) t := by
      intro t
      have h_lin : HasDerivAt (fun s => s * Δ) (1 * Δ) t := (hasDerivAt_id t).mul_const Δ
      have hd1 : HasDerivAt (fun s => sin (s * Δ) - s * sin Δ) (cos (t * Δ) * (1 * Δ) - 1 * sin Δ) t :=
        h_lin.sin.sub ((hasDerivAt_id t).mul_const (sin Δ))
      have hd2_a : HasDerivAt (fun s => Δ ^ 3 / 2 * s) (Δ ^ 3 / 2 * 1) t :=
        (hasDerivAt_id t).const_mul (Δ ^ 3 / 2)
      have hd2_b : HasDerivAt (fun s => 1 - s) (0 - 1) t :=
        (hasDerivAt_const t 1).sub (hasDerivAt_id t)
      have hd2 := hd2_a.mul hd2_b
      have hsub := hd1.sub hd2
      have heq : (cos (t * Δ) * (1 * Δ) - 1 * sin Δ) -
          (Δ ^ 3 / 2 * 1 * (1 - t) + Δ ^ 3 / 2 * t * (0 - 1)) = φ' t := by
        dsimp [φ']; ring
      rwa [heq] at hsub
    have hD2 : ∀ t, HasDerivAt φ' (Δ ^ 3 - Δ ^ 2 * sin (t * Δ)) t := by
      intro t
      have h_lin : HasDerivAt (fun s => s * Δ) (1 * Δ) t := (hasDerivAt_id t).mul_const Δ
      have hc : HasDerivAt (fun s => Δ * cos (s * Δ)) (Δ * (-sin (t * Δ) * (1 * Δ))) t :=
        h_lin.cos.const_mul Δ
      have hl1 : HasDerivAt (fun s => 1 - 2 * s) (0 - 2 * 1) t :=
        (hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul 2)
      have hl : HasDerivAt (fun s => Δ ^ 3 / 2 * (1 - 2 * s)) (Δ ^ 3 / 2 * (0 - 2 * 1)) t :=
        hl1.const_mul (Δ ^ 3 / 2)
      have hsub := (hc.sub (hasDerivAt_const t (sin Δ))).sub hl
      have heq : (Δ * (-sin (t * Δ) * (1 * Δ)) - 0) - Δ ^ 3 / 2 * (0 - 2 * 1) =
          Δ ^ 3 - Δ ^ 2 * sin (t * Δ) := by ring
      rwa [heq] at hsub
    have hmono : MonotoneOn φ' (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hD2 t).continuousAt.continuousWithinAt)
        (fun t _ => (hD2 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hD2 t).deriv]
          have hInt : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
          have htΔ0 : 0 ≤ t * Δ := mul_nonneg hInt.1.le hΔ0.le
          have hsin_le : sin (t * Δ) ≤ t * Δ := Real.sin_le htΔ0
          have htΔ : t * Δ ≤ Δ := mul_le_of_le_one_left hΔ0.le hInt.2.le
          nlinarith [sq_nonneg Δ])
    have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
      MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
        (fun t _ => (hD1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hD1 t).differentiableAt.differentiableWithinAt)
        ((hmono.mono interior_subset).congr (fun t _ => ((hD1 t).deriv).symm))
    have hkey := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr hτ1) hτ0 (sub_add_cancel 1 τ)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 0 := by simp [φ]
    have harg : (1 - τ) • (0 : ℝ) + τ • (1 : ℝ) = τ := by simp [smul_eq_mul]
    rw [harg, hφ0, hφ1] at hkey
    simp only [smul_eq_mul, mul_zero, add_zero, φ] at hkey
    linarith

/-- Steps 2–4 assembly of `Proposition 2.7` (`G1-general-LaM19-section4.md:389-405`):
combining `U_λ ≥ (b/Δ) U_0 + (a/Δ) U_1 - (K/2) a b`, `(2.4)`, `(2.5)`, `0 ≤ U_k ≤ 2`,
and `a + b = Δ ≤ φ < π` yields `(2.3)`. -/
theorem prop27_steps2_to_4 {lam s0 s1 D R0 R1 Rlam ρmin a b φ K U0 U1 Ulam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hs : s0 < s1) (hD : 0 ≤ D)
    (hρ : 0 < ρmin) (hRlam : ρmin ≤ Rlam)
    (ha : 0 < a) (hb : 0 < b) (hφ : a + b ≤ φ) (hφpi : φ < π) (hK : 0 ≤ K)
    (hU0_lo : 0 ≤ U0) (hU0_hi : U0 ≤ 2) (hU1_lo : 0 ≤ U1) (hU1_hi : U1 ≤ 2)
    (hw0 : (1 - lam) * R0 = Rlam * (sin b / sin (a + b)))
    (hw1 : lam * R1 = Rlam * (sin a / sin (a + b)))
    (hsina : sin a ≤ lam * D * (s1 - s0) / Rlam)
    (hsinb : sin b ≤ (1 - lam) * D * (s1 - s0) / Rlam)
    (hU_semi : Ulam ≥ (b / (a + b)) * U0 + (a / (a + b)) * U1 - (K / 2) * (a * b)) :
    let Ch := (1 / ρmin) * (φ / sin φ) ^ 2 * (2 * (φ / sin φ) + K / 2)
    Rlam * Ulam ≥ (1 - lam) * (R0 * U0) + lam * (R1 * U1) -
      Ch * D ^ 2 * lam * (1 - lam) * (s1 - s0) ^ 2 := by
  intro Ch
  set Δ := a + b
  have hΔ0 : 0 < Δ := by linarith
  have hΔpi : Δ < π := hφ.trans_lt hφpi
  have hsinΔ : 0 < sin Δ := sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hdef_b := (prop27_sin_defect (by positivity : 0 ≤ b / Δ)
    ((div_le_one hΔ0).mpr (by linarith)) hΔ0 hΔpi).2
  have hdef_a := (prop27_sin_defect (by positivity : 0 ≤ a / Δ)
    ((div_le_one hΔ0).mpr (by linarith)) hΔ0 hΔpi).2
  have hb_mul : b / Δ * Δ = b := div_mul_cancel₀ b hΔ0.ne'
  have ha_mul : a / Δ * Δ = a := div_mul_cancel₀ a hΔ0.ne'
  have h1mb : 1 - b / Δ = a / Δ := by
    rw [one_sub_div hΔ0.ne']
    have : Δ - b = a := by dsimp [Δ]; ring
    rw [this]
  have h1ma : 1 - a / Δ = b / Δ := by
    rw [one_sub_div hΔ0.ne']
    have : Δ - a = b := by dsimp [Δ]; ring
    rw [this]
  rw [hb_mul, h1mb] at hdef_b
  rw [ha_mul, h1ma] at hdef_a
  have hwb_err : sin b / sin Δ - b / Δ ≤ a * b * Δ / (2 * sin Δ) := by
    have : (sin b - b / Δ * sin Δ) / sin Δ ≤ (Δ ^ 3 / 2 * (b / Δ) * (a / Δ)) / sin Δ :=
      div_le_div_of_nonneg_right hdef_b hsinΔ.le
    calc sin b / sin Δ - b / Δ
        = (sin b - b / Δ * sin Δ) / sin Δ := by rw [sub_div, mul_div_cancel_right₀ _ hsinΔ.ne']
      _ ≤ (Δ ^ 3 / 2 * (b / Δ) * (a / Δ)) / sin Δ := this
      _ = a * b * Δ / (2 * sin Δ) := by field_simp [hΔ0.ne']
  have hwa_err : sin a / sin Δ - a / Δ ≤ a * b * Δ / (2 * sin Δ) := by
    have : (sin a - a / Δ * sin Δ) / sin Δ ≤ (Δ ^ 3 / 2 * (a / Δ) * (b / Δ)) / sin Δ :=
      div_le_div_of_nonneg_right hdef_a hsinΔ.le
    calc sin a / sin Δ - a / Δ
        = (sin a - a / Δ * sin Δ) / sin Δ := by rw [sub_div, mul_div_cancel_right₀ _ hsinΔ.ne']
      _ ≤ (Δ ^ 3 / 2 * (a / Δ) * (b / Δ)) / sin Δ := this
      _ = a * b * Δ / (2 * sin Δ) := by field_simp [hΔ0.ne']
  have hRlam_pos : 0 < Rlam := hρ.trans_le hRlam
  have hstep3 : Rlam * Ulam - ((1 - lam) * (R0 * U0) + lam * (R1 * U1)) ≥
      -Rlam * (a * b) * (2 * (Δ / sin Δ) + K / 2) := by
    have hcomb : (1 - lam) * (R0 * U0) + lam * (R1 * U1) =
        Rlam * ((sin b / sin Δ) * U0 + (sin a / sin Δ) * U1) := by
      calc (1 - lam) * (R0 * U0) + lam * (R1 * U1)
          = ((1 - lam) * R0) * U0 + (lam * R1) * U1 := by ring
        _ = Rlam * ((sin b / sin Δ) * U0 + (sin a / sin Δ) * U1) := by rw [hw0, hw1]; ring
    rw [hcomb]
    have hU0_prod : (sin b / sin Δ - b / Δ) * U0 ≤ (a * b * Δ / (2 * sin Δ)) * 2 := by
      have hwb_nn : 0 ≤ sin b / sin Δ - b / Δ := by
        have h0 := (prop27_sin_defect (by positivity : 0 ≤ b / Δ)
          ((div_le_one hΔ0).mpr (by linarith)) hΔ0 hΔpi).1
        rw [hb_mul] at h0
        have := div_nonneg h0 hsinΔ.le
        rwa [sub_div, mul_div_cancel_right₀ _ hsinΔ.ne'] at this
      exact mul_le_mul hwb_err hU0_hi hU0_lo (by positivity)
    have hU1_prod : (sin a / sin Δ - a / Δ) * U1 ≤ (a * b * Δ / (2 * sin Δ)) * 2 := by
      have hwa_nn : 0 ≤ sin a / sin Δ - a / Δ := by
        have h0 := (prop27_sin_defect (by positivity : 0 ≤ a / Δ)
          ((div_le_one hΔ0).mpr (by linarith)) hΔ0 hΔpi).1
        rw [ha_mul] at h0
        have := div_nonneg h0 hsinΔ.le
        rwa [sub_div, mul_div_cancel_right₀ _ hsinΔ.ne'] at this
      exact mul_le_mul hwa_err hU1_hi hU1_lo (by positivity)
    have hinner : Ulam - ((sin b / sin Δ) * U0 + (sin a / sin Δ) * U1) ≥
        -(a * b) * (2 * (Δ / sin Δ) + K / 2) := by
      have hid : a * b * Δ / (2 * sin Δ) * 2 + a * b * Δ / (2 * sin Δ) * 2 =
          (a * b) * (2 * (Δ / sin Δ)) := by ring
      linarith [hU_semi, hU0_prod, hU1_prod, hid]
    have hmul := mul_le_mul_of_nonneg_left hinner.le hRlam_pos.le
    linarith
  have hφ0 : 0 < φ := hΔ0.trans_le hφ
  have hsinφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 hφpi
  have hsina_pos : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsinb_pos : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have ha_le : a ≤ (φ / sin φ) * sin a := by
    have := div_sin_le_div_sin ha (by linarith : a ≤ φ) hφpi
    rwa [div_le_iff₀ hsina_pos] at this
  have hb_le : b ≤ (φ / sin φ) * sin b := by
    have := div_sin_le_div_sin hb (by linarith : b ≤ φ) hφpi
    rwa [div_le_iff₀ hsinb_pos] at this
  have hab_le : a * b ≤ (φ / sin φ) ^ 2 * (sin a * sin b) := by
    calc a * b ≤ ((φ / sin φ) * sin a) * ((φ / sin φ) * sin b) :=
        mul_le_mul ha_le hb_le hb.le (by positivity)
      _ = (φ / sin φ) ^ 2 * (sin a * sin b) := by ring
  have hsin_ab : sin a * sin b ≤ lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2 / Rlam ^ 2 := by
    calc sin a * sin b
        ≤ (lam * D * (s1 - s0) / Rlam) * ((1 - lam) * D * (s1 - s0) / Rlam) :=
          mul_le_mul hsina hsinb hsinb_pos.le (by positivity)
      _ = lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2 / Rlam ^ 2 := by ring
  have hΔ_le : Δ / sin Δ ≤ φ / sin φ := div_sin_le_div_sin hΔ0 hφ hφpi
  have hstep4 : Rlam * (a * b) * (2 * (Δ / sin Δ) + K / 2) ≤
      Ch * D ^ 2 * lam * (1 - lam) * (s1 - s0) ^ 2 := by
    have h1 : Rlam * (a * b) ≤ (1 / ρmin) * (φ / sin φ) ^ 2 *
        (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2) := by
      have hab2 : a * b ≤ (φ / sin φ) ^ 2 *
          (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2 / Rlam ^ 2) :=
        hab_le.trans (mul_le_mul_of_nonneg_left hsin_ab (sq_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hab2 hRlam_pos.le
      have hinv : 1 / Rlam ≤ 1 / ρmin := one_div_le_one_div_of_le hρ hRlam
      calc Rlam * (a * b)
          ≤ Rlam * ((φ / sin φ) ^ 2 * (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2 / Rlam ^ 2)) := hmul
        _ = (1 / Rlam) * ((φ / sin φ) ^ 2 * (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2)) := by
            field_simp [hRlam_pos.ne']
        _ ≤ (1 / ρmin) * ((φ / sin φ) ^ 2 * (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (1 / ρmin) * (φ / sin φ) ^ 2 * (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2) := by ring
    have h2 : 2 * (Δ / sin Δ) + K / 2 ≤ 2 * (φ / sin φ) + K / 2 := by linarith
    calc Rlam * (a * b) * (2 * (Δ / sin Δ) + K / 2)
        ≤ ((1 / ρmin) * (φ / sin φ) ^ 2 * (lam * (1 - lam) * D ^ 2 * (s1 - s0) ^ 2)) *
            (2 * (φ / sin φ) + K / 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Ch * D ^ 2 * lam * (1 - lam) * (s1 - s0) ^ 2 := by dsimp [Ch]; ring
  linarith

/-- Explicit constant checks for `Prop. 2.7` (`ρmin ≥ m / √2`), `§5.2` (`ρ₁ + D₀ < π`),
`Lemma 5.1(a)` (`(1 - t)^2 + c₀^2 t^2 ≥ c₀^2 / (1 + c₀^2)`), and `Theorem T3` (`K''` at `D_* = π / 2`). -/
theorem g1_explicit_constants_check :
    (∀ (s r0 r1 m φ : ℝ), 0 ≤ s → s ≤ 1 → 0 < m → m ≤ r0 → m ≤ r1 → 0 ≤ cos φ →
      m ^ 2 / 2 ≤ (1 - s) ^ 2 * r0 ^ 2 + s ^ 2 * r1 ^ 2 + 2 * s * (1 - s) * r0 * r1 * cos φ) ∧
    (∀ D0 : ℝ, 0 ≤ D0 → D0 < π / 2 → (1 / 2) * (π / 2 + D0) + D0 < π) ∧
    (∀ (t c0 : ℝ), c0 ^ 2 / (1 + c0 ^ 2) ≤ (1 - t) ^ 2 + c0 ^ 2 * t ^ 2) ∧
    (∀ κ : ℝ,
      let Dstar := π / 2
      let M := (1 + 4 * κ * sin (Dstar / 2) ^ 2) / (2 * cos (Dstar / 2)) + κ / cos (Dstar / 2) ^ 2
      let A1 := Dstar / sin Dstar
      let A2 := (sin Dstar - Dstar * cos Dstar) / sin Dstar ^ 3
      A1 * M + A2 = (π / 2) * ((1 + 2 * κ) / Real.sqrt 2 + 2 * κ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s r0 r1 m φ hs0 hs1 hm hr0 hr1 hcos
    have h1 : (1 - s) ^ 2 * m ^ 2 ≤ (1 - s) ^ 2 * r0 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hr0 2) (sq_nonneg _)
    have h2 : s ^ 2 * m ^ 2 ≤ s ^ 2 * r1 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hr1 2) (sq_nonneg _)
    have h3 : 0 ≤ 2 * s * (1 - s) * r0 * r1 * cos φ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs1))
        (hm.le.trans hr0)) (hm.le.trans hr1)) hcos
    have h4 : 1 / 2 ≤ (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg m)]
  · intro D0 _ hD0
    linarith
  · intro t c0
    have hpos : 0 < 1 + c0 ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have hsq : 0 ≤ ((1 + c0 ^ 2) * t - 1) ^ 2 := sq_nonneg _
    nlinarith
  · intro κ
    have hsin4 : sin (π / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]
    have hcos4 : cos (π / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show π / 2 / 2 = π / 4 by ring, cos_pi_div_four]
    dsimp only
    rw [hsin4, hcos4, sin_pi_div_two, cos_pi_div_two]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hM1 : (1 + 4 * κ * (Real.sqrt 2 / 2) ^ 2) / (2 * (Real.sqrt 2 / 2)) =
        (1 + 2 * κ) / Real.sqrt 2 := by
      calc (1 + 4 * κ * (Real.sqrt 2 / 2) ^ 2) / (2 * (Real.sqrt 2 / 2))
          = (1 + κ * (Real.sqrt 2) ^ 2) / Real.sqrt 2 := by ring
        _ = (1 + 2 * κ) / Real.sqrt 2 := by rw [hsq2]; ring
    have hM2 : κ / (Real.sqrt 2 / 2) ^ 2 = 2 * κ := by
      calc κ / (Real.sqrt 2 / 2) ^ 2 = 4 * κ / (Real.sqrt 2) ^ 2 := by ring
        _ = 2 * κ := by rw [hsq2]; ring
    rw [hM1, hM2]
    ring

#print axioms lemma26_concave_one_sub_cos_min_pi
#print axioms prop27_planar_weights
#print axioms prop27_sin_defect
#print axioms prop27_steps2_to_4
#print axioms g1_explicit_constants_check

end G1Audit
