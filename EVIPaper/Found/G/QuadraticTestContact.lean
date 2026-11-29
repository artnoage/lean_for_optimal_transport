module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.QuadraticTestMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! codex. The strict contact estimate for a symmetric quadratic potential, Appendix B. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Real Set Metric

private theorem logCos_support {r t : ℝ} (hr : r ∈ Ioo (-(π / 2)) (π / 2))
    (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    log (cos t) + t ^ 2 / 2 ≤ log (cos r) + r ^ 2 / 2 + (r - tan r) * (t - r) := by
  let S := Ioo (-(π / 2)) (π / 2)
  let f := fun z : ℝ ↦ log (cos z) + z ^ 2 / 2
  let p := fun z : ℝ ↦ z - tan z
  have df (z : ℝ) (hz : z ∈ S) : HasDerivAt f (p z) z := by
    have hc : 0 < cos z := cos_pos_of_mem_Ioo hz
    convert ((hasDerivAt_cos z).log hc.ne').add (((hasDerivAt_id z).pow 2).div_const 2) using 1
    · rfl
    · dsimp [p]
      rw [tan_eq_sin_div_cos]
      ring
  have dp (z : ℝ) (hz : z ∈ S) : HasDerivAt p (1 - 1 / cos z ^ 2) z :=
    (hasDerivAt_id z).sub (hasDerivAt_tan (cos_pos_of_mem_Ioo hz).ne')
  have hp : AntitoneOn p S := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun z hz ↦ (dp z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (dp z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hc := cos_pos_of_mem_Ioo (interior_subset hz)
    rw [(dp z (interior_subset hz)).deriv]
    exact sub_nonpos.2 ((one_le_div (sq_pos_of_pos hc)).2
      (by nlinarith [cos_le_one z, neg_one_le_cos z]))
  have hconc : ConcaveOn ℝ S f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _)
      (fun z hz ↦ (df z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (df z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz y hy hzy
    rw [(df z (interior_subset hz)).deriv, (df y (interior_subset hy)).deriv]
    exact hp (interior_subset hz) (interior_subset hy) hzy
  change f t ≤ f r + p r * (t - r)
  rcases lt_trichotomy r t with h | rfl | h
  · have hs := hconc.slope_le_of_hasDerivAt hr ht h (df r hr)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hconc.le_slope_of_hasDerivAt ht hr h (df r hr)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At the displacement `radialArctan a` the negative gradient of log-cos is exactly `a`. -/
theorem logCos_radialArctan_support (a u : V) (hu : ‖u‖ < π / 2) :
    log (cos ‖u‖) ≤ log (cos ‖radialArctan a‖) -
      inner ℝ a (u - radialArctan a) - ‖u - radialArctan a‖ ^ 2 / 2 := by
  let b := radialArctan a
  have hb : ‖b‖ < π / 2 := norm_radialArctan_lt _
  have h := logCos_support ⟨by linarith [norm_nonneg b, Real.pi_pos], hb⟩
    ⟨by linarith [norm_nonneg u, Real.pi_pos], hu⟩
  have ht : tan ‖b‖ = ‖a‖ := by simp [b]
  rw [ht] at h
  by_cases ha : a = 0
  · subst a
    simp [b] at h ⊢
    linarith
  have hbpos : 0 < ‖b‖ := by simpa [b] using Real.arctan_pos.mpr (norm_pos_iff.mpr ha)
  let k := ‖a‖ / ‖b‖
  have hk : 1 ≤ k := (one_le_div hbpos).2 (by simpa [b] using arctan_le_self (norm_nonneg a))
  have hkr : k * ‖b‖ = ‖a‖ := div_mul_cancel₀ _ hbpos.ne'
  have haeq : a = k • b := by
    have e := radialTan_radialArctan a
    change (tan ‖b‖ / ‖b‖) • b = a at e
    rwa [eq_comm, ht] at e
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm b u) (sub_nonneg.mpr hk)
  change log (cos ‖u‖) ≤ log (cos ‖b‖) - inner ℝ a (u - b) - ‖u - b‖ ^ 2 / 2
  rw [inner_sub_right, show inner ℝ a u = k * inner ℝ b u by
    conv_lhs => rw [haeq, real_inner_smul_left],
    show inner ℝ a b = k * ‖b‖ ^ 2 by
      calc inner ℝ a b = inner ℝ (k • b) b := congrArg (fun z ↦ inner ℝ z b) haeq
           _ = k * ‖b‖ ^ 2 := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq],
    norm_sub_sq_real, real_inner_comm u b]
  rw [← hkr] at h
  rw [real_inner_comm u b] at hcs
  nlinarith only [h, hcs]

/-- Strict quadratic contact with the whole terminal ball, including its boundary. -/
theorem strict_contact (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric)
    (hM : ‖M‖ ≤ 1 / 4) {r : ℝ} (hrπ : 9 * r < 2 * π) (v z : V)
    (hv : ‖v‖ ≤ r) (hz : ‖z‖ ≤ r) :
    let x := v - radialArctan (M v)
    dist x z < π / 2 ∧
      inner ℝ (M z) z / 2 + log (cos (dist x z)) ≤
        inner ℝ (M v) v / 2 + log (cos (dist x v)) - (3 / 8 : ℝ) * ‖z - v‖ ^ 2 := by
  intro x
  have hr : 0 ≤ r := (norm_nonneg _).trans hv
  have hdisp : dist x v = ‖radialArctan (M v)‖ := by
    rw [dist_comm, dist_eq_norm, show v - x = radialArctan (M v) by dsimp [x]; abel]
  have hrdisp : dist x v ≤ 1 / 4 * r := by
    rw [hdisp, norm_radialArctan]
    calc arctan ‖M v‖ ≤ ‖M v‖ := arctan_le_self (norm_nonneg _)
      _ ≤ ‖M‖ * ‖v‖ := M.le_opNorm _
      _ ≤ _ := mul_le_mul hM hv (norm_nonneg _) (by norm_num)
  have hshort : dist x z < π / 2 := by
    have hd : dist v z ≤ r + r := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add hv hz)
    linarith [dist_triangle x v z]
  refine ⟨hshort, ?_⟩
  have h := logCos_radialArctan_support (M v) (z - x)
    (by rwa [← dist_eq_norm, dist_comm])
  rw [show z - x - radialArctan (M v) = z - v by dsimp [x]; abel,
    ← hdisp, ← dist_eq_norm, dist_comm z x] at h
  let d := z - v
  have hq : inner ℝ (M z) z = inner ℝ (M v) v + 2 * inner ℝ (M v) d + inner ℝ (M d) d := by
    calc inner ℝ (M z) z = inner ℝ (M (v + d)) (v + d) := by rw [show v + d = z by dsimp [d]; abel]
         _ = _ := by
           rw [M.map_add, inner_add_left, inner_add_right, inner_add_right,
             show inner ℝ (M d) v = inner ℝ (M v) d from (hsymm d v).trans (real_inner_comm (M v) d)]
           ring
  have hbd : inner ℝ (M d) d ≤ 1 / 4 * ‖d‖ ^ 2 := by
    calc inner ℝ (M d) d ≤ ‖M d‖ * ‖d‖ := real_inner_le_norm _ _
         _ ≤ (1 / 4 * ‖d‖) * ‖d‖ := by
           gcongr
           exact (M.le_opNorm d).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
         _ = _ := by ring
  change inner ℝ (M z) z / 2 + _ ≤ inner ℝ (M v) v / 2 + _ - _ * ‖d‖ ^ 2
  change _ ≤ _ - inner ℝ (M v) d - ‖d‖ ^ 2 / 2 at h
  linarith

/-- The endpoint graph calibrates the squared transport cosine. Equality pairs a point only
with its own source. Both cutoffs are inactive on the two indicated balls. -/
theorem cos_sq_transport_contact (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric)
    (hM : ‖M‖ ≤ 1 / 4) (α : ℝ) (x : V) {r : ℝ} (hrπ : 9 * r < 2 * π)
    (y z : V) (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    let t := transport M α 0 x y
    let a := cos (dist t y) ^ 2 / scale M α (y - x)
    dist t y < π / 2 ∧ dist t z < π / 2 ∧
      cos (dist t z) ^ 2 ≤ a * scale M α (z - x) ∧
      (cos (dist t z) ^ 2 = a * scale M α (z - x) ↔ z = y) := by
  intro t a
  let v := y - x
  let w := z - x
  have his : t - x = v - radialArctan (M v) := by
    dsimp [t, v]; rw [transport_start]; abel
  have e₀ : dist (v - radialArctan (M v)) v = dist t y := by
    rw [← his, dist_sub_right]
  have e₁ : dist (v - radialArctan (M v)) w = dist t z := by
    rw [← his, dist_sub_right]
  have hv : ‖v‖ ≤ r := by simpa [v, mem_closedBall, dist_eq_norm] using hy
  have hw : ‖w‖ ≤ r := by simpa [w, mem_closedBall, dist_eq_norm] using hz
  obtain ⟨hnear, hlog⟩ := strict_contact M hsymm hM hrπ v w hv hw
  rw [e₁] at hnear
  rw [e₁, e₀] at hlog
  have hnear₀ := (strict_contact M hsymm hM hrπ v v hv hv).1
  rw [e₀] at hnear₀
  have hp₀ := cos_pos_of_mem_Ioo (show dist t y ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [dist_nonneg (x := t) (y := y), pi_pos], hnear₀⟩)
  have hp₁ := cos_pos_of_mem_Ioo (show dist t z ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [dist_nonneg (x := t) (y := z), pi_pos], hnear⟩)
  have hab : 0 < a * scale M α w := mul_pos (div_pos (sq_pos_of_pos hp₀) (scale_pos M α v))
    (scale_pos M α w)
  refine ⟨hnear₀, hnear, ?_⟩
  by_cases hzy : z = y
  · subst z
    have eq : cos (dist t y) ^ 2 = a * scale M α (y - x) :=
      (div_mul_cancel₀ _ (scale_pos M α _).ne').symm
    exact ⟨eq.le, iff_of_true eq rfl⟩
  have hvw : w ≠ v := fun h ↦ hzy (sub_left_inj.mp h)
  have hstrict : cos (dist t z) ^ 2 < a * scale M α w := by
    apply (log_lt_log_iff (sq_pos_of_pos hp₁) hab).1
    rw [log_pow, log_mul (div_pos (sq_pos_of_pos hp₀) (scale_pos M α v)).ne' (scale_pos M α w).ne',
      show log a = log (cos (dist t y) ^ 2) - log (scale M α v) from
        log_div (sq_pos_of_pos hp₀).ne' (scale_pos M α v).ne',
      log_pow]
    simp only [scale, log_exp, Nat.cast_ofNat]
    nlinarith only [hlog, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvw))]
  exact ⟨hstrict.le, iff_of_false hstrict.ne hzy⟩

end EVIPaper.QuadraticTest
