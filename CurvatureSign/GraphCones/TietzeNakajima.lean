module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The Tietze–Nakajima theorem in normed spaces

If a closed subset `S` of a real normed space `E` is locally convex (`∀ x ∈ S, ∃ r > 0,
Convex ℝ (S ∩ Metric.ball x r)`), then any two points of `S` joined by a polygonal chain or a
continuous path in `S` are joined by the straight line segment in `S`.

The proof is completely elementary and requires neither Arzelà–Ascoli nor finite-dimensionality:
1. `convex_segment_slide`: if `segment ℝ P Q ⊆ S` and `segment ℝ Q R ⊆ S`, let `λ_*` be the
   supremum of `λ ∈ [0, 1]` with `segment ℝ P ((1 - λ) • Q + λ • R) ⊆ S`. If `λ_* < 1`, cover
   the compact segment `[P, M]` (`M = (1 - λ_*) • Q + λ_* • R`) by a uniform convexity radius
   `η > 0`, and step a finite fan of triangles inward from `M` to `P` inside `η`-balls, halving
   the slope at each step to reach a strictly larger `λ' > λ_*`.
2. `segment_subset_of_chain`: immediate induction on the number of polygonal edges.
3. `segment_subset_of_continuous_path`: Lebesgue-number subdivision of any continuous path
   `c : [0, 1] → S` into a polygonal chain in `S`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Filter Topology Metric

section TietzeNakajima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S ⊆ E` is locally convex if every point of `S` has an open ball whose intersection
with `S` is convex. -/
def IsLocallyConvex (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ r > 0, Convex ℝ (S ∩ Metric.ball x r)

/-- Compact-segment uniform convexity radius: if `S` is locally convex and contains `segment ℝ P M`,
then there is a single `η > 0` such that `S ∩ Metric.ball x η` is convex for every `x ∈ segment ℝ P M`. -/
private theorem exists_uniform_convex_radius {S : Set E} (hloc : IsLocallyConvex S)
    {P M : E} (hPM : segment ℝ P M ⊆ S) :
    ∃ η > 0, ∀ x ∈ segment ℝ P M, Convex ℝ (S ∩ Metric.ball x η) := by
  have hcomp : IsCompact (segment ℝ P M) := by
    have heq : segment ℝ P M = (fun t : ℝ ↦ (1 - t) • P + t • M) '' Icc 0 1 := by
      ext z; constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        exact ⟨b, ⟨hb, by linarith only [ha, hab]⟩, by dsimp only; rw [show 1 - b = a by linarith only [hab]]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  have hcov : ∀ x ∈ segment ℝ P M, ∃ r > 0, Convex ℝ (S ∩ Metric.ball x r) :=
    fun x hx ↦ hloc x (hPM hx)
  choose r hr_pos hr_conv using hcov
  have hopen_cov : segment ℝ P M ⊆ ⋃ x : segment ℝ P M, Metric.ball x.1 (r x.1 x.2 / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : segment ℝ P M ↦ Metric.ball x.1 (r x.1 x.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hopen_cov
  have hne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hP : P ∈ segment ℝ P M := left_mem_segment ℝ P M
    have := ht hP
    simp [hemp] at this
  set η := t.inf' hne (fun x ↦ r x.1 x.2 / 2)
  have hη : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro x _; exact half_pos (hr_pos x.1 x.2)
  refine ⟨η, hη, fun x hx ↦ ?_⟩
  obtain ⟨y, hy_t, hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hη_le : η ≤ r y.1 y.2 / 2 := Finset.inf'_le _ hy_t
  have hsub : Metric.ball x η ⊆ Metric.ball y.1 (r y.1 y.2) := by
    intro z hz
    rw [Metric.mem_ball] at hz hxy ⊢
    calc dist z y.1 ≤ dist z x + dist x y.1 := dist_triangle z x y.1
      _ < η + r y.1 y.2 / 2 := add_lt_add hz hxy
      _ ≤ r y.1 y.2 := by linarith only [hη_le]
  -- `S ∩ ball x η = (S ∩ ball y r_y) ∩ ball x η`, intersection of two convex sets!
  have heq : S ∩ Metric.ball x η = (S ∩ Metric.ball y.1 (r y.1 y.2)) ∩ Metric.ball x η := by
    ext z; constructor
    · rintro ⟨hzS, hzB⟩; exact ⟨⟨hzS, hsub hzB⟩, hzB⟩
    · rintro ⟨⟨hzS, _⟩, hzB⟩; exact ⟨hzS, hzB⟩
  rw [heq]
  exact (hr_conv y.1 y.2).inter (convex_ball x η)

/-- **Triangle-sliding lemma (core of Tietze–Nakajima):**
If `S` is closed and locally convex and contains both `segment ℝ P Q` and `segment ℝ Q R`,
then `S` contains `segment ℝ P R`. -/
theorem convex_segment_slide {S : Set E} (hclosed : IsClosed S) (hloc : IsLocallyConvex S)
    {P Q R : E} (hPQ : segment ℝ P Q ⊆ S) (hQR : segment ℝ Q R ⊆ S) :
    segment ℝ P R ⊆ S := by
  let q : ℝ → E := fun lam ↦ (1 - lam) • Q + lam • R
  let J : Set ℝ := {lam ∈ Icc (0 : ℝ) 1 | segment ℝ P (q lam) ⊆ S}
  have h0J : (0 : ℝ) ∈ J := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [q] using hPQ
  have hJ_bdd : BddAbove J := ⟨1, fun _ hx ↦ hx.1.2⟩
  have hJ_closed : IsClosed J := by
    have heq : J = Icc (0 : ℝ) 1 ∩ ⋂ s : Icc (0 : ℝ) 1,
        (fun lam : ℝ ↦ (1 - s.1) • P + s.1 • q lam) ⁻¹' S := by
      ext lam
      simp only [J, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      constructor
      · rintro ⟨hlam, hseg⟩
        refine ⟨hlam, fun s ↦ hseg ?_⟩
        exact ⟨1 - s.1, s.1, sub_nonneg.mpr s.2.2, s.2.1, sub_add_cancel _ _, rfl⟩
      · rintro ⟨hlam, hall⟩
        refine ⟨hlam, fun z hz ↦ ?_⟩
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have ha_eq : a = 1 - b := by linarith only [hab]
        rw [ha_eq]
        exact hall ⟨b, hb, by linarith only [ha, hab]⟩
    rw [heq]
    refine isClosed_Icc.inter (isClosed_iInter fun s ↦ hclosed.preimage ?_)
    unfold q; fun_prop
  set lam_star := sSup J
  have hstar_mem : lam_star ∈ J := hJ_closed.csSup_mem ⟨0, h0J⟩ hJ_bdd
  have hstar_le : lam_star ≤ 1 := hstar_mem.1.2
  have hstar_eq : lam_star = 1 := by
    by_contra hne
    have hlt1 : lam_star < 1 := lt_of_le_of_ne hstar_le hne
    set M := q lam_star
    have hPM : segment ℝ P M ⊆ S := hstar_mem.2
    have hMR : segment ℝ M R ⊆ S := by
      intro z hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      apply hQR
      refine ⟨a * (1 - lam_star), a * lam_star + b,
        mul_nonneg ha (sub_nonneg.mpr hstar_le),
        add_nonneg (mul_nonneg ha hstar_mem.1.1) hb, by nlinarith only [hab], ?_⟩
      simp only [M, q, smul_add, smul_smul, add_smul, add_assoc]
    -- Degenerate cases `P = M` or `M = R` immediately give `1 ∈ J`
    by_cases hPM_eq : M = P
    · have h1J : (1 : ℝ) ∈ J := by
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        simpa [q, ← hPM_eq] using hMR
      exact not_lt_of_ge (le_csSup hJ_bdd h1J) hlt1
    by_cases hMR_eq : R = M
    · have h1J : (1 : ℝ) ∈ J := by
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        simpa [q, hMR_eq] using hPM
      exact not_lt_of_ge (le_csSup hJ_bdd h1J) hlt1
    have hL_pos : 0 < ‖M - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPM_eq)
    have hD_pos : 0 < ‖R - M‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hMR_eq)
    obtain ⟨η, hη, hη_conv⟩ := exists_uniform_convex_radius hloc hPM
    set L := ‖M - P‖
    set D := ‖R - M‖
    set Ht := min (1 : ℝ) (η / (2 * D))
    have hHt_pos : 0 < Ht := lt_min one_pos (div_pos hη (by linarith only [hD_pos]))
    have hHt_le1 : Ht ≤ 1 := min_le_left _ _
    set R' := (1 - Ht) • M + Ht • R
    have hR'_mem : R' ∈ S := hMR ⟨1 - Ht, Ht, sub_nonneg.mpr hHt_le1, hHt_pos.le, sub_add_cancel _ _, rfl⟩
    have hR'_sub : R' - M = Ht • (R - M) := by
      simp only [R', sub_smul, smul_sub, one_smul]; abel
    have hR'_norm : ‖R' - M‖ ≤ η / 2 := by
      rw [hR'_sub, norm_smul, Real.norm_of_nonneg hHt_pos.le]
      have h1 : Ht ≤ η / (2 * D) := min_le_right _ _
      have := (le_div_iff₀ (show 0 < 2 * D by linarith only [hD_pos])).mp h1
      linarith only [this]
    set d := min (1 : ℝ) (η / (2 * L))
    have hd_pos : 0 < d := lt_min one_pos (div_pos hη (by linarith only [hL_pos]))
    have hd_le1 : d ≤ 1 := min_le_left _ _
    have hdL : d * L ≤ η / 2 := by
      have h1 : d ≤ η / (2 * L) := min_le_right _ _
      have := (le_div_iff₀ (show 0 < 2 * L by linarith only [hL_pos])).mp h1
      linarith only [this]
    -- Parameterize the 2D triangle `x(s, y) = P + s • (M - P) + y • (R' - M)`
    let x : ℝ → ℝ → E := fun s y ↦ P + s • (M - P) + y • (R' - M)
    have hx_base : ∀ s ∈ Icc (0 : ℝ) 1, x s 0 ∈ S := by
      intro s hs
      have heq : x s 0 = (1 - s) • P + s • M := by
        simp only [x, zero_smul, sub_smul, smul_sub, one_smul]; abel
      rw [heq]
      exact hPM ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel _ _, rfl⟩
    have hx_base_seg : ∀ s ∈ Icc (0 : ℝ) 1, x s 0 ∈ segment ℝ P M := by
      intro s hs
      have heq : x s 0 = (1 - s) • P + s • M := by
        simp only [x, zero_smul, sub_smul, smul_sub, one_smul]; abel
      rw [heq]
      exact ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel _ _, rfl⟩
    have hx_top0 : x 1 1 ∈ S := by
      have heq : x 1 1 = R' := by simp only [x, one_smul]; abel
      rwa [heq]
    -- Local triangle step inside `S ∩ Metric.ball (x s₀ 0) η`:
    have hstep : ∀ {s₀ y₀ : ℝ}, s₀ ∈ Icc (0 : ℝ) 1 → 0 < s₀ → y₀ ∈ Icc (0 : ℝ) 1 →
        x s₀ y₀ ∈ S →
        ∀ s ∈ Icc (max 0 (s₀ - d)) s₀,
          ∀ y : ℝ, 0 ≤ y → y * (s₀ - max 0 (s₀ - d)) ≤ (s - max 0 (s₀ - d)) * y₀ →
            x s y ∈ S := by
      intro s₀ y₀ hs₀ hs₀_pos hy₀ hx_in s hs y hy_nn hy_le
      set s_lo := max 0 (s₀ - d)
      have hspan_pos : 0 < s₀ - s_lo := by
        have : s_lo < s₀ := max_lt hs₀_pos (by linarith only [hd_pos])
        linarith only [this]
      have hs_lo_mem : s_lo ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith only [hs₀.2, hd_pos])⟩
      -- All 3 triangle vertices `x s_lo 0`, `x s₀ 0`, `x s₀ y₀` lie in `S ∩ Metric.ball (x s₀ 0) η`!
      have hv1 : x s₀ 0 ∈ S ∩ Metric.ball (x s₀ 0) η := ⟨hx_base s₀ hs₀, Metric.mem_ball_self hη⟩
      have hv2 : x s_lo 0 ∈ S ∩ Metric.ball (x s₀ 0) η := by
        refine ⟨hx_base s_lo hs_lo_mem, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : x s_lo 0 - x s₀ 0 = (s_lo - s₀) • (M - P) := by
          simp only [x, zero_smul, add_zero, sub_smul]; abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hspan_pos]), neg_sub]
        have hdiff_le : s₀ - s_lo ≤ d := by
          have : s₀ - d ≤ s_lo := le_max_right _ _
          linarith only [this]
        have hmul : (s₀ - s_lo) * L ≤ d * L := mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _)
        linarith only [hmul, hdL, hη]
      have hv3 : x s₀ y₀ ∈ S ∩ Metric.ball (x s₀ 0) η := by
        refine ⟨hx_in, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : x s₀ y₀ - x s₀ 0 = y₀ • (R' - M) := by
          simp only [x, zero_smul, add_zero]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg hy₀.1]
        have hmul : y₀ * ‖R' - M‖ ≤ 1 * (η / 2) :=
          mul_le_mul hy₀.2 hR'_norm (norm_nonneg _) zero_le_one
        linarith only [hmul, hη]
      have hconv_ball := hη_conv (x s₀ 0) (hx_base_seg s₀ hs₀)
      by_cases hy0_zero : y₀ = 0
      · have hy_zero : y = 0 := by
          rw [hy0_zero, mul_zero] at hy_le
          have : y ≤ 0 := nonpos_of_mul_nonpos_left hy_le hspan_pos
          linarith only [hy_nn, this]
        rw [hy_zero]
        exact hx_base s ⟨le_trans (le_max_left _ _) hs.1, hs.2.trans hs₀.2⟩
      · have hy0_pos : 0 < y₀ := lt_of_le_of_ne hy₀.1 (Ne.symm hy0_zero)
        set a := (s₀ - s) / (s₀ - s_lo)
        set c := y / y₀
        set b := 1 - a - c
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs.2) hspan_pos.le
        have hc : 0 ≤ c := div_nonneg hy_nn hy0_pos.le
        have ha_le1 : a ≤ 1 := (div_le_one hspan_pos).mpr (by linarith only [hs.1])
        have hb : 0 ≤ b := by
          have h1ma : 1 - a = (s - s_lo) / (s₀ - s_lo) := by
            simp only [a]; field_simp [hspan_pos.ne']; ring
          have hc_le : c ≤ (s - s_lo) / (s₀ - s_lo) := by
            rw [div_le_div_iff₀ hy0_pos hspan_pos]
            exact hy_le
          linarith only [h1ma, hc_le]
        -- Combine `a • hv2 + b • hv1 + c • hv3` in two convex steps:
        by_cases h1ma_zero : b + c = 0
        · have hb0 : b = 0 := by linarith only [hb, hc, h1ma_zero]
          have hc0 : c = 0 := by linarith only [hb, hc, h1ma_zero]
          have ha1 : a = 1 := by linarith only [hb0, hc0]
          have hs_eq : s = s_lo := by
            have := (div_eq_one_iff_eq hspan_pos.ne').mp ha1
            linarith only [this]
          have hy_eq : y = 0 := by
            have := (div_eq_zero_iff.mp hc0).resolve_right hy0_pos.ne'
            exact this
          rw [hs_eq, hy_eq]; exact hv2.1
        · have hbc_pos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm h1ma_zero)
          have hw_in : (b / (b + c)) • x s₀ 0 + (c / (b + c)) • x s₀ y₀ ∈ S ∩ Metric.ball (x s₀ 0) η :=
            hconv_ball hv1 hv3 (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
              (by rw [← add_div, div_self hbc_pos.ne'])
          have hcomb_in : a • x s_lo 0 + (b + c) • ((b / (b + c)) • x s₀ 0 + (c / (b + c)) • x s₀ y₀) ∈
              S ∩ Metric.ball (x s₀ 0) η :=
            hconv_ball hv2 hw_in ha hbc_pos.le (by ring)
          have hcomb_eq : a • x s_lo 0 + (b + c) • ((b / (b + c)) • x s₀ 0 + (c / (b + c)) • x s₀ y₀) =
              x s y := by
            rw [smul_add (b + c), smul_smul, smul_smul, mul_div_cancel₀ _ hbc_pos.ne',
              mul_div_cancel₀ _ hbc_pos.ne']
            have hcoeff_P : a + b + c = 1 := by ring
            have hcoeff_s : a * s_lo + (b + c) * s₀ = s := by
              have hbc_eq : b + c = 1 - a := by ring
              rw [hbc_eq]
              simp only [a]; field_simp [hspan_pos.ne']; ring
            have hcoeff_y : c * y₀ = y := div_mul_cancel₀ y hy0_pos.ne'
            simp only [x, zero_smul, add_zero, smul_add, smul_smul]
            have h1 : a • P + (b • P + c • P) = P := by
              rw [← add_smul, ← add_smul, show a + (b + c) = 1 by ring, one_smul]
            have h2 : (a * s_lo) • (M - P) + ((b * s₀) • (M - P) + (c * s₀) • (M - P)) =
                s • (M - P) := by
              rw [← add_smul, ← add_smul, show a * s_lo + (b * s₀ + c * s₀) = a * s_lo + (b + c) * s₀ by ring,
                hcoeff_s]
            calc a • P + (a * s_lo) • (M - P) + (b • P + (b * s₀) • (M - P) +
                    (c • P + (c * s₀) • (M - P) + (c * y₀) • (R' - M)))
                = (a • P + (b • P + c • P)) +
                  ((a * s_lo) • (M - P) + ((b * s₀) • (M - P) + (c * s₀) • (M - P))) +
                  (c * y₀) • (R' - M) := by abel
              _ = P + s • (M - P) + y • (R' - M) := by rw [h1, h2, hcoeff_y]
          rw [← hcomb_eq]; exact hcomb_in.1
    -- Define the finite step sequence `s_j = 1 - j * (d / 2)`
    let sj : ℕ → ℝ := fun j ↦ 1 - (j : ℝ) * (d / 2)
    have hsj_in : ∀ j : ℕ, d / 2 ≤ sj j → x (sj j) ((1 / 2 : ℝ) ^ j) ∈ S := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa [sj] using hx_top0
      | succ j ih =>
        intro hsj1
        have hsj_ge : d ≤ sj j := by
          simp only [sj, Nat.cast_add, Nat.cast_one] at hsj1 ⊢; linarith only [hsj1]
        have hsj_mem : sj j ∈ Icc (0 : ℝ) 1 := by
          refine ⟨by linarith only [hsj_ge, hd_pos], ?_⟩
          simp only [sj]
          have : 0 ≤ (j : ℝ) * (d / 2) := mul_nonneg (Nat.cast_nonneg j) (by linarith only [hd_pos])
          linarith only [this]
        have hstep_j := hstep hsj_mem (by linarith only [hsj_ge, hd_pos])
          ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ (ih (by linarith only [hsj_ge, hd_pos]))
        have hmax_eq : max (0 : ℝ) (sj j - d) = sj j - d := max_eq_right (by linarith only [hsj_ge])
        have hsj1_eq : sj (j + 1) = sj j - d / 2 := by
          simp only [sj, Nat.cast_add, Nat.cast_one]; ring
        have hmem_s : sj (j + 1) ∈ Icc (max (0 : ℝ) (sj j - d)) (sj j) := by
          rw [hmax_eq, hsj1_eq]; exact ⟨by linarith only [hd_pos], by linarith only [hd_pos]⟩
        have hpow_le : (1 / 2 : ℝ) ^ (j + 1) * (sj j - max (0 : ℝ) (sj j - d)) ≤
            (sj (j + 1) - max (0 : ℝ) (sj j - d)) * (1 / 2 : ℝ) ^ j := by
          rw [hmax_eq, hsj1_eq, pow_succ]
          nlinarith only [hd_pos, pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) j]
        exact hstep_j (sj (j + 1)) hmem_s ((1 / 2 : ℝ) ^ (j + 1)) (by positivity) hpow_le
    -- Choose `K : ℕ` so that `d / 2 < sj K ≤ d` (or `K = 0` when `d = 1`)
    have hex_K : ∃ K : ℕ, d / 2 ≤ sj K ∧ sj K ≤ d := by
      have harch : ∃ N : ℕ, sj N ≤ d := by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / d)
        refine ⟨N, ?_⟩
        have h1 : 2 < (N : ℝ) * d := (div_lt_iff₀ hd_pos).mp hN
        simp only [sj]; linarith only [h1, hd_pos]
      classical
      let K := Nat.find harch
      have hK_le : sj K ≤ d := Nat.find_spec harch
      refine ⟨K, ?_, hK_le⟩
      by_cases hK0 : K = 0
      · rw [hK0]; simp only [sj, Nat.cast_zero, zero_mul, sub_zero]; linarith only [hd_le1]
      · have hprev : ¬(sj (K - 1) ≤ d) := Nat.find_min harch (Nat.sub_lt (Nat.pos_of_ne_zero hK0) one_pos)
        push Not at hprev
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK0), Nat.cast_one]
        simp only [sj, hcast] at hprev ⊢
        linarith only [hprev]
    obtain ⟨K, hK_ge, hK_le⟩ := hex_K
    set h := (1 / 2 : ℝ) ^ (K + 1)
    have hh_pos : 0 < h := by positivity
    have hh_le1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    -- Show `x s (s * h) ∈ S` for every `s ∈ [0, 1]`!
    have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, x s (s * h) ∈ S := by
      intro s hs
      by_cases hsK : s ≤ sj K
      · -- Final triangle `[0, sj K]`
        have hsK_mem : sj K ∈ Icc (0 : ℝ) 1 := by
          refine ⟨by linarith only [hK_ge, hd_pos], ?_⟩
          simp only [sj]
          have : 0 ≤ (K : ℝ) * (d / 2) := mul_nonneg (Nat.cast_nonneg K) (by linarith only [hd_pos])
          linarith only [this]
        have hmax0 : max (0 : ℝ) (sj K - d) = 0 := max_eq_left (by linarith only [hK_le])
        have hstep_K := hstep hsK_mem (by linarith only [hK_ge, hd_pos])
          ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ (hsj_in K hK_ge)
        refine hstep_K s (by rw [hmax0]; exact ⟨hs.1, hsK⟩) (s * h) (mul_nonneg hs.1 hh_pos.le) ?_
        rw [hmax0, sub_zero, sub_zero]
        have h_le : h * sj K ≤ (1 / 2 : ℝ) ^ K := by
          have : h ≤ (1 / 2 : ℝ) ^ K := by simp only [h, pow_succ]; nlinarith only [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) K]
          nlinarith only [this, hsK_mem.2, hh_pos]
        calc s * h * sj K = s * (h * sj K) := by ring
          _ ≤ s * (1 / 2 : ℝ) ^ K := mul_le_mul_of_nonneg_left h_le hs.1
      · -- `sj K < s ≤ 1`: find `j < K` with `sj (j + 1) ≤ s ≤ sj j`!
        push Not at hsK
        have hj_ex : ∃ j : ℕ, j < K ∧ sj (j + 1) ≤ s ∧ s ≤ sj j := by
          have hex : ∃ m : ℕ, sj (m + 1) ≤ s := ⟨K - 1, by
            have hK_pos : 0 < K := by
              by_contra h0
              have hK0 : K = 0 := by omega
              rw [hK0] at hsK; simp only [sj, Nat.cast_zero, zero_mul, sub_zero] at hsK
              linarith only [hs.2, hsK]
            rw [Nat.sub_add_cancel hK_pos]; exact hsK.le⟩
          classical
          let j := Nat.find hex
          have hj_le : sj (j + 1) ≤ s := Nat.find_spec hex
          have hj_lt : j < K := by
            have hK_pos : 0 < K := by
              by_contra h0
              have hK0 : K = 0 := by omega
              rw [hK0] at hsK; simp only [sj, Nat.cast_zero, zero_mul, sub_zero] at hsK
              linarith only [hs.2, hsK]
            have hmin := Nat.find_min' hex (m := K - 1) (by rw [Nat.sub_add_cancel hK_pos]; exact hsK.le)
            omega
          refine ⟨j, hj_lt, hj_le, ?_⟩
          by_cases hj0 : j = 0
          · rw [hj0]; simp only [sj, Nat.cast_zero, zero_mul, sub_zero]; exact hs.2
          · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
            push Not at hmin
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)] at hmin
            exact hmin.le
        obtain ⟨j, hj_lt, hs_lo_j, hs_hi_j⟩ := hj_ex
        have hsj_ge : d ≤ sj j := by
          have hj1 : j + 1 ≤ K := hj_lt
          have hcast : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj1
          simp only [sj] at hK_ge ⊢
          nlinarith only [hcast, hK_ge, hd_pos]
        have hsj_mem : sj j ∈ Icc (0 : ℝ) 1 := by
          refine ⟨by linarith only [hsj_ge, hd_pos], ?_⟩
          simp only [sj]
          have : 0 ≤ (j : ℝ) * (d / 2) := mul_nonneg (Nat.cast_nonneg j) (by linarith only [hd_pos])
          linarith only [this]
        have hmax_eq : max (0 : ℝ) (sj j - d) = sj j - d := max_eq_right (by linarith only [hsj_ge])
        have hsj1_eq : sj (j + 1) = sj j - d / 2 := by
          simp only [sj, Nat.cast_add, Nat.cast_one]; ring
        have hstep_j := hstep hsj_mem (by linarith only [hsj_ge, hd_pos])
          ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ (hsj_in j (by linarith only [hsj_ge, hd_pos]))
        refine hstep_j s (by rw [hmax_eq]; exact ⟨by linarith only [hs_lo_j, hsj1_eq, hd_pos], hs_hi_j⟩)
          (s * h) (mul_nonneg hs.1 hh_pos.le) ?_
        rw [hmax_eq]
        have hh_pow : h ≤ (1 / 2 : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hsh_le : s * h ≤ (1 / 2 : ℝ) ^ (j + 1) :=
          (mul_le_of_le_one_left hh_pos.le hs.2).trans hh_pow
        have hgap : d / 2 ≤ s - (sj j - d) := by linarith only [hs_lo_j, hsj1_eq]
        have hspan : sj j - (sj j - d) = d := by ring
        rw [hspan]
        calc s * h * d ≤ (1 / 2 : ℝ) ^ (j + 1) * d := mul_le_mul_of_nonneg_right hsh_le hd_pos.le
          _ = (d / 2) * (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring
          _ ≤ (s - (sj j - d)) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
    -- Therefore `lam' = lam_star + h * Ht * (1 - lam_star) ∈ J` with `lam' > lam_star`!
    set lam' := lam_star + h * Ht * (1 - lam_star)
    have hlam'_gt : lam_star < lam' := by
      have : 0 < h * Ht * (1 - lam_star) := mul_pos (mul_pos hh_pos hHt_pos) (sub_pos.mpr hlt1)
      linarith only [this]
    have hlam'_le1 : lam' ≤ 1 := by
      have hmul : h * Ht ≤ 1 := by
        calc h * Ht ≤ 1 * 1 := mul_le_mul hh_le1 hHt_le1 hHt_pos.le zero_le_one
          _ = 1 := one_mul 1
      nlinarith only [hmul, hlt1]
    have hlam'_in : lam' ∈ J := by
      refine ⟨⟨by linarith only [hstar_mem.1.1, hlam'_gt], hlam'_le1⟩, fun z hz ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have ha_eq : a = 1 - b := by linarith only [hab]
      rw [ha_eq]
      have hpt : (1 - b) • P + b • q lam' = x b (b * h) := by
        have hq_eq : q lam' = M + h • (R' - M) := by
          have h1 : R' - M = Ht • (R - M) := hR'_sub
          have h2 : R - M = (1 - lam_star) • (R - Q) := by
            simp only [M, q, sub_smul, smul_sub, one_smul]; abel
          rw [h1, h2, smul_smul, smul_smul]
          simp only [M, q, lam', sub_smul, smul_sub, add_smul, one_smul]
          module
        rw [hq_eq]
        simp only [x, smul_add, smul_smul, sub_smul, smul_sub, one_smul]
        abel
      rw [hpt]
      exact hdiag b ⟨hb, by linarith only [ha, hab]⟩
    exact not_lt_of_ge (le_csSup hJ_bdd hlam'_in) hlam'_gt
  have h1 := hstar_mem.2
  rw [hstar_eq] at h1
  simpa [q] using h1

/-- **Polygonal-chain Tietze–Nakajima:**
If `S` is closed and locally convex and contains each edge of a finite polygonal chain
`P 0, P 1, ..., P n`, then `S` contains `segment ℝ (P 0) (P (Fin.last n))`. -/
theorem segment_subset_of_chain {S : Set E} (hclosed : IsClosed S) (hloc : IsLocallyConvex S)
    {n : ℕ} (P : Fin (n + 1) → E) (h0 : P 0 ∈ S)
    (hedges : ∀ i : Fin n, segment ℝ (P i.castSucc) (P i.succ) ⊆ S) :
    segment ℝ (P 0) (P (Fin.last n)) ⊆ S := by
  induction n with
  | zero =>
    intro z hz
    rw [Fin.last_zero, segment_same, mem_singleton_iff] at hz
    exact hz ▸ h0
  | succ n ih =>
    have hprev := ih (fun i ↦ P i.castSucc) h0 (fun i ↦ hedges i.castSucc)
    have hlast := hedges (Fin.last n)
    exact convex_segment_slide hclosed hloc hprev hlast

/-- **Continuous-path Tietze–Nakajima theorem:**
In any real normed space `E`, if `S` is closed and locally convex and `c : [0, 1] → S` is
continuous, then `segment ℝ (c 0) (c 1) ⊆ S`. -/
theorem segment_subset_of_continuous_path {S : Set E} (hclosed : IsClosed S)
    (hloc : IsLocallyConvex S) {c : ℝ → E}
    (hcont : ContinuousOn c (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) :
    segment ℝ (c 0) (c 1) ⊆ S := by
  -- Cover `Icc 0 1` by open balls where `c` maps into convex balls of `S`
  have hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, Convex ℝ (S ∩ Metric.ball (c t) r) :=
    fun t ht ↦ hloc (c t) (hmem t ht)
  choose r hr_pos hr_conv using hcov
  have hopen : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), ∃ δ > 0,
      ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ → c s ∈ Metric.ball (c t) (r t ht) := by
    intro t ht
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) (r t ht) (hr_pos t ht)
    exact ⟨δ, hδ, fun s hs hst ↦ by
      rw [Metric.mem_ball]; exact hmap hs (by simpa only [Real.dist_eq] using hst)⟩
  choose δ hδ_pos hδ_map using hopen
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 ↦ Metric.ball t.1 (δ t.1 t.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hδ_pos t ht))⟩)
  have hne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF ⟨le_rfl, zero_le_one⟩; simp [hemp] at this
  set η := F.inf' hne (fun t ↦ δ t.1 t.2 / 2)
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr (fun t _ ↦ half_pos (hδ_pos t.1 t.2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN; exact not_lt_of_ge (div_nonneg zero_le_one hη.le) hN
  have hstep_lt : 1 / (N : ℝ) < η := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    ((div_lt_iff₀ hη).mp hN |> fun h ↦ by linarith only [h])
  let P : Fin (N + 1) → E := fun i ↦ c ((i.val : ℝ) / N)
  have hedges : ∀ i : Fin N, segment ℝ (P i.castSucc) (P i.succ) ⊆ S := by
    intro i
    have hi0 : ((i.val : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast i.isLt.le)⟩
    have hi1 : (((i.val + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
    obtain ⟨t, htF, hti⟩ := mem_iUnion₂.mp (hF hi0)
    have hη_le : η ≤ δ t.1 t.2 / 2 := Finset.inf'_le _ htF
    rw [Metric.mem_ball, Real.dist_eq] at hti
    have hclose0 : |(i.val : ℝ) / N - t.1| < δ t.1 t.2 :=
      hti.trans (by linarith only [hδ_pos t.1 t.2])
    have hclose1 : |((i.val + 1 : ℕ) : ℝ) / N - t.1| < δ t.1 t.2 := by
      have hdiff : ((i.val + 1 : ℕ) : ℝ) / N - t.1 = ((i.val : ℝ) / N - t.1) + 1 / N := by
        rw [Nat.cast_add, Nat.cast_one, add_div]; ring
      rw [hdiff]
      calc |((i.val : ℝ) / N - t.1) + 1 / N|
          ≤ |(i.val : ℝ) / N - t.1| + |1 / (N : ℝ)| := abs_add_le _ _
        _ < δ t.1 t.2 / 2 + η := add_lt_add hti (by rwa [abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr hN_pos))])
        _ ≤ δ t.1 t.2 := by linarith only [hη_le]
    have hp0 : P i.castSucc ∈ S ∩ Metric.ball (c t.1) (r t.1 t.2) :=
      ⟨hmem _ hi0, hδ_map t.1 t.2 _ hi0 hclose0⟩
    have hp1 : P i.succ ∈ S ∩ Metric.ball (c t.1) (r t.1 t.2) :=
      ⟨hmem _ hi1, hδ_map t.1 t.2 _ hi1 hclose1⟩
    exact ((hr_conv t.1 t.2).segment_subset hp0 hp1).trans inter_subset_left
  have hres := segment_subset_of_chain hclosed hloc P
    (by simpa [P, zero_div] using hmem 0 ⟨le_rfl, zero_le_one⟩) hedges
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  simpa [P, zero_div, div_self hN_ne] using hres

end TietzeNakajima

end CurvatureSign.GraphCone
