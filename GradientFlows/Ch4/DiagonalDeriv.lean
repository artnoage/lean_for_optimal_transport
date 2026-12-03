module

/- Written by codex. -/

public import GradientFlows.Ch1.MetricDerivative
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The derivative along the diagonal

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Lemma 4.3.4, p. 96.
The two upper derivatives take a backward increment in the first variable and a forward
increment in the second. The time domain can be any open subset of the real line.
-/

@[expose] public section

namespace GradientFlows

open Filter MeasureTheory Set Topology

/-- At almost every point a locally absolutely continuous real function is differentiable. -/
private theorem ae_diff_of_ac_on_compact_intervals {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ∀ a b, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t : ℝ, t ∈ I → DifferentiableAt ℝ f t := by
  have h (q : ℚ × ℚ) : ∀ᵐ t : ℝ, uIcc (q.1 : ℝ) q.2 ⊆ I → t ∈ uIcc (q.1 : ℝ) q.2 →
      DifferentiableAt ℝ f t := by
    by_cases hq : uIcc (q.1 : ℝ) q.2 ⊆ I
    · filter_upwards [(hf _ _ hq).ae_differentiableAt] with t ht _ using ht
    · exact .of_forall fun _ h' ↦ (hq h').elim
  filter_upwards [ae_all_iff.2 h] with t ht hti
  obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hI.mem_nhds hti)
  obtain ⟨p, hlp, hpt⟩ := exists_rat_btwn hlt
  obtain ⟨q, htq, hqr⟩ := exists_rat_btwn htr
  have hpq := uIcc_of_le (hpt.trans htq).le
  apply ht (p, q)
  · exact hpq ▸ (Icc_subset_Ioo hlp hqr).trans hsub
  · exact hpq ▸ ⟨hpt.le, htq.le⟩

/-- Slopes controlled by increments of a differentiable real function are bounded near the base. -/
private theorem bounded_section_slope {I : Set ℝ} {t : ℝ} {f v : ℝ → ℝ}
    (hI : I ∈ 𝓝 t) (hv : DifferentiableAt ℝ v t)
    (h : ∀ s ∈ I, dist (f s) (f t) ≤ dist (v s) (v t)) :
    (𝓝[≠] t).IsBoundedUnder (· ≤ ·) (slope f t) := by
  apply hv.hasDerivAt.tendsto_slope.abs.isBoundedUnder_le.mono_le
  filter_upwards [nhdsWithin_le_nhds hI] with s hs
  refine (le_abs_self _).trans ?_
  simp only [slope_def_field, abs_div]
  exact div_le_div_of_nonneg_right (h s hs) (abs_nonneg _)

/-- Compare diagonal slopes at points sharing an upper bound for the forward section slopes.
For each rational bound and rational right endpoint, only countably many members of the
corresponding set are isolated from the left. -/
private theorem ae_diagonal_slope_bound (d : ℝ → ℝ → ℝ) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (fun x ↦ d x x) t →
      (𝓝[<] t).IsBoundedUnder (· ≤ ·) (slope (fun x ↦ d x t) t) →
      (𝓝[>] t).IsBoundedUnder (· ≤ ·) (slope (d t) t) →
      deriv (fun x ↦ d x x) t ≤ limsup (slope (fun x ↦ d x t) t) (𝓝[<] t) +
        limsup (slope (d t) t) (𝓝[>] t) := by
  let E (q b : ℚ) : Set ℝ := {s | ∀ r ∈ Ioo s (b : ℝ), slope (d s) s r ≤ q}
  have regular (p : ℚ × ℚ) : ∀ᵐ t : ℝ, t ∈ E p.1 p.2 → (𝓝[E p.1 p.2 ∩ Iio t] t).NeBot := by
    filter_upwards [(countable_setOfPred_isolated_left_within (s := E p.1 p.2)).ae_notMem volume]
      with t ht htE
    exact ⟨fun hbot ↦ ht ⟨htE, hbot⟩⟩
  filter_upwards [ae_all_iff.2 regular] with t ht hdiff hfirst hsecond
  let A := limsup (slope (fun x ↦ d x t) t) (𝓝[<] t)
  let B := limsup (slope (d t) t) (𝓝[>] t)
  by_contra! hbad
  obtain ⟨q, hBq, hq⟩ := exists_rat_btwn (show B < deriv (fun x ↦ d x x) t - A by linarith)
  obtain ⟨a, hAa, ha⟩ := exists_between (show A < deriv (fun x ↦ d x x) t - q by linarith)
  have hforward := eventually_lt_of_limsup_lt hBq hsecond
  obtain ⟨r, htr, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hforward
  obtain ⟨b, htb, hbr⟩ := exists_rat_btwn htr
  have htE : t ∈ E q b := fun s hs ↦ (hr ⟨hs.1, hs.2.trans hbr⟩).le
  have : (𝓝[E q b ∩ Iio t] t).NeBot := ht (q, b) htE
  have hle : 𝓝[E q b ∩ Iio t] t ≤ 𝓝[<] t := nhdsWithin_mono _ inter_subset_right
  have hback := (eventually_lt_of_limsup_lt hAa hfirst).filter_mono hle
  have hdiag := (hasDerivAt_iff_tendsto_slope_left_right.1 hdiff.hasDerivAt).1
  have hgt : ∀ᶠ s in 𝓝[E q b ∩ Iio t] t, a + q < slope (fun x ↦ d x x) t s :=
    (hdiag.eventually (Ioi_mem_nhds (show a + q < _ by linarith))).filter_mono hle
  have hmem : ∀ᶠ s in 𝓝[E q b ∩ Iio t] t, s ∈ E q b ∩ Iio t := self_mem_nhdsWithin
  obtain ⟨s, ⟨hsE, hst⟩, hA, hD⟩ := (hmem.and (hback.and hgt)).exists
  have hB := hsE t ⟨hst, htb⟩
  have hsplit : slope (fun x ↦ d x x) t s = slope (fun x ↦ d x t) t s + slope (d s) s t := by
    rw [slope_comm (d s) s t]
    simp only [slope_def_field]
    ring
  linarith

private theorem limsup_backward_quotient (f : ℝ → ℝ) (t : ℝ) :
    limsup (fun h : ℝ ↦ (f t - f (t - h)) / h) (𝓝[>] 0) = limsup (slope f t) (𝓝[<] t) := by
  have heq : (fun h : ℝ ↦ (f t - f (t - h)) / h) = (slope f t) ∘ (t - ·) := by
    funext h
    simp [Function.comp_apply, slope_comm f t (t - h), slope_def_field]
  rw [heq, limsup_comp, map_subLeft_nhdsGT, sub_zero]

private theorem limsup_forward_quotient (f : ℝ → ℝ) (t : ℝ) :
    limsup (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[>] 0) = limsup (slope f t) (𝓝[>] t) := by
  have heq : (fun h : ℝ ↦ (f (t + h) - f t) / h) = (slope f t) ∘ (t + ·) := by
    funext h
    simp [Function.comp_apply, slope_def_field]
  rw [heq, limsup_comp, map_add_left_nhdsGT, add_zero]

section

variable {d : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {I : Set ℝ}
variable (h₁ : ∀ s ∈ I, ∀ r ∈ I, ∀ t ∈ I, dist (d s t) (d r t) ≤ dist (v s) (v r))
variable (h₂ : ∀ s ∈ I, ∀ t ∈ I, ∀ r ∈ I, dist (d s t) (d s r) ≤ dist (v t) (v r))
include h₁ h₂

/-- Absolute continuity of the diagonal on each compact subinterval in Lemma 4.3.4. -/
theorem absolutelyContinuousOnInterval_diagonal {a b : ℝ} (hab : uIcc a b ⊆ I)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ d t t) a b := by
  apply (hv.const_mul 2).of_dist_le
  intro s hs t ht
  calc
    dist (d s s) (d t t) ≤ dist (d s s) (d t s) + dist (d t s) (d t t) := dist_triangle ..
    _ ≤ dist (v s) (v t) + dist (v s) (v t) :=
      add_le_add (h₁ s (hab hs) t (hab ht) s (hab hs)) (h₂ t (hab ht) s (hab hs) t (hab ht))
    _ = dist (2 * v s) (2 * v t) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        two_mul]

/-- **AGS Lemma 4.3.4**, p. 96. The derivative of the diagonal is bounded almost everywhere by
the upper left derivative in the first argument plus the upper right derivative in the second. -/
theorem ae_deriv_diagonal_le (hI : IsOpen I)
    (hv : ∀ a b, uIcc a b ⊆ I → AbsolutelyContinuousOnInterval v a b) :
    ∀ᵐ t : ℝ, t ∈ I → deriv (fun x ↦ d x x) t ≤
      limsup (fun h : ℝ ↦ (d t t - d (t - h) t) / h) (𝓝[>] 0) +
        limsup (fun h : ℝ ↦ (d t (t + h) - d t t) / h) (𝓝[>] 0) := by
  have hδ := ae_diff_of_ac_on_compact_intervals hI fun a b hab ↦
    absolutelyContinuousOnInterval_diagonal h₁ h₂ hab (hv a b hab)
  filter_upwards [hδ, ae_diff_of_ac_on_compact_intervals hI hv, ae_diagonal_slope_bound d]
    with t hdt hvt hdiag ht
  rw [limsup_backward_quotient (fun s ↦ d s t) t, limsup_forward_quotient (d t) t]
  apply hdiag (hdt ht)
  · apply IsBoundedUnder.mono (nhdsLT_le_nhdsNE t)
    exact bounded_section_slope (hI.mem_nhds ht) (hvt ht) fun s hs ↦ h₁ s hs t ht t ht
  · apply IsBoundedUnder.mono (nhdsGT_le_nhdsNE t)
    exact bounded_section_slope (hI.mem_nhds ht) (hvt ht) fun s hs ↦ h₂ t ht s hs t ht

end
end GradientFlows
