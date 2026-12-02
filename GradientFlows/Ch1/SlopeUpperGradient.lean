module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.UpperGradients
public import GradientFlows.Ch1.Slopes
public import GradientFlows.Ch1.MaximalSlope

/-!
# AGS Theorem 1.2.5: slopes are upper gradients

* `isWeakUpperGradient_metricSlope` : **Theorem 1.2.5, first part** — the local slope `|∂φ|` is a
  weak upper gradient of `φ` (in the guarded sense of `IsWeakUpperGradient`: the inequality is
  asked where `|∂φ|(v t) < ∞`; without the guard the statement is false, see the tree entry
  `AGS-1.2.5`).

The second part (`l_φ` is a strong upper gradient for lower semicontinuous `φ`) is not yet here.

## Representation

`X` is a metric space (the book's setting). The slope as an upper gradient is
`fun x => (metricSlope φ x).toENNReal`, with `EVIPaper.Sec2.metricSlope`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- The one-sided core of the proof of Theorem 1.2.5 (p. 28). Along a filter `F` of times
`s → t`, `s ≠ t`, at which `φ ∘ v = ϕ`: if `(ϕ(t) - ϕ(s))/|t - s| → c > 0`, the difference
quotients of `v` converge to `m`, and `|∂φ|(v t) = L < ∞`, then `c ≤ L m`. -/
theorem le_slope_mul_of_tendsto {φ : X → EReal} {v : ℝ → X} {ϕ : ℝ → ℝ} {t c m L : ℝ}
    {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓝[≠] t) (hA : ∀ᶠ s in F, φ (v s) = (ϕ s : EReal))
    (ht : φ (v t) = (ϕ t : EReal)) (hv : Tendsto v (𝓝 t) (𝓝 (v t)))
    (hQ : Tendsto (fun s => (ϕ t - ϕ s) / |t - s|) F (𝓝 c)) (hc : 0 < c)
    (hR : Tendsto (fun s => dist (v s) (v t) / |s - t|) F (𝓝 m))
    (hL : metricSlope φ (v t) = (L : EReal)) : c ≤ L * m := by
  have hm : 0 ≤ m := ge_of_tendsto hR (Eventually.of_forall fun s =>
    div_nonneg dist_nonneg (abs_nonneg _))
  -- eventually `ϕ s < ϕ t`, hence `v s ≠ v t`
  have hne : ∀ᶠ s in F, s ≠ t := hF self_mem_nhdsWithin
  have hpos : ∀ᶠ s in F, 0 < (ϕ t - ϕ s) / |t - s| := hQ.eventually (lt_mem_nhds hc)
  have hlt : ∀ᶠ s in F, ϕ s < ϕ t := by
    filter_upwards [hpos, hne] with s hs hst
    have : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hst))
    have := (div_pos_iff_of_pos_right this).1 hs
    linarith
  have hvne : ∀ᶠ s in F, v s ≠ v t := by
    filter_upwards [hlt, hA] with s hs hAs h
    rw [h, ht] at hAs
    exact (ne_of_gt hs) (EReal.coe_injective hAs)
  have hvT : Tendsto v F (𝓝[≠] (v t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hv.mono_left (hF.trans nhdsWithin_le_nhds), hvne⟩
  have hdom : v t ∈ dom φ := by show φ (v t) < ⊤; rw [ht]; exact EReal.coe_lt_top _
  have hlim : limsup (slopeQuotient φ (v t)) (𝓝[≠] (v t)) ≤ (L : EReal) := by
    rw [← hL, metricSlope, ite_eq_left hdom]; exact le_max_right _ _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (m + 1) with hε
  have hε0 : 0 < ε := div_pos hδ (by linarith)
  have hev : ∀ᶠ s in F, slopeQuotient φ (v t) (v s) < ((L + ε : ℝ) : EReal) :=
    hvT.eventually (eventually_lt_of_limsup_lt
      (hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))))
  have hbound : ∀ᶠ s in F, (ϕ t - ϕ s) / |t - s| ≤
      (L + ε) * (dist (v s) (v t) / |s - t|) := by
    filter_upwards [hev, hvne, hlt, hA, hne] with s hs hvs hlts hAs hst
    have hd : 0 < dist (v t) (v s) := dist_pos.2 (Ne.symm hvs)
    have hq : (ϕ t - ϕ s) / dist (v t) (v s) < L + ε := by
      rw [slopeQuotient, ite_eq_right hd.ne', ht, hAs, ← EReal.coe_sub,
        max_eq_left (EReal.coe_nonneg.2 (by linarith)), ← EReal.coe_div] at hs
      exact EReal.coe_lt_coe_iff.1 hs
    have hts : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hst))
    rw [dist_comm, abs_sub_comm s t]
    calc (ϕ t - ϕ s) / |t - s| = (ϕ t - ϕ s) / dist (v t) (v s) * (dist (v t) (v s) / |t - s|) := by
          field_simp
      _ ≤ (L + ε) * (dist (v t) (v s) / |t - s|) :=
          mul_le_mul_of_nonneg_right hq.le (div_nonneg hd.le hts.le)
  have := le_of_tendsto_of_tendsto hQ (hR.const_mul (L + ε)) hbound
  have hεm : ε * m ≤ δ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

/-- **AGS Theorem 1.2.5, first part.** On a metric space, the local slope `|∂φ|` is a weak upper
gradient of `φ` (Definition 1.2.2 with the guard `|∂φ|(v t) < ∞`). -/
theorem isWeakUpperGradient_metricSlope (φ : X → EReal) :
    IsWeakUpperGradient φ (fun x => (metricSlope φ x).toENNReal) := by
  intro I hIo hI v hv _hint ϕ hbv hϕ
  have hdiff : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ ϕ t := by
    filter_upwards [hbv.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem_real] with
      t ht htI
    exact (ht htI).differentiableAt (hIo.mem_nhds htI)
  have hvc : ContinuousOn v I := hv.continuousOn hI le_rfl
  filter_upwards [hdiff, hv.ae_tendsto_dist_div hI le_rfl, hv.ae_tendsto_metricDeriv hI le_rfl,
    hϕ] with t hd hR hfin hϕt htI hgfin
  have hIn : I ∈ 𝓝 t := hIo.mem_nhds htI
  have hvt : Tendsto v (𝓝 t) (𝓝 (v t)) := (hvc.continuousAt hIn).tendsto
  have hϕt := hϕt htI
  have hR := hR htI
  -- the slope at `v t` is a finite real `L`
  have hS : metricSlope φ (v t) ≠ ⊤ := fun h => by simp [h] at hgfin
  have hS0 : 0 ≤ metricSlope φ (v t) := metricSlope_nonneg φ (v t)
  set L := (metricSlope φ (v t)).toReal with hLdef
  have hL : metricSlope φ (v t) = (L : EReal) :=
    (EReal.coe_toReal hS (ne_bot_of_le_ne_bot (by simp) hS0)).symm
  set m := (metricDeriv v t).toReal with hmdef
  -- the target inequality in real numbers
  suffices hmain : |deriv ϕ t| ≤ L * m by
    rw [EReal.toENNReal_of_ne_top hS, ← hLdef, ← ENNReal.ofReal_toReal (hfin htI).1.ne,
      ← hmdef, ← ENNReal.ofReal_mul (EReal.toReal_nonneg hS0)]
    exact ENNReal.ofReal_le_ofReal hmain
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hd htI).hasDerivAt
  have hAe : ∀ᵐ s, s ∈ I → φ (v s) = (ϕ s : EReal) := hϕ
  rcases lt_trichotomy (deriv ϕ t) 0 with hneg | hzero | hpos
  · -- `ϕ' (t) < 0`: approach `t` from the right
    have hfreq := frequently_nhdsGT_of_ae hAe t
    have : (𝓝[>] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)}).NeBot :=
      frequently_iff_neBot.1 hfreq
    have hF : 𝓝[>] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)} ≤ 𝓝[≠] t :=
      inf_le_left.trans (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
    have hA : ∀ᶠ s in 𝓝[>] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)},
        φ (v s) = (ϕ s : EReal) := by
      filter_upwards [inf_le_right (a := 𝓝[>] t) (mem_principal_self _),
        inf_le_left (b := 𝓟 _) (nhdsWithin_le_nhds hIn)] with s hs hsI using hs hsI
    have hQ : Tendsto (fun s => (ϕ t - ϕ s) / |t - s|)
        (𝓝[>] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)}) (𝓝 (-deriv ϕ t)) := by
      refine (hslope.neg.mono_left hF).congr' ?_
      filter_upwards [inf_le_left (b := 𝓟 _) self_mem_nhdsWithin] with s hs
      rw [slope_def_field, abs_of_neg (sub_neg.2 (show t < s from hs)), neg_sub t s, ← neg_div,
        neg_sub]
    have := le_slope_mul_of_tendsto hF hA hϕt hvt hQ (by linarith) (hR.mono_left hF) hL
    rwa [abs_of_neg hneg]
  · rw [hzero, abs_zero]
    exact mul_nonneg (EReal.toReal_nonneg hS0) ENNReal.toReal_nonneg
  · -- `ϕ' (t) > 0`: approach `t` from the left
    have hfreq := frequently_nhdsLT_of_ae hAe t
    have : (𝓝[<] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)}).NeBot :=
      frequently_iff_neBot.1 hfreq
    have hF : 𝓝[<] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)} ≤ 𝓝[≠] t :=
      inf_le_left.trans (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
    have hA : ∀ᶠ s in 𝓝[<] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)},
        φ (v s) = (ϕ s : EReal) := by
      filter_upwards [inf_le_right (a := 𝓝[<] t) (mem_principal_self _),
        inf_le_left (b := 𝓟 _) (nhdsWithin_le_nhds hIn)] with s hs hsI using hs hsI
    have hQ : Tendsto (fun s => (ϕ t - ϕ s) / |t - s|)
        (𝓝[<] t ⊓ 𝓟 {s | s ∈ I → φ (v s) = (ϕ s : EReal)}) (𝓝 (deriv ϕ t)) := by
      refine (hslope.mono_left hF).congr' ?_
      filter_upwards [inf_le_left (b := 𝓟 _) self_mem_nhdsWithin] with s hs
      rw [slope_def_field, abs_of_pos (sub_pos.2 (show s < t from hs)), ← neg_sub t s,
        ← neg_sub (ϕ t) (ϕ s), neg_div_neg_eq]
    have := le_slope_mul_of_tendsto hF hA hϕt hvt hQ hpos (hR.mono_left hF) hL
    rwa [abs_of_pos hpos]

end GradientFlows
