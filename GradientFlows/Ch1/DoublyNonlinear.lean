module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch1.ConvexSubdiff
public import GradientFlows.Ch1.MaximalSlope
public import GradientFlows.Ch1.VectorDerivative
public import GradientFlows.Ch1.SlopeUpperGradient

/-!
# AGS Chapter 1.4: (1.4.10), Proposition 1.4.1 (doubly nonlinear inclusions) and Corollary 1.4.2 (Hilbert spaces)

Formalises `AGS-1.4.0` (1.4.10), `AGS-1.4.1` (Proposition 1.4.1, p. 34, (1.4.11)–(1.4.14)), and
`AGS-1.4.2` (Corollary 1.4.2, p. 35, (1.4.15)).

## Main definitions
* `dualityMap p v` : the `p`-duality map `J_p : B → Set (StrongDual ℝ B)` (AGS (1.4.6), p. 33).

## Main theorems
* `isWeakUpperGradient_subdiffNorm` : AGS (1.4.10), `‖∂°φ‖_*` is a weak upper gradient of `φ`.
* `mem_dualityMap_iff_young` : for `p > 1`, `ξ ∈ J_p(v) ↔ ‖v‖^p / p + ‖ξ‖^q / q ≤ ξ v`.
* `dualityMap_subsingleton_of_differentiableAt_norm` : if the norm is differentiable on `B \ {0}`,
  `J_p(v)` has at most one element.
* `nonempty_minimalSection_of_isClosed_weakDual` : under weak*-closedness (1.4.8), Banach–Alaoglu
  implies `∂°φ(v)` is nonempty whenever `∂φ(v)` is nonempty.
* `metricDeriv_eq_ofReal_norm_deriv` : alias for `metricDeriv_eq_of_hasDerivAt`.
* `ae_chain_rule_frechetSubdiff` : the pointwise chain rule `ϕ'(t) = ⟨ξ, u'(t)⟩` (AGS (1.4.13)).
* `IsCurveOfMaximalSlope.neg_minimalSection_subset_dualityMap` : AGS Proposition 1.4.1, (1.4.11).
* `IsCurveOfMaximalSlope.dualityMap_eq_neg_minimalSection` : AGS Proposition 1.4.1, (1.4.12).
* `isCurveOfMaximalSlope_of_neg_minimalSection_mem_dualityMap` : converse of Proposition 1.4.1.
* `isClosed_frechetSubdiff_weakDual_hilbert` : in a real Hilbert space, every Fréchet
  subdifferential `∂φ(x)` is automatically weak*-closed (via Hahn–Banach and Riesz).
* `dualityMap_two_hilbert`, `IsCurveOfMaximalSlope.hilbert_gradient_flow`,
  `IsCurveOfMaximalSlope.hilbert_gradient_flow_finDim` : AGS Corollary 1.4.2
  (gradient flows in Hilbert spaces, (1.4.15)).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

section NormedSpace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-! ### The `p`-duality map `J_p` (AGS (1.4.6), p. 33) -/

/-- **AGS (1.4.6), the `p`-duality map `J_p : B → Set (StrongDual ℝ B)`.**
For `p ∈ (1, ∞)` and `q = p / (p - 1)`,
`ξ ∈ J_p(v) ↔ ⟨ξ, v⟩ = ‖v‖^p = ‖ξ‖_*^q = ‖v‖ ‖ξ‖_*`. -/
def dualityMap (p : ℝ) (v : B) : Set (StrongDual ℝ B) :=
  {ξ | ξ v = ‖v‖ ^ p ∧ ‖v‖ ^ p = ‖ξ‖ ^ p.conjExponent ∧ ‖ξ‖ ^ p.conjExponent = ‖v‖ * ‖ξ‖}

/-- Characterization of `J_p(v)` via Young's inequality: for `1 < p`,
`ξ ∈ J_p(v)` iff `‖v‖^p / p + ‖ξ‖^q / q ≤ ξ v` (equivalently, equality holds). -/
theorem mem_dualityMap_iff_young {p : ℝ} (hp : 1 < p) {v : B} {ξ : StrongDual ℝ B} :
    ξ ∈ dualityMap p v ↔
      ‖v‖ ^ p / p + ‖ξ‖ ^ p.conjExponent / p.conjExponent ≤ ξ v := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum_inv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  constructor
  · rintro ⟨h1, h2, _⟩
    have hcalc : ‖v‖ ^ p / p + ‖ξ‖ ^ q / q = ‖v‖ ^ p := by
      rw [← h2, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hsum_inv, mul_one]
    linarith
  · intro hle
    have hpair : ξ v ≤ ‖v‖ * ‖ξ‖ := by
      calc ξ v ≤ |ξ v| := le_abs_self _
        _ ≤ ‖ξ‖ * ‖v‖ := ξ.le_opNorm v
        _ = ‖v‖ * ‖ξ‖ := mul_comm _ _
    have hY : ‖v‖ * ‖ξ‖ ≤ ‖v‖ ^ p / p + ‖ξ‖ ^ q / q := by
      have h := Real.young_inequality ‖v‖ ‖ξ‖ hpq
      rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg (norm_nonneg ξ)] at h
    have hY_eq : ‖v‖ * ‖ξ‖ = ‖v‖ ^ p / p + ‖ξ‖ ^ q / q := le_antisymm hY (hle.trans hpair)
    have hpair_eq : ξ v = ‖v‖ * ‖ξ‖ := le_antisymm hpair (hY_eq.symm ▸ hle)
    -- Pass to `ENNReal` to use `ENNReal.young_inequality_eq_iff`
    have hE : ENNReal.ofReal ‖v‖ * ENNReal.ofReal ‖ξ‖ =
        ENNReal.ofReal ‖v‖ ^ p / ENNReal.ofReal p + ENNReal.ofReal ‖ξ‖ ^ q / ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (norm_nonneg v),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) hq0.le,
        ← ENNReal.ofReal_div_of_pos hp0, ← ENNReal.ofReal_div_of_pos hq0,
        ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (norm_nonneg v) p) hp0.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg ξ) q) hq0.le),
        hY_eq]
    have hEq : ENNReal.ofReal ‖v‖ ^ p = ENNReal.ofReal ‖ξ‖ ^ q := by
      rcases (ENNReal.young_inequality_eq_iff _ _ hpq).1 hE with h | h | h
      · exact absurd h.1 ENNReal.ofReal_ne_top
      · exact absurd h.2 ENNReal.ofReal_ne_top
      · exact h
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) hq0.le,
      ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (norm_nonneg v) p)
        (Real.rpow_nonneg (norm_nonneg ξ) q)] at hEq
    have hprod : ‖ξ‖ ^ q = ‖v‖ * ‖ξ‖ := by
      rw [hY_eq, ← hEq, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hsum_inv, mul_one]
    exact ⟨by linarith, hEq, hprod⟩

theorem dualityMap_zero {p : ℝ} (hp : 1 < p) : dualityMap p (0 : B) = {0} := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  ext ξ
  rw [mem_dualityMap_iff_young hp, mem_singleton_iff]
  simp only [norm_zero, map_zero, Real.zero_rpow hpq.pos.ne', zero_div, zero_add]
  constructor
  · intro h
    have hnn : 0 ≤ ‖ξ‖ ^ p.conjExponent / p.conjExponent :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) hpq.symm.pos.le
    have h0 : ‖ξ‖ ^ p.conjExponent / p.conjExponent = 0 := le_antisymm h hnn
    have h1 : ‖ξ‖ ^ p.conjExponent = 0 := (div_eq_zero_iff.1 h0).resolve_right hpq.symm.pos.ne'
    have h2 : ‖ξ‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hne)) _).ne' h1
    exact norm_eq_zero.1 h2
  · rintro rfl
    simp [Real.zero_rpow hpq.symm.pos.ne']

/-- **Single-valuedness of `J_p` when the norm is differentiable (AGS p. 33–34):**
if `v = 0` or the norm `x ↦ ‖x‖` is Fréchet differentiable at `v`, then `J_p(v)` has at most
one element. -/
theorem dualityMap_subsingleton_of_differentiableAt_norm {p : ℝ} (hp : 1 < p) {v : B}
    (hdiff : v ≠ 0 → DifferentiableAt ℝ (fun x : B => ‖x‖) v) :
    (dualityMap p v).Subsingleton := by
  by_cases hv : v = 0
  · subst hv
    rw [dualityMap_zero hp]
    exact subsingleton_singleton
  obtain ⟨D, hD⟩ := hdiff hv
  intro ξ₁ hξ₁ ξ₂ hξ₂
  have hformula : ∀ ξ ∈ dualityMap p v, ∀ h : B, ξ h = ‖ξ‖ * D h := by
    intro ξ hξ h
    have hξv : ξ v = ‖v‖ * ‖ξ‖ := hξ.1.trans (hξ.2.1.trans hξ.2.2)
    have hge : ∀ w : B, ξ w ≤ ‖ξ‖ * (‖v + w‖ - ‖v‖) := by
      intro w
      have h1 : ξ (v + w) ≤ ‖ξ‖ * ‖v + w‖ :=
        (le_abs_self _).trans (ξ.le_opNorm (v + w))
      rw [map_add] at h1
      linarith
    have hpos_dir : ∀ z : B, ξ z ≤ ‖ξ‖ * D z := by
      intro z
      have hDh : HasDerivAt (fun t : ℝ => ‖v + t • z‖) (D z) 0 := by
        have hline : HasDerivAt (fun t : ℝ => v + t • z) z 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const z |>.const_add v
        have hD' : HasFDerivAt (fun x : B => ‖x‖) D (v + (0 : ℝ) • z) := by simpa using hD
        exact hD'.comp_hasDerivAt 0 hline
      have hT : Tendsto (fun t : ℝ => ‖ξ‖ * ((‖v + t • z‖ - ‖v‖) / t))
          (𝓝[>] (0 : ℝ)) (𝓝 (‖ξ‖ * D z)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.1 hDh).mono_left
          (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ht.ne'))
        have hs' : Tendsto (fun t : ℝ => (‖v + t • z‖ - ‖v‖) / t) (𝓝[>] (0 : ℝ)) (𝓝 (D z)) :=
          hs.congr (fun t => by simp [slope_def_field])
        exact hs'.const_mul ‖ξ‖
      refine ge_of_tendsto hT ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 := hge (t • z)
      rw [map_smul, smul_eq_mul] at h1
      have h2 := div_le_div_of_nonneg_right h1 ht.le
      rw [mul_div_cancel_left₀ _ ht.ne', mul_div_assoc] at h2
      exact h2
    have hpos : ξ h ≤ ‖ξ‖ * D h := hpos_dir h
    have hneg : ‖ξ‖ * D h ≤ ξ h := by
      have h1 := hpos_dir (-h)
      rw [map_neg, map_neg, mul_neg] at h1
      linarith
    exact le_antisymm hpos hneg
  have hnorm_eq : ‖ξ₁‖ = ‖ξ₂‖ := by
    have hq0 : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
    have hpow : ‖ξ₁‖ ^ p.conjExponent = ‖ξ₂‖ ^ p.conjExponent :=
      hξ₁.2.1.symm.trans hξ₂.2.1
    have h1 := congrArg (fun x => x ^ p.conjExponent⁻¹) hpow
    rw [← Real.rpow_mul (norm_nonneg ξ₁), ← Real.rpow_mul (norm_nonneg ξ₂),
      mul_inv_cancel₀ hq0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  ext h
  rw [hformula ξ₁ hξ₁ h, hformula ξ₂ hξ₂ h, hnorm_eq]

/-! ### Banach–Alaoglu attainment of `∂°φ(v)` under weak*-closedness (1.4.8) -/

/-- **AGS (1.4.8) ⇒ nonemptiness of minimal section `∂°φ(v)`:**
by Banach–Alaoglu (`WeakDual.isCompact_closedBall`), if `∂φ(v)` is weak*-closed and nonempty,
then `∂°φ(v)` is nonempty (the minimum dual norm is attained). -/
theorem nonempty_minimalSection_of_isClosed_weakDual {φ : B → EReal} {v : B}
    (hwc : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ v))
    (hne : (frechetSubdiff φ v).Nonempty) :
    (minimalSection φ v).Nonempty := by
  set M : ℝ := (subdiffNorm φ v).toReal
  have hM_fin : subdiffNorm φ v ≠ ⊤ := by
    obtain ⟨ξ₀, hξ₀⟩ := hne
    exact ne_top_of_le_ne_top (EReal.coe_ne_top ‖ξ₀‖) (subdiffNorm_le_of_mem hξ₀)
  have hM_ne_bot : subdiffNorm φ v ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (subdiffNorm_nonneg φ v))
  have hM_eq : subdiffNorm φ v = (M : EReal) := (EReal.coe_toReal hM_fin hM_ne_bot).symm
  let K : ℕ → Set (WeakDual ℝ B) := fun n =>
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
      (frechetSubdiff φ v ∩ Metric.closedBall 0 (M + 1 / ((n : ℝ) + 1)))
  have hK_closed : ∀ n, IsClosed (K n) := by
    intro n
    have hball_compact : IsCompact
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
          Metric.closedBall (0 : StrongDual ℝ B) (M + 1 / ((n : ℝ) + 1))) :=
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ B) _
    exact hwc.inter hball_compact.isClosed
  have hK_compact : ∀ n, IsCompact (K n) := by
    intro n
    have hball_compact : IsCompact
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
          Metric.closedBall (0 : StrongDual ℝ B) (M + 1 / ((n : ℝ) + 1))) :=
      WeakDual.isCompact_closedBall (0 : StrongDual ℝ B) _
    exact hball_compact.of_isClosed_subset (hK_closed n) (fun _ hx => hx.2)
  have hK_anti : Antitone K := by
    intro m n hmn x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx2 ⊢
    have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
      linarith
    linarith
  have hK_ne : ∀ n, (K n).Nonempty := by
    intro n
    have hlt : subdiffNorm φ v < ((M + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hM_eq, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    unfold subdiffNorm at hlt
    rw [iInf_lt_iff] at hlt
    obtain ⟨ξ, hξlt⟩ := hlt
    rw [iInf_lt_iff] at hξlt
    obtain ⟨hξ, hnorm⟩ := hξlt
    rw [EReal.coe_lt_coe_iff] at hnorm
    refine ⟨(WeakDual.toStrongDual (𝕜 := ℝ) (E := B)).symm ξ, ?_, ?_⟩
    · simpa using hξ
    · simp only [LinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
      exact hnorm.le
  obtain ⟨ξw, hξw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n => hK_anti (Nat.le_succ n)) hK_ne (hK_compact 0) hK_closed
  set ξ : StrongDual ℝ B := WeakDual.toStrongDual ξw
  have hξ_mem : ξ ∈ frechetSubdiff φ v := (mem_iInter.1 hξw 0).1
  refine ⟨ξ, hξ_mem, fun η hη => ?_⟩
  have hξ_le_M : ‖ξ‖ ≤ M := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hmem_n := (mem_iInter.1 hξw n).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmem_n
    linarith
  have hM_le_η : M ≤ ‖η‖ := by
    have hle := subdiffNorm_le_of_mem hη
    rw [hM_eq, EReal.coe_le_coe_iff] at hle
    exact hle
  exact hξ_le_M.trans hM_le_η

/-! ### `AGS-1.4.0` (1.4.10): `‖∂°φ‖_*` is a weak upper gradient -/

/-- **AGS (1.4.10), p. 34:** `x ↦ ‖∂°φ(x)‖_*` is a weak upper gradient of `φ` (in the guarded
sense of `IsWeakUpperGradient`, deduced directly from Theorem 1.2.5 and (1.4.9)). -/
theorem isWeakUpperGradient_subdiffNorm {φ : B → EReal} (hnb : NeverBot φ) :
    IsWeakUpperGradient φ (fun x => (subdiffNorm φ x).toENNReal) :=
  (isWeakUpperGradient_metricSlope φ).mono fun x =>
    EReal.toENNReal_le_toENNReal (metricSlope_le_subdiffNorm hnb x)

/-! ### Metric derivative and chain rule for differentiable curves (AGS (1.4.13)) -/

/-- At a point of differentiability, the metric derivative equals the norm of the derivative:
`|u'|(t) = ‖u'(t)‖`. Delegates to `metricDeriv_eq_of_hasDerivAt`. -/
theorem metricDeriv_eq_ofReal_norm_deriv {u : ℝ → B} {u' : B} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    metricDeriv u t = ENNReal.ofReal ‖u'‖ :=
  metricDeriv_eq_of_hasDerivAt hu

/-- **AGS (1.4.13), pointwise chain rule:** on an open set `I`, if `NeverBot φ` and `φ ∘ u = ϕ`
a.e. on `I`, then for a.e. `t ∈ I`, whenever `u` and `ϕ` are differentiable at `t` and
`ξ ∈ ∂φ(u t)`, we have `ϕ'(t) = ⟨ξ, u'(t)⟩`. -/
theorem ae_chain_rule_frechetSubdiff {φ : B → EReal} (hnb : NeverBot φ) {u : ℝ → B} {ϕ : ℝ → ℝ}
    {I : Set ℝ} (hIo : IsOpen I) (hϕu : ∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal)) :
    ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t → DifferentiableAt ℝ ϕ t →
      ∀ ξ ∈ frechetSubdiff φ (u t), deriv ϕ t = ξ (deriv u t) := by
  set A : Set ℝ := {t ∈ I | φ (u t) = (ϕ t : EReal)}
  have hA_full : ∀ᵐ t, t ∈ I → t ∈ A := by
    filter_upwards [hϕu] with t ht htI
    exact ⟨htI, ht htI⟩
  filter_upwards [hA_full] with t htA htI hdu hdϕ ξ hξ
  have hAt : t ∈ A := htA htI
  -- Any open interval `(t, t + δ) ⊆ I` meets `A`, and any `(t - δ, t) ⊆ I` meets `A`
  have hnebot_right : (𝓝[A ∩ Ioi t] t).NeBot := by
    rw [nhdsWithin_neBot]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hIo.mem_nhds htI))
    have hIoo_pos : 0 < volume (Ioo t (t + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith)
    have hsub_UI : Ioo t (t + δ) ⊆ U ∩ I := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hnull : volume (Ioo t (t + δ) \ A) = 0 := by
      rw [ae_iff] at hA_full
      refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) hA_full
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨(hsub_UI hx1).2, hx2⟩
    have hne : (Ioo t (t + δ) ∩ A).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ioo t (t + δ) ⊆ Ioo t (t + δ) \ A := fun x hx =>
        ⟨hx, fun hxA => Set.eq_empty_iff_forall_notMem.1 hemp x ⟨hx, hxA⟩⟩
      exact hIoo_pos.ne' (measure_mono_null hsub hnull)
    obtain ⟨s, hsIoo, hsA⟩ := hne
    exact ⟨s, (hsub_UI hsIoo).1, hsA, hsIoo.1⟩
  have hnebot_left : (𝓝[A ∩ Iio t] t).NeBot := by
    rw [nhdsWithin_neBot]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hIo.mem_nhds htI))
    have hIoo_pos : 0 < volume (Ioo (t - δ) t) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith)
    have hsub_UI : Ioo (t - δ) t ⊆ U ∩ I := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hnull : volume (Ioo (t - δ) t \ A) = 0 := by
      rw [ae_iff] at hA_full
      refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_) hA_full
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨(hsub_UI hx1).2, hx2⟩
    have hne : (Ioo (t - δ) t ∩ A).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ioo (t - δ) t ⊆ Ioo (t - δ) t \ A := fun x hx =>
        ⟨hx, fun hxA => Set.eq_empty_iff_forall_notMem.1 hemp x ⟨hx, hxA⟩⟩
      exact hIoo_pos.ne' (measure_mono_null hsub hnull)
    obtain ⟨s, hsIoo, hsA⟩ := hne
    exact ⟨s, (hsub_UI hsIoo).1, hsA, hsIoo.2⟩
  obtain ⟨_, hε⟩ := (mem_frechetSubdiff_iff hnb).1 hξ
  have hφut_toReal : (φ (u t)).toReal = ϕ t := by rw [hAt.2, EReal.toReal_coe]
  have hcont_u : ContinuousAt u t := hdu.continuousAt
  have hslope_ϕ : Tendsto (fun s => (ϕ s - ϕ t) / (s - t)) (𝓝[≠] t) (𝓝 (deriv ϕ t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hdϕ.hasDerivAt).congr (fun s => by simp [slope_def_field])
  have hslope_ξu : Tendsto (fun s => ξ (u s - u t) / (s - t)) (𝓝[≠] t) (𝓝 (ξ (deriv u t))) := by
    have hd : HasDerivAt (fun s => ξ (u s)) (ξ (deriv u t)) t :=
      ξ.hasFDerivAt.comp_hasDerivAt t hdu.hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope.1 hd).congr (fun s => by simp [slope_def_field, map_sub])
  have hslope_norm : Tendsto (fun s => ‖u s - u t‖ / |s - t|) (𝓝[≠] t) (𝓝 ‖deriv u t‖) := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hdu.hasDerivAt).norm
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div]
  have hge : ξ (deriv u t) ≤ deriv ϕ t := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε : ℝ := δ / (‖deriv u t‖ + 1)
    have hεpos : 0 < ε := div_pos hδ (by positivity)
    have hsub_r : 𝓝[A ∩ Ioi t] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono t (fun s hs => ne_of_gt hs.2)
    have hT_rhs : Tendsto (fun s => ξ (u s - u t) / (s - t) - ε * (‖u s - u t‖ / |s - t|))
        (𝓝[A ∩ Ioi t] t) (𝓝 (ξ (deriv u t) - ε * ‖deriv u t‖)) :=
      ((hslope_ξu.mono_left hsub_r).sub ((hslope_norm.mono_left hsub_r).const_mul ε))
    have hle_ev : (fun s => ξ (u s - u t) / (s - t) - ε * (‖u s - u t‖ / |s - t|))
        ≤ᶠ[𝓝[A ∩ Ioi t] t] (fun s => (ϕ s - ϕ t) / (s - t)) := by
      have hev_u := (hcont_u.tendsto.mono_left (nhdsWithin_le_nhds (s := A ∩ Ioi t))).eventually
        (hε ε hεpos)
      filter_upwards [hev_u, self_mem_nhdsWithin] with s hs ⟨hsA, (hst : t < s)⟩
      rw [hsA.2, hφut_toReal, EReal.coe_le_coe_iff] at hs
      have hpos : 0 < s - t := sub_pos.2 hst
      rw [abs_of_pos hpos, ← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have hlim := le_of_tendsto_of_tendsto hT_rhs (hslope_ϕ.mono_left hsub_r) hle_ev
    have hεbd : ε * ‖deriv u t‖ ≤ δ := by
      have : ε * (‖deriv u t‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
      nlinarith [hεpos]
    linarith
  have hle : deriv ϕ t ≤ ξ (deriv u t) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε : ℝ := δ / (‖deriv u t‖ + 1)
    have hεpos : 0 < ε := div_pos hδ (by positivity)
    have hsub_l : 𝓝[A ∩ Iio t] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono t (fun s hs => ne_of_lt hs.2)
    have hT_rhs : Tendsto (fun s => ξ (u s - u t) / (s - t) + ε * (‖u s - u t‖ / |s - t|))
        (𝓝[A ∩ Iio t] t) (𝓝 (ξ (deriv u t) + ε * ‖deriv u t‖)) :=
      ((hslope_ξu.mono_left hsub_l).add ((hslope_norm.mono_left hsub_l).const_mul ε))
    have hle_ev : (fun s => (ϕ s - ϕ t) / (s - t)) ≤ᶠ[𝓝[A ∩ Iio t] t]
        (fun s => ξ (u s - u t) / (s - t) + ε * (‖u s - u t‖ / |s - t|)) := by
      have hev_u := (hcont_u.tendsto.mono_left (nhdsWithin_le_nhds (s := A ∩ Iio t))).eventually
        (hε ε hεpos)
      filter_upwards [hev_u, self_mem_nhdsWithin] with s hs ⟨hsA, (hst : s < t)⟩
      rw [hsA.2, hφut_toReal, EReal.coe_le_coe_iff] at hs
      have hneg : s - t < 0 := sub_neg.2 hst
      have hpos : 0 < -(s - t) := neg_pos.2 hneg
      rw [abs_of_neg hneg]
      have h1 : ϕ t - ϕ s ≤ -(ξ (u s - u t)) + ε * ‖u s - u t‖ := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hpos.le
      have hL : (ϕ t - ϕ s) / -(s - t) = (ϕ s - ϕ t) / (s - t) := by
        rw [← neg_sub (ϕ s) (ϕ t), neg_div_neg_eq]
      have hR : (-(ξ (u s - u t)) + ε * ‖u s - u t‖) / -(s - t) =
          ξ (u s - u t) / (s - t) + ε * (‖u s - u t‖ / -(s - t)) := by
        rw [add_div, neg_div_neg_eq, mul_div_assoc]
      rwa [hL, hR] at h2
    have hlim := le_of_tendsto_of_tendsto (hslope_ϕ.mono_left hsub_l) hT_rhs hle_ev
    have hεbd : ε * ‖deriv u t‖ ≤ δ := by
      have : ε * (‖deriv u t‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
      nlinarith [hεpos]
    linarith
  exact le_antisymm hle hge

/-! ### `AGS-1.4.1`: Proposition 1.4.1 (Doubly nonlinear differential inclusions, p. 34) -/

/-- Helper: an antitone function on an open set `I` is differentiable a.e. on `I`. -/
private theorem ae_differentiableAt_of_antitoneOn {ϕ : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I)
    (hϕ : AntitoneOn ϕ I) : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ ϕ t := by
  have hmono : MonotoneOn (fun x => -ϕ x) I := fun x hx y hy hxy => neg_le_neg (hϕ hx hy hxy)
  have hdiff := (ae_restrict_iff' hIo.measurableSet).1
    (hmono.ae_differentiableWithinAt hIo.measurableSet)
  filter_upwards [hdiff] with t ht htI
  have hd_neg : DifferentiableAt ℝ (fun x => -ϕ x) t :=
    (ht htI).differentiableAt (hIo.mem_nhds htI)
  simpa using hd_neg.neg

/-- **AGS Proposition 1.4.1, forward direction ((1.4.11)):**
if `φ : B → (-∞, +∞]` has weak*-closed subdifferentials (1.4.8), `u` is a.e. differentiable
on open `I`, and `u` is a `p`-curve of maximal slope (`p > 1`) with respect to `‖∂°φ‖_*`, then
for a.e. `t ∈ I`, `∅ ≠ -∂°φ(u t) ⊆ J_p(u' t)`. -/
theorem IsCurveOfMaximalSlope.neg_minimalSection_subset_dualityMap {p : ℝ} {φ : B → EReal}
    {u : ℝ → B} {I : Set ℝ} (hIo : IsOpen I) (hp : 1 < p) (hnb : NeverBot φ)
    (hwc : ∀ x : B, IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ x))
    (hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t)
    (hu : IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u I) :
    ∀ᵐ t, t ∈ I → (minimalSection φ (u t)).Nonempty ∧
      ∀ ξ ∈ minimalSection φ (u t), -ξ ∈ dualityMap p (deriv u t) := by
  obtain ⟨_, ϕ, hϕ, hϕu, hineq⟩ := hu
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  filter_upwards [hdu, ae_differentiableAt_of_antitoneOn hIo hϕ,
    ae_chain_rule_frechetSubdiff hnb hIo hϕu, hineq] with t hdut hdϕt hchain hineqt htI
  have hdu' := hdut htI
  have hdϕ' := hdϕt htI
  have hmd : metricDeriv u t = ENNReal.ofReal ‖deriv u t‖ :=
    metricDeriv_eq_ofReal_norm_deriv hdu'.hasDerivAt
  have h1 := hineqt htI
  rw [hmd] at h1
  -- From (1.3.13), `(subdiffNorm φ (u t)).toENNReal < ⊤`, hence `frechetSubdiff φ (u t)` is nonempty
  have hg_ne_top : (subdiffNorm φ (u t)).toENNReal ≠ ⊤ := by
    intro htop
    have hpow : (subdiffNorm φ (u t)).toENNReal ^ q / ENNReal.ofReal q = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hq0]
      exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.ofReal_ne_top (top_le_iff.1 (hpow ▸ le_add_self.trans h1))
  have hsub_ne : (frechetSubdiff φ (u t)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : subdiffNorm φ (u t) = ⊤ := subdiffNorm_eq_top_of_empty hemp
    rw [this, EReal.toENNReal_top] at hg_ne_top
    exact hg_ne_top rfl
  refine ⟨nonempty_minimalSection_of_isClosed_weakDual (hwc (u t)) hsub_ne, fun ξ hξ => ?_⟩
  have hnorm_eq : (subdiffNorm φ (u t)).toENNReal = ENNReal.ofReal ‖ξ‖ := by
    rw [← norm_eq_subdiffNorm_of_mem_minimalSection hξ]
    simp [EReal.toENNReal]
  have hderiv_eq : deriv ϕ t = ξ (deriv u t) := hchain htI hdu' hdϕ' ξ hξ.1
  rw [hnorm_eq, hderiv_eq] at h1
  have hle_real : ‖deriv u t‖ ^ p / p + ‖-ξ‖ ^ q / q ≤ (-ξ) (deriv u t) := by
    rw [norm_neg]
    change ‖deriv u t‖ ^ p / p + ‖ξ‖ ^ q / q ≤ -(ξ (deriv u t))
    have h1' : ENNReal.ofReal (‖deriv u t‖ ^ p / p + ‖ξ‖ ^ q / q) ≤
        ENNReal.ofReal (-ξ (deriv u t)) := by
      rw [ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hp0.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hq0.le),
        ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_div_of_pos hq0,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      exact h1
    have hnn : 0 ≤ -ξ (deriv u t) := by
      rw [← hderiv_eq]
      have hle0 : deriv ϕ t ≤ 0 := by
        have hmono : MonotoneOn (fun x => -ϕ x) I := fun x hx y hy hxy => neg_le_neg (hϕ hx hy hxy)
        have hderiv_nn : 0 ≤ deriv (fun x => -ϕ x) t := by
          refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hdϕ'.neg.hasDerivAt) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hIo.mem_nhds htI)] with
            s (hst : s ≠ t) hsI
          rw [slope_def_field]
          rcases lt_or_gt_of_ne hst with hlt | hgt
          · exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono hsI htI hlt.le)) (sub_nonpos.2 hlt.le)
          · exact div_nonneg (sub_nonneg.2 (hmono htI hsI hgt.le)) (sub_nonneg.2 hgt.le)
        change 0 ≤ deriv (-ϕ) t at hderiv_nn
        rw [deriv.neg] at hderiv_nn
        linarith
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hnn).1 h1'
  exact (mem_dualityMap_iff_young hp).2 hle_real

/-- **AGS Proposition 1.4.1, differentiable norm case ((1.4.12)):**
if in addition the norm of `B` is Fréchet differentiable on `B \ {0}`, then
`J_p(u' t) = -∂°φ(u t)` a.e. on `I`. -/
theorem IsCurveOfMaximalSlope.dualityMap_eq_neg_minimalSection {p : ℝ} {φ : B → EReal}
    {u : ℝ → B} {I : Set ℝ} (hIo : IsOpen I) (hp : 1 < p) (hnb : NeverBot φ)
    (hwc : ∀ x : B, IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ x))
    (hnorm_diff : ∀ v : B, v ≠ 0 → DifferentiableAt ℝ (fun x : B => ‖x‖) v)
    (hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t)
    (hu : IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u I) :
    ∀ᵐ t, t ∈ I → dualityMap p (deriv u t) = Neg.neg '' minimalSection φ (u t) := by
  filter_upwards [hu.neg_minimalSection_subset_dualityMap hIo hp hnb hwc hdu] with t ht htI
  obtain ⟨⟨ξ₀, hξ₀⟩, hsub⟩ := ht htI
  have hss : (dualityMap p (deriv u t)).Subsingleton :=
    dualityMap_subsingleton_of_differentiableAt_norm hp (hnorm_diff (deriv u t))
  ext η
  constructor
  · intro hη
    have h1 : η = -ξ₀ := hss hη (hsub ξ₀ hξ₀)
    exact ⟨ξ₀, hξ₀, h1.symm⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact hsub ξ hξ

/-- **AGS Proposition 1.4.1, converse:**
if `u` is locally AC and a.e. differentiable on open `I`, `φ ∘ u` agrees a.e. with a
non-increasing `ϕ`, and for a.e. `t ∈ I` there exists `ξ ∈ ∂°φ(u t)` with `-ξ ∈ J_p(u' t)`,
then `u` is a `p`-curve of maximal slope for `φ` with respect to `‖∂°φ‖_*`. -/
theorem isCurveOfMaximalSlope_of_neg_minimalSection_mem_dualityMap {p : ℝ} {φ : B → EReal}
    {u : ℝ → B} {I : Set ℝ} (hIo : IsOpen I) (hp : 1 < p) (hnb : NeverBot φ)
    (hac : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → IsACp 1 u (Icc s t))
    (hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t)
    {ϕ : ℝ → ℝ} (hϕ : AntitoneOn ϕ I) (hϕu : ∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal))
    (hincl : ∀ᵐ t, t ∈ I → ∃ ξ ∈ minimalSection φ (u t), -ξ ∈ dualityMap p (deriv u t)) :
    IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u I := by
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  refine ⟨hac, ϕ, hϕ, hϕu, ?_⟩
  filter_upwards [hdu, ae_differentiableAt_of_antitoneOn hIo hϕ,
    ae_chain_rule_frechetSubdiff hnb hIo hϕu, hincl] with t hdut hdϕt hchain hinclt htI
  obtain ⟨ξ, hξ, hJ⟩ := hinclt htI
  have hdu' := hdut htI
  have hdϕ' := hdϕt htI
  have hmd : metricDeriv u t = ENNReal.ofReal ‖deriv u t‖ :=
    metricDeriv_eq_ofReal_norm_deriv hdu'.hasDerivAt
  have hnorm_eq : (subdiffNorm φ (u t)).toENNReal = ENNReal.ofReal ‖ξ‖ := by
    rw [← norm_eq_subdiffNorm_of_mem_minimalSection hξ]
    simp [EReal.toENNReal]
  have hderiv_eq : deriv ϕ t = ξ (deriv u t) := hchain htI hdu' hdϕ' ξ hξ.1
  have hY : ‖deriv u t‖ ^ p / p + ‖ξ‖ ^ q / q ≤ -ξ (deriv u t) := by
    have h := (mem_dualityMap_iff_young hp).1 hJ
    rw [norm_neg] at h
    exact h
  rw [hmd, hnorm_eq, hderiv_eq,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
    ← ENNReal.ofReal_div_of_pos hp0, ← ENNReal.ofReal_div_of_pos hq0,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hp0.le)
      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) q) hq0.le)]
  exact ENNReal.ofReal_le_ofReal hY

end NormedSpace

/-! ### `AGS-1.4.2`: Corollary 1.4.2 (Gradient flows in Hilbert spaces, p. 35, (1.4.15)) -/

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space, the 2-duality map `J_2(v)` is the singleton `{toDual ℝ H v}`. -/
theorem dualityMap_two_hilbert (v : H) :
    dualityMap 2 v = {InnerProductSpace.toDual ℝ H v} := by
  have h2conj : (2 : ℝ).conjExponent = 2 := by
    rw [Real.conjExponent]
    norm_num
  ext ξ
  rw [mem_dualityMap_iff_young (by norm_num : (1 : ℝ) < 2), h2conj, mem_singleton_iff]
  set w : H := (InnerProductSpace.toDual ℝ H).symm ξ
  have hξ_eq : ξ = InnerProductSpace.toDual ℝ H w := (LinearIsometryEquiv.apply_symm_apply _ ξ).symm
  have hnorm_w : ‖ξ‖ = ‖w‖ := by
    rw [hξ_eq, LinearIsometryEquiv.norm_map]
  have hpair : ξ v = ⟪w, v⟫ := by
    rw [hξ_eq, InnerProductSpace.toDual_apply_apply]
  have hsq : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫ + ‖v‖ ^ 2 :=
    norm_sub_sq_real w v
  rw [hnorm_w, hpair, Real.rpow_two, Real.rpow_two]
  constructor
  · intro h
    have h0 : ‖w - v‖ ^ 2 ≤ 0 := by linarith
    have h0' : ‖w - v‖ = 0 := by nlinarith [norm_nonneg (w - v)]
    have hwv : w = v := sub_eq_zero.1 (norm_eq_zero.1 h0')
    rw [hξ_eq, hwv]
  · rintro rfl
    have hwv : w = v := (InnerProductSpace.toDual ℝ H).injective hξ_eq.symm
    rw [hwv, real_inner_self_eq_norm_sq]
    linarith

/-- In a real Hilbert space, `∂°φ(v)` has at most one element (since `∂φ(v)` is convex and
the dual norm is strictly convex via the parallelogram law). -/
theorem minimalSection_subsingleton_hilbert {φ : H → EReal} (hnb : NeverBot φ) (v : H) :
    (minimalSection φ v).Subsingleton := by
  intro ξ₁ hξ₁ ξ₂ hξ₂
  set w₁ : H := (InnerProductSpace.toDual ℝ H).symm ξ₁
  set w₂ : H := (InnerProductSpace.toDual ℝ H).symm ξ₂
  have h1 : ‖w₁‖ = ‖ξ₁‖ := LinearIsometryEquiv.norm_map _ ξ₁
  have h2 : ‖w₂‖ = ‖ξ₂‖ := LinearIsometryEquiv.norm_map _ ξ₂
  have heq_norm : ‖ξ₁‖ = ‖ξ₂‖ := le_antisymm (hξ₁.2 ξ₂ hξ₂.1) (hξ₂.2 ξ₁ hξ₁.1)
  have hmid_mem : ((1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂) ∈ frechetSubdiff φ v :=
    convex_frechetSubdiff hnb v hξ₁.1 hξ₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : ‖ξ₁‖ ≤ ‖(1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂‖ := hξ₁.2 _ hmid_mem
  have hmid_eq : (InnerProductSpace.toDual ℝ H).symm ((1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂) =
      (1 / 2 : ℝ) • (w₁ + w₂) := by
    rw [map_add, map_smul, map_smul, smul_add]
  have hmid_norm : ‖(1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂‖ = (1 / 2 : ℝ) * ‖w₁ + w₂‖ := by
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ H).symm, hmid_eq,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpara : ‖w₁ + w₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 = 2 * ‖w₁‖ ^ 2 + 2 * ‖w₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hsub0 : ‖w₁ - w₂‖ ^ 2 ≤ 0 := by
    have hge2 : 2 * ‖ξ₁‖ ≤ ‖w₁ + w₂‖ := by linarith
    have hsq : (2 * ‖ξ₁‖) ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ξ₁, norm_nonneg (w₁ + w₂)]) hge2
    have h4 : (2 * ‖ξ₁‖) ^ 2 = 4 * ‖ξ₁‖ ^ 2 := by ring
    rw [h1, h2, ← heq_norm] at hpara
    linarith
  have hw_eq : w₁ = w₂ := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w₁ - w₂)]))
  exact (InnerProductSpace.toDual ℝ H).symm.injective hw_eq

/-- In a real Hilbert space, every Fréchet subdifferential `∂φ(x)` is automatically weak*-closed
(AGS (1.4.8)): being convex and strongly closed, its Riesz preimage in `H` is separated from any
exterior point by a continuous linear functional, which by Riesz representation is an evaluation
functional in the weak* topology. -/
theorem isClosed_frechetSubdiff_weakDual_hilbert {φ : H → EReal} (hnb : NeverBot φ) (x : H) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := H)) ⁻¹' frechetSubdiff φ x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro ξ₀ hξ₀
  set e := InnerProductSpace.toDual ℝ H
  set K : Set H := e ⁻¹' frechetSubdiff φ x
  have hK_conv : Convex ℝ K := (convex_frechetSubdiff hnb x).linear_preimage e.toLinearMap
  have hK_closed : IsClosed K := (isClosed_frechetSubdiff hnb x).preimage e.continuous
  set w₀ : H := e.symm (WeakDual.toStrongDual ξ₀)
  have hw₀ : w₀ ∉ K := by
    intro hmem
    apply hξ₀
    change WeakDual.toStrongDual ξ₀ ∈ frechetSubdiff φ x
    simpa [K, w₀] using hmem
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hw₀
  set y : H := e.symm f
  have hf_eq : ∀ ξ : WeakDual ℝ H, ξ y = f (e.symm (WeakDual.toStrongDual ξ)) := by
    intro ξ
    have h1 : f (e.symm (WeakDual.toStrongDual ξ)) = ⟪y, e.symm (WeakDual.toStrongDual ξ)⟫ := by
      have hf : f = e y := (LinearIsometryEquiv.apply_symm_apply e f).symm
      conv_lhs => rw [hf]
      exact InnerProductSpace.toDual_apply_apply
    have h2 : ⟪y, e.symm (WeakDual.toStrongDual ξ)⟫ = ⟪e.symm (WeakDual.toStrongDual ξ), y⟫ :=
      real_inner_comm _ _
    have h3 : ⟪e.symm (WeakDual.toStrongDual ξ), y⟫ = (WeakDual.toStrongDual ξ) y := by
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2, h3]
    rfl
  refine ⟨{ξ : WeakDual ℝ H | u < ξ y}, ?_, ?_, ?_⟩
  · intro ξ hξ hmem
    have hKmem : e.symm (WeakDual.toStrongDual ξ) ∈ K := by
      simpa [K] using hmem
    have := hlt _ hKmem
    rw [← hf_eq ξ] at this
    exact lt_asymm hξ this
  · exact isOpen_lt continuous_const (WeakDual.eval_continuous y)
  · show u < ξ₀ y
    rw [hf_eq ξ₀]
    exact hgt

/-- **AGS Corollary 1.4.2 (Gradient flows in Hilbert spaces, p. 35, (1.4.15)):**
in a real Hilbert space `H` identified with its dual via the Riesz isomorphism `toDual ℝ H`,
any a.e. differentiable 2-curve of maximal slope `u` with respect to `‖∂°φ‖` satisfies
`u'(t) = -∂°φ(u(t))` a.e. on `I`. Weak*-closedness of `∂φ(x)` is discharged unconditionally by
`isClosed_frechetSubdiff_weakDual_hilbert`. -/
theorem IsCurveOfMaximalSlope.hilbert_gradient_flow {φ : H → EReal} {u : ℝ → H} {I : Set ℝ}
    (hIo : IsOpen I) (hnb : NeverBot φ)
    (hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t)
    (hu : IsCurveOfMaximalSlope 2 φ (fun x => (subdiffNorm φ x).toENNReal) u I) :
    ∀ᵐ t, t ∈ I → (minimalSection φ (u t)).Nonempty ∧
      ∀ ξ ∈ minimalSection φ (u t),
        deriv u t = -(InnerProductSpace.toDual ℝ H).symm ξ := by
  filter_upwards [hu.neg_minimalSection_subset_dualityMap hIo (by norm_num : (1 : ℝ) < 2)
    hnb (isClosed_frechetSubdiff_weakDual_hilbert hnb) hdu] with t ht htI
  obtain ⟨hne, hsub⟩ := ht htI
  refine ⟨hne, fun ξ hξ => ?_⟩
  have hmem := hsub ξ hξ
  rw [dualityMap_two_hilbert, mem_singleton_iff] at hmem
  have h1 := congrArg (InnerProductSpace.toDual ℝ H).symm hmem
  simpa using h1.symm

/-- **AGS Corollary 1.4.2, unconditional finite-dimensional Hilbert case:**
when `[FiniteDimensional ℝ H]`, both weak*-closedness of `∂φ(x)` and a.e. vector
differentiability of `u` follow automatically, so every 2-curve of maximal slope solves
`u'(t) = -∂°φ(u(t))` a.e. on `I`. -/
theorem IsCurveOfMaximalSlope.hilbert_gradient_flow_finDim [FiniteDimensional ℝ H]
    {φ : H → EReal} {u : ℝ → H} {I : Set ℝ}
    (hIo : IsOpen I) (hnb : NeverBot φ)
    (hu : IsCurveOfMaximalSlope 2 φ (fun x => (subdiffNorm φ x).toENNReal) u I) :
    ∀ᵐ t, t ∈ I → (minimalSection φ (u t)).Nonempty ∧
      ∀ ξ ∈ minimalSection φ (u t),
        deriv u t = -(InnerProductSpace.toDual ℝ H).symm ξ := by
  have hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t := by
    have hall : ∀ p : ℚ × ℚ, ∀ᵐ t, Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I →
        t ∈ Icc (p.1 : ℝ) (p.2 : ℝ) → DifferentiableAt ℝ u t := by
      intro ⟨q₁, q₂⟩
      by_cases hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I
      · by_cases hle : (q₁ : ℝ) ≤ (q₂ : ℝ)
        · have hac : IsACp 1 u (Icc (q₁ : ℝ) (q₂ : ℝ)) :=
            hu.1 (hsub (left_mem_Icc.2 hle)) (hsub (right_mem_Icc.2 hle))
          have hdiff := (ae_restrict_iff' measurableSet_Icc).1
            (hac.ae_differentiableAt ordConnected_Icc le_rfl)
          filter_upwards [hdiff] with t ht _ htIcc using ht htIcc
        · filter_upwards with t _ htIcc
          exact absurd (htIcc.1.trans htIcc.2) hle
      · filter_upwards with t hsub'
        exact absurd hsub' hsub
    filter_upwards [ae_all_iff.2 hall] with t ht htI
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds htI)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ht (q₁, q₂) hsub ⟨hq₁_hi.le, hq₂_lo.le⟩
  exact hu.hilbert_gradient_flow hIo hnb hdu

end HilbertSpace

end GradientFlows
