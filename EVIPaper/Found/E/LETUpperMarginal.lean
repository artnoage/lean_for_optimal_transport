module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic

/-!
# A bound on the second marginal of an optimal ordinary LET plan

Only the part of the source with label less than the reciprocal threshold
needs to be dominated by the scaled target. The diagonal inequality applies
there once local domination transfers target-null sets to source-null sets.
Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.LogEntropyTransport

open Filter MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- If the source restricted to first factors below `1/k` is dominated by
`k²` times the target, the second marginal factor is at most `k` target-a.e. -/
theorem secondFactor_le_of_small_firstFactors {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {k : ℝ} (hk : 0 < k)
    (hlocal : μ.toMeasure.restrict {x | (γ.1.toMeasure.fst.rnDeriv μ x).toReal < 1/k} ≤
      ENNReal.ofReal k ^ 2 • ν.toMeasure) :
    ∀ᵐ x ∂ν.toMeasure, (γ.1.toMeasure.snd.rnDeriv ν x).toReal ≤ k := by
  let η := γ.1.toMeasure
  let u := fun x ↦ (η.fst.rnDeriv μ x).toReal
  let v := fun x ↦ (η.snd.rnDeriv ν x).toReal
  let U := {x | u x < 1/k}
  let A := {x | k < v x}
  have hU : MeasurableSet U := measurableSet_lt (Measure.measurable_rnDeriv _ _).ennreal_toReal measurable_const
  have hA : MeasurableSet A := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hac : μ.toMeasure.restrict U ≪ ν.toMeasure :=
    hlocal.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  obtain ⟨S,T,_,_,hS,hT,hpolar⟩ := exists_conull_rnDeriv_product_of_minimizes γ hmin
  have hAon : ∀ᵐ x ∂μ.toMeasure.restrict U, x ∈ A := by
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (show ∀ᵐ x ∂μ.toMeasure, x ∈ S
      from mem_ae_iff.mpr hS), hac.ae_le (show ∀ᵐ x ∂ν.toMeasure, x ∈ T from mem_ae_iff.mpr hT)]
      with x hx hs ht
    have hd : 1 ≤ u x * v x := by simpa only [dist_self, hopfLaxCos_zero, one_pow] using hpolar x hs x ht
    have hu : u x * k < 1 := (lt_div_iff₀ hk).mp hx
    exact lt_of_not_ge fun h ↦ hu.not_ge (hd.trans (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg))
  have hm : μ.toMeasure U ≤ ENNReal.ofReal k ^ 2 * ν.toMeasure A := by
    apply le_trans _ (hlocal A)
    rw [Measure.restrict_apply hA]
    apply measure_mono_ae
    filter_upwards [(ae_restrict_iff' hU).mp hAon] with x hx hxU
    exact ⟨hx hxU, hxU⟩
  have hmr := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hk.le] at hmr
  have hedge : η.snd A ≤ η.fst U := by
    rw [Measure.snd_apply hA, Measure.fst_apply hU]
    apply measure_mono_ae
    filter_upwards [ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin] with z hz hy
    let t := min (dist z.1 z.2) (Real.pi/2)
    have hcos := Real.cos_sq_le_one t
    have hprod : u z.1 * v z.2 ≤ 1 := by
      have H := congrArg ENNReal.toReal hz
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at H
      exact H.trans_le hcos
    apply (lt_div_iff₀ hk).mpr
    by_contra! hu
    have hpos : 0 < u z.1 := by_contra fun hn ↦ by
      have he := le_antisymm (le_of_not_gt hn) (show 0 ≤ u z.1 from ENNReal.toReal_nonneg)
      rw [he, zero_mul] at hu
      linarith
    exact (hu.trans_lt (mul_lt_mul_of_pos_left (show k < v z.2 from hy) hpos)).not_ge hprod
  have huInt : Integrable u μ.toMeasure := Measure.integrable_toReal_rnDeriv
  have hvInt : Integrable v ν.toMeasure := Measure.integrable_toReal_rnDeriv
  have hj₀ : (∫ x in U, u x ∂μ.toMeasure) = η.fst.real U := Measure.setIntegral_toReal_rnDeriv γ.2.1 U
  have hj₁ : (∫ x in A, v x ∂ν.toMeasure) = η.snd.real A := Measure.setIntegral_toReal_rnDeriv γ.2.2 A
  have huBound := integral_mono_ae huInt.integrableOn (integrable_const (1/k))
    ((ae_restrict_mem hU).mono fun x hx ↦ (show u x < 1/k from hx).le)
  rw [hj₀, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at huBound
  have hedge' := ENNReal.toReal_mono (measure_ne_top η.fst U) hedge
  have hmass : μ.toMeasure.real U ≤ k ^ 2 * ν.toMeasure.real A := hmr
  have hup : (∫ x in A, v x ∂ν.toMeasure) ≤ ∫ _ in A, k ∂ν.toMeasure := by
    rw [hj₁, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    calc η.snd.real A ≤ η.fst.real U := hedge'
         _ ≤ μ.toMeasure.real U * (1/k) := huBound
         _ ≤ (k^2 * ν.toMeasure.real A) * (1/k) :=
           mul_le_mul_of_nonneg_right hmass (one_div_pos.mpr hk).le
         _ = _ := by field_simp
  have hlo : (fun _ : X ↦ k) ≤ᵐ[ν.toMeasure.restrict A] v :=
    (ae_restrict_mem hA).mono fun x hx ↦ (show k < v x from hx).le
  have heq := (integral_eq_iff_of_ae_le (integrable_const k) hvInt.integrableOn hlo).mp
    (le_antisymm (integral_mono_ae (integrable_const _) hvInt.integrableOn hlo) hup)
  filter_upwards [(ae_restrict_iff' hA).mp heq] with x hx
  exact le_of_not_gt fun h ↦ h.ne (hx h)

end EVIPaper.LogEntropyTransport
