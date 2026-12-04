module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! codex. An L² vector field for a bounded density gives an L² weak gradient
for the reference measure after multiplication by that density. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The kinetic energy of an L² field on a weighted measure, with its exact integral
against the reference. The density may vanish or be unbounded. -/
theorem density_kinetic_integral {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m ν : Measure X) {r : X → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hν : ν = m.withDensity (fun x ↦ ENNReal.ofReal (r x)))
    (v : Lp V 2 ν) :
    Integrable (fun x ↦ r x * ‖v x‖^2) m ∧ (∫ x, r x * ‖v x‖^2 ∂m) = ‖v‖^2 := by
  have hfin : ∀ᵐ x ∂m, ENNReal.ofReal (r x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hiv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have weighted (f : X → ℝ) (hi : Integrable f ν) : Integrable (fun x ↦ r x * f x) m := by
    rw [hν, integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal hfin] at hi
    simpa only [ENNReal.toReal_ofReal (hr0 _), smul_eq_mul] using hi
  have hweighted := weighted _ hiv
  have hchange (f : X → ℝ) : (∫ x, f x ∂ν) = ∫ x, r x * f x ∂m := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hr0 _), smul_eq_mul]
  have hvnorm : (∫ x, ‖v x‖ ^ 2 ∂ν) = ‖v‖ ^ 2 := by
    calc _ = ∫ x, ⟪v x, v x⟫ ∂ν := by simp only [real_inner_self_eq_norm_sq]
         _ = ⟪v, v⟫ := (MeasureTheory.L2.inner_def v v).symm
         _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  exact ⟨hweighted, (hchange (fun x ↦ ‖v x‖^2)).symm.trans hvnorm⟩

/-- Against a bounded density, the weak gradient `ρ • v` is square integrable for the
reference if `v` is square integrable for the weighted measure. -/
theorem density_smul_l2 {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m ν : Measure X) {r : X → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (hν : ν = m.withDensity (fun x ↦ ENNReal.ofReal (r x)))
    {M : ℝ} (hcap : ∀ᵐ x ∂m, r x ≤ M) (v : Lp V 2 ν)
    (hg : AEStronglyMeasurable (fun x ↦ r x • v x) m) :
    MemLp (fun x ↦ r x • v x) 2 m ∧
    (∫ x, ‖r x • v x‖ ^ 2 ∂m) ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨hweighted, hvnorm⟩ := density_kinetic_integral m ν hr hr0 hν v
  have hbound : ∀ᵐ x ∂m, ‖r x • v x‖ ^ 2 ≤ M * (r x * ‖v x‖ ^ 2) := by
    filter_upwards [hcap] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr0 x), mul_pow]
    calc r x ^ 2 * ‖v x‖ ^ 2 = r x * (r x * ‖v x‖ ^ 2) := by ring
         _ ≤ M * (r x * ‖v x‖ ^ 2) :=
           mul_le_mul_of_nonneg_right hx (mul_nonneg (hr0 x) (sq_nonneg _))
  have hig : Integrable (fun x ↦ ‖r x • v x‖ ^ 2) m :=
    (hweighted.const_mul M).mono' (hg.norm.pow 2)
      (hbound.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖r x • v x‖)]
        exact hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm hg).mpr hig, ?_⟩
  calc (∫ x, ‖r x • v x‖ ^ 2 ∂m) ≤ ∫ x, M * (r x * ‖v x‖ ^ 2) ∂m :=
         integral_mono_ae hig (hweighted.const_mul M) hbound
       _ = M * ‖v‖ ^ 2 := by rw [integral_const_mul, hvnorm]

end EVIPaper.Sec8
