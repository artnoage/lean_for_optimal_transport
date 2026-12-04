module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureTimeMeasurability
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! The inverse of the pressure of a sum of powers and its derivative on positive
arguments. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.PowerPressureInverse

open Set Filter Topology
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α p : ι → ℝ}

noncomputable def extension (α p : ι → ℝ) (c : ℝ) :=
  min c 0 + powerPressure α p (max c 0)

omit [Nonempty ι] in
private theorem extension_nonneg {c : ℝ} (hc : 0 ≤ c) :
    extension α p c = powerPressure α p c := by simp [extension, hc]

omit [Nonempty ι] in
private theorem extension_nonpos (hp : ∀ i, 1 < p i) {c : ℝ} (hc : c ≤ 0) :
    extension α p c = c := by
  simp only [extension, min_eq_left hc, max_eq_right hc, powerPressure, powerE_zero (fun i ↦ (hp i).le), add_zero]

private theorem strictOn (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    StrictMonoOn (powerPressure α p) (Ici 0) := by
  intro a ha b _ hab
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab (zero_lt_one.trans (hp i)))
      (mul_pos (hα i) (sub_pos.mpr (hp i)))

theorem strict_extension (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    StrictMono (extension α p) := by
  intro a b hab
  by_cases hb : b ≤ 0
  · simpa only [extension_nonpos hp hb, extension_nonpos hp (hab.le.trans hb)] using hab
  by_cases ha : 0 ≤ a
  · rw [extension_nonneg ha, extension_nonneg (le_trans ha hab.le)]
    exact strictOn hα hp ha (le_trans ha hab.le) hab
  rw [extension_nonpos hp (le_of_not_ge ha), extension_nonneg (le_of_not_ge hb)]
  exact (lt_of_not_ge ha).trans_le (powerPressure_nonneg (fun i ↦ (hα i).le) hp (le_of_not_ge hb))

theorem onto_extension (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    Function.Surjective (extension α p) := by
  intro y
  by_cases hy : y ≤ 0
  · exact ⟨y, extension_nonpos hp hy⟩
  let j : ι := Classical.choice inferInstance
  let a := α j * (p j-1)
  have ha : 0 < a := mul_pos (hα j) (sub_pos.mpr (hp j))
  let R := max 1 (y/a)
  have hR : 1 ≤ R := le_max_left ..
  have hR₀ := zero_le_one.trans hR
  have hcont : Continuous (powerPressure α p) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (Real.continuous_rpow_const (zero_lt_one.trans (hp i)).le)
  have hyR : y ≤ powerPressure α p R := by
    calc y ≤ R*a := (div_le_iff₀ ha).mp (le_max_right ..)
         _ = a*R := mul_comm _ _
         _ ≤ a*R^p j := mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hR (hp j).le) ha.le
         _ ≤ _ := Finset.single_le_sum (f := fun i ↦ α i*(p i-1)*R^p i)
           (fun i _ ↦ mul_nonneg (mul_nonneg (hα i).le (sub_nonneg.mpr (hp i).le)) (Real.rpow_nonneg hR₀ _))
           (Finset.mem_univ j)
  have hy0 : powerPressure α p 0 ≤ y := by
    rw [powerPressure, powerE_zero (fun i ↦ (hp i).le)]; exact le_of_not_ge hy
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hR₀ hcont.continuousOn ⟨hy0,hyR⟩
  exact ⟨x, (extension_nonneg hx.1).trans hxy⟩

/-- Order isomorphism agreeing with the power pressure on nonnegative arguments.
The identity on the negative half-line gives an ambient real inverse. -/
noncomputable def pressureIso (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) : ℝ ≃o ℝ :=
  (strict_extension hα hp).orderIsoOfSurjective _ (onto_extension hα hp)

theorem pressureIso_apply (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {c : ℝ} (hc : 0 ≤ c) :
    pressureIso hα hp c = powerPressure α p c := extension_nonneg hc

theorem pressureIso_zero (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    pressureIso hα hp 0 = 0 := extension_nonpos hp le_rfl

theorem inverse_pos (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {y : ℝ} (hy : 0 < y) :
    0 < (pressureIso hα hp).symm y := by
  apply (pressureIso hα hp).lt_iff_lt.mp
  rw [pressureIso_zero, OrderIso.apply_symm_apply]; exact hy

/-- The denominator of the inverse derivative. -/
noncomputable abbrev pressureDerivative (α p : ι → ℝ) (c : ℝ) :=
  powerE' (fun i ↦ α i*(p i-1)) p c

theorem derivative_pos (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {c : ℝ} (hc : 0 < c) :
    0 < pressureDerivative α p c := by
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (mul_pos (mul_pos (hα i) (sub_pos.mpr (hp i))) (zero_lt_one.trans (hp i))) (Real.rpow_pos_of_pos hc _)
  · exact Finset.univ_nonempty

private theorem forward_hasDerivAt (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (pressureIso hα hp) (pressureDerivative α p c) c := by
  have hd : HasDerivAt (powerPressure α p) (pressureDerivative α p c) c := by
    unfold pressureDerivative powerE' powerPressure powerE
    convert! HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (Real.hasDerivAt_rpow_const (p := p i) (Or.inl hc.ne')).const_mul (α i*(p i-1))) using 1
    apply Finset.sum_congr rfl
    intro i _; ring
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hc).mono fun x hx ↦ pressureIso_apply hα hp hx.le)

theorem inverse_hasDerivAt (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (pressureIso hα hp).symm (pressureDerivative α p ((pressureIso hα hp).symm y))⁻¹ y := by
  let I := pressureIso hα hp
  have hc := inverse_pos hα hp hy
  exact (forward_hasDerivAt hα hp hc).of_local_left_inverse I.symm.continuous.continuousAt
    (derivative_pos hα hp hc).ne' (Eventually.of_forall I.apply_symm_apply)

theorem inverse_contDiffAt (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 1 (pressureIso hα hp).symm y := by
  let I := pressureIso hα hp
  have hc := inverse_pos hα hp hy
  have hfor : ContDiffAt ℝ 1 (I : ℝ → ℝ) (I.symm y) := by
    have H : ContDiffAt ℝ 1 (powerPressure α p) (I.symm y) := by
      exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hc.ne')
    exact H.congr_of_eventuallyEq ((eventually_gt_nhds hc).mono fun x hx ↦ pressureIso_apply hα hp hx.le)
  exact I.toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv
    (derivative_pos hα hp hc).ne' (mem_univ _) (forward_hasDerivAt hα hp hc) hfor

/-- Coefficient of the $i$-th gradient in the squared slope estimate. -/
noncomputable def weight (α p : ι → ℝ) (i : ι) := α i*(p i-1)*p i/(p i-1/2)

noncomputable def coefficient (α p : ι → ℝ) (i : ι) (c : ℝ) :=
  (p i-1/2)*c^(p i-1/2-1)/(pressureDerivative α p c)

/-- The density power expressed in pressure coordinates. -/
noncomputable def inversePower (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) (y : ℝ) :=
  (pressureIso hα hp).symm y ^ (p i-1/2)

omit [Fintype ι] [Nonempty ι] in
theorem weight_pos (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) :
    0 < weight α p i := div_pos (mul_pos (mul_pos (hα i) (sub_pos.mpr (hp i))) (zero_lt_one.trans (hp i))) (by linarith [hp i])

theorem coefficient_pos (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) {c : ℝ} (hc : 0 < c) :
    0 < coefficient α p i c := div_pos (mul_pos (by linarith [hp i]) (Real.rpow_pos_of_pos hc _)) (derivative_pos hα hp hc)

theorem inversePower_contDiffAt (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 1 (inversePower hα hp i) y :=
  (inverse_contDiffAt hα hp hy).rpow_const_of_ne (inverse_pos hα hp hy).ne'

theorem inversePower_hasDerivAt (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (inversePower hα hp i) (coefficient α p i ((pressureIso hα hp).symm y)) y := by
  unfold inversePower coefficient
  rw [div_eq_mul_inv]
  exact
    (Real.hasDerivAt_rpow_const (p := p i-1/2) (Or.inl (inverse_pos hα hp hy).ne')).comp y (inverse_hasDerivAt hα hp hy)

theorem inversePower_at_pressure (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    inversePower hα hp i (powerPressure α p c) = c^(p i-1/2) := by
  rw [inversePower, ← pressureIso_apply hα hp hc, OrderIso.symm_apply_apply]

/-- At each positive density, the normalized contributions are nonnegative and sum to
one. Their squares therefore sum to at most one. -/
theorem sum_weighted_derivatives (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) {c : ℝ} (hc : 0 < c) :
    (∑ i, (weight α p i * coefficient α p i c)^2)*c ≤ 1 := by
  let a i := α i*(p i-1)*p i*c^(p i-1)
  let D := pressureDerivative α p c
  have ha (i : ι) : 0 ≤ a i :=
    (mul_pos (mul_pos (mul_pos (hα i) (sub_pos.mpr (hp i))) (zero_lt_one.trans (hp i))) (Real.rpow_pos_of_pos hc _)).le
  have hD : 0 < D := derivative_pos hα hp hc
  have hsum : ∑ i, a i=D := rfl
  have he (i : ι) : weight α p i*coefficient α p i c*Real.sqrt c = a i/D := by
    have hexp : c^(p i-1/2-1)*Real.sqrt c = c^(p i-1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]; congr 1; ring
    have hq : p i-1/2 ≠ 0 := by linarith [hp i]
    unfold weight coefficient
    change _ = α i*(p i-1)*p i*c^(p i-1)/D
    rw [← hexp]
    change _ / (p i-1/2) * (_ / D) * _ = _
    have alg (u b z d s : ℝ) (hb : b ≠ 0) : (u/b)*(b*z/d)*s = u*(z*s)/d := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc _ = u*(b⁻¹*b)*(z*s)*d⁻¹ := by ring
           _ = _ := by rw [inv_mul_cancel₀ hb, mul_one]
    exact alg _ _ _ _ _ hq
  have hadd : ∑ i, a i/D = 1 := by rw [← Finset.sum_div, hsum, div_self hD.ne']
  calc (∑ i, (weight α p i*coefficient α p i c)^2)*c =
        ∑ i, (a i/D)^2 := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
          rw [← he, mul_pow (weight α p i*coefficient α p i c), Real.sq_sqrt hc.le]
       _ ≤ ∑ i, a i/D := by
          apply Finset.sum_le_sum; intro i _
          have hj : a i ≤ D := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ _)
          have h₁ : a i/D ≤ 1 := (div_le_iff₀ hD).mpr (by simpa using hj)
          have h₀ := div_nonneg (ha i) hD.le
          nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
       _ = 1 := hadd

end EVIPaper.Sec8.PowerPressureInverse
