module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch4.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Integrals of the discrete residuals

AGS Lemma 4.2.1, p. 90. The cell computations use step minimality and apply to
variable partitions. The upper endpoint of the energy drop is the first node at or after `T`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter EVIPaper.Sec2

variable {X : Type*} [MetricSpace X] {P : Partition} {U : ℕ → X} {φ : X → EReal}

private theorem cell_integrable_of_eq {f g : ℝ → ℝ} {n : ℕ} (hg : Continuous g)
    (h : EqOn f g (Ioc (P.t n) (P.t (n + 1)))) :
    IntervalIntegrable f volume (P.t n) (P.t (n + 1)) := by
  apply (intervalIntegrable_congr _).2 (hg.intervalIntegrable _ _)
  simpa only [uIoc_of_le (P.t_strictMono.monotone (Nat.le_succ n))] using h

/-- The `k`th moment of `1 − ℓ` on a full cell. In particular its integral is half the step
and its second moment is one third of the step. -/
theorem Partition.integral_one_sub_ell_pow (P : Partition) (n k : ℕ) :
    ∫ t in P.t n..P.t (n + 1), (1 - P.ell t) ^ k = P.step n / (k + 1) := by
  have hτ := P.step_pos n
  have hab := P.t_strictMono.monotone (Nat.le_succ n)
  calc
    _ = ∫ t in P.t n..P.t (n + 1), (P.t (n + 1) - t) ^ k / (P.step n) ^ k := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro t ht
      dsimp only
      rw [Partition.ell_of_mem_Ioc ⟨ht.1, ht.2.le⟩, ← div_pow, P.t_succ]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x ^ k), sub_self, P.t_succ, add_sub_cancel_left, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
      field_simp

/-- The first moment of the interpolation parameter on a cell of a variable partition. -/
theorem Partition.integral_ell (P : Partition) (n : ℕ) :
    ∫ t in P.t n..P.t (n + 1), P.ell t = P.step n / 2 := by
  have hi : IntervalIntegrable P.ell volume (P.t n) (P.t (n + 1)) :=
    cell_integrable_of_eq (g := fun t ↦ (t - P.t n) / P.step n) (by fun_prop)
      (fun _ ht ↦ Partition.ell_of_mem_Ioc ht)
  have h := P.integral_one_sub_ell_pow n 1
  norm_num only [pow_one, Nat.cast_one, one_add_one_eq_two] at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    P.t_succ, add_sub_cancel_left, smul_eq_mul, mul_one] at h
  rw [P.t_succ]
  linarith

/-- One step compared with the previous iterate in the minimisation problem. -/
private theorem step_penalty_le_drop (hnb : NeverBot φ) (hU : IsDiscreteSolution φ 2 P U)
    (h0 : U 0 ∈ dom φ) (n : ℕ) :
    dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  have h := toReal_add_le_of_mem_resolvent hnb (P.step_pos n) (hU n)
    (hU.mem_dom hnb h0 (n + 1)) (hU.mem_dom hnb h0 n)
  norm_num [coeffP, Real.rpow_natCast] at h
  rw [Real.rpow_neg_one] at h
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  linarith

private theorem posPart_residual_integrable_cell (P : Partition) (φ : X → EReal) (U : ℕ → X) (n : ℕ) :
    IntervalIntegrable (fun t ↦ max (residual P φ U t) 0) volume (P.t n) (P.t (n + 1)) := by
  have hab := P.t_strictMono.monotone (Nat.le_succ n)
  have hi := intervalIntegrable_residual_cell P φ U n le_rfl hab le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  exact hi.sup integrableOn_zero

/-- AGS (4.2.4), the integral of the positive part of the residual on a full cell. -/
theorem IsDiscreteSolution.integral_posPart_residual_cell_le (hnb : NeverBot φ)
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) (n : ℕ) :
    ∫ t in P.t n..P.t (n + 1), max (residual P φ U t) 0 ≤
      P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
        dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n)) := by
  let gap := (φ (U n)).toReal - (φ (U (n + 1))).toReal - dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n)
  have hgap : 0 ≤ gap := sub_nonneg.mpr (step_penalty_le_drop hnb hU h0 n)
  have hτ := P.step_pos n
  have hab := P.t_strictMono.monotone (Nat.le_succ n)
  have hD : P.step n / 2 * discreteDerivSq P U n = dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) := by
    rw [discreteDerivSq]; field_simp
  have hlin : IntervalIntegrable (fun t ↦ (1 - P.ell t) * (2 * gap)) volume (P.t n) (P.t (n + 1)) := by
    apply cell_integrable_of_eq (g := fun t ↦ (1 - (t - P.t n) / P.step n) * (2 * gap))
    · fun_prop
    · intro t ht; simp only [Partition.ell_of_mem_Ioc ht]
  calc
    _ ≤ ∫ t in P.t n..P.t (n + 1), (1 - P.ell t) * (2 * gap) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab
        (posPart_residual_integrable_cell P φ U n) hlin
      intro t ht
      have hm : t ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨ht.1, ht.2.le⟩
      have hℓ := Partition.ell_mem_Icc hm
      have hnon := mul_nonneg (sub_nonneg.mpr hℓ.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hgap)
      rw [residual_of_mem_Ioc P φ U hm, hD]
      refine max_le ?_ hnon
      change 2 * (1 - P.ell t) * gap - _ ≤ _
      have hd : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [mul_nonneg (mul_nonneg hℓ.1 hτ.le) hd, mul_left_comm (2 : ℝ) (1 - P.ell t) gap,
        mul_assoc (2 : ℝ) (1 - P.ell t) gap]
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      have hm := P.integral_one_sub_ell_pow n 1
      norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
      rw [hm]; dsimp [gap]; ring

/-- Weighted Cauchy–Schwarz for the exponential in AGS (4.2.2), with its finite-horizon factor. -/
theorem sq_integral_exp_mul_le {D : ℝ → ℝ} {lam T : ℝ} (hlam : lam ≤ 0) (hT : 0 ≤ T)
    (hD : IntervalIntegrable D volume 0 T)
    (hD2 : IntervalIntegrable (fun t ↦ D t ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * D t) ^ 2 ≤
      (1 - Real.exp (2 * lam * T)) / 2 * ∫ t in (0 : ℝ)..T, |lam| * D t ^ 2 := by
  let w := fun t : ℝ ↦ |lam| * Real.exp (2 * lam * t)
  let b := fun t : ℝ ↦ |lam| * Real.exp (lam * t) * D t
  let q := fun t : ℝ ↦ |lam| * D t ^ 2
  have hw : IntervalIntegrable w volume 0 T := Continuous.intervalIntegrable (by dsimp [w]; fun_prop) _ _
  have hb : IntervalIntegrable b volume 0 T := hD.continuousOn_mul (by fun_prop)
  have hq : IntervalIntegrable q volume 0 T := hD2.const_mul _
  have hmass : (∫ t in (0 : ℝ)..T, w t) = (1 - Real.exp (2 * lam * T)) / 2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -Real.exp (2 * lam * t) / 2)
      (f' := w) (a := 0) (b := T) (fun t _ ↦ ?_) hw
    · rw [he, mul_zero, Real.exp_zero]; ring
    · have hlin : HasDerivAt (fun s : ℝ ↦ 2 * lam * s) (2 * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * lam)
      convert hlin.exp.neg.div_const 2 using 1
      dsimp [w]; rw [abs_of_nonpos hlam]; ring
  have hquad (c : ℝ) :
      2 * c * (∫ t in (0 : ℝ)..T, b t) ≤ c ^ 2 * (∫ t in (0 : ℝ)..T, w t) + ∫ t in (0 : ℝ)..T, q t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hw.const_mul _) hq]
    apply intervalIntegral.integral_mono hT (hb.const_mul _) ((hw.const_mul _).add hq)
    intro t
    dsimp [b, w, q]
    rw [show 2 * lam * t = lam * t + lam * t by ring, Real.exp_add]
    nlinarith [mul_nonneg (abs_nonneg lam) (sq_nonneg (c * Real.exp (lam * t) - D t))]
  have hdisc := discrim_le_zero (a := ∫ t in (0 : ℝ)..T, w t) (b := -2 * ∫ t in (0 : ℝ)..T, b t)
    (c := ∫ t in (0 : ℝ)..T, q t) fun c ↦ by linarith [hquad c]
  rw [discrim, hmass] at hdisc
  change (∫ t in (0 : ℝ)..T, b t) ^ 2 ≤ _ * ∫ t in (0 : ℝ)..T, q t
  nlinarith

section Defect

private theorem defect_cell {n : ℕ} {t : ℝ} (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    interpStepDist P U t = (1 - P.ell t) * dist (U n) (U (n + 1)) := by
  rw [interpStepDist, Partition.interp_of_mem_Ioc U ht, Partition.delayed_of_mem_Ioc U ht, dist_comm]

private theorem defect_pow_integrable_cell (P : Partition) (U : ℕ → X) (n k : ℕ) :
    IntervalIntegrable (fun t ↦ interpStepDist P U t ^ k) volume (P.t n) (P.t (n + 1)) := by
  apply cell_integrable_of_eq (g := fun t ↦ ((1 - (t - P.t n) / P.step n) * dist (U n) (U (n + 1))) ^ k)
  · fun_prop
  · intro t ht; simp only [defect_cell ht, Partition.ell_of_mem_Ioc ht]

/-- Exact cell integral underlying AGS (4.2.5). -/
theorem integral_interpStepDist_sq_cell (P : Partition) (U : ℕ → X) (n : ℕ) :
    ∫ t in P.t n..P.t (n + 1), interpStepDist P U t ^ 2 = P.step n / 3 * dist (U n) (U (n + 1)) ^ 2 := by
  calc
    _ = ∫ t in P.t n..P.t (n + 1), (1 - P.ell t) ^ 2 * dist (U n) (U (n + 1)) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (P.t_strictMono.monotone (Nat.le_succ n))
      intro t ht; simp only [defect_cell ⟨ht.1, ht.2.le⟩, mul_pow]
    _ = _ := by rw [intervalIntegral.integral_mul_const, P.integral_one_sub_ell_pow]; norm_num

/-- AGS (4.2.6), the weighted residual and squared defect on one cell. -/
theorem IsDiscreteSolution.residual_integral_cell_le (hnb : NeverBot φ)
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {lam : ℝ} (hlam : lam ≤ 0)
    (n : ℕ) (hadm : 0 ≤ 1 + lam * P.step n) :
    (∫ t in P.t n..P.t (n + 1), Real.exp (2 * lam * t) *
      (max (residual P φ U t) 0 + |lam| * interpStepDist P U t ^ 2)) ≤
      P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal) := by
  let R := fun t ↦ max (residual P φ U t) 0
  let K := fun t ↦ |lam| * interpStepDist P U t ^ 2
  have hRK := (posPart_residual_integrable_cell P φ U n).add ((defect_pow_integrable_cell P U n 2).const_mul |lam|)
  have hτ := P.step_pos n
  have hle : |lam| * P.step n ≤ 1 := by rw [abs_of_nonpos hlam]; linarith
  have hp := mul_le_mul_of_nonneg_right hle (sq_nonneg (dist (U n) (U (n + 1))))
  have hr := hU.integral_posPart_residual_cell_le hnb h0 n
  field_simp [hτ.ne'] at hr
  calc
    _ ≤ ∫ t in P.t n..P.t (n + 1), R t + K t := by
      apply intervalIntegral.integral_mono_on (P.t_strictMono.monotone (Nat.le_succ n))
        (hRK.continuousOn_mul (by fun_prop)) hRK
      intro t ht
      apply mul_le_of_le_one_left (add_nonneg (le_max_right _ _) (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((P.t_nonneg n).trans ht.1))
    _ = _ := intervalIntegral.integral_add (posPart_residual_integrable_cell P φ U n)
      ((defect_pow_integrable_cell P U n 2).const_mul |lam|)
    _ ≤ _ := by
      dsimp [K, R]
      rw [intervalIntegral.integral_const_mul, integral_interpStepDist_sq_cell]
      nlinarith [sq_nonneg (dist (U n) (U (n + 1)))]

/-- Sum full-cell bounds and truncate the final cell at an arbitrary nonnegative time. -/
private theorem integral_le_of_cell_drop {f : ℝ → ℝ} {e : ℕ → ℝ} {C T : ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hTN : T ≤ P.t N) (hnn : ∀ t, 0 ≤ f t)
    (hint : ∀ n, IntervalIntegrable f volume (P.t n) (P.t (n + 1)))
    (hcell : ∀ n, (∫ t in P.t n..P.t (n + 1), f t) ≤ C * (e n - e (n + 1))) :
    (∫ t in (0 : ℝ)..T, f t) ≤ C * (e 0 - e N) := by
  have hi : IntervalIntegrable f volume (P.t 0) (P.t N) :=
    IntervalIntegrable.trans_iterate fun n _ ↦ hint n
  calc
    _ ≤ ∫ t in P.t 0..P.t N, f t := by
      rw [P.t_zero] at hi ⊢
      exact intervalIntegral.integral_mono_interval le_rfl hT hTN (ae_of_all _ hnn) hi
    _ = _ := (intervalIntegral.sum_integral_adjacent_intervals fun n _ ↦ hint n).symm
    _ ≤ ∑ n ∈ Finset.range N, C * (e n - e (n + 1)) := Finset.sum_le_sum fun n _ ↦ hcell n
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']

/-- **AGS Lemma 4.2.1, (4.2.1)–(4.2.3).** The squared-defect integral in the
Cauchy–Schwarz bound has the weight given by the proof on p. 90. One may take `N = P.index T`,
including at a node or at `T = 0`. Step minimality suffices for all three bounds. -/
theorem IsDiscreteSolution.residual_integral_bounds (hnb : NeverBot φ)
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {lam T : ℝ} (hlam : lam ≤ 0)
    (hadm : ∀ n, 0 ≤ 1 + lam * P.step n) {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    let drop := (φ (U 0)).toReal - (φ (U N)).toReal
    (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) *
      (max (residual P φ U t) 0 + |lam| * interpStepDist P U t ^ 2)) ≤ P.mesh * drop ∧
    (∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t) ^ 2 ≤
      (1 / 2) * (∫ t in (0 : ℝ)..T, |lam| * interpStepDist P U t ^ 2) ∧
    (1 / 2) * (∫ t in (0 : ℝ)..T, |lam| * interpStepDist P U t ^ 2) ≤ |lam| * P.mesh ^ 2 / 3 * drop := by
  let e := fun n ↦ (φ (U n)).toReal
  let R := fun t ↦ max (residual P φ U t) 0
  let D := interpStepDist P U
  let K := fun t ↦ |lam| * D t ^ 2
  let F := fun t ↦ Real.exp (2 * lam * t) * (R t + K t)
  have hK0 (t : ℝ) : 0 ≤ K t := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hF0 (t : ℝ) : 0 ≤ F t := mul_nonneg (Real.exp_pos _).le (add_nonneg (le_max_right _ _) (hK0 t))
  have hR (n : ℕ) : IntervalIntegrable R volume (P.t n) (P.t (n + 1)) :=
    posPart_residual_integrable_cell P φ U n
  have hK (n : ℕ) : IntervalIntegrable K volume (P.t n) (P.t (n + 1)) :=
    (defect_pow_integrable_cell P U n 2).const_mul _
  have hF (n : ℕ) : IntervalIntegrable F volume (P.t n) (P.t (n + 1)) :=
    ((hR n).add (hK n)).continuousOn_mul (by fun_prop)
  have hKi (n : ℕ) : ∫ t in P.t n..P.t (n + 1), K t = |lam| * (P.step n / 3 * dist (U n) (U (n + 1)) ^ 2) := by
    dsimp [K, D]; rw [intervalIntegral.integral_const_mul, integral_interpStepDist_sq_cell]
  have hdrop (n : ℕ) : 0 ≤ e n - e (n + 1) :=
    (div_nonneg (sq_nonneg _) (by positivity [P.step_pos n])).trans (step_penalty_le_drop hnb hU h0 n)
  have hcomb (n : ℕ) : (∫ t in P.t n..P.t (n + 1), F t) ≤ P.mesh * (e n - e (n + 1)) :=
    (hU.residual_integral_cell_le hnb h0 hlam n (hadm n)).trans
      (mul_le_mul_of_nonneg_right (P.step_le_mesh n) (hdrop n))
  have hquad (n : ℕ) : (∫ t in P.t n..P.t (n + 1), K t) ≤ (2 * |lam| * P.mesh ^ 2 / 3) * (e n - e (n + 1)) := by
    have hτ := P.step_pos n
    have hp := (div_le_iff₀ (by positivity : 0 < 2 * P.step n)).mp (step_penalty_le_drop hnb hU h0 n)
    change dist (U n) (U (n + 1)) ^ 2 ≤ (e n - e (n + 1)) * (2 * P.step n) at hp
    rw [hKi]
    calc
      _ ≤ |lam| * (P.step n / 3 * ((e n - e (n + 1)) * (2 * P.step n))) := by gcongr
      _ = (2 * |lam| / 3 * P.step n ^ 2) * (e n - e (n + 1)) := by ring
      _ ≤ (2 * |lam| / 3 * P.mesh ^ 2) * (e n - e (n + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (hdrop n)
        gcongr
        exact P.step_le_mesh n
      _ = _ := by ring
  have hDi (k : ℕ) : IntervalIntegrable (fun t ↦ D t ^ k) volume 0 T := by
    have hh : IntervalIntegrable (fun t ↦ D t ^ k) volume (P.t 0) (P.t N) :=
      IntervalIntegrable.trans_iterate fun n _ ↦ defect_pow_integrable_cell P U n k
    rw [P.t_zero] at hh
    apply hh.mono_set
    rw [uIcc_of_le hT, uIcc_of_le (P.t_nonneg N)]; exact Icc_subset_Icc_right hTN
  have hcs := sq_integral_exp_mul_le hlam hT (by simpa only [pow_one] using hDi 1) (hDi 2)
  have hkint : 0 ≤ ∫ t in (0 : ℝ)..T, K t := intervalIntegral.integral_nonneg_of_forall hT hK0
  have hsum := integral_le_of_cell_drop hT hTN hK0 hK hquad
  exact ⟨integral_le_of_cell_drop hT hTN hF0 hF hcomb,
    hcs.trans (mul_le_mul_of_nonneg_right (by linarith [(Real.exp_pos (2 * lam * T))]) hkint), by linarith⟩

end Defect

end GradientFlows
