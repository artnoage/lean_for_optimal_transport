module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Kantorovich
public import GradientFlows.Ch6.CTransform

/-!
# The support of an optimal plan is c-monotone (continuous costs)

The necessity part of AGS Theorem 6.1.4 (p. 136) for a continuous real-valued cost, proved
directly, without the duality (6.1.1), which the book uses here.

Suppose `(xᵢ, yᵢ) ∈ supp γ`, `i < n`, and a permutation `σ` lowers the cost:
`∑ c(xᵢ, y_{σ i}) < ∑ c(xᵢ, yᵢ)`. Then small boxes `Bᵢ = U_i × V_i` around the points have positive
mass, and on `U_i × V_j` the cost is within `δ` of `c(xᵢ, yⱼ)`. With the normalised restrictions
`αᵢ = γ|Bᵢ / γ(Bᵢ)` and their marginals `aᵢ`, `bᵢ`, the plan

  `γ' = (γ − λ ∑ αᵢ) + λ ∑ aᵢ ⊗ b_{σ i}`

has the same marginals as `γ`, and for small `λ > 0` it is a probability measure with strictly
smaller cost. So an optimal plan of finite cost has a c-monotone support.

## Main theorems
* `GradientFlows.cMonotone_support_of_mem_optimalPlans`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GradientFlows

theorem ENNReal.ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

/-- **Necessity in Theorem 6.1.4 for continuous costs**: for a continuous real-valued cost, the
support of an optimal plan of finite cost is c-monotone. -/
theorem cMonotone_support_of_mem_optimalPlans {c : X × Y → ℝ≥0∞} (hc : Continuous c)
    (hfin : ∀ z, c z ≠ ⊤) {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ optimalPlans c μ ν) (hcost : planCost c γ ≠ ⊤) :
    CMonotone c (γ : Measure (X × Y)).support := by
  classical
  intro n p hp σ
  by_contra hlt
  push Not at hlt
  set c' : X × Y → ℝ := fun z ↦ (c z).toReal with hc'def
  have hc' : Continuous c' := ENNReal.continuousOn_toReal.comp_continuous hc hfin
  have hcc' : ∀ z, c z = ENNReal.ofReal (c' z) := fun z ↦ (ENNReal.ofReal_toReal (hfin z)).symm
  set A := ∑ i, c' (p i) with hA
  set B := ∑ i, c' ((p i).1, (p (σ i)).2) with hB
  have hAB : B < A := by
    have h := (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)
      (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)).2 hlt
    rwa [ENNReal.toReal_sum (fun i _ ↦ hfin _), ENNReal.toReal_sum (fun i _ ↦ hfin _)] at h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [hA, hB] at hAB
    · exact h0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set δ : ℝ := (A - B) / (4 * n) with hδdef
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hnδ : 4 * n * δ = A - B := by rw [hδdef]; field_simp
  -- a common radius for all pairs of points
  have hr : ∀ i j, ∃ r > 0, ∀ z, dist z ((p i).1, (p j).2) < r →
      |c' z - c' ((p i).1, (p j).2)| < δ := fun i j ↦ by
    obtain ⟨r, hr, h⟩ := Metric.continuous_iff.1 hc' ((p i).1, (p j).2) δ hδ
    exact ⟨r, hr, fun z hz ↦ by simpa [Real.dist_eq] using h z hz⟩
  choose R hRpos hR using hr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set r := Finset.univ.inf' Finset.univ_nonempty fun ij : Fin n × Fin n ↦ R ij.1 ij.2 with hrdef
  have hr0 : 0 < r := (Finset.lt_inf'_iff _).2 fun ij _ ↦ hRpos _ _
  have hrle : ∀ i j, r ≤ R i j := fun i j ↦
    Finset.inf'_le (fun ij : Fin n × Fin n ↦ R ij.1 ij.2) (Finset.mem_univ (i, j))
  set U : Fin n → Set X := fun i ↦ ball (p i).1 r
  set V : Fin n → Set Y := fun j ↦ ball (p j).2 r
  set Bx : Fin n → Set (X × Y) := fun i ↦ U i ×ˢ V i with hBx
  have hbound : ∀ i j (x : X) (y : Y), x ∈ U i → y ∈ V j →
      |c' (x, y) - c' ((p i).1, (p j).2)| < δ := by
    intro i j x y hx hy
    refine hR i j _ ?_
    rw [Prod.dist_eq]
    exact lt_of_lt_of_le (max_lt hx hy) (hrle i j)
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  have hmeasB : ∀ i, MeasurableSet (Bx i) := fun i ↦ measurableSet_ball.prod measurableSet_ball
  have hm0 : ∀ i, 0 < γm (Bx i) := fun i ↦ by
    refine (Measure.mem_support_iff_forall _).1 (hp i) _ ?_
    rw [show Bx i = ball (p i) r from ball_prod_same _ _ _]
    exact ball_mem_nhds _ hr0
  set m : Fin n → ℝ≥0∞ := fun i ↦ γm (Bx i) with hmdef
  have hmtop : ∀ i, m i ≠ ⊤ := fun i ↦ measure_ne_top _ _
  have hm0' : ∀ i, m i ≠ 0 := fun i ↦ (hm0 i).ne'
  -- normalised restrictions and their marginals
  set α : Fin n → Measure (X × Y) := fun i ↦ (m i)⁻¹ • γm.restrict (Bx i) with hαdef
  have hαprob : ∀ i, IsProbabilityMeasure (α i) := fun i ↦ ⟨by
    simp only [hαdef, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hm0' i) (hmtop i)⟩
  set a : Fin n → Measure X := fun i ↦ (α i).fst
  set b : Fin n → Measure Y := fun i ↦ (α i).snd
  have : ∀ i, IsProbabilityMeasure (a i) := fun i ↦ by have := hαprob i; infer_instance
  have : ∀ i, IsProbabilityMeasure (b i) := fun i ↦ by have := hαprob i; infer_instance
  -- the step size
  set w := Finset.univ.inf' Finset.univ_nonempty m with hwdef
  have hw0 : w ≠ 0 := ((Finset.lt_inf'_iff _).2 fun i _ ↦ hm0 i).ne'
  have hwle : ∀ i, w ≤ m i := fun i ↦ Finset.inf'_le m (Finset.mem_univ i)
  have hwtop : w ≠ ⊤ := ne_top_of_le_ne_top (hmtop ⟨0, hn⟩) (hwle _)
  set lam : ℝ≥0∞ := w / n with hlam
  have hlam0 : lam ≠ 0 := by simp [hlam, hw0]
  have hlamtop : lam ≠ ⊤ := by simp [hlam, ENNReal.div_eq_top, hwtop, hn.ne']
  set Rm : Measure (X × Y) := ∑ i, lam • α i with hRm
  set Am : Measure (X × Y) := ∑ i, lam • (a i).prod (b (σ i)) with hAm
  -- `Rm ≤ γ`
  have hRle : Rm ≤ γm := by
    refine Measure.le_iff'.2 fun s ↦ ?_
    have hcoef : ∀ i, lam * (m i)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := fun i ↦ by
      calc lam * (m i)⁻¹ = w * (m i)⁻¹ * (n : ℝ≥0∞)⁻¹ := by rw [hlam, div_eq_mul_inv]; ring
        _ ≤ m i * (m i)⁻¹ * (n : ℝ≥0∞)⁻¹ := by gcongr; exact hwle i
        _ = (n : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel (hm0' i) (hmtop i), one_mul]
    calc Rm s = ∑ i, lam * ((m i)⁻¹ * γm.restrict (Bx i) s) := by
          simp [hRm, hαdef, Measure.coe_finsetSum, Finset.sum_apply]
      _ ≤ ∑ _i : Fin n, (n : ℝ≥0∞)⁻¹ * γm s := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← mul_assoc]
          exact mul_le_mul' (hcoef i) (Measure.restrict_apply_le _ _)
      _ = γm s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul]
  -- marginals of the exchanged mass
  have hfst : Am.fst = Rm.fst := by
    ext s hs
    simp only [hAm, hRm, Measure.fst_apply hs, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one, prod_univ]
    exact congrArg _ (Measure.fst_apply hs)
  have hsnd : Am.snd = Rm.snd := by
    ext s hs
    simp only [hAm, hRm, Measure.snd_apply hs, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp σ (fun i ↦ lam * α i (Prod.snd ⁻¹' s))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul, univ_prod]
    exact congrArg _ (Measure.snd_apply hs)
  -- the competitor
  have : IsFiniteMeasure Rm := isFiniteMeasure_of_le _ hRle
  set γ0 : Measure (X × Y) := γm - Rm
  have hsplit : γ0 + Rm = γm := Measure.sub_add_cancel_of_le hRle
  set γ' : Measure (X × Y) := γ0 + Am with hγ'
  have hγfst : γm.fst = μ := hγ.1.1
  have hγsnd : γm.snd = ν := hγ.1.2
  have h'fst : γ'.fst = μ := by
    rw [hγ', Measure.fst_add, hfst, ← Measure.fst_add, hsplit, hγfst]
  have h'snd : γ'.snd = ν := by
    rw [hγ', Measure.snd_add, hsnd, ← Measure.snd_add, hsplit, hγsnd]
  have hγ'prob : IsProbabilityMeasure γ' := ⟨by rw [← Measure.fst_univ, h'fst, measure_univ]⟩
  have hplan : (⟨γ', hγ'prob⟩ : ProbabilityMeasure (X × Y)) ∈ transportPlans μ ν :=
    ⟨h'fst, h'snd⟩
  -- the cost of the removed mass
  have hRcost : lam * ENNReal.ofReal (A - n * δ) ≤ ∫⁻ z, c z ∂Rm := by
    have hi : ∀ i, ENNReal.ofReal (c' (p i) - δ) ≤ ∫⁻ z, c z ∂(α i) := by
      intro i
      rw [hαdef, lintegral_smul_measure]
      have hlow : ∫⁻ _ in Bx i, ENNReal.ofReal (c' (p i) - δ) ∂γm ≤ ∫⁻ z in Bx i, c z ∂γm := by
        refine setLIntegral_mono' (hmeasB i) fun z hz ↦ ?_
        rw [hcc' z]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hbound i i z.1 z.2 hz.1 hz.2
        rw [abs_lt] at this
        linarith [this.1]
      rw [setLIntegral_const] at hlow
      calc ENNReal.ofReal (c' (p i) - δ)
          = (m i)⁻¹ * (ENNReal.ofReal (c' (p i) - δ) * m i) := by
            rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel (hm0' i) (hmtop i),
              one_mul]
        _ ≤ (m i)⁻¹ * ∫⁻ z in Bx i, c z ∂γm := by gcongr
    calc lam * ENNReal.ofReal (A - n * δ)
        = lam * ENNReal.ofReal (∑ i, (c' (p i) - δ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ lam * ∑ i, ENNReal.ofReal (c' (p i) - δ) := by gcongr; exact ENNReal.ofReal_sum_le _ _
      _ ≤ lam * ∑ i, ∫⁻ z, c z ∂(α i) := by gcongr with i; exact hi i
      _ = ∫⁻ z, c z ∂Rm := by
          rw [hRm, lintegral_finsetSum_measure, Finset.mul_sum]
          simp only [lintegral_smul_measure, smul_eq_mul]
  -- the cost of the added mass
  have hAcost : ∫⁻ z, c z ∂Am ≤ lam * ENNReal.ofReal (B + n * δ) := by
    have hi : ∀ i, ∫⁻ z, c z ∂((a i).prod (b (σ i))) ≤
        ENNReal.ofReal (c' ((p i).1, (p (σ i)).2) + δ) := by
      intro i
      have hE1 : Prod.fst ⁻¹' (U i)ᶜ ∩ Bx i = ∅ :=
        eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.1 hz.2.1
      have hE2 : Prod.snd ⁻¹' (V (σ i))ᶜ ∩ Bx (σ i) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.1 hz.2.2
      have haU : a i (U i)ᶜ = 0 := by
        show ((m i)⁻¹ • γm.restrict (Bx i)).fst (U i)ᶜ = 0
        rw [Measure.fst_apply measurableSet_ball.compl, Measure.smul_apply,
          Measure.restrict_apply (measurable_fst measurableSet_ball.compl), hE1, measure_empty,
          smul_zero]
      have hbV : b (σ i) (V (σ i))ᶜ = 0 := by
        show ((m (σ i))⁻¹ • γm.restrict (Bx (σ i))).snd (V (σ i))ᶜ = 0
        rw [Measure.snd_apply measurableSet_ball.compl, Measure.smul_apply,
          Measure.restrict_apply (measurable_snd measurableSet_ball.compl), hE2, measure_empty,
          smul_zero]
      have h1 : (a i).prod (b (σ i)) ((U i)ᶜ ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, haU, zero_mul]
      have h2 : (a i).prod (b (σ i)) (univ ×ˢ (V (σ i))ᶜ) = 0 := by
        rw [Measure.prod_prod, hbV, mul_zero]
      have hae : ∀ᵐ z ∂((a i).prod (b (σ i))), z ∈ U i ×ˢ V (σ i) := by
        rw [ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null h1 h2)
        rw [← compl_prod_eq_union]
        exact hz
      calc ∫⁻ z, c z ∂((a i).prod (b (σ i)))
          ≤ ∫⁻ _, ENNReal.ofReal (c' ((p i).1, (p (σ i)).2) + δ) ∂((a i).prod (b (σ i))) := by
            refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
            rw [hcc' z]
            refine ENNReal.ofReal_le_ofReal ?_
            have := hbound i (σ i) z.1 z.2 hz.1 hz.2
            rw [abs_lt] at this
            linarith [this.2]
        _ = ENNReal.ofReal (c' ((p i).1, (p (σ i)).2) + δ) := by simp
    calc ∫⁻ z, c z ∂Am = lam * ∑ i, ∫⁻ z, c z ∂((a i).prod (b (σ i))) := by
          rw [hAm, lintegral_finsetSum_measure, Finset.mul_sum]
          simp only [lintegral_smul_measure, smul_eq_mul]
      _ ≤ lam * ∑ i, ENNReal.ofReal (c' ((p i).1, (p (σ i)).2) + δ) := by
          gcongr with i; exact hi i
      _ = lam * ENNReal.ofReal (B + n * δ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- strict decrease
  have hstrict : lam * ENNReal.ofReal (B + n * δ) < lam * ENNReal.ofReal (A - n * δ) := by
    refine ENNReal.mul_lt_mul_right hlam0 hlamtop ?_
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
    have hnδ0 : 0 < n * δ := mul_pos hnR hδ
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hγ0fin : ∫⁻ z, c z ∂γ0 ≠ ⊤ := by
    refine ne_top_of_le_ne_top hcost ?_
    calc ∫⁻ z, c z ∂γ0 ≤ ∫⁻ z, c z ∂(γ0 + Rm) := lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
      _ = planCost c γ := by rw [hsplit]; rfl
  have hlt' : planCost c ⟨γ', hγ'prob⟩ < planCost c γ := by
    calc planCost c ⟨γ', hγ'prob⟩ = ∫⁻ z, c z ∂γ0 + ∫⁻ z, c z ∂Am := lintegral_add_measure _ _ _
      _ < ∫⁻ z, c z ∂γ0 + ∫⁻ z, c z ∂Rm :=
          ENNReal.add_lt_add_left hγ0fin (hAcost.trans_lt (hstrict.trans_le hRcost))
      _ = planCost c γ := by rw [← lintegral_add_measure, hsplit]; rfl
  exact absurd (le_planCost_of_mem_optimalPlans hγ hplan) (not_le.2 hlt')

end GradientFlows
