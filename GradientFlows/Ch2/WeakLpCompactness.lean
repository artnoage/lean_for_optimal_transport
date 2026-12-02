module

/- Written by codex. -/

import GradientFlows.Ch2.Diagonal
import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Scalar weak compactness for the discrete speeds

The local weak convergence in Ambrosio, Gigli and Savaré, *Gradient Flows*
(2nd ed., 2008), Corollary 3.3.4, pp. 70–71, concerns scalar speeds.
We represent scalar `Lq` functionals on finite measure spaces using their values on
indicators and the Radon–Nikodym theorem. Sequential Banach–Alaoglu then gives weak
compactness on each finite interval. A diagonal subsequence has consistent limits on
all integer horizons, whose pointwise liminf supplies a single measurable representative.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory

open scoped ENNReal Topology symmDiff

namespace GradientFlows

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem hasSum_indicatorConstLp {s : ℕ → Set α} (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise fun i j ↦ Disjoint (s i) (s j)) :
    HasSum (fun i ↦ indicatorConstLp (μ := μ) q (hs i) (measure_ne_top _ _) (1 : ℝ))
      (indicatorConstLp q (MeasurableSet.iUnion hs) (measure_ne_top _ _) 1) := by
  classical
  let U (I : Finset ℕ) := ⋃ i ∈ I, s i
  have hm (I : Finset ℕ) : MeasurableSet (U I) := I.measurableSet_biUnion fun i _ ↦ hs i
  have hsub (I : Finset ℕ) : U I ⊆ ⋃ i, s i :=
    iUnion_subset fun i ↦ iUnion_subset fun _ ↦ subset_iUnion _ i
  have hsum (I : Finset ℕ) :
      ∑ i ∈ I, indicatorConstLp (μ := μ) q (hs i) (measure_ne_top _ _) (1 : ℝ) =
        indicatorConstLp q (hm I) (measure_ne_top _ _) 1 := by
    induction I using Finset.induction_on with
    | empty => simp [U]
    | @insert i I hi ih =>
      have hU : U (insert i I) = s i ∪ U I := by simp [U]
      have hdis : Disjoint (s i) (U I) := disjoint_iUnion_right.mpr fun j ↦
        disjoint_iUnion_right.mpr fun hj ↦ hd (fun hij ↦ hi (hij ▸ hj))
      rw [Finset.sum_insert hi, ih, ← indicatorConstLp_disjoint_union (hs i) (hm I)
        (measure_ne_top μ _) (measure_ne_top μ _) hdis]
      congr 1
      exact hU.symm
  have hμ : Tendsto (fun I : Finset ℕ ↦ μ (U I)) atTop (𝓝 (μ (⋃ i, s i))) := by
    simpa only [HasSum, SummationFilter.unconditional_filter, U,
      measure_biUnion_finset (hd.set_pairwise _) (fun i _ ↦ hs i), measure_iUnion hd hs] using
      (ENNReal.summable.hasSum (f := fun i ↦ μ (s i)))
  have hdiff : Tendsto (fun I : Finset ℕ ↦ μ (U I ∆ ⋃ i, s i)) atTop (𝓝 0) := by
    have hu (I : Finset ℕ) : μ (U I ∆ ⋃ i, s i) = μ (⋃ i, s i) - μ (U I) := by
      rw [symmDiff_of_le (hsub I), measure_sdiff (hsub I) (hm I).nullMeasurableSet
        (measure_ne_top _ _)]
    simpa only [hu, tsub_self] using
      ENNReal.Tendsto.sub (a := μ (⋃ i, s i)) tendsto_const_nhds hμ
        (Or.inl (measure_ne_top _ _))
  change Tendsto _ _ _
  simp only [hsum]
  exact (tendsto_indicatorConstLp_set (hs := MeasurableSet.iUnion hs)
    (ht := hm) (c := (1 : ℝ)) (hμs := measure_ne_top μ _) (hμt := fun _ ↦ measure_ne_top μ _)
    hq hdiff)

private noncomputable def dualSignedMeasure (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ)) :
    SignedMeasure α := by
  classical
  exact {
    measureOf' := fun s ↦ if hs : MeasurableSet s then
      F (indicatorConstLp q hs (measure_ne_top _ _) 1) else 0
    empty' := by simp
    not_measurable' := fun _ hs ↦ by simp [hs]
    m_iUnion' := fun _ hs hd ↦ by
      simpa only [hs, MeasurableSet.iUnion hs, dite_eq_left] using
        F.hasSum (hasSum_indicatorConstLp hq hs hd) }

private theorem dualSignedMeasure_apply (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ))
    {s : Set α} (hs : MeasurableSet s) :
    dualSignedMeasure hq F s = F (indicatorConstLp q hs (measure_ne_top _ _) 1) := by
  classical
  simp [dualSignedMeasure, VectorMeasure.coe_mk, hs]

private theorem dualSignedMeasure_ac (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ)) :
    dualSignedMeasure hq F ≪ᵥ μ.toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro s hs hμ
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμ
  rw [dualSignedMeasure_apply hq F hs]
  have hzero : indicatorConstLp (μ := μ) q hs (measure_ne_top _ _) (1 : ℝ) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_indicatorConstLp (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq]
    have hpos := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
    simp [measureReal_def, hμ, Real.zero_rpow (inv_ne_zero hpos.ne')]
  simp [hzero]

private theorem dual_indicator_eq_setIntegral (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ))
    {s : Set α} (hs : MeasurableSet s) (c : ℝ) :
    F (indicatorConstLp q hs (measure_ne_top μ _) c) =
      c * ∫ x in s, (dualSignedMeasure hq F).rnDeriv μ x ∂μ := by
  let ν := dualSignedMeasure hq F
  have heq : F (indicatorConstLp q hs (measure_ne_top μ _) 1) = ∫ x in s, ν.rnDeriv μ x ∂μ := by
    rw [← dualSignedMeasure_apply hq F hs, ← withDensityᵥ_apply (ν.integrable_rnDeriv μ) hs,
      ν.withDensityᵥ_rnDeriv_eq μ (dualSignedMeasure_ac hq F)]
  have helem : indicatorConstLp q hs (measure_ne_top μ _) c =
      c • indicatorConstLp q hs (measure_ne_top μ _) 1 := by
    ext1
    filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := measure_ne_top μ s)
      (c := c), Lp.coeFn_smul c (indicatorConstLp q hs (measure_ne_top μ s) (1 : ℝ)),
      indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))]
      with x hx hx' hx''
    rw [hx, hx', Pi.smul_apply, hx'']
    by_cases h : x ∈ s <;> simp [h]
  simpa only [helem, map_smul, smul_eq_mul] using congrArg (c * ·) heq

private abbrev scalarPairing {p : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q

private def indicatorMap {s : Set α} (hs : MeasurableSet s) : Lp ℝ q μ →L[ℝ] Lp ℝ q μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ q q <|
    indicatorConstLp ∞ hs (measure_ne_top _ _) 1

private theorem coe_indicatorMap {s : Set α} (hs : MeasurableSet s) (g : Lp ℝ q μ) :
    ⇑(indicatorMap hs g) =ᵐ[μ] s.indicator g := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := q)
    (indicatorConstLp ∞ hs (measure_ne_top μ s) 1) g,
    indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))]
    with x hx hx'
  rw [show (indicatorMap hs g) x = _ from hx, hx']
  by_cases h : x ∈ s <;> simp [h]

private theorem norm_indicatorMap_le {s : Set α} (hs : MeasurableSet s) (g : Lp ℝ q μ) :
    ‖indicatorMap hs g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coe_indicatorMap hs g)]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
    (eLpNorm_indicator_le _ hs.nullMeasurableSet)

private theorem eq_of_dual_indicator {F G : StrongDual ℝ (Lp ℝ q μ)} (hq : q ≠ ∞)
    (h : ∀ (c : ℝ) (s : Set α) (hs : MeasurableSet s),
      F (indicatorConstLp q hs (measure_ne_top μ _) c) =
        G (indicatorConstLp q hs (measure_ne_top μ _) c)) : F = G := by
  ext f
  apply Lp.induction hq (fun g ↦ F g = G g) _ _ _ f
  · intro c s hs hμ
    exact h c s hs
  · intro f g hf hg _ ef eg
    simp [ef, eg]
  · exact isClosed_eq F.continuous G.continuous

private theorem dual_indicatorMap {p : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ)) {s : Set α} (hs : MeasurableSet s)
    (hf : MemLp (s.indicator ((dualSignedMeasure hq F).rnDeriv μ)) p μ) :
    F.comp (indicatorMap hs) = scalarPairing (q := q) (hf.toLp _) := by
  let f := (dualSignedMeasure hq F).rnDeriv μ
  apply eq_of_dual_indicator hq
  intro c t ht
  let g := indicatorConstLp q ht (measure_ne_top μ t) c
  have hind : indicatorMap hs g = indicatorConstLp q (hs.inter ht) (measure_ne_top μ _) c := by
    ext1
    filter_upwards [coe_indicatorMap hs g, indicatorConstLp_coeFn (p := q) (hs := ht)
      (hμs := measure_ne_top μ t) (c := c), indicatorConstLp_coeFn (p := q) (hs := hs.inter ht)
      (hμs := measure_ne_top μ _) (c := c)] with x hx hx' hx''
    change g x = _ at hx'
    rw [hx, hx'']
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, hx']
  change F (indicatorMap hs g) = _
  rw [hind, dual_indicator_eq_setIntegral hq F (hs.inter ht) c,
    ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_const_mul, ← integral_indicator (hs.inter ht)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, indicatorConstLp_coeFn (p := q) (hs := ht)
    (hμs := measure_ne_top μ t) (c := c)] with x hx hx'
  change g x = _ at hx'
  change _ = _ * g x
  rw [hx, hx']
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, mul_comm]

omit [IsFiniteMeasure μ] in
/-- The Hölder tests detect the norm of every real scalar `Lp` function. -/
theorem norm_le_lpPairing_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (f : Lp ℝ p μ) :
    ‖f‖ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f‖ := by
  let L := scalarPairing (q := q) f
  have hc := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hm := (Lp.memLp f).aestronglyMeasurable
  let r := p.toReal - 1
  have hr : 0 < r := hc.sub_one_pos
  -- The signed power realizes equality in Hölder’s inequality.
  let g (x : α) := if 0 ≤ f x then ‖f x‖ ^ r else -(‖f x‖ ^ r)
  have hg (x) : ‖g x‖ = ‖f x‖ ^ r := by
    by_cases h : 0 ≤ f x <;> simp only [g, h, ite_true, ite_false, norm_neg,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hgmeas : AEStronglyMeasurable g μ := by
    apply Measurable.aestronglyMeasurable
    have hf : Measurable (f : α → ℝ) := (Lp.stronglyMeasurable f).measurable
    dsimp [g]
    exact (hf.norm.pow_const r).ite (measurableSet_le measurable_const hf)
      (hf.norm.pow_const r).neg
  have hexp : q * ENNReal.ofReal r = p := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm,
      show r * q.toReal = p.toReal from hc.sub_one_mul_conj, ENNReal.ofReal_toReal hp]
  have hnorm : eLpNorm g q μ = (eLpNorm f p μ) ^ r := by
    calc
      _ = eLpNorm (fun x ↦ ‖f x‖ ^ r) q μ := by
        apply eLpNorm_congr_norm_ae hgmeas (hm.norm.aemeasurable.pow_const r).aestronglyMeasurable
        exact .of_forall fun x ↦ (hg x).trans
          (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ = _ := by rw [eLpNorm_norm_rpow f hm hr, hexp]
  have hgm : MemLp g q μ := by
    rw [memLp_iff, hnorm]
    exact ENNReal.rpow_lt_top_of_nonneg hr.le (Lp.memLp f).eLpNorm_ne_top
  let G := hgm.toLp g
  have hG : ‖G‖ = ‖f‖ ^ r := by
    rw [show ‖G‖ = _ from Lp.norm_toLp _ _, hnorm, ← ENNReal.toReal_rpow, Lp.norm_def]
  have hpow (z : ℝ) (hz : 0 ≤ z) : z * z ^ r = z ^ p.toReal := by
    have hrp : 1 + r = p.toReal := by dsimp [r]; ring
    simpa only [Real.rpow_one, hrp] using (Real.rpow_add_of_nonneg hz zero_le_one hr.le).symm
  have hprod (x) : f x * g x = ‖f x‖ ^ p.toReal := by
    by_cases hx : 0 ≤ f x
    · simpa only [g, ite_eq_left hx, Real.norm_of_nonneg hx] using hpow (f x) hx
    · have hnx : f x < 0 := lt_of_not_ge hx
      simp only [g, ite_eq_right hx, Real.norm_eq_abs, abs_of_neg hnx, mul_neg]
      simpa only [neg_mul] using hpow (-(f x)) (neg_nonneg.mpr hnx.le)
  have hval : L G = ‖f‖ ^ p.toReal := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f G = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    have hn : ‖f‖ = (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ :=
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.HolderConjugate.ne_zero p q) hp hm
    rw [hn, ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hc.pos.ne', Real.rpow_one]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp] with x hx
    change f x * G x = _
    exact (congrArg (f x * ·) hx).trans (hprod x)
  by_cases hz : ‖f‖ = 0
  · rw [hz]
    exact norm_nonneg _
  have hb := L.le_opNorm G
  rw [hval, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hG,
    ← hpow _ (norm_nonneg _)] at hb
  exact le_of_mul_le_mul_right hb (Real.rpow_pos_of_pos ((norm_nonneg _).lt_of_ne' hz) _)

/-- On a finite measure space, the dual of scalar `Lq` is represented by scalar `Lp`
for finite conjugate exponents. The representing function has norm at most the functional's
operator norm. -/
theorem exists_lpPairing_eq_dual {p : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (F : StrongDual ℝ (Lp ℝ q μ)) :
    ∃ f : Lp ℝ p μ, (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f = F ∧ ‖f‖ ≤ ‖F‖ := by
  let f := (dualSignedMeasure hq F).rnDeriv μ
  have hm : Measurable f := SignedMeasure.measurable_rnDeriv _ _
  -- Restrict first so that the Radon–Nikodym density is bounded.
  let S (n : ℕ) := {x | ‖f x‖ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.norm measurable_const
  have hLp (n : ℕ) : MemLp ((S n).indicator f) p μ := by
    refine MemLp.of_bound (hm.indicator (hS n)).aestronglyMeasurable n (.of_forall fun x ↦ ?_)
    by_cases h : x ∈ S n
    · simpa only [Set.indicator_of_mem h] using (show ‖f x‖ ≤ n from h)
    · simp [h]
  have hbound (n : ℕ) : eLpNorm ((S n).indicator f) p μ ≤ ENNReal.ofReal ‖F‖ := by
    let fₙ := (hLp n).toLp _
    have hdual := dual_indicatorMap hq F (hS n) (hLp n)
    have hnorm : ‖fₙ‖ ≤ ‖F‖ := calc
      ‖fₙ‖ ≤ ‖scalarPairing (q := q) fₙ‖ := norm_le_lpPairing_norm hp hq _
      _ = ‖F.comp (indicatorMap (hS n))‖ := congrArg norm hdual.symm
      _ ≤ ‖F‖ := (F.comp (indicatorMap (hS n))).opNorm_le_bound (norm_nonneg _) fun g ↦
        (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_indicatorMap_le (hS n) g)
          (norm_nonneg F))
    simpa only [fₙ, Lp.norm_toLp, ENNReal.ofReal_toReal (hLp n).eLpNorm_ne_top] using
      ENNReal.ofReal_le_ofReal hnorm
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (S n).indicator f x) atTop (𝓝 (f x)) := by
    refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)] with n hn
    exact (Set.indicator_of_mem (show x ∈ S n from hn) f).symm
  have hfull : eLpNorm f p μ ≤ ENNReal.ofReal ‖F‖ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hLp n).aestronglyMeasurable) f
      hm.aestronglyMeasurable hlim).trans <| liminf_le_of_frequently_le' <|
        .of_forall hbound
  have hf : MemLp f p μ := hfull.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf.toLp f, ?_, ?_⟩
  · have h := dual_indicatorMap (p := p) hq F MeasurableSet.univ
        (by simpa only [Set.indicator_univ] using hf)
    have hid : indicatorMap (μ := μ) (q := q) MeasurableSet.univ = ContinuousLinearMap.id ℝ _ := by
      ext1 g
      apply Lp.ext
      simpa only [Set.indicator_univ, ContinuousLinearMap.id_apply] using
        coe_indicatorMap MeasurableSet.univ g
    rw [hid, ContinuousLinearMap.comp_id] at h
    simpa only [Set.indicator_univ] using h.symm
  · simpa only [Lp.norm_toLp, ENNReal.toReal_ofReal (norm_nonneg F)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hfull

/-- On a finite separable measure space, any bounded sequence in scalar `Lp` has a
subsequence converging against every continuous linear functional. -/
theorem exists_subseq_weakLp_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    [MeasureTheory.IsSeparable μ] (hp : p ≠ ∞) (hq : q ≠ ∞) (f : ℕ → Lp ℝ p μ)
    {R : ℝ} (hb : ∀ n, ‖f n‖ ≤ R) :
    ∃ (u : Lp ℝ p μ) (k : ℕ → ℕ), StrictMono k ∧ ‖u‖ ≤ R ∧
      ∀ F : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n ↦ F (f (k n))) atTop (𝓝 (F u)) := by
  let : Fact (q ≠ ∞) := ⟨hq⟩
  let J := scalarPairing (μ := μ) (p := p) (q := q)
  let v (n : ℕ) := StrongDual.toWeakDual (J (f n))
  have hv (n : ℕ) : v n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (‖J‖ * R) := by
    change dist (J (f n)) 0 ≤ _
    rw [dist_zero_right]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  obtain ⟨U, _, k, hk, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ _ 0 _ hv
  obtain ⟨u, hu, _⟩ := exists_lpPairing_eq_dual hp hq U.toStrongDual
  have htest (F : StrongDual ℝ (Lp ℝ p μ)) :
      Tendsto (fun n ↦ F (f (k n))) atTop (𝓝 (F u)) := by
    let : ENNReal.HolderConjugate q p := ENNReal.HolderTriple.symm
    obtain ⟨g, hg, _⟩ := exists_lpPairing_eq_dual (p := q) (q := p) hq hp F
    have hsym (w : Lp ℝ p μ) : F w = J w g := by
      rw [← hg]
      change (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g w =
        (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q w g
      simp only [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
      apply integral_congr_ae
      exact .of_forall fun x ↦ mul_comm _ _
    simp only [hsym]
    have h := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) g
    change Tendsto (fun n ↦ J (f (k n)) g) atTop (𝓝 (U.toStrongDual g)) at h
    simpa only [← hu] using h
  refine ⟨u, k, hk, ?_, htest⟩
  obtain ⟨F, hF, huF⟩ := exists_dual_vector'' ℝ u
  change F u = ‖u‖ at huF
  rw [← huF]
  refine le_of_tendsto (htest F) (.of_forall fun n ↦ ?_)
  calc
    F (f (k n)) ≤ ‖F (f (k n))‖ := le_abs_self _
    _ ≤ ‖F‖ * ‖f (k n)‖ := F.le_opNorm _
    _ ≤ 1 * ‖f (k n)‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
    _ ≤ R := by simpa using hb (k n)

private theorem lpPairing_indicator_eq_setIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {f : α → ℝ} (hf : MemLp f p μ) {s : Set α}
    (hs : MeasurableSet s) :
    scalarPairing (q := q) (hf.toLp f) (indicatorConstLp q hs (measure_ne_top μ _) 1) =
      ∫ x in s, f x ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, indicatorConstLp_coeFn (p := q) (hs := hs)
    (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hx hx'
  change (hf.toLp f) x * (indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)) x = _
  rw [hx, hx']
  by_cases h : x ∈ s <;> simp [h]

/-- Integrals over moving measurable sets converge if their symmetric differences shrink in
measure and the functions converge weakly in a bounded `Lp` ball. This permits moving
partition endpoints as in AGS (3.3.12)–(3.3.13). -/
theorem tendsto_setIntegral_of_weakLp_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] (hq : q ≠ ∞) {ι : Type*} {l : Filter ι} {f : ι → α → ℝ}
    (hf : ∀ i, MemLp (f i) p μ) {u : α → ℝ} (hu : MemLp u p μ)
    (hw : ∀ F : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun i ↦ F ((hf i).toLp _)) l (𝓝 (F (hu.toLp u))))
    {R : ℝ} (hb : ∀ i, ‖(hf i).toLp _‖ ≤ R) {s : ι → Set α} {t : Set α}
    (hs : ∀ i, MeasurableSet (s i)) (ht : MeasurableSet t)
    (hd : Tendsto (fun i ↦ μ (s i ∆ t)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in s i, f i x ∂μ) l (𝓝 (∫ x in t, u x ∂μ)) := by
  let J := scalarPairing (μ := μ) (p := p) (q := q)
  let v (i) := (hf i).toLp (f i)
  let g (i) := indicatorConstLp q (hs i) (measure_ne_top μ _) (1 : ℝ)
  let G := indicatorConstLp q ht (measure_ne_top μ _) (1 : ℝ)
  have hg : Tendsto g l (𝓝 G) := tendsto_indicatorConstLp_set hq hd
  have hnorm : Tendsto (fun i ↦ (‖J‖ * R) * ‖g i - G‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul (‖J‖ * R)
  have herr : Tendsto (fun i ↦ J (v i) (g i - G)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_) hnorm
    calc
      ‖J (v i) (g i - G)‖ ≤ ‖J (v i)‖ * ‖g i - G‖ := (J (v i)).le_opNorm _
      _ ≤ (‖J‖ * R) * ‖g i - G‖ := mul_le_mul_of_nonneg_right
        ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))) (norm_nonneg _)
  have hconst : Tendsto (fun i ↦ J (v i) G) l (𝓝 (J (hu.toLp u) G)) := hw (J.flip G)
  have htest := herr.add hconst
  simp only [map_sub, sub_add_cancel, zero_add] at htest
  simpa only [J, v, g, G, lpPairing_indicator_eq_setIntegral] using htest

/-- A weak limit of nonnegative scalar speeds is nonnegative almost everywhere. -/
theorem ae_nonneg_of_weakLp_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → α → ℝ}
    (hf : ∀ i, MemLp (f i) p μ) {u : α → ℝ} (hu : MemLp u p μ)
    (hw : ∀ F : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun i ↦ F ((hf i).toLp _)) l (𝓝 (F (hu.toLp u))))
    (hpos : ∀ i, 0 ≤ᵐ[μ] f i) : 0 ≤ᵐ[μ] u := by
  apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun s _ _ ↦ (hu.integrable (Fact.out : 1 ≤ p)).integrableOn)
  intro s hs _
  let G := indicatorConstLp q hs (measure_ne_top μ _) (1 : ℝ)
  have h := hw ((scalarPairing (p := p) (q := q)).flip G)
  change Tendsto (fun i ↦ scalarPairing (q := q) ((hf i).toLp _) G) l
    (𝓝 (scalarPairing (q := q) (hu.toLp u) G)) at h
  simp only [G, lpPairing_indicator_eq_setIntegral] at h
  apply ge_of_tendsto h
  exact .of_forall fun i ↦ integral_nonneg_of_ae (ae_restrict_le (hpos i))

section Local

variable {β : Type*} [MeasurableSpace β] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {ν₁ ν₂ : Measure β}

private abbrev lpRestrict (h : ν₁ ≤ ν₂) : Lp ℝ p ν₂ →L[ℝ] Lp ℝ p ν₁ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using h)

private theorem lpRestrict_coe (h : ν₁ ≤ ν₂) (g : Lp ℝ p ν₂) :
    ⇑(lpRestrict h g) =ᵐ[ν₁] g :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ g

private theorem lpRestrict_toLp (h : ν₁ ≤ ν₂) {g : β → ℝ} (hg : MemLp g p ν₂) :
    lpRestrict h (hg.toLp g) = (hg.mono_measure h).toLp g := by
  apply Lp.ext
  have he : ⇑(hg.toLp g) =ᵐ[ν₁] g := (Measure.absolutelyContinuous_of_le h).ae_eq hg.coeFn_toLp
  exact (lpRestrict_coe h _).trans (he.trans (hg.mono_measure h).coeFn_toLp.symm)

/-- Restrict weak `Lp` convergence to a smaller measure. -/
theorem tendsto_weakLp_of_measure_le {ι : Type*} {l : Filter ι} (h : ν₁ ≤ ν₂)
    {f : ι → β → ℝ} (hf : ∀ i, MemLp (f i) p ν₂) {u : β → ℝ} (hu : MemLp u p ν₂)
    (hl : ∀ F : StrongDual ℝ (Lp ℝ p ν₂),
      Tendsto (fun i ↦ F ((hf i).toLp _)) l (𝓝 (F (hu.toLp u)))) (F : StrongDual ℝ (Lp ℝ p ν₁)) :
    Tendsto (fun i ↦ F (((hf i).mono_measure h).toLp _)) l
      (𝓝 (F ((hu.mono_measure h).toLp u))) := by
  simpa only [ContinuousLinearMap.comp_apply, lpRestrict_toLp] using hl (F.comp (lpRestrict h))

/-- A single subsequence and a single measurable function give weak `Lp` convergence for a
countable increasing family of finite separable measures. Taking restrictions of Lebesgue
measure to increasing bounded time intervals yields local weak compactness. -/
theorem exists_subseq_weakLp_tendsto_loc {ν : ℕ → Measure β} [∀ i, IsFiniteMeasure (ν i)]
    [∀ i, MeasureTheory.IsSeparable (ν i)] {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hν : Monotone ν) {f : ℕ → β → ℝ}
    (hf : ∀ m n, MemLp (f n) p (ν m)) {R : ℕ → ℝ} (hb : ∀ m n, ‖(hf m n).toLp _‖ ≤ R m) :
    ∃ (k : ℕ → ℕ) (u : β → ℝ), StrictMono k ∧ Measurable u ∧
      ∃ hu : ∀ m, MemLp u p (ν m), ∀ m, ‖(hu m).toLp u‖ ≤ R m ∧
        ∀ F : StrongDual ℝ (Lp ℝ p (ν m)),
          Tendsto (fun n ↦ F ((hf m (k n)).toLp _)) atTop (𝓝 (F ((hu m).toLp u))) := by
  let v (m n : ℕ) := (hf m n).toLp (f n)
  let P (m : ℕ) (l : Filter ℕ) := ∃ w : Lp ℝ p (ν m), ‖w‖ ≤ R m ∧
    ∀ F : StrongDual ℝ (Lp ℝ p (ν m)), Tendsto (fun n ↦ F (v m n)) l (𝓝 (F w))
  have hmono (m) {l₁ l₂ : Filter ℕ} (h : l₁ ≤ l₂) : P m l₂ → P m l₁ := by
    rintro ⟨w, hw, hlim⟩
    exact ⟨w, hw, fun F ↦ (hlim F).mono_left h⟩
  have hrefine (m) (k : ℕ → ℕ) (_ : StrictMono k) :
      ∃ j : ℕ → ℕ, StrictMono j ∧ P m (map (k ∘ j) atTop) := by
    obtain ⟨w, j, hj, hw, hlim⟩ := exists_subseq_weakLp_tendsto hp hq (fun n ↦ v m (k n))
      (fun n ↦ hb m (k n))
    exact ⟨j, hj, w, hw, fun F ↦ tendsto_map' (hlim F)⟩
  obtain ⟨k, hk, hP⟩ := exists_subseq_forall_of_countable P hmono hrefine
  choose w hw hwconv using hP
  have hconv (m) (F : StrongDual ℝ (Lp ℝ p (ν m))) :
      Tendsto (fun n ↦ F (v m (k n))) atTop (𝓝 (F (w m))) := tendsto_map'_iff.mp (hwconv m F)
  have hcompatible {i j : ℕ} (hij : i ≤ j) : ⇑(w j) =ᵐ[ν i] w i := by
    let D := lpRestrict (p := p) (hν hij)
    have hD (n) : D (v j n) = v i n := lpRestrict_toLp (hν hij) (hf j n)
    have heq : D (w j) = w i := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
      intro F
      apply tendsto_nhds_unique _ (hconv i F)
      simpa only [ContinuousLinearMap.comp_apply, hD] using hconv j (F.comp D)
    exact (lpRestrict_coe (hν hij) (w j)).symm.trans (heq ▸ Filter.EventuallyEq.rfl)
  -- On each fixed measure the representatives agree almost everywhere from that horizon on.
  let u (x : β) := liminf (fun j ↦ w j x) atTop
  have hu (i : ℕ) : u =ᵐ[ν i] w i := by
    have hc : ∀ᵐ x ∂ν i, ∀ j, i ≤ j → w j x = w i x := by
      apply ae_all_iff.mpr
      intro j
      by_cases h : i ≤ j
      · exact (hcompatible h).mono fun _ e _ ↦ e
      · exact .of_forall fun _ h' ↦ (h h').elim
    filter_upwards [hc] with x hx
    exact (Filter.liminf_congr ((eventually_ge_atTop i).mono fun j hj ↦ hx j hj)).trans
      (Filter.liminf_const _)
  have hm (i) : MemLp u p (ν i) := (Lp.memLp (w i)).ae_eq (hu i).symm
  have heq (i) : (hm i).toLp u = w i := Lp.ext ((hm i).coeFn_toLp.trans (hu i))
  refine ⟨k, u, hk, Measurable.liminf (fun i ↦ (Lp.stronglyMeasurable (w i)).measurable), hm,
    fun i ↦ ?_⟩
  rw [heq]
  exact ⟨hw i, hconv i⟩

end Local

/-- Weak `Lp` convergence on every bounded initial subinterval of the positive time axis.
The dual tests are all continuous linear functionals on that interval's `Lp` space. -/
structure TendstoWeakLpLoc (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℕ → ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  seq_memLp (T : ℝ) (n : ℕ) : MemLp (v n) p (volume.restrict (Icc 0 T))
  limit_memLp (T : ℝ) : MemLp u p (volume.restrict (Icc 0 T))
  tendsto (T : ℝ) (F : StrongDual ℝ (Lp ℝ p (volume.restrict (Icc 0 T)))) :
    Tendsto (fun n ↦ F ((seq_memLp T n).toLp (v n))) atTop (𝓝 (F ((limit_memLp T).toLp u)))

/-- Further subsequences preserve the local weak limit. -/
theorem TendstoWeakLpLoc.comp {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (h : TendstoWeakLpLoc p v u) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    TendstoWeakLpLoc p (v ∘ k) u where
  seq_memLp T n := h.seq_memLp T (k n)
  limit_memLp := h.limit_memLp
  tendsto T F := (h.tendsto T F).comp hk

/-- Weak local convergence of the speeds gives convergence of their integrals on each
fixed compact time interval. -/
theorem TendstoWeakLpLoc.tendsto_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (h : TendstoWeakLpLoc p v u) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : Tendsto (fun n ↦ ∫ r in s..t, v n r) atTop (𝓝 (∫ r in s..t, u r)) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 t)
  let q := ENNReal.conjExponent p
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let G := indicatorConstLp (μ := μ) q (measurableSet_Ioc (a := s) (b := t))
    (measure_ne_top μ _) (1 : ℝ)
  have hc := h.tendsto t ((scalarPairing (μ := μ) (p := p) (q := q)).flip G)
  change Tendsto (fun n ↦ scalarPairing (q := q) ((h.seq_memLp t n).toLp _) G) atTop
    (𝓝 (scalarPairing (q := q) ((h.limit_memLp t).toLp _) G)) at hc
  have hsub : Ioc s t ⊆ Icc 0 t := fun _ hx ↦ ⟨hs.trans hx.1.le, hx.2⟩
  simpa only [intervalIntegral.integral_of_le hst, G, lpPairing_indicator_eq_setIntegral,
    μ, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub] using hc

/-- Selection of a nonnegative measurable local weak limit of nonnegative scalar speeds.
Only integer horizons are needed in the bounds. -/
theorem exists_subseq_nonneg_weakLpLoc {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ∞)
    {v : ℕ → ℝ → ℝ} (hv : ∀ (m n : ℕ), MemLp (v n) p (volume.restrict (Icc 0 (m : ℝ))))
    (hb : ∀ m, ∃ R : ℝ, ∀ n, ‖(hv m n).toLp (v n)‖ ≤ R)
    (hpos : ∀ n, 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] v n) :
    ∃ (k : ℕ → ℕ) (u : ℝ → ℝ), StrictMono k ∧ Measurable u ∧ (∀ t, 0 ≤ u t) ∧
      TendstoWeakLpLoc p (fun n ↦ v (k n)) u := by
  let q := ENNReal.conjExponent p
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : q ≠ ∞ := by simp [q, ENNReal.conjExponent, (tsub_pos_of_lt hp).ne']
  let ν (m : ℕ) := (volume : Measure ℝ).restrict (Icc 0 (m : ℝ))
  have hmono : Monotone ν := fun m j h ↦ Measure.restrict_mono (Icc_subset_Icc_right
    (Nat.cast_le.mpr h)) le_rfl
  choose R hR using hb
  obtain ⟨k, a, hk, ha, hmem, hweak⟩ := exists_subseq_weakLp_tendsto_loc hp' hq hmono hv hR
  let u (t : ℝ) := max (a t) 0
  have hnon (m n : ℕ) : 0 ≤ᵐ[ν m] v n :=
    ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) (hpos n)
  have hueq (m : ℕ) : a =ᵐ[ν m] u := by
    have H := ae_nonneg_of_weakLp_tendsto (q := q) (fun n ↦ hv m (k n)) (hmem m)
      (hweak m).2 (fun n ↦ hnon m (k n))
    exact H.mono fun t ht ↦ (max_eq_left ht).symm
  have hmu (m) : MemLp u p (ν m) := (hmem m).ae_eq (hueq m)
  have hw (m) (F : StrongDual ℝ (Lp ℝ p (ν m))) :
      Tendsto (fun n ↦ F ((hv m (k n)).toLp _)) atTop (𝓝 (F ((hmu m).toLp _))) := by
    rw [← MemLp.toLp_congr (hmem m) (hmu m) (hueq m)]
    exact (hweak m).2 F
  have hsub (T : ℝ) : volume.restrict (Icc 0 T) ≤ ν ⌈T⌉₊ :=
    Measure.restrict_mono (Icc_subset_Icc_right <| Nat.le_ceil _) le_rfl
  refine ⟨k, u, hk, ha.max measurable_const, fun t ↦ le_max_right _ _, ?_⟩
  exact {
    seq_memLp := fun T n ↦ (hv ⌈T⌉₊ (k n)).mono_measure (hsub T)
    limit_memLp := fun T ↦ (hmu ⌈T⌉₊).mono_measure (hsub T)
    tendsto := fun T F ↦ tendsto_weakLp_of_measure_le (hsub T) (fun n ↦ hv ⌈T⌉₊ (k n))
      (hmu ⌈T⌉₊) (hw ⌈T⌉₊) F }

end GradientFlows
