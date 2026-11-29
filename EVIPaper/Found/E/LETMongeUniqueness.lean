module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETDualUniqueness
public import EVIPaper.Found.E.LETOptimalPotentials
public import EVIPaper.Found.E.TransportGrowth
public import EVIPaper.Found.G.LETLogContact
public import EVIPaper.Found.R.DualFactorContact

/-! codex. Equality in the transport–growth cost of LMS23 Problem 2.9 forces short
logarithmic contact on the positive-growth set and determines the source amplitude there. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem transportGrowth_pullback_ae {μ ν : Measure X} {T : X → X} {q : X → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q) (hpush : transportGrowthMeasure μ T q = ν)
    {P : X → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, q x ≠ 0 → P (T x) := by
  subst ν
  have he := (ae_withDensity_iff (hq.coe_nnreal_ennreal.pow_const 2)).mp
    (ae_of_ae_map hT.aemeasurable h)
  filter_upwards [he] with x hx hpos
  exact hx (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hpos))

private theorem transportGrowth_integral {μ ν : Measure X} {T : X → X} {q : X → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q) (hpush : transportGrowthMeasure μ T q = ν)
    {b : X → ℝ} (hb : Measurable b) (ib : Integrable b ν) :
    Integrable (fun x ↦ (q x : ℝ) ^ 2 * b (T x)) μ ∧
      (∫ x, (q x : ℝ) ^ 2 * b (T x) ∂μ) = ∫ y, b y ∂ν := by
  subst ν
  have hw : Measurable (fun x ↦ (q x : ℝ≥0∞) ^ 2) := hq.coe_nnreal_ennreal.pow_const 2
  have hfin : ∀ᵐ x ∂μ, (q x : ℝ≥0∞) ^ 2 < ⊤ := .of_forall fun x ↦ by finiteness
  have hi := (integrable_map_measure hb.aestronglyMeasurable hT.aemeasurable).mp ib
  constructor
  · have he := (integrable_withDensity_iff_integrable_smul' hw hfin).mp hi
    simpa only [Function.comp_apply, ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul] using he
  · rw [transportGrowthMeasure, integral_map hT.aemeasurable hb.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul]

/-- The scalar Monge duality gap is nonnegative for a positive target factor.
At equality the two identities recover the amplitudes and the product constraint is saturated. -/
private theorem monge_gap {a b q k : ℝ} (hb : 0 < b) (hp : k ^ 2 ≤ a * b) :
    0 ≤ a + q ^ 2 * b - 2 * q * k ∧
      (a + q ^ 2 * b - 2 * q * k = 0 → q * k = a ∧ q * b = k) := by
  have hsq : (q * b - k) ^ 2 ≤ b * (a + q ^ 2 * b - 2 * q * k) := by
    nlinarith only [hp]
  constructor
  · by_contra! hn
    exact (sq_nonneg (q * b - k)).not_gt (hsq.trans_lt (mul_neg_of_pos_of_neg hb hn))
  · intro he
    rw [he, mul_zero] at hsq
    have hqb : q * b = k := by nlinarith only [hsq, sq_nonneg (q * b - k)]
    refine ⟨?_, hqb⟩
    rw [← hqb] at he ⊢
    linarith only [he]

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal} {T : X → X} {q : X → ℝ≥0}

/-- On every optimal transport–growth representative, the source factor equals growth times
the clipped cosine. When the target factor is nonzero almost everywhere, growth vanishes
exactly where the source factor vanishes, and every positive-growth pair has finite contact. -/
theorem IsBorelOptimalDualPair.ae_monge_contact_of_transportGrowth
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hB : ∀ᵐ y ∂ν.toMeasure, dualTargetFactor τ (g y) ≠ 0)
    (hT : Measurable T) (hq : Measurable q)
    (hs : Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure)
    (hpush : transportGrowth μ T q hs = ν)
    (hcost : (∫ x, 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x))
      ∂μ.toMeasure) = hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) :
    ∀ᵐ x ∂μ.toMeasure,
      (q x : ℝ) * hopfLaxCos (dist x (T x)) = (dualSourceFactor τ (f x)).toReal ∧
      (q x = 0 ↔ dualSourceFactor τ (f x) = 0) ∧
      (0 < q x → (x, T x) ∈ logFiniteContact τ f g) := by
  let A (x : X) := (dualSourceFactor τ (f x)).toReal
  let B (y : X) := (dualTargetFactor τ (g y)).toReal
  let k (x : X) := hopfLaxCos (dist x (T x))
  let C (x : X) := 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * k x
  let W (x : X) := (q x : ℝ) ^ 2 * B (T x)
  let G (x : X) := A x + W x - (1 + (q x : ℝ) ^ 2) + C x
  have hG (x : X) : G x = A x + (q x : ℝ) ^ 2 * B (T x) - 2 * (q x : ℝ) * k x := by
    dsimp only [G, C, W]
    ring
  have hr := dualFactorsOn_extended ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source h.measurable_target
    h.sourceFactor_lt_top h.targetFactor_lt_top h.admissible
  have hp : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure := congrArg FiniteMeasure.toMeasure hpush
  have hb := transportGrowth_pullback_ae hT hq hp (hr.full_right.and hB)
  have hav : ∀ᵐ x ∂μ.toMeasure, 0 ≤ G x := by
    filter_upwards [hr.full_left, hb] with x hax hbx
    rw [hG]
    by_cases hz : q x = 0
    · simp only [hz, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero,
        add_zero, sub_zero]
      exact ENNReal.toReal_nonneg
    · obtain ⟨hby, hne⟩ := hbx hz
      exact (monge_gap (ENNReal.toReal_pos hne (LT.lt.ne hby))
        (hr.product_bound x hax (T x) hby)).1
  have ione : Integrable (fun _ : X ↦ (1 : ℝ)) μ.toMeasure := integrable_const _
  have iC : Integrable C μ.toMeasure := by
    simpa only [C, k, hopfLaxCos, id_eq, NNReal.coe_one, one_pow, mul_one] using
      integrable_transportGrowthCost μ (T₀ := id) (T₁ := T) (q₀ := fun _ ↦ 1) (q₁ := q)
        measurable_id hT measurable_const hq (by simp) hs
  obtain ⟨iW, intW⟩ := transportGrowth_integral hT hq hp hr.measurable_right hr.integrable_right
  have intQ : (∫ x, (q x : ℝ) ^ 2 ∂μ.toMeasure) = ν.toMeasure.real univ := by
    simpa using (transportGrowth_integral hT hq hp (b := fun _ ↦ (1 : ℝ)) measurable_const
      (integrable_const _)).2
  have intAB := (extended_attains_iff_factor_mass ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source h.measurable_target
    h.sourceFactor_lt_top h.targetFactor_lt_top).mp h.value_eq.symm
  change (∫ x, A x ∂μ.toMeasure) + (∫ y, B y ∂ν.toMeasure) = _ at intAB
  change (∫ x, W x ∂μ.toMeasure) = ∫ y, B y ∂ν.toMeasure at intW
  change (∫ x, C x ∂μ.toMeasure) = _ at hcost
  change Integrable W μ.toMeasure at iW
  have iA : Integrable A μ.toMeasure := hr.integrable_left
  have iAW : Integrable (fun x ↦ A x + W x) μ.toMeasure := iA.add iW
  have i1Q : Integrable (fun x ↦ 1 + (q x : ℝ) ^ 2) μ.toMeasure := ione.add hs
  have iDiff : Integrable (fun x ↦ A x + W x - (1 + (q x : ℝ) ^ 2)) μ.toMeasure := iAW.sub i1Q
  have iG : Integrable G μ.toMeasure := iDiff.add iC
  have intG : (∫ x, G x ∂μ.toMeasure) = 0 := by
    dsimp only [G]
    rw [integral_add iDiff iC, integral_sub iAW i1Q, integral_add iA iW,
      integral_add ione hs, intW, intQ, intAB, hcost, integral_const, smul_eq_mul, mul_one]
    change μ.toMeasure.real univ + ν.toMeasure.real univ - _ -
      (μ.toMeasure.real univ + ν.toMeasure.real univ) + _ = 0
    ring
  have he := (integral_eq_zero_iff_of_nonneg_ae hav iG).mp intG
  filter_upwards [he, hr.full_left, hb] with x hx hax hbx
  change G x = 0 at hx
  rw [hG] at hx
  by_cases hz : q x = 0
  · have ha : A x = 0 := by simpa [hz] using hx
    have haz : dualSourceFactor τ (f x) = 0 := by
      by_contra hn
      exact (ENNReal.toReal_pos hn (LT.lt.ne hax)).ne' ha
    exact ⟨by simpa [hz] using ha.symm, iff_of_true hz haz, fun hqpos ↦ (hqpos.ne' hz).elim⟩
  · obtain ⟨hby, hne⟩ := hbx hz
    have qb : 0 < B (T x) := ENNReal.toReal_pos hne (LT.lt.ne hby)
    have qp : 0 < (q x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
    obtain ⟨eA, eB⟩ := (monge_gap qb (hr.product_bound x hax (T x) hby)).2 hx
    change (q x : ℝ) * k x = A x at eA
    change (q x : ℝ) * B (T x) = k x at eB
    have hk : 0 < k x := eB ▸ mul_pos qp qb
    have hshort : dist x (T x) < Real.pi / 2 := by
      by_contra! hfar
      exact hk.ne' (hopfLaxCos_of_far hfar)
    have ha : 0 < A x := eA ▸ mul_pos qp hk
    have hnA : dualSourceFactor τ (f x) ≠ 0 := (ENNReal.toReal_pos_iff.mp ha).1.ne'
    refine ⟨eA, iff_of_false hz hnA, fun _ ↦ ⟨hshort, ?_⟩⟩
    apply exists_real_dual_contact_of_factor_eq hτ dist_nonneg hshort (LT.lt.ne hax) (LT.lt.ne hby)
    have hprod : A x * B (T x) = (k x) ^ 2 := by
      rw [← eA, mul_assoc, mul_comm (k x), ← mul_assoc, eB, pow_two]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (LT.lt.ne hax) (LT.lt.ne hby))
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    simpa only [k, hopfLaxCos, min_eq_left hshort.le] using hprod

/-- A calibrated representative is unique in growth and in its base point wherever the
growth is positive, provided the active source admits only its prescribed finite contact.
Neither the target point of zero mass nor its distance needs to be prescribed. -/
theorem IsBorelOptimalDualPair.ae_monge_unique_of_calibrated
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hB : ∀ᵐ y ∂ν.toMeasure, dualTargetFactor τ (g y) ≠ 0)
    (hT : Measurable T) (hq : Measurable q)
    (hs : Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure)
    (hpush : transportGrowth μ T q hs = ν)
    (hcost : (∫ x, 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x))
      ∂μ.toMeasure) = hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2)
    {D : Set X} {T₀ : X → X} {q₀ : X → ℝ≥0}
    (hD : ∀ᵐ x ∂μ.toMeasure, x ∉ D → dualSourceFactor τ (f x) = 0)
    (htarget : ∀ x ∈ D, ∀ y, (x,y) ∈ logFiniteContact τ f g → y = T₀ x)
    (hcal : ∀ᵐ x ∂μ.toMeasure,
      (q₀ x : ℝ) * hopfLaxCos (dist x (T₀ x)) = (dualSourceFactor τ (f x)).toReal)
    (hshort : ∀ᵐ x ∂μ.toMeasure, 0 < q₀ x → dist x (T₀ x) < Real.pi / 2) :
    q =ᵐ[μ.toMeasure] q₀ ∧ (∀ᵐ x ∂μ.toMeasure, 0 < q₀ x → T x = T₀ x) := by
  apply Filter.eventually_and.mp
  filter_upwards [h.ae_monge_contact_of_transportGrowth hτ hB hT hq hs hpush hcost,
    hD, hcal, hshort] with x hc hd he hnear
  obtain ⟨hamp, hzero, hcontact⟩ := hc
  rcases eq_zero_or_pos (q x) with hqzero | hqpos
  · have ha := hzero.mp hqzero
    have hzero₀ : q₀ x = 0 := by
      by_contra hn
      have hpos := pos_iff_ne_zero.mpr hn
      have hp := mul_pos (NNReal.coe_pos.mpr hpos) (hopfLaxCos_pos dist_nonneg (hnear hpos))
      rw [he, ha, ENNReal.toReal_zero] at hp
      exact hp.false
    exact ⟨hqzero.trans hzero₀.symm, fun hp ↦ (hp.ne' hzero₀).elim⟩
  · have hx : x ∈ D := by
      by_contra hn
      exact hqpos.ne' (hzero.mpr (hd hn))
    have hc := hcontact hqpos
    have hmap := htarget x hx (T x) hc
    have hcos := (hopfLaxCos_pos dist_nonneg hc.1).ne'
    rw [← hmap] at he
    exact ⟨NNReal.coe_injective (mul_right_cancel₀ hcos (hamp.trans he.symm)), fun _ ↦ hmap⟩

end EVIPaper.LogEntropyTransport
