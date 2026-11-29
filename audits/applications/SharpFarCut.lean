/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.FarCut
import EVIPaper.Inst.Sec2.HKMeasure
import EVIPaper.Sec7.FarCut
import Mathlib.Analysis.Real.Pi.Bounds

/-! Normalized restriction, the exact strictness boundary, and the sharp uniform factor.
Author: codex. -/

namespace SharpFarCut

open EVIPaper MeasureTheory Set Filter
open scoped ENNReal Topology

section Measures

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompleteSpace X]
  [SecondCountableTopology X]

noncomputable abbrev outside (ν : SHKMeasure X) (s : Set X) :=
  ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal

noncomputable abbrev affinity (μ ν : SHKMeasure X) := Real.cos (dist μ ν)

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem tail_lt_one {ν : SHKMeasure X} {s : Set X}
    (ht : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) : outside ν s < 1 := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 ht

/-- The weighted affinity of the retained probability lies between I − √(aε) and I. -/
theorem weighted_affinity_bounds (μ ν : SHKMeasure X) {source keep : Set X}
    (hS : MeasurableSet source) (hK : MeasurableSet keep)
    (hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y)
    (ht : (ν.toProbabilityMeasure : Measure X) keepᶜ < 1) :
    let a := outside ν keep
    let ε := outside μ source
    let v := Real.sqrt (1 - a) * affinity μ (ν.normalizedRestrict hK ht)
    affinity μ ν - Real.sqrt (a * ε) ≤ v ∧ v ≤ affinity μ ν := by
  intro a ε v
  let raw : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict keep⟩
  have hm : HKMeasure.hkSpace.mass raw = 1 - a := by
    change (((ν.toProbabilityMeasure : Measure X).restrict keep) univ).toReal = 1 - _
    rw [Measure.restrict_apply_univ, ← compl_compl keep, prob_compl_eq_one_sub hK.compl,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hpo : 0 < 1 - a := sub_pos.mpr (tail_lt_one ht)
  have hn : SHKMeasure.sphere.toM (ν.normalizedRestrict hK ht) = HKMeasure.hkSpace.normalise raw :=
    HKMeasure.equiv.injective ((ν.normalizedRestrict_toFiniteMeasure hK ht).trans
      raw.normalise_toFiniteMeasure.symm)
  have hnorm := SHKMeasure.sphere.prelim_normalise μ _ (hm.trans_gt hpo) hn
  rw [hm, eq_div_iff (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpo)).ne'] at hnorm
  change affinity μ (ν.normalizedRestrict hK ht) * (2 * Real.sqrt (1 - a)) =
    1 + (1 - a) - hkDistance μ.toHKMeasure raw ^ 2 at hnorm
  have hfull : affinity μ ν = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 :=
    SHKMeasure.sphere.cos_dist μ ν
  have hl := hkDistance_farCut_sq hS hK.compl hsep μ.toHKMeasure ν.toHKMeasure
  simp only [compl_compl] at hl
  change hkDistance μ.toHKMeasure raw ^ 2 ≤ hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 -
    a + 2 * Real.sqrt (a * ε) at hl
  have hu := hkDistance_sq_add_le μ.toHKMeasure raw ⟨0⟩ ⟨ν.toHKMeasure.toFiniteMeasure.restrict keepᶜ⟩
  rw [hkDistance_zero_left_sq] at hu
  have hsum := FiniteMeasureOps.restrict_add_compl ν.toHKMeasure.toFiniteMeasure hK
  dsimp only [raw] at hu
  simp only [add_zero, hsum, FiniteMeasure.restrict_measure_eq,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at hu
  change hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ hkDistance μ.toHKMeasure raw ^ 2 + a at hu
  dsimp only [v]
  constructor <;> linarith only [hfull, hnorm, hl, hu]

private theorem cos_lt_iff {μ ν ν' : SHKMeasure X} :
    affinity μ ν < affinity μ ν' ↔ dist μ ν' < dist μ ν := by
  have hmem (w : SHKMeasure X) : dist μ w ∈ Icc 0 Real.pi :=
    ⟨dist_nonneg, (SHKMeasure.sphere.dist_le_pi_div_two μ w).trans (by linarith [Real.pi_pos])⟩
  exact Real.strictAntiOn_cos.lt_iff_gt (hmem ν) (hmem ν')

/-- The gain in half squared SHK distance at the factor-two threshold. -/
theorem squared_distance_gain (μ ν : SHKMeasure X) {source keep : Set X}
    (hS : MeasurableSet source) (hK : MeasurableSet keep)
    (hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y)
    (ht : (ν.toProbabilityMeasure : Measure X) keepᶜ < 1)
    (hc : 2 * Real.sqrt (outside ν keep * outside μ source) ≤ outside ν keep * affinity μ ν) :
    dist μ (ν.normalizedRestrict hK ht) ^ 2 / 2 ≤ dist μ ν ^ 2 / 2 -
      (outside ν keep * affinity μ ν / 2 - Real.sqrt (outside ν keep * outside μ source)) := by
  let a := outside ν keep
  let b := Real.sqrt (a * outside μ source)
  let I := affinity μ ν
  let J := affinity μ (ν.normalizedRestrict hK ht)
  let s := Real.sqrt (1 - a)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (tail_lt_one ht))
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hsq : s ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr (tail_lt_one ht).le)
  have hs1 : s ≤ 1 := by nlinarith only [hsq, ha, sq_nonneg (s-1)]
  have hq : a / 2 ≤ 1 - s := by nlinarith only [hsq, sq_nonneg (1-s)]
  have hI : 0 ≤ I := EVIPaper.Sec7.cos_dist_nonneg SHKMeasure.sphere μ ν
  have hJ : J ≤ 1 := Real.cos_le_one _
  have hraw : I - b ≤ s * J := (weighted_affinity_bounds μ ν hS hK hsep ht).1
  change 2*b ≤ a*I at hc
  have hstep : a*I/2 - b ≤ s * (J - I) := by
    linarith only [hraw, mul_le_mul_of_nonneg_right hq hI]
  have hIJ : I ≤ J := by
    by_contra! h
    linarith only [hstep, hc, mul_neg_of_pos_of_neg hs (sub_neg.mpr h)]
  have hdist := EVIPaper.Sec7.shk_eq_G hI hIJ hJ
  have hG (w : SHKMeasure X) := EVIPaper.Sec7.half_sq_eq_G (dist_nonneg (x := μ) (y := w))
    ((SHKMeasure.sphere.dist_le_pi_div_two μ w).trans (by linarith [Real.pi_pos]))
  have hIJ' : s * (J-I) ≤ J-I := by
    simpa using mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hIJ)
  change _ ≤ _ - (a * I / 2 - b)
  linarith only [hG ν, hG (ν.normalizedRestrict hK ht), hdist, hstep, hIJ']

/-- Complete strictness criterion at the improved numerical threshold. -/
theorem strict_decrease_iff (μ ν : SHKMeasure X) {source keep : Set X}
    (hS : MeasurableSet source) (hK : MeasurableSet keep)
    (hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y)
    (ht : (ν.toProbabilityMeasure : Measure X) keepᶜ < 1)
    (hc : 2 * Real.sqrt (outside ν keep * outside μ source) ≤ outside ν keep * affinity μ ν) :
    dist μ (ν.normalizedRestrict hK ht) < dist μ ν ↔
      0 < outside ν keep ∧ 0 < affinity μ ν := by
  let a := outside ν keep
  let b := Real.sqrt (a * outside μ source)
  let I := affinity μ ν
  let J := affinity μ (ν.normalizedRestrict hK ht)
  let s := Real.sqrt (1 - a)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (tail_lt_one ht))
  have hsq : s ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr (tail_lt_one ht).le)
  have hI : 0 ≤ I := EVIPaper.Sec7.cos_dist_nonneg SHKMeasure.sphere μ ν
  have bounds : I - b ≤ s * J ∧ s * J ≤ I := weighted_affinity_bounds μ ν hS hK hsep ht
  rw [← cos_lt_iff]
  change I < J ↔ 0 < a ∧ 0 < I
  change 2*b ≤ a*I at hc
  constructor
  · intro hIJ
    constructor
    · by_contra! h
      have h0 : a = 0 := le_antisymm h ha
      have hs1 : s = 1 := by simp [s, h0]
      linarith only [hs1 ▸ bounds.2, hIJ]
    · by_contra! h
      have hJ : 0 < J := hI.trans_lt hIJ
      linarith only [mul_pos hs hJ, bounds.2, h]
  · rintro ⟨hap, hIp⟩
    have hs1 : s < 1 := by nlinarith only [hsq, sq_nonneg (s-1), hap, hs]
    have hf : a/2 < 1-s := by nlinarith only [hsq, sq_pos_of_pos (sub_pos.mpr hs1)]
    by_contra! hJI
    linarith only [bounds.1, hc, mul_lt_mul_of_pos_right hf hIp,
      mul_le_mul_of_nonneg_left hJI hs.le]

end Measures

/-- Algebra of two unit vectors of square roots of masses at widely separated atoms. -/
theorem sharp_family (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    let x := (1 - u ^ 2) / (1 + u ^ 2)
    let y := 2 * u / (1 + u ^ 2)
    let z := (4 - u ^ 2) / (4 + u ^ 2)
    let w := 4 * u / (4 + u ^ 2)
    let I := x * z + y * w
    x ^ 2 + y ^ 2 = 1 ∧ z ^ 2 + w ^ 2 = 1 ∧
      0 < x ∧ 0 < z ∧ 0 < w ∧ w ≤ y ∧ y < 1 ∧ z < I ∧
        y ^ 2 * I / (y * w) = (4 + 3 * u ^ 2 + u ^ 4) / (2 * (1 + u ^ 2) ^ 2) := by
  intro x y z w I
  have h₁ : 0 < 1 + u ^ 2 := by positivity
  have h₄ : 0 < 4 + u ^ 2 := by positivity
  have hu₂ : u ^ 2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hu1) (show 0 < 1 + u by linarith)]
  have hx : 0 < x := div_pos (sub_pos.mpr hu₂) h₁
  have hz : 0 < z := div_pos (by linarith) h₄
  have hw : 0 < w := div_pos (by positivity) h₄
  have hwy : w ≤ y := by
    apply (div_le_div_iff₀ h₄ h₁).2
    nlinarith only [mul_pos hu (show 0 < 2 - u ^ 2 by linarith)]
  have hy1 : y < 1 := (div_lt_one h₁).2 (by nlinarith only [sq_pos_of_pos (sub_pos.mpr hu1)])
  have hgain : I - z = 2 * u ^ 4 / ((4 + u ^ 2) * (1 + u ^ 2)) := by
    dsimp [I, x, y, z, w]
    field_simp
    ring
  have hgap : 0 < 2 * u ^ 4 / ((4 + u ^ 2) * (1 + u ^ 2)) := by positivity
  refine ⟨?_, ?_, hx, hz, hw, hwy, hy1, by linarith only [hgain, hgap], ?_⟩
  · dsimp [x, y]; field_simp; ring
  · dsimp [z, w]; field_simp; ring
  · dsimp [I, x, y, z, w]; field_simp [hu.ne']; ring

theorem sharp_ratio_tends_to_two :
    Tendsto (fun u : ℝ ↦ (4 + 3 * u ^ 2 + u ^ 4) / (2 * (1 + u ^ 2) ^ 2))
      (𝓝 0) (𝓝 2) := by
  convert! (show ContinuousAt (fun u : ℝ ↦ (4 + 3 * u ^ 2 + u ^ 4) /
    (2 * (1 + u ^ 2) ^ 2)) 0 by fun_prop (disch := norm_num)).tendsto using 1
  norm_num

section TwoSites

open scoped NNReal

noncomputable def point (p : ℝ) : SHKMeasure ℝ := ⟨(Measure.dirac p).toProbabilityMeasure⟩

private noncomputable def rawPair (x y : ℝ≥0) : HKMeasure ℝ :=
  ⟨((point 0).toHKMeasure.scaleRadius x).toFiniteMeasure +
   ((point 4).toHKMeasure.scaleRadius y).toFiniteMeasure⟩

private theorem rawPair_measure (x y : ℝ≥0) :
    ((rawPair x y).toFiniteMeasure : Measure ℝ) =
      (x ^ 2) • Measure.dirac 0 + (y ^ 2) • Measure.dirac 4 := rfl

private theorem rawPair_mass (x y : ℝ≥0) :
    (((rawPair x y).toFiniteMeasure : Measure ℝ) univ).toReal = (x : ℝ)^2 + (y : ℝ)^2 := by
  rw [rawPair_measure]
  simp [Measure.add_apply, Measure.smul_apply, ENNReal.smul_def]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

noncomputable def pair (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1) : SHKMeasure ℝ :=
  SHKMeasure.equivMassOne.symm ⟨rawPair x y, (rawPair_mass x y).trans hxy⟩

private theorem pair_hk (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1) :
    (pair x y hxy).toHKMeasure = rawPair x y := rfl

private theorem pair_measure (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1) :
    ((pair x y hxy).toProbabilityMeasure : Measure ℝ) =
      (x ^ 2) • Measure.dirac 0 + (y ^ 2) • Measure.dirac 4 := rfl

private abbrev inner : Set ℝ := Metric.ball 0 1
private noncomputable abbrev keepSet : Set ℝ := Metric.ball 0 (1 + Real.pi / 2)

private theorem sites_geometry :
    (0 : ℝ) ∈ inner ∧ (4 : ℝ) ∉ inner ∧ (0 : ℝ) ∈ keepSet ∧ (4 : ℝ) ∉ keepSet ∧
      (∀ p ∈ inner, ∀ q ∈ keepSetᶜ, Real.pi / 2 ≤ dist p q) := by
  have hp := Real.pi_pos
  refine ⟨by simp [inner], by norm_num [inner, Metric.mem_ball, Real.dist_eq],
    by simpa [keepSet] using (show (0 : ℝ) < 1 + Real.pi / 2 by linarith), ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    norm_num
    linarith [Real.pi_lt_four]
  · intro p hp' q hq
    have h₁ : dist p 0 < 1 := hp'
    have h₂ : 1 + Real.pi / 2 ≤ dist q 0 := le_of_not_gt hq
    linarith [dist_triangle_left q 0 p, dist_comm p q]

private theorem pair_outside (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1)
    {A : Set ℝ} (hm : MeasurableSet A) (h₀ : (0 : ℝ) ∈ A) (h₄ : (4 : ℝ) ∉ A) :
    outside (pair x y hxy) A = (y : ℝ)^2 := by
  change (((pair x y hxy).toProbabilityMeasure : Measure ℝ) Aᶜ).toReal = _
  rw [pair_measure]
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm.compl,
    h₀, h₄, ENNReal.smul_def]

private theorem pair_keep (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1)
    (ht : ((pair x y hxy).toProbabilityMeasure : Measure ℝ) keepSetᶜ < 1) :
    (pair x y hxy).normalizedRestrict measurableSet_ball ht = point 0 := by
  classical
  have hzero := sites_geometry.2.2.1
  have hfour := sites_geometry.2.2.2.1
  have hp : (pair x y hxy).toProbabilityMeasure keepSet ≠ 0 := by
    intro h
    exact ht.ne ((prob_compl_eq_one_iff measurableSet_ball).2
      (((pair x y hxy).toProbabilityMeasure.null_iff_toMeasure_null keepSet).mp h))
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  change (((pair x y hxy).normalizedRestrict measurableSet_ball ht).toProbabilityMeasure : Measure ℝ) =
    ((point 0).toProbabilityMeasure : Measure ℝ)
  have he : (pair x y hxy).toProbabilityMeasure keepSet = x ^ 2 := by
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, pair_measure]
    simp [Measure.add_apply, Measure.smul_apply, ENNReal.smul_def,
      Measure.dirac_apply' _ measurableSet_ball, hzero, hfour]
  have he' : ((pair x y hxy).toProbabilityMeasure : Measure ℝ) keepSet = ↑(x^2) := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, he]
  rw [he] at hp
  rw [SHKMeasure.normalizedRestrict_toMeasure, he', pair_measure]
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    restrict_dirac' measurableSet_ball, restrict_dirac' measurableSet_ball]
  rw [ite_eq_left hzero, ite_eq_right hfour, smul_zero, add_zero]
  change (↑(x^2) : ℝ≥0∞)⁻¹ • ((↑(x^2) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) = Measure.dirac 0
  rw [smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast hp) ENNReal.coe_ne_top, one_smul]

private theorem pair_keep_lt (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1) (hx : 0 < x) :
    ((pair x y hxy).toProbabilityMeasure : Measure ℝ) keepSetᶜ < 1 := by
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).1
  change outside _ keepSet < (1 : ℝ≥0∞).toReal
  rw [pair_outside _ _ hxy measurableSet_ball sites_geometry.2.2.1 sites_geometry.2.2.2.1,
    ENNReal.toReal_one]
  nlinarith only [hxy, sq_pos_of_pos (show 0 < (x : ℝ) from hx)]

private theorem affinity_pair_point (x y : ℝ≥0) (hxy : (x : ℝ)^2 + (y : ℝ)^2 = 1)
    (hx : 0 < x) : affinity (pair x y hxy) (point 0) = x := by
  have ht := pair_keep_lt x y hxy hx
  have hε : outside (point 0) inner = 0 := by
    change (Measure.dirac (0 : ℝ) innerᶜ).toReal = 0
    simp [Measure.dirac_apply' _ measurableSet_ball.compl, sites_geometry.1]
  have h := weighted_affinity_bounds (point 0) (pair x y hxy) measurableSet_ball
    measurableSet_ball sites_geometry.2.2.2.2 ht
  dsimp only at h
  rw [pair_keep _ _ _ ht, hε,
    pair_outside _ _ hxy measurableSet_ball sites_geometry.2.2.1 sites_geometry.2.2.2.1] at h
  have hr : 1 - (y : ℝ)^2 = (x : ℝ)^2 := by linarith only [hxy]
  rw [hr, Real.sqrt_sq x.coe_nonneg] at h
  simp only [affinity, dist_self, Real.cos_zero, mul_one, mul_zero, Real.sqrt_zero, sub_zero] at h
  rw [affinity, dist_comm]
  exact le_antisymm h.1 h.2

/-- Exact angular cosine for two probabilities on the two concrete sites zero and four. -/
theorem two_site_affinity (x y z w : ℝ≥0) (htgt : (x : ℝ)^2 + (y : ℝ)^2 = 1)
    (hsrc : (z : ℝ)^2 + (w : ℝ)^2 = 1) (hx : 0 < x) (hz : 0 < z) :
    affinity (pair z w hsrc) (pair x y htgt) = (x : ℝ)*z + (y : ℝ)*w := by
  have ht := pair_keep_lt _ _ htgt hx
  have h := (weighted_affinity_bounds (pair z w hsrc) (pair x y htgt) measurableSet_ball
    measurableSet_ball sites_geometry.2.2.2.2 ht).1
  rw [pair_keep _ _ _ ht, affinity_pair_point _ _ _ hz,
    pair_outside _ _ htgt measurableSet_ball sites_geometry.2.2.1 sites_geometry.2.2.2.1,
    pair_outside _ _ hsrc measurableSet_ball sites_geometry.1 sites_geometry.2.1] at h
  have ht' : 1 - (y : ℝ)^2 = (x : ℝ)^2 := by linarith only [htgt]
  rw [ht', ← mul_pow, Real.sqrt_sq x.coe_nonneg,
    Real.sqrt_sq (mul_nonneg y.coe_nonneg w.coe_nonneg)] at h
  have chord := SHKMeasure.sphere.cos_dist (pair z w hsrc) (pair x y htgt)
  change affinity _ _ = 1 - hkDistance (pair z w hsrc).toHKMeasure
    (pair x y htgt).toHKMeasure ^ 2 / 2 at chord
  rw [pair_hk, pair_hk] at chord
  have hab := hkDistance_sq_add_le ((point 0).toHKMeasure.scaleRadius z)
    ((point 0).toHKMeasure.scaleRadius x) ((point 4).toHKMeasure.scaleRadius w)
    ((point 4).toHKMeasure.scaleRadius y)
  have hu (p : ℝ) : (((point p).toHKMeasure.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
    change (Measure.dirac p univ).toReal = 1
    simp
  rw [hkDistance_scaleRadius_same, hkDistance_scaleRadius_same, hu, hu,
    Real.sqrt_one, mul_one, mul_one, sq_abs, sq_abs] at hab
  change hkDistance (rawPair z w) (rawPair x y) ^ 2 ≤ _ at hab
  apply le_antisymm <;> linarith only [h, hab, chord, htgt, hsrc]

/-- Any uniform coefficient below two allows a spherical far cut which strictly increases
distance. The witnesses are actual probabilities on the real line with inner radius one. -/
theorem no_smaller_factor (C : ℝ) (hC : C < 2) :
    ∃ μ ν : SHKMeasure ℝ, ∃ ht : (ν.toProbabilityMeasure : Measure ℝ) keepSetᶜ < 1,
      outside μ inner ≤ outside ν keepSet ∧
      C * Real.sqrt (outside ν keepSet * outside μ inner) < outside ν keepSet * affinity μ ν ∧
      dist μ ν < dist μ (ν.normalizedRestrict measurableSet_ball ht) := by
  obtain ⟨δ, hδ, hlimit⟩ := Metric.tendsto_nhds_nhds.mp sharp_ratio_tends_to_two
    (2 - C) (sub_pos.mpr hC)
  let u := min (δ / 2) (1 / 2)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hu1 : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hud : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hr := hlimit hud
  rw [Real.dist_eq] at hr
  have hratio : C < (4 + 3 * u ^ 2 + u ^ 4) / (2 * (1 + u ^ 2) ^ 2) := by
    linarith only [(abs_lt.mp hr).1]
  let x := (1 - u ^ 2) / (1 + u ^ 2)
  let y := 2 * u / (1 + u ^ 2)
  let z := (4 - u ^ 2) / (4 + u ^ 2)
  let w := 4 * u / (4 + u ^ 2)
  have hf := sharp_family u hu hu1
  change x^2 + y^2 = 1 ∧ z^2 + w^2 = 1 ∧ 0 < x ∧ 0 < z ∧ 0 < w ∧ w ≤ y ∧ y < 1 ∧
    z < x*z + y*w ∧ y^2 * (x*z + y*w) / (y*w) = _ at hf
  obtain ⟨htgt, hsrc, hx, hz, hw, hwy, _, hdist, hrat⟩ := hf
  have hy : 0 < y := hw.trans_le hwy
  let xn : ℝ≥0 := ⟨x, hx.le⟩
  let yn : ℝ≥0 := ⟨y, hy.le⟩
  let zn : ℝ≥0 := ⟨z, hz.le⟩
  let wn : ℝ≥0 := ⟨w, hw.le⟩
  let μ := pair zn wn hsrc
  let ν := pair xn yn htgt
  have ht := pair_keep_lt xn yn htgt hx
  have ha : outside ν keepSet = y^2 :=
    pair_outside xn yn htgt measurableSet_ball sites_geometry.2.2.1 sites_geometry.2.2.2.1
  have hε : outside μ inner = w^2 :=
    pair_outside zn wn hsrc measurableSet_ball sites_geometry.1 sites_geometry.2.1
  have hI : affinity μ ν = x*z + y*w := two_site_affinity xn yn zn wn htgt hsrc hx hz
  have hJ : affinity μ (ν.normalizedRestrict measurableSet_ball ht) = z :=
    (congrArg (affinity μ) (pair_keep xn yn htgt ht)).trans (affinity_pair_point zn wn hsrc hz)
  refine ⟨μ, ν, ht, ?_, ?_, ?_⟩
  · rw [ha, hε]; exact pow_le_pow_left₀ hw.le hwy 2
  · rw [ha, hε, hI, ← mul_pow, Real.sqrt_sq (mul_nonneg hy.le hw.le)]
    exact (lt_div_iff₀ (mul_pos hy hw)).mp (hratio.trans_eq hrat.symm)
  · exact cos_lt_iff.mp (by rw [hI, hJ]; exact hdist)

end TwoSites

#print axioms weighted_affinity_bounds
#print axioms squared_distance_gain
#print axioms strict_decrease_iff
#print axioms sharp_family
#print axioms sharp_ratio_tends_to_two
#print axioms two_site_affinity
#print axioms no_smaller_factor

end SharpFarCut
