/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec7.SharpFarCut
import EVIPaper.Sec8.Powers
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Fixed-delta normalization in the proof of LaM19 Theorem 4.12.
Author: codex. Audit of LaM19 Theorem 4.12 (reference volume). -/

open MeasureTheory Set Filter

namespace ReferenceVolumeAudit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- All densities in the initial interval have normalized values in [k,1/k]. -/
def NormalizedBand (μ : Measure X) (lo hi k : ℝ) : Prop :=
  ∀ f : X → ℝ, AEMeasurable f μ → (∀ᵐ x ∂μ, lo ≤ f x ∧ f x ≤ hi) →
    ∀ᵐ x ∂μ, k ≤ f x / (∫ y, f y ∂μ) ∧ f x / (∫ y, f y ∂μ) ≤ 1 / k

omit [IsFiniteMeasure μ] in
private theorem scaleBand {lo hi k c : ℝ} (hc : 0 < c)
    (h : NormalizedBand μ lo hi k) : NormalizedBand μ (c * lo) (c * hi) k := by
  intro f hf hb
  have hbound : ∀ᵐ x ∂μ, lo ≤ f x / c ∧ f x / c ≤ hi := by
    filter_upwards [hb] with x hx
    exact ⟨(le_div_iff₀ hc).2 (by linarith [hx.1]),
      (div_le_iff₀ hc).2 (by linarith [hx.2])⟩
  have hn := h _ (hf.div_const c) hbound
  simpa only [integral_div, div_div_div_cancel_right₀ hc.ne'] using hn

private theorem twoLevelTest {A : Set X} (hA : MeasurableSet A) (ht : 0 < μ.real A)
    {k u v : ℝ} (hu : k ≤ u ∧ u ≤ 1) (hv : k ≤ v ∧ v ≤ 1)
    (h : NormalizedBand μ k 1 k) :
    let z := μ.real A * u + (μ.real univ - μ.real A) * v
    k ≤ u / z ∧ u / z ≤ 1 / k := by
  classical
  let f := A.piecewise (fun _ => u) (fun _ => v)
  have hm : Measurable f := measurable_const.piecewise hA measurable_const
  have hb : ∀ᵐ x ∂μ, k ≤ f x ∧ f x ≤ 1 := by
    apply ae_of_all
    intro x
    by_cases hx : x ∈ A
    · simpa [f, hx] using hu
    · simpa [f, hx] using hv
  have hz : (∫ x, f x ∂μ) = μ.real A * u + (μ.real univ - μ.real A) * v := by
    simp only [f, integral_piecewise hA (integrable_const u).integrableOn
      (integrable_const v).integrableOn, setIntegral_const, smul_eq_mul, measureReal_compl hA]
  have hne : μ A ≠ 0 := by
    intro heq
    simp [measureReal_def, heq] at ht
  obtain ⟨x, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_restrict_of_ae (h f hm.aemeasurable hb))
  rw [hz] at hn
  simpa [f, hx] using hn

/-- On a finite measure with arbitrarily small positive sets, the normalized band
of densities in [k,1] fits in [k,1/k] exactly at reference mass one. -/
theorem band_iff_unit {k : ℝ} (hk : 0 < k) (hk1 : k < 1)
    (small : ∀ η : ℝ, 0 < η → ∃ A : Set X, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A < η) :
    NormalizedBand μ k 1 k ↔ μ.real univ = 1 := by
  constructor
  · intro h
    apply le_antisymm
    · by_contra! hbig
      obtain ⟨A, hA, ht, htiny⟩ := small _ (sub_pos.mpr hbig)
      have hlo := (twoLevelTest hA ht ⟨le_rfl, hk1.le⟩ ⟨hk1.le, le_rfl⟩ h).1
      let z := μ.real A * k + (μ.real univ - μ.real A) * 1
      have hzone : 1 < z := by
        dsimp [z]
        nlinarith only [htiny, mul_nonneg ht.le hk.le]
      have hzbound : k * z ≤ k := (le_div_iff₀ (zero_lt_one.trans hzone)).mp hlo
      exact (lt_mul_of_one_lt_right hk hzone).not_ge hzbound
    · by_contra! hlittle
      obtain ⟨A, hA, ht, htiny⟩ := small _ (mul_pos hk (sub_pos.mpr hlittle))
      have hhi := (twoLevelTest hA ht ⟨hk1.le, le_rfl⟩ ⟨le_rfl, hk1.le⟩ h).2
      let z := μ.real A * 1 + (μ.real univ - μ.real A) * k
      have hAV : μ.real A ≤ μ.real univ := measureReal_mono (subset_univ A)
      have hzpos : 0 < z := by
        dsimp [z]
        linarith only [ht, mul_nonneg (sub_nonneg.mpr hAV) hk.le]
      have hzlt : z < k := by
        dsimp [z]
        nlinarith only [htiny, mul_nonneg ht.le hk.le]
      have hzbound := (div_le_div_iff₀ hzpos hk).mp hhi
      linarith
  · intro hV f hf hb
    have hlo : (fun _ : X => k) ≤ᵐ[μ] f := hb.mono fun _ hx => hx.1
    have hhi : f ≤ᵐ[μ] (fun _ : X => (1 : ℝ)) := hb.mono fun _ hx => hx.2
    have hi := integrable_of_le_of_le hf.aestronglyMeasurable hlo hhi
      (integrable_const k) (integrable_const 1)
    have hzlo := integral_mono_ae (integrable_const k) hi hlo
    have hzhi := integral_mono_ae hi (integrable_const 1) hhi
    simp only [integral_const, smul_eq_mul, hV, one_mul] at hzlo hzhi
    have hzpos := hk.trans_le hzlo
    filter_upwards [hb] with x hx
    refine ⟨(le_div_iff₀ hzpos).2 ?_, (div_le_div_iff₀ hzpos hk).2 ?_⟩
    · exact (mul_le_of_le_one_right hk.le hzhi).trans hx.1
    · simpa only [one_mul] using (mul_le_of_le_one_left hk.le hx.2).trans hzlo

/-- The density interval and normalization from LaM19, for one fixed delta. -/
theorem lam19_fixed_delta {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (small : ∀ η : ℝ, 0 < η → ∃ A : Set X, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A < η) :
    NormalizedBand μ δ (1 / δ) (δ ^ 2) ↔ μ.real univ = 1 := by
  have hk : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hk1 : δ ^ 2 < 1 := by nlinarith [mul_pos hδ (sub_pos.mpr hδ1)]
  have hb := band_iff_unit hk hk1 small
  constructor
  · intro h
    apply hb.mp
    simpa [pow_two, div_eq_mul_inv, hδ.ne'] using scaleBand hδ h
  · intro h
    have scaled := scaleBand (inv_pos.mpr hδ) (hb.mpr h)
    simpa [pow_two, ← mul_assoc, hδ.ne', one_div] using scaled

private theorem smallSets [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [Infinite X]
    (hopen : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ.real U)
    (η : ℝ) (hη : 0 < η) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A < η := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.real univ / η)
  have hcap : μ.real univ < n * η := (div_lt_iff₀ hη).mp hn
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq X n
  obtain ⟨U, hU, hpair⟩ := S.finite_toSet.t2_separation
  have htotal : (∑ x ∈ S, μ.real (U x)) ≤ μ.real univ := by
    rw [← measureReal_biUnion_finset hpair (fun x _ => (hU x).2.measurableSet)]
    exact measureReal_mono (subset_univ _)
  by_contra! hno
  have hge (x : X) : η ≤ μ.real (U x) :=
    hno (U x) (hU x).2.measurableSet (hopen _ (hU x).2 ⟨x, (hU x).1⟩)
  have hsum := Finset.sum_le_sum (s := S) (fun x _ => hge x)
  simp only [Finset.sum_const, nsmul_eq_mul, hS] at hsum
  linarith

/-- Infinite metric bases with a finite nonzero reference satisfying the ball comparison
in LaM19 Definition 4.6 have the fixed-delta inclusion exactly at unit reference mass.
Only a finite comparison factor for each concentric pair of positive-radius balls is used. -/
theorem lam19_locally_doubling {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Infinite Y] (ν : Measure Y) [IsFiniteMeasure ν] (hV : 0 < ν.real univ)
    (hballs : ∀ x : Y, ∀ r R : ℝ, 0 < r → r ≤ R → ∃ C : ℝ,
      ν.real (Metric.ball x R) ≤ C * ν.real (Metric.ball x r))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    NormalizedBand ν δ (1 / δ) (δ ^ 2) ↔ ν.real univ = 1 := by
  apply lam19_fixed_delta hδ hδ1
  apply smallSets
  intro U hU ⟨x, hx⟩
  by_contra! hzero
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hball0 : ν.real (Metric.ball x r) = 0 :=
    le_antisymm ((measureReal_mono hsub).trans hzero) measureReal_nonneg
  have hall (n : ℕ) : ν (Metric.ball x n) = 0 := by
    obtain ⟨C, hC⟩ := hballs x r (max r (n : ℝ)) hr (le_max_left _ _)
    rw [hball0, mul_zero] at hC
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (le_antisymm
      ((measureReal_mono (Metric.ball_subset_ball (le_max_right r (n : ℝ)))).trans hC)
      measureReal_nonneg)
  have hnull := measure_iUnion_null hall
  rw [Metric.iUnion_ball_nat] at hnull
  exact hV.ne' ((measureReal_eq_zero_iff (measure_ne_top ν _)).mpr hnull)

/-- A geodesic joining distinct points embeds the unit interval in the base. -/
private theorem infiniteGeodesic (Y : Type*) [MetricSpace Y] [Nontrivial Y]
    [EVIPaper.Sec2.GeodesicSpace Y] : Infinite Y := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Y
  obtain ⟨γ, hγ, hp, hq⟩ := EVIPaper.Sec2.GeodesicSpace.exists_geodesic p q
  let : Infinite (Icc (0 : ℝ) 1) := Set.Icc.infinite zero_lt_one
  apply Infinite.of_injective (fun t : Icc (0 : ℝ) 1 => γ t)
  intro s t heq
  change γ (s : ℝ) = γ (t : ℝ) at heq
  have hdist := hγ.dist_eq s s.property t t.property
  rw [heq, dist_self, hp, hq] at hdist
  have hz := (mul_eq_zero.mp hdist.symm).resolve_right (dist_ne_zero.mpr hpq)
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

/-- The fixed-delta criterion on any nontrivial geodesic base with the stated
finite nonzero locally doubling reference. -/
theorem lam19_geodesic {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nontrivial Y] [EVIPaper.Sec2.GeodesicSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (hV : 0 < ν.real univ)
    (hballs : ∀ x : Y, ∀ r R : ℝ, 0 < r → r ≤ R → ∃ C : ℝ,
      ν.real (Metric.ball x R) ≤ C * ν.real (Metric.ball x r))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    NormalizedBand ν δ (1 / δ) (δ ^ 2) ↔ ν.real univ = 1 := by
  let : Infinite Y := infiniteGeodesic Y
  exact lam19_locally_doubling ν hV hballs hδ hδ1

/-- The one-point exception: the band contains the sole probability exactly when
the reference mass itself lies between delta squared and its reciprocal. -/
theorem lam19_singleton [Subsingleton X] (hV : 0 < μ.real univ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    NormalizedBand μ δ (1 / δ) (δ ^ 2) ↔ δ ^ 2 ≤ μ.real univ ∧ μ.real univ ≤ 1 / δ ^ 2 := by
  have hk : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have existsOfAe {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∃ x, p x := by
    have hne := (measureReal_ne_zero_iff (measure_ne_top μ univ)).mp hV.ne'
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae hp)
    exact ⟨x, hx⟩
  have hlow : δ ^ 2 ≤ 1 / μ.real univ ↔ μ.real univ ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ hV, le_div_iff₀ hk, mul_comm]
  have hupp : 1 / μ.real univ ≤ 1 / δ ^ 2 ↔ δ ^ 2 ≤ μ.real univ := by
    rw [div_le_div_iff₀ hV hk, one_mul, one_mul]
  constructor
  · intro h
    have h1 : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith)
    obtain ⟨x, hx⟩ := existsOfAe (h (fun _ => 1) aemeasurable_const
      (ae_of_all _ fun _ => ⟨hδ1.le, h1⟩))
    simp only [integral_const, smul_eq_mul, mul_one] at hx
    exact ⟨hupp.mp hx.2, hlow.mp hx.1⟩
  · rintro ⟨hl, hu⟩ f _ hb
    obtain ⟨x, hx⟩ := existsOfAe hb
    have hfx : f x ≠ 0 := (hδ.trans_le hx.1).ne'
    have heq (y : X) : f y = f x := congrArg f (Subsingleton.elim y x)
    have hz : (∫ y, f y ∂μ) = μ.real univ * f x := by
      simpa only [integral_const, smul_eq_mul] using integral_congr_ae (ae_of_all μ heq)
    apply ae_of_all
    intro y
    rw [hz, heq y, show f x / (μ.real univ * f x) = 1 / μ.real univ by
      field_simp]
    exact ⟨hlow.mpr hu, hupp.mpr hl⟩

/-- The coefficient comparisons in the far-cut referee report require a positive tail
for strictness. Both equalities at zero are admitted in the profitable branch. -/
theorem coefficient_strict_iff (ε : ℝ) :
    ((256 / 49 : ℝ) * ε < 16 * ε ↔ 0 < ε) ∧
    ((64 / 9 : ℝ) * ε < 16 * ε ↔ 0 < ε) := by
  constructor <;> constructor <;> intro h <;> linarith

#print axioms lam19_fixed_delta
#print axioms lam19_locally_doubling
#print axioms lam19_geodesic
#print axioms lam19_singleton
#print axioms coefficient_strict_iff
#print axioms EVIPaper.hkDistance_farCut_preimage_ball
#print axioms EVIPaper.hkDistance_farTarget_sq
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_sharp
#print axioms EVIPaper.Sec8.sub_resolvent_caseA
#print axioms EVIPaper.Sec8.sub_resolvent_caseB

end ReferenceVolumeAudit
