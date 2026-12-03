module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch5.UnifIntegrable
public import Mathlib.Data.EReal.Inv

/-!
# AGS Proposition 5.1.10: integrands that are regular on large closed sets

Formalises `AGS-5.1.10` (Proposition 5.1.10, pp. 112–113). Let `μₙ → μ` narrowly. If for every
`ε > 0` there is a closed set `A` on which `f` is continuous (resp. `g` is lower semicontinuous) and
`limsup μₙ(X \ A) < ε` (5.1.26), then the conclusions of Lemma 5.1.7 hold: (5.1.1) for `f` when `|f|`
is uniformly integrable, and (5.1.15) for `g` when `g⁻` is uniformly integrable.

## Main theorems
* `GradientFlows.lintegral_le_liminf_of_lowerSemicontinuousOn` — (5.1.15) for `g : X → [0, ∞]`.
* `GradientFlows.limsup_lintegral_le_of_upperSemicontinuousOn` — the `lim sup` form for uniformly
  integrable `h : X → [0, ∞]`.
* `GradientFlows.erealIntegral_le_liminf_of_lowerSemicontinuousOn` — (5.1.15) for `g : X → EReal`.
* `GradientFlows.tendsto_integral_of_continuousOn` — (5.1.1) for real `f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GradientFlows

variable {X : Type*} [TopologicalSpace X]

/-- A function lower semicontinuous on a closed set `A`, truncated at `k` on `A` and set to `k` off
`A`, is lower semicontinuous. -/
theorem lowerSemicontinuous_piecewise_min {A : Set X} (hA : IsClosed A) {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuousOn g A) (k : ℝ≥0∞) [DecidablePred (· ∈ A)] :
    LowerSemicontinuous (A.piecewise (fun x ↦ min (g x) k) fun _ ↦ k) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  obtain ⟨u, hu, hAu⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hg y
  by_cases hyk : y < k
  · convert hu.union hA.isOpen_compl using 1
    ext x
    by_cases hx : x ∈ A
    · have : x ∈ g ⁻¹' Ioi y ↔ x ∈ u := by
        constructor
        · intro h; exact ((Set.ext_iff.1 hAu x).1 ⟨hx, h⟩).2
        · intro h; exact ((Set.ext_iff.1 hAu x).2 ⟨hx, h⟩).2
      simp [lt_min_iff, hyk, hx, ← this]
    · simp [hyk, hx]
  · convert isOpen_empty using 1
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_preimage, piecewise_eq_of_mem _ _ _ hx, mem_Ioi, lt_min_iff,
        mem_empty_iff_false, iff_false, not_and]
      exact fun _ ↦ hyk
    · simp [piecewise_eq_of_notMem _ _ _ hx, hyk]

/-- A function upper semicontinuous on a closed set `A`, truncated at `k` on `A` and set to `0` off
`A`, is upper semicontinuous. -/
theorem upperSemicontinuous_indicator_min {A : Set X} (hA : IsClosed A) {h : X → ℝ≥0∞}
    (hh : UpperSemicontinuousOn h A) (k : ℝ≥0∞) :
    UpperSemicontinuous (A.indicator fun x ↦ min (h x) k) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  obtain ⟨v, hv, hAv⟩ := upperSemicontinuousOn_iff_preimage_Ici.1 hh y
  rcases eq_or_ne y 0 with rfl | hy0
  · convert isClosed_univ using 1
    ext x; simp
  by_cases hyk : y ≤ k
  · convert hA.inter hv using 1
    ext x
    by_cases hx : x ∈ A
    · have : x ∈ h ⁻¹' Ici y ↔ x ∈ v := by
        constructor
        · intro h'; exact ((Set.ext_iff.1 hAv x).1 ⟨hx, h'⟩).2
        · intro h'; exact ((Set.ext_iff.1 hAv x).2 ⟨hx, h'⟩).2
      simp [hyk, hx, ← this]
    · simp [hx, hy0]
  · convert isClosed_empty using 1
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_preimage, indicator_of_mem hx, mem_Ici, le_min_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact fun _ ↦ hyk
    · simp [indicator_of_notMem hx, hy0]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]

/-- **Proposition 5.1.10**, (5.1.15) for `g : X → [0, ∞]`: if `μₙ → μ` narrowly, `g` is Borel and
for every `ε > 0` some closed `A` has `g|_A` lower semicontinuous and `limsup μₙ(X \ A) < ε`, then
`∫ g dμ ≤ liminf ∫ g dμₙ`. -/
theorem lintegral_le_liminf_of_lowerSemicontinuousOn {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {g : X → ℝ≥0∞}
    (hgm : Measurable g)
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ LowerSemicontinuousOn g A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    ∫⁻ x, g x ∂(μ : Measure X) ≤ atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n : Measure X)) := by
  classical
  have hk : ∀ k : ℕ, ∫⁻ x, min (g x) k ∂(μ : Measure X) ≤
      atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n : Measure X)) := by
    intro k
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hδ : 0 < (ε : ℝ≥0∞) / (k + 1) := ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)
    obtain ⟨A, hAc, hgA, hlim⟩ := hA _ hδ
    set G := A.piecewise (fun x ↦ min (g x) (k : ℝ≥0∞)) fun _ ↦ (k : ℝ≥0∞) with hG
    have hGl := lowerSemicontinuous_piecewise_min hAc hgA (k : ℝ≥0∞)
    have hkδ : (k : ℝ≥0∞) * ((ε : ℝ≥0∞) / (k + 1)) ≤ ε :=
      calc (k : ℝ≥0∞) * ((ε : ℝ≥0∞) / (k + 1)) ≤ (k + 1) * ((ε : ℝ≥0∞) / (k + 1)) := by
            gcongr; exact le_self_add
        _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)
    have hev : ∀ᶠ n in atTop, ∫⁻ x, G x ∂(μs n : Measure X) ≤
        ∫⁻ x, g x ∂(μs n : Measure X) + ε := by
      filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
      calc ∫⁻ x, G x ∂(μs n : Measure X)
          ≤ ∫⁻ x, g x + Aᶜ.indicator (fun _ ↦ (k : ℝ≥0∞)) x ∂(μs n : Measure X) := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ A
            · simp [hG, piecewise_eq_of_mem _ _ _ hx, indicator_of_notMem (notMem_compl_iff.2 hx)]
            · simp [hG, piecewise_eq_of_notMem _ _ _ hx, indicator_of_mem (mem_compl hx)]
        _ = ∫⁻ x, g x ∂(μs n : Measure X) + k * (μs n : Measure X) Aᶜ := by
            rw [lintegral_add_left hgm, lintegral_indicator_const hAc.measurableSet.compl]
        _ ≤ ∫⁻ x, g x ∂(μs n : Measure X) + ε := by
            gcongr; exact (mul_le_mul_of_nonneg_left hn.le bot_le).trans hkδ
    calc ∫⁻ x, min (g x) k ∂(μ : Measure X) ≤ ∫⁻ x, G x ∂(μ : Measure X) := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ A
          · simp [hG, piecewise_eq_of_mem _ _ _ hx]
          · simp [hG, piecewise_eq_of_notMem _ _ _ hx]
      _ ≤ atTop.liminf (fun n ↦ ∫⁻ x, G x ∂(μs n : Measure X)) :=
          lintegral_le_liminf_of_lowerSemicontinuous hμ hGl
      _ ≤ atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n : Measure X) + ε) := liminf_le_liminf hev
      _ = atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n : Measure X)) + ε :=
          (Monotone.map_liminf_of_continuousAt (f := fun a : ℝ≥0∞ ↦ a + ε)
            (fun _ _ hab ↦ add_le_add_left hab _) _
            (continuous_id.add continuous_const).continuousAt).symm
  have hsup : ∀ x, ⨆ k : ℕ, min (g x) (k : ℝ≥0∞) = g x := by
    intro x
    show ⨆ k : ℕ, g x ⊓ (k : ℝ≥0∞) = g x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc ∫⁻ x, g x ∂(μ : Measure X) = ⨆ k : ℕ, ∫⁻ x, min (g x) k ∂(μ : Measure X) := by
        rw [← lintegral_iSup (fun k ↦ hgm.min measurable_const)
          (fun a b hab x ↦ min_le_min_left _ (by exact_mod_cast hab))]
        simp [hsup]
    _ ≤ _ := iSup_le hk

/-- **Proposition 5.1.10**, the `lim sup` form: if `μₙ → μ` narrowly, `h : X → [0, ∞]` is Borel and
uniformly integrable w.r.t. `{μₙ}`, and for every `ε > 0` some closed `A` has `h|_A` upper
semicontinuous and `limsup μₙ(X \ A) < ε`, then `limsup ∫ h dμₙ ≤ ∫ h dμ`. -/
theorem limsup_lintegral_le_of_upperSemicontinuousOn {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {h : X → ℝ≥0∞}
    (hhm : Measurable h) (hUI : UnifIntegrableWRT h (range fun n ↦ (μs n : Measure X)))
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ UpperSemicontinuousOn h A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    atTop.limsup (fun n ↦ ∫⁻ x, h x ∂(μs n : Measure X)) ≤ ∫⁻ x, h x ∂(μ : Measure X) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : 0 < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  obtain ⟨k, hk⟩ := hUI _ hε2
  have hδ : 0 < (ε : ℝ≥0∞) / 2 / (k + 1) := ENNReal.div_pos hε2.ne' (by simp)
  obtain ⟨A, hAc, hhA, hlim⟩ := hA _ hδ
  set H := A.indicator fun x ↦ min (h x) (k : ℝ≥0∞) with hH
  have hHu := upperSemicontinuous_indicator_min hAc hhA (k : ℝ≥0∞)
  have hHk : ∀ x, H x ≤ k := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [hH, indicator_of_mem hx]
    · simp [hH, indicator_of_notMem hx]
  have hkδ : (k : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2 / (k + 1)) ≤ ε / 2 :=
    calc (k : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2 / (k + 1)) ≤ (k + 1) * ((ε : ℝ≥0∞) / 2 / (k + 1)) := by
          gcongr; exact le_self_add
      _ = ε / 2 := ENNReal.mul_div_cancel (by simp) (by simp)
  have hev : ∀ᶠ n in atTop, ∫⁻ x, h x ∂(μs n : Measure X) ≤
      ∫⁻ x, H x ∂(μs n : Measure X) + ε := by
    filter_upwards [eventually_lt_of_limsup_lt hlim] with n hn
    calc ∫⁻ x, h x ∂(μs n : Measure X)
        ≤ ∫⁻ x, min (h x) k ∂(μs n : Measure X) +
            ∫⁻ x in {x | (k : ℝ≥0∞) ≤ h x}, h x ∂(μs n : Measure X) :=
          lintegral_le_lintegral_min_add hhm _ k
      _ ≤ ∫⁻ x, H x + Aᶜ.indicator (fun _ ↦ (k : ℝ≥0∞)) x ∂(μs n : Measure X) + ε / 2 := by
          refine add_le_add (lintegral_mono fun x ↦ ?_) (hk _ ⟨n, rfl⟩)
          by_cases hx : x ∈ A
          · simp [hH, indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.2 hx)]
          · simp [hH, indicator_of_notMem hx, indicator_of_mem (mem_compl hx)]
      _ = ∫⁻ x, H x ∂(μs n : Measure X) + k * (μs n : Measure X) Aᶜ + ε / 2 := by
          rw [lintegral_add_left hHu.measurable, lintegral_indicator_const hAc.measurableSet.compl]
      _ ≤ ∫⁻ x, H x ∂(μs n : Measure X) + ε / 2 + ε / 2 := by
          gcongr; exact (mul_le_mul_of_nonneg_left hn.le bot_le).trans hkδ
      _ = ∫⁻ x, H x ∂(μs n : Measure X) + ε := by rw [add_assoc, ENNReal.add_halves]
  calc atTop.limsup (fun n ↦ ∫⁻ x, h x ∂(μs n : Measure X))
      ≤ atTop.limsup (fun n ↦ ∫⁻ x, H x ∂(μs n : Measure X) + ε) := limsup_le_limsup hev
    _ = atTop.limsup (fun n ↦ ∫⁻ x, H x ∂(μs n : Measure X)) + ε :=
        (Monotone.map_limsup_of_continuousAt (f := fun a : ℝ≥0∞ ↦ a + ε)
          (fun _ _ hab ↦ add_le_add_left hab _) _
          (continuous_id.add continuous_const).continuousAt).symm
    _ ≤ ∫⁻ x, H x ∂(μ : Measure X) + ε :=
        add_le_add (limsup_lintegral_le_of_upperSemicontinuous hμ hHu hHk) le_rfl
    _ ≤ ∫⁻ x, h x ∂(μ : Measure X) + ε := by
        gcongr with x
        by_cases hx : x ∈ A
        · simp [hH, indicator_of_mem hx]
        · simp [hH, indicator_of_notMem hx]

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
private lemma ereal_sub_le_liminf {P N : ℕ → ℝ≥0∞} {p q : ℝ≥0∞}
    (hP : p ≤ atTop.liminf P) (hN : atTop.limsup N ≤ q) :
    (p : EReal) - q ≤ atTop.liminf (fun n ↦ (P n : EReal) - N n) := by
  have hmono : Monotone ((↑) : ℝ≥0∞ → EReal) := fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  have hP' : (p : EReal) ≤ atTop.liminf (fun n ↦ (P n : EReal)) := by
    rw [show (fun n ↦ (P n : EReal)) = ((↑) : ℝ≥0∞ → EReal) ∘ P from rfl,
      ← Monotone.map_liminf_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal)) hmono P
      continuous_coe_ennreal_ereal.continuousAt]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hP
  have hN' : atTop.limsup (fun n ↦ (N n : EReal)) ≤ (q : EReal) := by
    rw [show (fun n ↦ (N n : EReal)) = ((↑) : ℝ≥0∞ → EReal) ∘ N from rfl,
      ← Monotone.map_limsup_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal)) hmono N
      continuous_coe_ennreal_ereal.continuousAt]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hN
  calc (p : EReal) - q ≤ atTop.liminf (fun n ↦ (P n : EReal)) -
        atTop.limsup (fun n ↦ (N n : EReal)) := EReal.sub_le_sub hP' hN'
    _ = atTop.liminf (fun n ↦ (P n : EReal)) + atTop.liminf (-fun n ↦ (N n : EReal)) := by
        rw [EReal.liminf_neg, sub_eq_add_neg]
    _ ≤ atTop.liminf ((fun n ↦ (P n : EReal)) + -fun n ↦ (N n : EReal)) := EReal.le_liminf_add
    _ = atTop.liminf (fun n ↦ (P n : EReal) - N n) := rfl

/-- **Proposition 5.1.10**, (5.1.15) for `g : X → (−∞, +∞]`: if `μₙ → μ` narrowly, `g` is Borel,
`g⁻` is uniformly integrable w.r.t. `{μₙ}`, and (5.1.26) holds with `g|_A` lower semicontinuous,
then `∫ g dμ ≤ liminf ∫ g dμₙ`. -/
theorem erealIntegral_le_liminf_of_lowerSemicontinuousOn {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {g : X → EReal}
    (hgm : Measurable g)
    (hUI : UnifIntegrableWRT (fun x ↦ (-g x).toENNReal) (range fun n ↦ (μs n : Measure X)))
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ LowerSemicontinuousOn g A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    erealIntegral μ g ≤ atTop.liminf (fun n ↦ erealIntegral (μs n) g) :=
  ereal_sub_le_liminf
    (lintegral_le_liminf_of_lowerSemicontinuousOn hμ
      (EReal.continuous_toENNReal.measurable.comp hgm) fun ε hε ↦
        let ⟨A, hAc, hgA, hl⟩ := hA ε hε
        ⟨A, hAc, EReal.continuous_toENNReal.comp_lowerSemicontinuousOn hgA
          fun _ _ h ↦ EReal.toENNReal_le_toENNReal h, hl⟩)
    (limsup_lintegral_le_of_upperSemicontinuousOn hμ
      ((EReal.continuous_toENNReal.comp continuous_neg).measurable.comp hgm) hUI fun ε hε ↦
        let ⟨A, hAc, hgA, hl⟩ := hA ε hε
        ⟨A, hAc, (EReal.continuous_toENNReal.comp continuous_neg).comp_lowerSemicontinuousOn_antitone
          hgA fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h), hl⟩)

/-- **Proposition 5.1.10**, (5.1.1): if `μₙ → μ` narrowly, `f : X → ℝ` is Borel, `|f|` is uniformly
integrable w.r.t. `{μₙ}`, and (5.1.26) holds with `f|_A` continuous, then `f` is integrable for `μ`
and every `μₙ`, and `∫ f dμₙ → ∫ f dμ`. -/
theorem tendsto_integral_of_continuousOn {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ}
    (hfm : Measurable f)
    (hUI : UnifIntegrableWRT (fun x ↦ ‖f x‖ₑ) (range fun n ↦ (μs n : Measure X)))
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ ContinuousOn f A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    Integrable f (μ : Measure X) ∧ (∀ n, Integrable f (μs n : Measure X)) ∧
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hen : Measurable fun x ↦ ‖f x‖ₑ := hfm.enorm
  obtain ⟨C, hC⟩ := hUI.exists_lintegral_le hen (by rintro _ ⟨n, rfl⟩; infer_instance)
  have hint_n : ∀ n, Integrable f (μs n : Measure X) := fun n ↦
    ⟨hfm.aestronglyMeasurable, lt_of_le_of_lt (hC _ ⟨n, rfl⟩) ENNReal.coe_lt_top⟩
  have hint : Integrable f (μ : Measure X) := by
    refine ⟨hfm.aestronglyMeasurable, lt_of_le_of_lt ?_ (ENNReal.coe_lt_top (r := C))⟩
    refine (lintegral_le_liminf_of_lowerSemicontinuousOn hμ hen fun ε hε ↦ ?_).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hC _ ⟨n, rfl⟩))
    obtain ⟨A, hAc, hfA, hl⟩ := hA ε hε
    exact ⟨A, hAc, (continuous_enorm.comp_continuousOn hfA).lowerSemicontinuousOn, hl⟩
  refine ⟨hint, hint_n, ?_⟩
  have hA' : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧
      LowerSemicontinuousOn (fun x ↦ ((s * f x : ℝ) : EReal)) A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε := by
    intro s _ ε hε
    obtain ⟨A, hAc, hfA, hl⟩ := hA ε hε
    exact ⟨A, hAc, (continuous_coe_real_ereal.comp_continuousOn
      (continuousOn_const.mul hfA)).lowerSemicontinuousOn, hl⟩
  have h1 := erealIntegral_le_liminf_of_lowerSemicontinuousOn hμ
    (g := fun x ↦ ((1 * f x : ℝ) : EReal)) (continuous_coe_real_ereal.measurable.comp
      (measurable_const.mul hfm)) (hUI.mono_fun fun x ↦ by
        rw [one_mul, ← EReal.coe_neg, EReal.real_coe_toENNReal, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _)) (hA' 1 (Or.inl rfl))
  have h2 := erealIntegral_le_liminf_of_lowerSemicontinuousOn hμ
    (g := fun x ↦ ((-1 * f x : ℝ) : EReal)) (continuous_coe_real_ereal.measurable.comp
      (measurable_const.mul hfm)) (hUI.mono_fun fun x ↦ by
        rw [neg_one_mul, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal,
          Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)) (hA' (-1) (Or.inr rfl))
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [erealIntegral_coe hint] at h1
  rw [erealIntegral_coe (f := fun x ↦ -f x) hint.neg, integral_neg] at h2
  simp_rw [erealIntegral_coe (hint_n _)] at h1
  simp_rw [erealIntegral_coe (f := fun x ↦ -f x) (hint_n _).neg, integral_neg, EReal.coe_neg] at h2
  have h2' : atTop.limsup (fun n ↦ ((∫ x, f x ∂(μs n : Measure X) : ℝ) : EReal)) ≤
      ((∫ x, f x ∂(μ : Measure X) : ℝ) : EReal) := by
    have := h2
    rw [show (fun n ↦ -((∫ x, f x ∂(μs n : Measure X) : ℝ) : EReal)) =
      -(fun n ↦ ((∫ x, f x ∂(μs n : Measure X) : ℝ) : EReal)) from rfl, EReal.liminf_neg] at this
    exact EReal.neg_le_neg_iff.1 this
  exact EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le h1 h2')

/-! ### The extended-valued continuous test in Proposition 5.1.10 (codex) -/

variable {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}

private lemma ereal_abs_eq_max_toENNReal (x : EReal) : x.abs = max x.toENNReal (-x).toENNReal := by
  cases x using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    change ENNReal.ofReal |x| = max (ENNReal.ofReal x) (ENNReal.ofReal (-x))
    by_cases hx : 0 ≤ x
    · simp [abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
    · simp [abs_of_neg (lt_of_not_ge hx), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]

/-- The absolute value of an extended real number is continuous with values in `ℝ≥0∞`. -/
theorem continuous_ereal_abs : Continuous EReal.abs := by
  simp_rw [funext ereal_abs_eq_max_toENNReal]
  exact EReal.continuous_toENNReal.max (EReal.continuous_toENNReal.comp continuous_neg)

/-- Nonnegative tests continuous on the large closed sets in (5.1.26) have convergent finite integrals. -/
theorem tendsto_lintegral_of_continuousOn (hμ : Tendsto μs atTop (𝓝 μ)) {h : X → ℝ≥0∞}
    (hm : Measurable h) (hui : UnifIntegrableWRT h (range fun n ↦ (μs n).toMeasure))
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ ContinuousOn h A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    (∫⁻ x, h x ∂μ.toMeasure) < ∞ ∧ (∀ n, (∫⁻ x, h x ∂(μs n).toMeasure) < ∞) ∧
      Tendsto (fun n ↦ ∫⁻ x, h x ∂(μs n).toMeasure) atTop (𝓝 (∫⁻ x, h x ∂μ.toMeasure)) := by
  have hlo := lintegral_le_liminf_of_lowerSemicontinuousOn hμ hm fun ε hε ↦
    let ⟨A, hAc, hR, htail⟩ := hA ε hε
    ⟨A, hAc, hR.lowerSemicontinuousOn, htail⟩
  have hhi := limsup_lintegral_le_of_upperSemicontinuousOn hμ hm hui fun ε hε ↦
    let ⟨A, hAc, hR, htail⟩ := hA ε hε
    ⟨A, hAc, hR.upperSemicontinuousOn, htail⟩
  obtain ⟨C, hC⟩ := hui.exists_lintegral_le hm (by rintro _ ⟨n, rfl⟩; infer_instance)
  exact ⟨lt_of_le_of_lt (hlo.trans (liminf_le_of_frequently_le' <|
    Frequently.of_forall fun n ↦ hC _ ⟨n, rfl⟩)) ENNReal.coe_lt_top,
    fun n ↦ (hC _ ⟨n, rfl⟩).trans_lt ENNReal.coe_lt_top, tendsto_of_le_liminf_of_limsup_le hlo hhi⟩

/-- The continuous assertion of AGS Proposition 5.1.10 for possibly extended-valued Borel tests. -/
theorem tendsto_erealIntegral_of_continuousOn (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → EReal}
    (hfm : Measurable f) (hui : UnifIntegrableWRT (fun x ↦ (f x).abs) (range fun n ↦ (μs n).toMeasure))
    (hA : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set X, IsClosed A ∧ ContinuousOn f A ∧
      atTop.limsup (fun n ↦ (μs n : Measure X) Aᶜ) < ε) :
    (∫⁻ x, (f x).abs ∂μ.toMeasure) < ∞ ∧ (∀ n, (∫⁻ x, (f x).abs ∂(μs n).toMeasure) < ∞) ∧
      Tendsto (fun n ↦ erealIntegral (μs n) f) atTop (𝓝 (erealIntegral μ f)) := by
  have D (F : EReal → ℝ≥0∞) (hc : Continuous F) (hle : ∀ z, F z ≤ z.abs) :=
    tendsto_lintegral_of_continuousOn hμ (hc.measurable.comp hfm) (hui.mono_fun fun x ↦ hle (f x)) fun ε hε ↦
      let ⟨A, hAc, hR, htail⟩ := hA ε hε
      ⟨A, hAc, hc.comp_continuousOn hR, htail⟩
  obtain ⟨hm₀, hmₙ, -⟩ := D EReal.abs continuous_ereal_abs (fun _ ↦ le_rfl)
  obtain ⟨hp, -, hP⟩ := D EReal.toENNReal EReal.continuous_toENNReal
    (fun z ↦ by rw [ereal_abs_eq_max_toENNReal]; exact le_max_left ..)
  obtain ⟨_, -, hN⟩ := D (fun z ↦ (-z).toENNReal) (EReal.continuous_toENNReal.comp continuous_neg)
    (fun z ↦ by rw [ereal_abs_eq_max_toENNReal]; exact le_max_right ..)
  refine ⟨hm₀, hmₙ, ?_⟩
  let P (ν : ProbabilityMeasure X) : EReal := (∫⁻ x, (f x).toENNReal ∂ν.toMeasure : ℝ≥0∞)
  let N (ν : ProbabilityMeasure X) : EReal := (∫⁻ x, (-f x).toENNReal ∂ν.toMeasure : ℝ≥0∞)
  have hP' : Tendsto (fun n ↦ P (μs n)) atTop (𝓝 (P μ)) := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hP
  have hN' : Tendsto (fun n ↦ N (μs n)) atTop (𝓝 (N μ)) := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hN
  exact (EReal.continuousAt_add (p := (P μ, - N μ))
    (.inl (EReal.coe_ennreal_eq_top_iff.not.mpr hp.ne)) (.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
      (hP'.prodMk_nhds hN'.neg)

end GradientFlows
