module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# AGS §5.1.1: lower semicontinuous and unbounded integrands

Formalises `AGS-5.1.15` ((5.1.15)–(5.1.22), pp. 109–110) and `AGS-5.1.7` (Lemma 5.1.7, pp. 110–111).

Narrow convergence (5.1.1) is the topology of `MeasureTheory.ProbabilityMeasure X`.

## Main definitions
* `GradientFlows.UnifIntegrableWRT g K` — (5.1.18): `∫_{g ≥ k} g dμ → 0` as `k → ∞`, uniformly in
  `μ ∈ K`. This is uniform integrability of one function with respect to a family of measures;
  Mathlib's `UnifIntegrable` is the dual notion (a family of functions and one measure).
* `GradientFlows.HasUnifIntegrableMoments p x̄ K` — (5.1.19).
* `GradientFlows.HasFiniteMoment p μ` — membership in `P_p(X)`, (5.1.22).
* `GradientFlows.erealIntegral μ g` — `∫ g⁺ dμ − ∫ g⁻ dμ ∈ [−∞, +∞]` for `g : X → EReal`.

## Main theorems
* `GradientFlows.lintegral_le_liminf_of_lowerSemicontinuous` — (5.1.15) for `g : X → [0, ∞]`;
  `GradientFlows.limsup_lintegral_le_of_upperSemicontinuous` — its `lim sup` form for bounded
  upper semicontinuous integrands. (5.1.16)–(5.1.17) are Mathlib's
  `ProbabilityMeasure.le_liminf_measure_open_of_tendsto` and
  `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`.
* `GradientFlows.erealIntegral_le_liminf` — (5.1.23a), corrected: the book's final claim
  `∫ g dμ > −∞` fails in general; what holds is `liminf ∫ g dμₙ > −∞`.
* `GradientFlows.tendsto_integral_of_unifIntegrableWRT` — (5.1.23b), with integrability of `f`.
* `GradientFlows.unifIntegrableWRT_of_limsup_le` — the converse (5.1.24).
* `GradientFlows.hasUnifIntegrableMoments_iff_tendsto` — the final assertion of Lemma 5.1.7.
* `GradientFlows.HasUnifIntegrableMoments.of_basePoint`, `GradientFlows.HasFiniteMoment.lintegral_lt_top`
  — independence of the base point in (5.1.19) and (5.1.22).
* `GradientFlows.hasUnifIntegrableMoments_of_lintegral_le` — (5.1.20).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GradientFlows

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-! ### (5.1.15): lower semicontinuity of integrals of l.s.c. integrands -/

omit [MeasurableSpace X] in
/-- The strict superlevel sets of the truncation at height `k` of a lower semicontinuous
`[0, ∞]`-valued function are open. -/
private lemma setOf_lt_truncate_isOpen {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) (k : ℝ≥0)
    {t : ℝ} (ht : 0 < t) : IsOpen {x | t < (min (g x) (k : ℝ≥0∞)).toReal} := by
  have : {x | t < (min (g x) (k : ℝ≥0∞)).toReal} =
      if ENNReal.ofReal t < k then {x | ENNReal.ofReal t < g x} else ∅ := by
    ext x
    have hne : min (g x) (k : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have key : t < (min (g x) (k : ℝ≥0∞)).toReal ↔ ENNReal.ofReal t < min (g x) k :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht.le hne).symm
    simp only [mem_ofPred_eq, key, lt_min_iff]
    split_ifs with h <;> simp [h]
  rw [this]
  split_ifs
  · exact hg.isOpen_preimage _
  · exact isOpen_empty

variable [OpensMeasurableSpace X]

/-- **(5.1.15)** for nonnegative integrands, with the convergence hypothesis in the form "the
measure of every open set is lower semicontinuous along the sequence" (5.1.16). -/
theorem lintegral_le_liminf_of_forall_isOpen {μ : Measure X} {μs : ℕ → Measure X}
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun n ↦ μs n G))
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    ∫⁻ x, g x ∂μ ≤ atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n)) := by
  have hgm : Measurable g := hg.measurable
  -- truncations
  set gk : ℕ → X → ℝ≥0∞ := fun k x ↦ min (g x) (k : ℝ≥0∞) with hgk
  have hgk_meas : ∀ k, Measurable (gk k) := fun k ↦ hgm.min measurable_const
  have hsup : ∀ x, ⨆ k : ℕ, gk k x = g x := by
    intro x
    show ⨆ k : ℕ, g x ⊓ (k : ℝ≥0∞) = g x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmono : Monotone gk := fun a b hab x ↦ min_le_min_left _ (by exact_mod_cast hab)
  -- layer cake for each truncation
  have hk : ∀ k : ℕ, ∫⁻ x, gk k x ∂μ ≤ atTop.liminf (fun n ↦ ∫⁻ x, gk k x ∂(μs n)) := by
    intro k
    set f : X → ℝ := fun x ↦ (gk k x).toReal with hf
    have hfm : Measurable f := (hgk_meas k).ennreal_toReal
    have hof : ∀ x, ENNReal.ofReal (f x) = gk k x := fun x ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _))
    have hlc : ∀ ν : Measure X, ∫⁻ x, gk k x ∂ν = ∫⁻ t in Ioi 0, ν {a | t < f a} := by
      intro ν
      rw [← lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall fun x ↦ ENNReal.toReal_nonneg)
        hfm.aemeasurable]
      exact lintegral_congr fun x ↦ (hof x).symm
    simp_rw [hlc]
    calc ∫⁻ t in Ioi 0, μ {a | t < f a}
        ≤ ∫⁻ t in Ioi 0, atTop.liminf (fun n ↦ μs n {a | t < f a}) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ h_opens _ ?_
          have := setOf_lt_truncate_isOpen hg (k : ℝ≥0) (t := t) ht
          simpa [hf, hgk] using this
      _ ≤ atTop.liminf (fun n ↦ ∫⁻ t in Ioi 0, μs n {a | t < f a}) :=
          lintegral_liminf_le fun n ↦ Antitone.measurable fun s t hst ↦
            measure_mono fun ω hω ↦ lt_of_le_of_lt hst hω
  calc ∫⁻ x, g x ∂μ = ⨆ k : ℕ, ∫⁻ x, gk k x ∂μ := by
        rw [← lintegral_iSup hgk_meas hmono]; simp [hsup]
    _ ≤ atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n)) := by
        refine iSup_le fun k ↦ (hk k).trans ?_
        exact liminf_le_liminf (Eventually.of_forall fun n ↦
          lintegral_mono fun x ↦ min_le_left _ _)

variable [HasOuterApproxClosed X]

/-- **(5.1.15)**: if `μₙ → μ` narrowly and `g : X → [0, ∞]` is lower semicontinuous, then
`∫ g dμ ≤ liminf ∫ g dμₙ`. A real `g` bounded from below reduces to this by adding a constant. -/
theorem lintegral_le_liminf_of_lowerSemicontinuous {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    ∫⁻ x, g x ∂(μ : Measure X) ≤ atTop.liminf (fun n ↦ ∫⁻ x, g x ∂(μs n : Measure X)) :=
  lintegral_le_liminf_of_forall_isOpen
    (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG) hg

/-- The `lim sup` form of (5.1.15): for an upper semicontinuous `h : X → [0, k]`,
`limsup ∫ h dμₙ ≤ ∫ h dμ`. -/
theorem limsup_lintegral_le_of_upperSemicontinuous {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {h : X → ℝ≥0∞} (hh : UpperSemicontinuous h) {k : ℝ≥0} (hk : ∀ x, h x ≤ k) :
    atTop.limsup (fun n ↦ ∫⁻ x, h x ∂(μs n : Measure X)) ≤ ∫⁻ x, h x ∂(μ : Measure X) := by
  set f : X → ℝ := fun x ↦ (h x).toReal with hf
  have hfin : ∀ x, h x ≠ ⊤ := fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hk x)
  have hof : ∀ x, ENNReal.ofReal (f x) = h x := fun x ↦ ENNReal.ofReal_toReal (hfin x)
  have hfm : Measurable f := hh.measurable.ennreal_toReal
  have hlc : ∀ ν : Measure X, ∫⁻ x, h x ∂ν = ∫⁻ t in Ioi 0, ν {a | t ≤ f a} := by
    intro ν
    rw [← lintegral_eq_lintegral_meas_le ν (Eventually.of_forall fun x ↦ ENNReal.toReal_nonneg)
      hfm.aemeasurable]
    exact lintegral_congr fun x ↦ (hof x).symm
  have hclosed : ∀ t : ℝ, IsClosed {a | t ≤ f a} ∨ t ≤ 0 := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inr ht
    left
    have : {a | t ≤ f a} = h ⁻¹' Ici (ENNReal.ofReal t) := by
      ext a
      exact (ENNReal.ofReal_le_iff_le_toReal (hfin a)).symm
    rw [this]
    exact hh.isClosed_preimage _
  have hbound : ∀ n, (fun t : ℝ ↦ (μs n : Measure X) {a | t ≤ f a}) ≤ᵐ[volume.restrict (Ioi 0)]
      (Iic (k : ℝ)).indicator 1 := by
    intro n
    refine Eventually.of_forall fun t ↦ ?_
    by_cases htk : t ≤ k
    · simp only [indicator_of_mem (show t ∈ Iic (k : ℝ) from htk), Pi.one_apply]
      exact prob_le_one
    · have : {a | t ≤ f a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        refine lt_of_le_of_lt ?_ (not_le.1 htk)
        have := ENNReal.toReal_mono ENNReal.coe_ne_top (hk a)
        simpa [hf] using this
      simp [this]
  have hfin_int : ∫⁻ t in Ioi 0, (Iic (k : ℝ)).indicator 1 t ≠ ∞ := by
    rw [lintegral_indicator measurableSet_Iic]
    simp only [Pi.one_apply, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
      univ_inter, one_mul]
    refine ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) k)) (by simp) ?_
    rw [Measure.restrict_apply measurableSet_Iic]
    exact measure_mono fun t ht ↦ ⟨le_of_lt ht.2, ht.1⟩
  simp_rw [hlc]
  calc atTop.limsup (fun n ↦ ∫⁻ t in Ioi 0, (μs n : Measure X) {a | t ≤ f a})
      ≤ ∫⁻ t in Ioi 0, atTop.limsup (fun n ↦ (μs n : Measure X) {a | t ≤ f a}) :=
        limsup_lintegral_le _ (fun n ↦ Antitone.measurable fun s t hst ↦
          measure_mono fun ω hω ↦ le_trans hst hω) hbound hfin_int
    _ ≤ ∫⁻ t in Ioi 0, (μ : Measure X) {a | t ≤ f a} := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        rcases hclosed t with hc | hc
        · exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hc
        · exact absurd ht (not_lt.2 hc)

/-! ### Uniform integrability with respect to a family of measures, (5.1.18)–(5.1.22) -/

/-- **(5.1.18)**: `g : X → [0, ∞]` is uniformly integrable with respect to the family `K` if
`∫_{g ≥ k} g dμ → 0` as `k → ∞`, uniformly in `μ ∈ K`. (The integral is monotone in `k`, so the
limit can be stated as: for every `ε > 0` some level `k` works for every `μ ∈ K`.) -/
def UnifIntegrableWRT (g : X → ℝ≥0∞) (K : Set (Measure X)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℝ≥0, ∀ μ ∈ K, ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂μ ≤ ε

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
theorem UnifIntegrableWRT.mono_set {g : X → ℝ≥0∞} {K K' : Set (Measure X)}
    (h : UnifIntegrableWRT g K) (hK : K' ⊆ K) : UnifIntegrableWRT g K' := fun ε hε ↦ by
  obtain ⟨k, hk⟩ := h ε hε
  exact ⟨k, fun μ hμ ↦ hk μ (hK hμ)⟩

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- A function dominated by a uniformly integrable one is uniformly integrable. -/
theorem UnifIntegrableWRT.mono_fun {g h : X → ℝ≥0∞} {K : Set (Measure X)}
    (hg : UnifIntegrableWRT g K) (hle : ∀ x, h x ≤ g x) : UnifIntegrableWRT h K := fun ε hε ↦ by
  obtain ⟨k, hk⟩ := hg ε hε
  refine ⟨k, fun μ hμ ↦ le_trans ?_ (hk μ hμ)⟩
  calc ∫⁻ x in {x | (k : ℝ≥0∞) ≤ h x}, h x ∂μ ≤ ∫⁻ x in {x | (k : ℝ≥0∞) ≤ h x}, g x ∂μ :=
        lintegral_mono fun x ↦ hle x
    _ ≤ ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂μ :=
        lintegral_mono_set fun x hx ↦ le_trans hx (hle x)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- The truncation bound: `∫ g dμ ≤ ∫ min(g, k) dμ + ∫_{g ≥ k} g dμ`. -/
theorem lintegral_le_lintegral_min_add {g : X → ℝ≥0∞} (hg : Measurable g) (μ : Measure X)
    (k : ℝ≥0∞) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, min (g x) k ∂μ + ∫⁻ x in {x | k ≤ g x}, g x ∂μ := by
  have hS : MeasurableSet {x | k ≤ g x} := measurableSet_le measurable_const hg
  rw [← lintegral_indicator hS, ← lintegral_add_left (hg.min measurable_const)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : k ≤ g x
  · simp [indicator_of_mem (show x ∈ {x | k ≤ g x} from hx)]
  · rw [indicator_of_notMem (show x ∉ {x | k ≤ g x} from hx), add_zero,
      min_eq_left (not_le.1 hx).le]

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- A uniformly integrable function has uniformly bounded integrals on a family of probability
measures. -/
theorem UnifIntegrableWRT.exists_lintegral_le {g : X → ℝ≥0∞} (hgm : Measurable g)
    {K : Set (Measure X)} (hK : ∀ μ ∈ K, IsProbabilityMeasure μ) (hg : UnifIntegrableWRT g K) :
    ∃ C : ℝ≥0, ∀ μ ∈ K, ∫⁻ x, g x ∂μ ≤ C := by
  obtain ⟨k, hk⟩ := hg 1 one_pos
  refine ⟨k + 1, fun μ hμ ↦ ?_⟩
  have := hK μ hμ
  calc ∫⁻ x, g x ∂μ ≤ ∫⁻ x, min (g x) k ∂μ + ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂μ :=
        lintegral_le_lintegral_min_add hgm μ k
    _ ≤ ∫⁻ _x, (k : ℝ≥0∞) ∂μ + 1 := add_le_add (lintegral_mono fun x ↦ min_le_right _ _) (hk μ hμ)
    _ = ((k + 1 : ℝ≥0) : ℝ≥0∞) := by simp

/-- **(5.1.19)**: `K` has uniformly integrable `p`-moments (with respect to the base point `x̄`).
The book cuts the integral outside the balls `B_k(x̄)`; cutting at the levels of `d^p` is the same
family of sets. -/
def HasUnifIntegrableMoments {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (p : ℝ) (x₀ : X)
    (K : Set (Measure X)) : Prop :=
  UnifIntegrableWRT (fun x ↦ ENNReal.ofReal (dist x x₀ ^ p)) K

/-- **(5.1.22)**: `μ ∈ P_p(X)`, i.e. `∫ d(x, x̄)^p dμ < ∞` for some `x̄`. -/
def HasFiniteMoment {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (p : ℝ)
    (μ : Measure X) : Prop :=
  ∃ x₀ : X, ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p) ∂μ < ∞

/-! ### Lemma 5.1.7 -/

/-- The integral `∫ g⁺ dμ − ∫ g⁻ dμ ∈ [−∞, +∞]` of an extended-real function (with the convention
`+∞ − (+∞) = −∞` of `EReal`, used only when neither part is finite). -/
noncomputable def erealIntegral (μ : Measure X) (g : X → EReal) : EReal :=
  ((∫⁻ x, (g x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-g x).toENNReal ∂μ : ℝ≥0∞) : EReal)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
theorem erealIntegral_coe {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun x ↦ (f x : EReal)) = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x ↦ by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (f x)))
  have h2 : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x ↦ by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs (f x)))
  rw [erealIntegral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]
  rw [← EReal.coe_ennreal_toReal h1, ← EReal.coe_ennreal_toReal h2]
  rfl

private lemma coe_liminf_le {u : ℕ → ℝ≥0∞} :
    ((atTop.liminf u : ℝ≥0∞) : EReal) = atTop.liminf (fun n ↦ (u n : EReal)) :=
  Monotone.map_liminf_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal))
    (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h) u
    continuous_coe_ennreal_ereal.continuousAt

private lemma coe_limsup_le {u : ℕ → ℝ≥0∞} :
    ((atTop.limsup u : ℝ≥0∞) : EReal) = atTop.limsup (fun n ↦ (u n : EReal)) :=
  Monotone.map_limsup_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal))
    (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h) u
    continuous_coe_ennreal_ereal.continuousAt

omit [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- The negative part of a lower semicontinuous extended-real function is upper semicontinuous. -/
theorem upperSemicontinuous_negPart {g : X → EReal} (hg : LowerSemicontinuous g) :
    UpperSemicontinuous (fun x ↦ (-g x).toENNReal) :=
  (EReal.continuous_toENNReal.comp continuous_neg).comp_lowerSemicontinuous_antitone hg
    fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- The positive part of a lower semicontinuous extended-real function is lower semicontinuous. -/
theorem lowerSemicontinuous_posPart {g : X → EReal} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ (g x).toENNReal) :=
  EReal.continuous_toENNReal.comp_lowerSemicontinuous hg fun _ _ h ↦ EReal.toENNReal_le_toENNReal h

/-- The negative parts in Lemma 5.1.7: if `μₙ → μ` narrowly and the upper semicontinuous
`h : X → [0, ∞]` is uniformly integrable w.r.t. `{μₙ}`, then `limsup ∫ h dμₙ ≤ ∫ h dμ`. -/
theorem limsup_lintegral_le_of_unifIntegrableWRT {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {h : X → ℝ≥0∞} (hh : UpperSemicontinuous h)
    (hUI : UnifIntegrableWRT h (range fun n ↦ (μs n : Measure X))) :
    atTop.limsup (fun n ↦ ∫⁻ x, h x ∂(μs n : Measure X)) ≤ ∫⁻ x, h x ∂(μ : Measure X) := by
  have hm : Measurable h := hh.measurable
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨k, hk⟩ := hUI ε (by exact_mod_cast hε)
  have hmin_usc : UpperSemicontinuous (fun x ↦ min (h x) (k : ℝ≥0∞)) :=
    hh.inf upperSemicontinuous_const
  calc atTop.limsup (fun n ↦ ∫⁻ x, h x ∂(μs n : Measure X))
      ≤ atTop.limsup (fun n ↦ ∫⁻ x, min (h x) k ∂(μs n : Measure X) + ε) := by
        refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
        refine (lintegral_le_lintegral_min_add hm _ k).trans (add_le_add le_rfl ?_)
        exact hk _ ⟨n, rfl⟩
    _ = atTop.limsup (fun n ↦ ∫⁻ x, min (h x) k ∂(μs n : Measure X)) + ε :=
        (Monotone.map_limsup_of_continuousAt (f := fun a : ℝ≥0∞ ↦ a + ε)
          (fun _ _ hab ↦ add_le_add_left hab _) _
          (continuous_id.add continuous_const).continuousAt).symm
    _ ≤ ∫⁻ x, min (h x) k ∂(μ : Measure X) + ε :=
        add_le_add (limsup_lintegral_le_of_upperSemicontinuous hμ hmin_usc
          fun x ↦ min_le_right _ _) le_rfl
    _ ≤ ∫⁻ x, h x ∂(μ : Measure X) + ε :=
        add_le_add (lintegral_mono fun x ↦ min_le_left _ _) le_rfl

/-- **Lemma 5.1.7, (5.1.23a)**, corrected. If `μₙ → μ` narrowly, `g : X → (−∞, +∞]` is lower
semicontinuous and `g⁻` is uniformly integrable w.r.t. `{μₙ}`, then
`∫ g dμ ≤ liminf ∫ g dμₙ`, and the `lim inf` is `> −∞`.

The book also asserts `∫ g dμ > −∞`; that is false in general: a lower semicontinuous `g` may
have `∫ g⁻ dμ = ∞` while `∫ g⁻ dμₙ = 0` for all `n`. It holds when `g⁻` is moreover lower
semicontinuous, e.g. for continuous `g` (see `tendsto_integral_of_unifIntegrableWRT`). -/
theorem erealIntegral_le_liminf {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {g : X → EReal} (hg : LowerSemicontinuous g)
    (hUI : UnifIntegrableWRT (fun x ↦ (-g x).toENNReal) (range fun n ↦ (μs n : Measure X))) :
    erealIntegral μ g ≤ atTop.liminf (fun n ↦ erealIntegral (μs n) g) ∧
      ⊥ < atTop.liminf (fun n ↦ erealIntegral (μs n) g) := by
  set P : Measure X → ℝ≥0∞ := fun ν ↦ ∫⁻ x, (g x).toENNReal ∂ν with hP
  set N : Measure X → ℝ≥0∞ := fun ν ↦ ∫⁻ x, (-g x).toENNReal ∂ν with hN
  have hPl : (P μ : EReal) ≤ atTop.liminf (fun n ↦ (P (μs n) : EReal)) := by
    rw [← coe_liminf_le]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_le_liminf_of_lowerSemicontinuous hμ (lowerSemicontinuous_posPart hg))
  have hNl : atTop.limsup (fun n ↦ (N (μs n) : EReal)) ≤ (N μ : EReal) := by
    rw [← coe_limsup_le]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (limsup_lintegral_le_of_unifIntegrableWRT hμ (upperSemicontinuous_negPart hg) hUI)
  have hsplit : ∀ ν, erealIntegral ν g = (P ν : EReal) + -(N ν : EReal) := fun ν ↦ sub_eq_add_neg _ _
  constructor
  · calc erealIntegral μ g = (P μ : EReal) - (N μ : EReal) := rfl
      _ ≤ atTop.liminf (fun n ↦ (P (μs n) : EReal)) - atTop.limsup (fun n ↦ (N (μs n) : EReal)) :=
          EReal.sub_le_sub hPl hNl
      _ = atTop.liminf (fun n ↦ (P (μs n) : EReal)) +
            atTop.liminf (-fun n ↦ (N (μs n) : EReal)) := by
          rw [EReal.liminf_neg, sub_eq_add_neg]
      _ ≤ atTop.liminf ((fun n ↦ (P (μs n) : EReal)) + -fun n ↦ (N (μs n) : EReal)) :=
          EReal.le_liminf_add
      _ = atTop.liminf (fun n ↦ erealIntegral (μs n) g) := by
          rfl
  · obtain ⟨C, hC⟩ := hUI.exists_lintegral_le (upperSemicontinuous_negPart hg).measurable
      (by rintro _ ⟨n, rfl⟩; infer_instance)
    refine lt_of_lt_of_le (EReal.bot_lt_coe (-(C : ℝ) - 1)) ?_
    refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    rw [hsplit]
    have hNn : (N (μs n) : EReal) ≤ (C : ℝ) := by
      have := hC _ ⟨n, rfl⟩
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 this).trans_eq
        (by rw [← EReal.coe_ennreal_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal])
    calc ((-(C : ℝ) - 1 : ℝ) : EReal) ≤ ((-(C : ℝ) : ℝ) : EReal) := by
          exact_mod_cast (by linarith : -(C : ℝ) - 1 ≤ -(C : ℝ))
      _ ≤ 0 + -(N (μs n) : EReal) := by
          rw [zero_add, EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hNn
      _ ≤ (P (μs n) : EReal) + -(N (μs n) : EReal) :=
          add_le_add (EReal.coe_ennreal_nonneg _) le_rfl

/-- **Lemma 5.1.7, (5.1.23b)**: if `μₙ → μ` narrowly, `f : X → ℝ` is continuous and `|f|` is
uniformly integrable w.r.t. `{μₙ}`, then `f` is integrable for `μ` and every `μₙ`, and
`∫ f dμₙ → ∫ f dμ`. -/
theorem tendsto_integral_of_unifIntegrableWRT {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ}
    (hf : Continuous f) (hUI : UnifIntegrableWRT (fun x ↦ ‖f x‖ₑ) (range fun n ↦ (μs n : Measure X))) :
    Integrable f (μ : Measure X) ∧ (∀ n, Integrable f (μs n : Measure X)) ∧
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hen : Continuous fun x ↦ ‖f x‖ₑ := hf.enorm
  obtain ⟨C, hC⟩ := hUI.exists_lintegral_le hen.measurable (by rintro _ ⟨n, rfl⟩; infer_instance)
  have hint_n : ∀ n, Integrable f (μs n : Measure X) := fun n ↦
    ⟨hf.aestronglyMeasurable, lt_of_le_of_lt (hC _ ⟨n, rfl⟩) ENNReal.coe_lt_top⟩
  have hint : Integrable f (μ : Measure X) := by
    refine ⟨hf.aestronglyMeasurable, lt_of_le_of_lt ?_ (ENNReal.coe_lt_top (r := C))⟩
    exact (lintegral_le_liminf_of_lowerSemicontinuous hμ hen.lowerSemicontinuous).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hC _ ⟨n, rfl⟩))
  refine ⟨hint, hint_n, ?_⟩
  -- apply (5.1.23a) to `f` and `-f`
  have hcf : Continuous fun x ↦ (f x : EReal) := continuous_coe_real_ereal.comp hf
  have hcnf : Continuous fun x ↦ ((-f x : ℝ) : EReal) := continuous_coe_real_ereal.comp hf.neg
  have h1 := (erealIntegral_le_liminf hμ hcf.lowerSemicontinuous (hUI.mono_fun fun x ↦ by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _))).1
  have h2 := (erealIntegral_le_liminf hμ hcnf.lowerSemicontinuous (hUI.mono_fun fun x ↦ by
    rw [← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _))).1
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

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- A single measure: an integrable `g` is uniformly integrable w.r.t. `{ν}`. -/
theorem exists_setLIntegral_le_of_lintegral_lt_top {g : X → ℝ≥0∞} (hg : Measurable g)
    {ν : Measure X} (hfin : ∫⁻ x, g x ∂ν < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k : ℝ≥0, ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂ν ≤ ε := by
  have hlim : Tendsto (fun k : ℕ ↦ ∫⁻ x, {x | ((k : ℝ≥0) : ℝ≥0∞) ≤ g x}.indicator g x ∂ν)
      atTop (𝓝 (∫⁻ _x, 0 ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence g
      (fun k ↦ hg.indicator (measurableSet_le measurable_const hg))
      (fun k ↦ Eventually.of_forall fun x ↦ indicator_le_self _ _ x) hfin.ne ?_
    filter_upwards [ae_lt_top hg hfin.ne] with x hx
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hx.ne
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩)
    have : ¬ (((k : ℝ≥0) : ℝ≥0∞) ≤ g x) := by
      rw [not_le]
      exact hm.trans_le (by exact_mod_cast hk)
    exact (indicator_of_notMem (s := {x | ((k : ℝ≥0) : ℝ≥0∞) ≤ g x}) this g).symm
  rw [lintegral_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_nhds hε)).exists
  refine ⟨k, ?_⟩
  rw [← lintegral_indicator (measurableSet_le measurable_const hg)]
  exact hk.le

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- The level integrals `∫_{g ≥ k} g` decrease in `k`. -/
theorem setLIntegral_le_of_le {g : X → ℝ≥0∞} {ν : Measure X} {k k' : ℝ≥0} (hk : k ≤ k') :
    ∫⁻ x in {x | (k' : ℝ≥0∞) ≤ g x}, g x ∂ν ≤ ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂ν :=
  lintegral_mono_set fun x hx ↦ show (k : ℝ≥0∞) ≤ g x from le_trans (by exact_mod_cast hk) hx

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- The identity `∫ g + k ν{g ≥ k} = ∫_{g ≥ k} g + ∫ min(g, k)` behind the proof of (5.1.24). -/
theorem lintegral_add_mul_measure_eq {g : X → ℝ≥0∞} (hg : Measurable g) (ν : Measure X)
    (k : ℝ≥0∞) :
    ∫⁻ x, g x ∂ν + k * ν {x | k ≤ g x} =
      ∫⁻ x in {x | k ≤ g x}, g x ∂ν + ∫⁻ x, min (g x) k ∂ν := by
  have hS : MeasurableSet {x | k ≤ g x} := measurableSet_le measurable_const hg
  rw [← lintegral_indicator hS, ← lintegral_indicator_const hS,
    ← lintegral_add_left hg, ← lintegral_add_left (hg.indicator hS)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : k ≤ g x
  · simp [indicator_of_mem (show x ∈ {x | k ≤ g x} from hx), min_eq_right hx, add_comm]
  · simp [indicator_of_notMem (show x ∉ {x | k ≤ g x} from hx), min_eq_left (not_le.1 hx).le]

/-- **Lemma 5.1.7, the converse (5.1.24)**: if `μₙ → μ` narrowly, `f : X → [0, ∞)` is continuous
and `μₙ`-integrable, and `limsup ∫ f dμₙ ≤ ∫ f dμ < ∞`, then `f` is uniformly integrable
w.r.t. `{μₙ}`. -/
theorem unifIntegrableWRT_of_limsup_le {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ)) {f : X → ℝ}
    (hf : Continuous f)
    (hfin : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂(μs n : Measure X) < ∞)
    (hlim : atTop.limsup (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μs n : Measure X)) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X))
    (hμfin : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X) < ∞) :
    UnifIntegrableWRT (fun x ↦ ENNReal.ofReal (f x)) (range fun n ↦ (μs n : Measure X)) := by
  set F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x) with hFdef
  have hFc : Continuous F := ENNReal.continuous_ofReal.comp hf
  have hFm : Measurable F := hFc.measurable
  intro ε hε
  -- a level for `μ`
  obtain ⟨k, hk⟩ := exists_setLIntegral_le_of_lintegral_lt_top hFm hμfin
    (ENNReal.half_pos hε.ne')
  set S : Set X := {x | (k : ℝ≥0∞) ≤ F x} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hFc
  set δ : ℝ≥0∞ := min (ε / 2 / (2 + k)) 1 with hδ
  have hδpos : 0 < δ := lt_min (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp)) one_pos
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδk : δ * (2 + k) ≤ ε / 2 :=
    (mul_le_mul_left (min_le_left _ _) _ |>.trans_eq (ENNReal.div_mul_cancel (by simp) (by simp)))
  -- three eventual estimates
  have e1 : ∀ᶠ n in atTop, ∫⁻ x, F x ∂(μs n : Measure X) < ∫⁻ x, F x ∂(μ : Measure X) + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (ENNReal.lt_add_right hμfin.ne hδpos.ne'))
  have e2 : ∀ᶠ n in atTop, (μs n : Measure X) S < (μ : Measure X) S + δ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hSc)
      (ENNReal.lt_add_right (measure_ne_top _ _) hδpos.ne'))
  have hminc : LowerSemicontinuous (fun x ↦ min (F x) (k : ℝ≥0∞)) :=
    (hFc.min continuous_const).lowerSemicontinuous
  have e3 : ∀ᶠ n in atTop, ∫⁻ x, min (F x) k ∂(μ : Measure X) <
      ∫⁻ x, min (F x) k ∂(μs n : Measure X) + δ := by
    set a := ∫⁻ x, min (F x) k ∂(μ : Measure X)
    have ha : a ≠ ∞ := ne_top_of_le_ne_top (b := ∫⁻ _x, (k : ℝ≥0∞) ∂(μ : Measure X))
      (by simp) (lintegral_mono fun x ↦ min_le_right _ _)
    rcases eq_or_ne a 0 with h0 | h0
    · exact Eventually.of_forall fun n ↦ by rw [h0]; exact lt_of_lt_of_le hδpos le_add_self
    · have := eventually_lt_of_lt_liminf (lt_of_lt_of_le (ENNReal.sub_lt_self ha h0 hδpos.ne')
        (lintegral_le_liminf_of_lowerSemicontinuous hμ hminc))
      filter_upwards [this] with n hn
      exact AddLECancellable.lt_add_of_tsub_lt_right
        (ENNReal.cancel_of_ne hδtop) hn
  -- the tail of the sequence
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and e3))
  have htail : ∀ n ≥ N, ∫⁻ x in S, F x ∂(μs n : Measure X) ≤ ε := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hN n hn
    set Mn := ∫⁻ x, min (F x) k ∂(μs n : Measure X)
    have hMn : Mn ≠ ∞ := ne_top_of_le_ne_top (b := ∫⁻ _x, (k : ℝ≥0∞) ∂(μs n : Measure X))
      (by simp) (lintegral_mono fun x ↦ min_le_right _ _)
    have hid_n := lintegral_add_mul_measure_eq hFm (μs n : Measure X) k
    have hid := lintegral_add_mul_measure_eq hFm (μ : Measure X) k
    have key : ∫⁻ x in S, F x ∂(μs n : Measure X) + Mn ≤
        ∫⁻ x in S, F x ∂(μ : Measure X) + δ * (2 + k) + Mn := by
      calc ∫⁻ x in S, F x ∂(μs n : Measure X) + Mn
          = ∫⁻ x, F x ∂(μs n : Measure X) + k * (μs n : Measure X) S := hid_n.symm
        _ ≤ (∫⁻ x, F x ∂(μ : Measure X) + δ) + k * ((μ : Measure X) S + δ) :=
            add_le_add h1.le (by gcongr)
        _ = (∫⁻ x, F x ∂(μ : Measure X) + k * (μ : Measure X) S) + δ * (1 + k) := by ring
        _ = ∫⁻ x in S, F x ∂(μ : Measure X) + ∫⁻ x, min (F x) k ∂(μ : Measure X) +
              δ * (1 + k) := by rw [hid]
        _ ≤ ∫⁻ x in S, F x ∂(μ : Measure X) + (Mn + δ) + δ * (1 + k) :=
            add_le_add (add_le_add le_rfl h3.le) le_rfl
        _ = ∫⁻ x in S, F x ∂(μ : Measure X) + δ * (2 + k) + Mn := by ring
    calc ∫⁻ x in S, F x ∂(μs n : Measure X)
        ≤ ∫⁻ x in S, F x ∂(μ : Measure X) + δ * (2 + k) :=
          (ENNReal.add_le_add_iff_right hMn).1 key
      _ ≤ ε / 2 + ε / 2 := add_le_add hk hδk
      _ = ε := ENNReal.add_halves ε
  -- the first `N` measures
  have hhead : ∀ n, ∃ kn : ℝ≥0, ∫⁻ x in {x | (kn : ℝ≥0∞) ≤ F x}, F x ∂(μs n : Measure X) ≤ ε :=
    fun n ↦ exists_setLIntegral_le_of_lintegral_lt_top hFm (hfin n) hε
  choose kn hkn using hhead
  refine ⟨k ⊔ (Finset.range N).sup kn, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · refine le_trans (setLIntegral_le_of_le ?_) (hkn n)
    exact le_sup_of_le_right (Finset.le_sup (Finset.mem_range.2 hn))
  · exact le_trans (setLIntegral_le_of_le le_sup_left) (htail n hn)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
/-- Uniform integrability on probability measures survives `g ↦ A + B g`. -/
theorem UnifIntegrableWRT.const_add_mul {g : X → ℝ≥0∞} (hgm : Measurable g)
    {K : Set (Measure X)} (hg : UnifIntegrableWRT g K) (A B : ℝ≥0) :
    UnifIntegrableWRT (fun x ↦ (A : ℝ≥0∞) + B * g x) K := by
  intro ε hε
  rcases eq_or_ne B 0 with hB | hB
  · refine ⟨A + 1, fun μ _ ↦ ?_⟩
    have : {x | ((A + 1 : ℝ≥0) : ℝ≥0∞) ≤ (A : ℝ≥0∞) + B * g x} = ∅ := by
      ext x
      simp only [hB, ENNReal.coe_zero, zero_mul, add_zero, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_le]
      exact_mod_cast lt_add_one A
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB
  have h2B0 : (2 * B : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero hB0
  have h2Bt : (2 * B : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  obtain ⟨k₀, hk₀⟩ := hg (ε / (2 * B)) (ENNReal.div_pos hε.ne' h2Bt)
  refine ⟨2 * A + 2 * B * k₀, fun μ hμ ↦ ?_⟩
  set S := {x | ((2 * A + 2 * B * k₀ : ℝ≥0) : ℝ≥0∞) ≤ (A : ℝ≥0∞) + B * g x}
  have hpt : ∀ x ∈ S, (k₀ : ℝ≥0∞) ≤ g x ∧ (A : ℝ≥0∞) + B * g x ≤ 2 * B * g x := by
    intro x hx
    have hx' : (A : ℝ≥0∞) + (A + 2 * B * k₀) ≤ A + B * g x := by
      have : ((2 * A + 2 * B * k₀ : ℝ≥0) : ℝ≥0∞) = (A : ℝ≥0∞) + (A + 2 * B * k₀) := by
        push_cast; ring
      rw [← this]; exact hx
    have h1 : (A : ℝ≥0∞) + 2 * B * k₀ ≤ B * g x :=
      (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 hx'
    have hA : (A : ℝ≥0∞) ≤ B * g x := le_trans le_self_add h1
    have hk : (B : ℝ≥0∞) * k₀ ≤ B * g x := by
      refine le_trans ?_ (le_trans le_add_self h1)
      calc (B : ℝ≥0∞) * k₀ = 1 * (B * k₀) := (one_mul _).symm
        _ ≤ 2 * (B * k₀) := by gcongr; norm_num
        _ = 2 * B * k₀ := by ring
    refine ⟨(ENNReal.mul_le_mul_iff_right hB0 ENNReal.coe_ne_top).1 hk, ?_⟩
    calc (A : ℝ≥0∞) + B * g x ≤ B * g x + B * g x := add_le_add hA le_rfl
      _ = 2 * B * g x := by ring
  calc ∫⁻ x in S, (A : ℝ≥0∞) + B * g x ∂μ ≤ ∫⁻ x in S, 2 * B * g x ∂μ :=
        setLIntegral_mono' (measurableSet_le measurable_const
          (measurable_const.add (measurable_const.mul hgm))) fun x hx ↦ (hpt x hx).2
    _ = 2 * B * ∫⁻ x in S, g x ∂μ := lintegral_const_mul _ hgm
    _ ≤ 2 * B * ∫⁻ x in {x | (k₀ : ℝ≥0∞) ≤ g x}, g x ∂μ := by
        gcongr
        exact fun x hx ↦ (hpt x hx).1
    _ ≤ 2 * B * (ε / (2 * B)) := by gcongr; exact hk₀ μ hμ
    _ = ε := ENNReal.mul_div_cancel h2B0 h2Bt

section Moments

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- `d(x, x₁)^p ≤ 2^p d(x₀, x₁)^p + 2^p d(x, x₀)^p` for `p ≥ 0`. -/
theorem dist_rpow_le (x x₀ x₁ : M) {p : ℝ} (hp : 0 ≤ p) :
    dist x x₁ ^ p ≤ 2 ^ p * dist x₀ x₁ ^ p + 2 ^ p * dist x x₀ ^ p := by
  have ha := dist_nonneg (x := x) (y := x₀)
  have hb := dist_nonneg (x := x₀) (y := x₁)
  have hl := le_max_left (dist x x₀) (dist x₀ x₁)
  have hr := le_max_right (dist x x₀) (dist x₀ x₁)
  have hmax : dist x x₁ ≤ 2 * max (dist x x₀) (dist x₀ x₁) := by
    linarith [dist_triangle x x₀ x₁]
  calc dist x x₁ ^ p ≤ (2 * max (dist x x₀) (dist x₀ x₁)) ^ p :=
        Real.rpow_le_rpow dist_nonneg hmax hp
    _ = 2 ^ p * max (dist x x₀) (dist x₀ x₁) ^ p :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (dist x₀ x₁ ^ p + dist x x₀ ^ p) := by
        gcongr
        rcases le_total (dist x x₀) (dist x₀ x₁) with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
    _ = 2 ^ p * dist x₀ x₁ ^ p + 2 ^ p * dist x x₀ ^ p := by ring

/-- (5.1.19) does not depend on the base point. -/
theorem HasUnifIntegrableMoments.of_basePoint {p : ℝ} (hp : 0 ≤ p) {x₀ : M} (x₁ : M)
    {K : Set (Measure M)} (h : HasUnifIntegrableMoments p x₀ K) :
    HasUnifIntegrableMoments p x₁ K := by
  have hm : Measurable fun x : M ↦ ENNReal.ofReal (dist x x₀ ^ p) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hp).measurable
  refine (h.const_add_mul hm ((2 : ℝ) ^ p * dist x₀ x₁ ^ p).toNNReal ((2 : ℝ) ^ p).toNNReal).mono_fun
    fun x ↦ ?_
  have h2 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) p
  show ENNReal.ofReal _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (dist_rpow_le x x₀ x₁ hp)

/-- **Lemma 5.1.7, final assertion**: if `μₙ → μ` narrowly and `p > 0`, then `{μₙ}` has uniformly
integrable `p`-moments iff for every continuous `f : X → ℝ` with `p`-growth (5.1.21) about some
point, `f` is integrable for `μ` and every `μₙ` and `∫ f dμₙ → ∫ f dμ`. -/
theorem hasUnifIntegrableMoments_iff_tendsto [HasOuterApproxClosed M] {μ : ProbabilityMeasure M}
    {μs : ℕ → ProbabilityMeasure M} (hμ : Tendsto μs atTop (𝓝 μ)) {p : ℝ} (hp : 0 < p)
    (x₀ : M) :
    HasUnifIntegrableMoments p x₀ (range fun n ↦ (μs n : Measure M)) ↔
      ∀ f : M → ℝ, Continuous f → (∃ (x₁ : M) (A B : ℝ), ∀ x, |f x| ≤ A + B * dist x x₁ ^ p) →
        Integrable f (μ : Measure M) ∧ (∀ n, Integrable f (μs n : Measure M)) ∧
          Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure M)) atTop (𝓝 (∫ x, f x ∂(μ : Measure M))) := by
  have hcont : ∀ x₁ : M, Continuous fun x : M ↦ dist x x₁ ^ p := fun x₁ ↦
    (continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hp.le
  constructor
  · rintro h f hf ⟨x₁, A, B, hAB⟩
    have h₁ := h.of_basePoint hp.le x₁
    have hm : Measurable fun x : M ↦ ENNReal.ofReal (dist x x₁ ^ p) :=
      ENNReal.measurable_ofReal.comp (hcont x₁).measurable
    refine tendsto_integral_of_unifIntegrableWRT hμ hf
      ((h₁.const_add_mul hm (|A|).toNNReal (|B|).toNNReal).mono_fun fun x ↦ ?_)
    show ‖f x‖ₑ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ * ENNReal.ofReal _
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg B),
      ← ENNReal.ofReal_add (abs_nonneg A) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hAB x).trans ?_)
    have := Real.rpow_nonneg (dist_nonneg (x := x) (y := x₁)) p
    gcongr
    · exact le_abs_self A
    · exact le_abs_self B
  · intro h
    obtain ⟨hint, hint_n, hlim⟩ := h (fun x ↦ dist x x₀ ^ p) (hcont x₀)
      ⟨x₀, 0, 1, fun x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg dist_nonneg p)]; linarith⟩
    have hnn : ∀ ν : Measure M, 0 ≤ᵐ[ν] fun x ↦ dist x x₀ ^ p := fun ν ↦
      Eventually.of_forall fun x ↦ Real.rpow_nonneg dist_nonneg p
    have hconv : ∀ ν : Measure M, Integrable (fun x ↦ dist x x₀ ^ p) ν →
        ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p) ∂ν = ENNReal.ofReal (∫ x, dist x x₀ ^ p ∂ν) :=
      fun ν hi ↦ (ofReal_integral_eq_lintegral_ofReal hi (hnn ν)).symm
    refine unifIntegrableWRT_of_limsup_le hμ (hcont x₀)
      (fun n ↦ by rw [hconv _ (hint_n n)]; exact ENNReal.ofReal_lt_top) ?_
      (by rw [hconv _ hint]; exact ENNReal.ofReal_lt_top)
    simp_rw [hconv _ (hint_n _), hconv _ hint]
    exact ((ENNReal.tendsto_ofReal hlim).limsup_eq).le

/-- The pointwise bound behind (5.1.20): if `d^p ≥ k > 0` and `p < p₁`, then
`d^p ≤ k^{-(p₁-p)/p} d^{p₁}`. -/
theorem rpow_le_rpow_neg_mul_rpow {D k p p₁ : ℝ} (hD : 0 ≤ D) (hk : 0 < k) (hp : 0 < p)
    (hpp : p < p₁) (hDk : k ≤ D ^ p) :
    D ^ p ≤ k ^ (-((p₁ - p) / p)) * D ^ p₁ := by
  have hDpos : 0 < D := by
    rcases hD.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.zero_rpow hp.ne'] at hDk; linarith
  set q := (p₁ - p) / p with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hp.le
  have hsplit : D ^ p₁ = D ^ p * (D ^ p) ^ q := by
    rw [← Real.rpow_mul hD, ← Real.rpow_add hDpos]
    congr 1; rw [hq]; field_simp; ring
  have hkq : k ^ q ≤ (D ^ p) ^ q := Real.rpow_le_rpow hk.le hDk hq0
  rw [hsplit, Real.rpow_neg hk.le, ← mul_assoc, mul_comm _ (D ^ p), mul_assoc]
  have hkq0 : 0 < k ^ q := Real.rpow_pos_of_pos hk q
  calc D ^ p = D ^ p * ((k ^ q)⁻¹ * k ^ q) := by rw [inv_mul_cancel₀ hkq0.ne', mul_one]
    _ ≤ D ^ p * ((k ^ q)⁻¹ * (D ^ p) ^ q) := by gcongr

/-- **(5.1.20)**: if `0 < p < p₁` and the `p₁`-moments of `K` are bounded, then `K` has uniformly
integrable `p`-moments. -/
theorem hasUnifIntegrableMoments_of_lintegral_le {p p₁ : ℝ} (hp : 0 < p) (hpp : p < p₁)
    (x₀ : M) {K : Set (Measure M)} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hK : ∀ μ ∈ K, ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p₁) ∂μ ≤ C) :
    HasUnifIntegrableMoments p x₀ K := by
  intro ε hε
  set q := (p₁ - p) / p with hq
  have hq0 : 0 < q := div_pos (by linarith) hp
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-q)) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-q))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hq0).comp tendsto_natCast_atTop_atTop
      simpa using ENNReal.tendsto_ofReal this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hC)
  obtain ⟨n, hn, hn1⟩ :=
    ((hlim.eventually (eventually_lt_nhds hε)).and (eventually_ge_atTop 1)).exists
  have hm₁ : Measurable fun x : M ↦ ENNReal.ofReal (dist x x₀ ^ p₁) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr (hp.le.trans hpp.le)).measurable
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  refine ⟨(n : ℝ≥0), fun μ hμ ↦ ?_⟩
  calc ∫⁻ x in {x | ((n : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (dist x x₀ ^ p)},
        ENNReal.ofReal (dist x x₀ ^ p) ∂μ
      ≤ ∫⁻ x in {x | ((n : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (dist x x₀ ^ p)},
          ENNReal.ofReal ((n : ℝ) ^ (-q)) * ENNReal.ofReal (dist x x₀ ^ p₁) ∂μ := by
        refine setLIntegral_mono_ae' ?_ (Eventually.of_forall fun x hx ↦ ?_)
        · exact measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp
            ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hp.le).measurable)
        · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hnpos.le _)]
          refine ENNReal.ofReal_le_ofReal (rpow_le_rpow_neg_mul_rpow dist_nonneg hnpos hp hpp ?_)
          have hx' : ENNReal.ofReal n ≤ ENNReal.ofReal (dist x x₀ ^ p) := by
            simpa [ENNReal.ofReal_natCast] using hx
          exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg dist_nonneg p)).1 hx'
    _ ≤ ∫⁻ x, ENNReal.ofReal ((n : ℝ) ^ (-q)) * ENNReal.ofReal (dist x x₀ ^ p₁) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((n : ℝ) ^ (-q)) * ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p₁) ∂μ :=
        lintegral_const_mul _ hm₁
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) * C := by gcongr; exact hK μ hμ
    _ ≤ ε := hn.le

/-- `P_p(X)` does not depend on the base point: (5.1.22) holds for every `x₀` once it holds for
one. -/
theorem HasFiniteMoment.lintegral_lt_top {p : ℝ} (hp : 0 ≤ p) {μ : Measure M} [IsFiniteMeasure μ] (h : HasFiniteMoment p μ)
    (x₁ : M) : ∫⁻ x, ENNReal.ofReal (dist x x₁ ^ p) ∂μ < ∞ := by
  obtain ⟨x₀, hx₀⟩ := h
  have hm : Measurable fun x : M ↦ ENNReal.ofReal (dist x x₀ ^ p) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hp).measurable
  have h2 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) p
  calc ∫⁻ x, ENNReal.ofReal (dist x x₁ ^ p) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p * dist x₀ x₁ ^ p) +
          ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (dist x x₀ ^ p) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (dist_rpow_le x x₀ x₁ hp)
    _ = ENNReal.ofReal (2 ^ p * dist x₀ x₁ ^ p) * μ univ +
          ENNReal.ofReal (2 ^ p) * ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hm]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀⟩

end Moments

end GradientFlows
