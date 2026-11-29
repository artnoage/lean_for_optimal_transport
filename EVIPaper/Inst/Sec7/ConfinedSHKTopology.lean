module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec6.ConfinedResolvent
public import EVIPaper.Sec3.Transfer
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic

/-!
# Topology and radial scaling of the confined negative-power energy

On SHK probabilities the mass cap is automatic. Compact energy sublevels give
a finite-energy minimiser from every starting probability at every positive
step. Truncations by the potential approximate finite measures in HK and
probabilities in SHK. Radial scaling controls the derivative used in the
cone-to-sphere transfer of E6 Proposition 4.1.

Proofs by antigravity. Closedness of lower measure and density bounds and canonical
integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5
open scoped ENNReal NNReal

section SHKTopologyAndJKO

variable {X : Type*} [MeasurableSpace X]

/-- `[on actual measures]` **Global lower bound `m_low = -C0 - K0 ≤ 𝓔_{q, V}(ν)` on `SHKMeasure X`.** -/
theorem confinedNegPowerEnergy_shk_ge_lower (m : Measure X) [SigmaFinite m]
    {q C0 : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) (ν : SHKMeasure X) :
    ((-C0 - (1 - q) * (2 * q) ^ (q / (1 - q)) *
        ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m : ℝ) : EReal) ≤
      confinedNegPowerEnergy m q V ν.toHKMeasure := by
  by_cases hdom : ν.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V)
  · have hV_int : Integrable V (ν.toHKMeasure.toFiniteMeasure : Measure X) :=
      (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int ν.toHKMeasure).mp hdom
    obtain ⟨_, _, _, hcoerc⟩ :=
      confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := ν.toHKMeasure) hV_int
    have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂(ν.toHKMeasure.toFiniteMeasure : Measure X) :=
      integral_nonneg fun x ↦ (hW_pos x).le
    have hmass1 : (ν.toHKMeasure.toFiniteMeasure : Measure X).real Set.univ = 1 := by
      change ((ν.toProbabilityMeasure : Measure X) Set.univ).toReal = 1
      rw [measure_univ, ENNReal.toReal_one]
    rw [hmass1, mul_one] at hcoerc
    have hcoe : ((confinedNegPowerEnergy m q V ν.toHKMeasure).toReal : EReal) =
        confinedNegPowerEnergy m q V ν.toHKMeasure :=
      EReal.coe_toReal hdom.ne (confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure)
    rw [← hcoe, EReal.coe_le_coe_iff]
    linarith
  · have htop : confinedNegPowerEnergy m q V ν.toHKMeasure = ⊤ := not_lt_top_iff.mp hdom
    rw [htop]
    exact le_top

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **`SHK` lower semicontinuity of `confinedNegPowerEnergy m q V`.** -/
theorem lowerSemicontinuous_confinedNegPowerEnergy_shk
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    LowerSemicontinuous (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) :=
  LowerSemicontinuous.comp
    (lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int)
    SHKMeasure.lipschitzWith_toHKMeasure.continuous

/-- `[on actual measures]` **Proposition 4.1(1) (Compactness of all energy sublevels in `(SHKMeasure X, SHK)`).**
Under `Tendsto V (cocompact X) atTop`, for every `c : ℝ`, the energy sublevel
`sublevel (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) c` is compact in
`(SHKMeasure X, SHK)`. -/
theorem isCompact_confinedNegPowerEnergy_sublevel_shk
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop) (c : ℝ) :
    IsCompact (sublevel (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) c) := by
  have hcomp_hk := isCompact_confinedNegPowerEnergy_capped_sublevel_hk m hq0 hq1 hV hW_pos hW_int
    hconf c 1
  have hce : Topology.IsClosedEmbedding (SHKMeasure.toHKMeasure (X := X)) :=
    ⟨SHKMeasure.isUniformEmbedding_toHKMeasure.isEmbedding, SHKMeasure.isClosed_range_toHKMeasure⟩
  have hpre : sublevel (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) c =
      SHKMeasure.toHKMeasure ⁻¹' {μ : HKMeasure X |
        confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
          ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ 1} := by
    ext ν
    change confinedNegPowerEnergy m q V ν.toHKMeasure ≤ (c : EReal) ↔
      confinedNegPowerEnergy m q V ν.toHKMeasure ≤ (c : EReal) ∧
        ((ν.toProbabilityMeasure : Measure X) Set.univ).toReal ≤ 1
    rw [measure_univ, ENNReal.toReal_one]
    exact ⟨fun h ↦ ⟨h, le_rfl⟩, fun h ↦ h.1⟩
  rw [hpre]
  exact hce.isCompact_preimage hcomp_hk

/-- `[on actual measures]` **Theorem 4.4(3) (Unconditional exact `SHK` JKO step attainment for EVERY `τ > 0`).**
For every σ-finite `m`, `0 < q < 1`, continuous confining `V` (`Tendsto V (cocompact X) atTop`),
shift `C0 : ℝ` with `V + C0 > 0` and `(V + C0)^{-(q/(1-q))} ∈ L¹(m)`, EVERY `τ > 0` (no small-step
restriction!), and EVERY `ν₀ : SHKMeasure X` (including infinite initial energy): there exists a
global `SHK` JKO minimiser `ν ∈ dom` of `mmFunctional`. -/
theorem confinedNegPowerEnergy_shk_exists_mmStep
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop) {τ : ℝ} (hτ : 0 < τ) (ν₀ : SHKMeasure X) :
    let φ : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    ∃ ν : SHKMeasure X, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ := by
  intro φ
  have hneX : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨ν₀⟩
  let x₀ : X := Classical.arbitrary X
  let δ₀ : SHKMeasure X := ⟨⟨Measure.dirac x₀, inferInstance⟩⟩
  have hV_δ : Integrable V (δ₀.toHKMeasure.toFiniteMeasure : Measure X) := by
    change Integrable V (Measure.dirac x₀)
    exact integrable_dirac (by simp)
  have hδ_dom : δ₀ ∈ dom φ :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int δ₀.toHKMeasure).mpr hV_δ
  have hδ_bot : φ δ₀ ≠ ⊥ := confinedNegPowerEnergy_ne_bot m q V δ₀.toHKMeasure
  let C : ℝ := (mmFunctional φ τ ν₀ δ₀).toReal
  have hδ_eq : mmFunctional φ τ ν₀ δ₀ = (C : EReal) := by
    dsimp only [C]
    have hlt : mmFunctional φ τ ν₀ δ₀ < ⊤ := by
      unfold mmFunctional
      rw [← EReal.coe_toReal hδ_dom.ne hδ_bot, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    have hnb : mmFunctional φ τ ν₀ δ₀ ≠ ⊥ := by
      unfold mmFunctional
      rw [← EReal.coe_toReal hδ_dom.ne hδ_bot, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    exact (EReal.coe_toReal hlt.ne hnb).symm
  let S : Set (SHKMeasure X) := sublevel φ C
  have hsub : ∀ ν : SHKMeasure X, mmFunctional φ τ ν₀ ν ≤ (C : EReal) → ν ∈ S := by
    intro ν hν
    have hnn : (0 : EReal) ≤ ((dist ν₀ ν ^ 2 / (2 * τ) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
    change φ ν ≤ (C : EReal)
    calc
      φ ν = φ ν + 0 := (add_zero _).symm
      _ ≤ φ ν + ((dist ν₀ ν ^ 2 / (2 * τ) : ℝ) : EReal) := add_le_add_right hnn _
      _ ≤ (C : EReal) := hν
  have hS_comp : IsCompact S :=
    isCompact_confinedNegPowerEnergy_sublevel_shk m hq0 hq1 hV hW_pos hW_int hconf C
  have hδS : δ₀ ∈ S := hsub δ₀ hδ_eq.le
  have hlsc := lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  have hstepLsc := lowerSemicontinuous_mmFunctional hlsc τ ν₀
  obtain ⟨ν, hνS, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨δ₀, hδS⟩ hS_comp
    (hstepLsc.lowerSemicontinuousOn S)
  refine ⟨ν, fun η ↦ ?_, lt_of_le_of_lt hνS (EReal.coe_lt_top C)⟩
  by_cases hη : mmFunctional φ τ ν₀ η ≤ (C : EReal)
  · exact hmin (hsub η hη)
  · exact (hmin hδS).trans (hδ_eq.le.trans (le_of_not_ge hη))

/-! ## Part 3: Density of Finite-Energy Domains on `HKMeasure X` and `SHKMeasure X` (`[on actual measures]`) -/

omit [CompleteSpace X] [SecondCountableTopology X] in
private theorem tendsto_measure_abs_le_compl_zero {V : X → ℝ} (hV : Continuous V)
    (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ ↦ μ ({x : X | |V x| ≤ (n : ℝ)}ᶜ)) atTop (𝓝 0) := by
  have hinter : (⋂ n : ℕ, {x : X | |V x| ≤ (n : ℝ)}ᶜ) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_not]
    exact exists_nat_ge |V x|
  have hmeas : ∀ n : ℕ, NullMeasurableSet ({x : X | |V x| ≤ (n : ℝ)}ᶜ) μ := fun n ↦
    (isClosed_le hV.abs continuous_const).measurableSet.compl.nullMeasurableSet
  have hanti : Antitone fun n : ℕ ↦ ({x : X | |V x| ≤ (n : ℝ)}ᶜ : Set X) := fun i j hij x hx hle ↦ by
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact hx (show |V x| ≤ (j : ℝ) from le_trans hle hij')
  have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  rwa [hinter, measure_empty] at h

/-- `[on actual measures]` **Density of `dom (confinedNegPowerEnergy m q V)` in `(HKMeasure X, HK)`.**
Proved by truncating any `μ : HKMeasure X` to `{x | |V x| ≤ n}` (no `ProperSpace` required). -/
theorem dense_dom_confinedNegPowerEnergy_hk
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    Dense (dom (confinedNegPowerEnergy m q V)) := by
  rw [Metric.dense_iff]
  intro μ ε hε
  let s : ℕ → Set X := fun n ↦ {x : X | |V x| ≤ (n : ℝ)}
  have hs_meas (n : ℕ) : MeasurableSet (s n) := (isClosed_le hV.abs continuous_const).measurableSet
  have ht := tendsto_measure_abs_le_compl_zero hV (μ.toFiniteMeasure : Measure X)
  have htoReal : Tendsto (fun n : ℕ ↦ ((μ.toFiniteMeasure : Measure X) (s n)ᶜ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨n, hn⟩ := (htoReal.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  let ν : HKMeasure X := ⟨μ.toFiniteMeasure.restrict (s n)⟩
  have hdist_sq : dist μ ν ^ 2 ≤ ((μ.toFiniteMeasure : Measure X) (s n)ᶜ).toReal := by
    rw [HKMeasure.dist_eq_hkDistance]
    exact hkDistance_restrict_sq_le μ (hs_meas n)
  have hdist : dist μ ν < ε := by
    have hsq : dist μ ν ^ 2 < ε ^ 2 := lt_of_le_of_lt hdist_sq hn
    nlinarith [dist_nonneg (x := μ) (y := ν)]
  have hV_int : Integrable V (ν.toFiniteMeasure : Measure X) := by
    change Integrable V ((μ.toFiniteMeasure : Measure X).restrict (s n))
    refine (integrable_const (n : ℝ)).mono' hV.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hs_meas n)] with x hx
    simpa [Real.norm_eq_abs, s] using hx
  have hdom : ν ∈ dom (confinedNegPowerEnergy m q V) :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int ν).mpr hV_int
  exact ⟨ν, by simpa [Metric.mem_ball, dist_comm] using hdist, hdom⟩

/-- `[on actual measures]` **Density of `dom (𝓔_{q, V})` in `(SHKMeasure X, SHK)`.**
Proved by normalized truncation to `{x | |V x| ≤ n}` via `Sec2.prelim_eq_truncSHK`
(no `ProperSpace` required). -/
theorem dense_dom_confinedNegPowerEnergy_shk
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    Dense (dom (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure)) := by
  rw [Metric.dense_iff]
  intro ν ε hε
  let s : ℕ → Set X := fun n ↦ {x : X | |V x| ≤ (n : ℝ)}
  have hs_meas (n : ℕ) : MeasurableSet (s n) := (isClosed_le hV.abs continuous_const).measurableSet
  have ht := tendsto_measure_abs_le_compl_zero hV (ν.toProbabilityMeasure : Measure X)
  have htoReal : Tendsto (fun n : ℕ ↦ ((ν.toProbabilityMeasure : Measure X) (s n)ᶜ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hlt1 : ∀ᶠ n : ℕ in atTop, (ν.toProbabilityMeasure : Measure X) (s n)ᶜ < 1 :=
    ht.eventually (gt_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((ν.toProbabilityMeasure : Measure X) (s n)ᶜ).toReal < (ε / (Real.pi / 2)) ^ 2 :=
    htoReal.eventually (gt_mem_nhds (sq_pos_of_pos (div_pos hε (by positivity))))
  obtain ⟨n, htail, hsq⟩ := (hlt1.and hsmall).exists
  let η : SHKMeasure X := ν.normalizedRestrict (hs_meas n) htail
  have htrunc := Sec2.prelim_eq_truncSHK ν (hs_meas n) htail
  have hdist : dist ν η < ε := by
    have hsqrt : Real.sqrt (((ν.toProbabilityMeasure : Measure X) (s n)ᶜ).toReal) <
        ε / (Real.pi / 2) := by
      have hpos : 0 ≤ ε / (Real.pi / 2) := div_nonneg hε.le (by positivity)
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hsq
    have hmul := mul_lt_mul_of_pos_left hsqrt (by positivity : (0 : ℝ) < Real.pi / 2)
    rw [mul_div_cancel₀ _ (by positivity : (Real.pi / 2 : ℝ) ≠ 0)] at hmul
    exact lt_of_le_of_lt (htrunc.1.trans htrunc.2) hmul
  have hV_int : Integrable V (η.toHKMeasure.toFiniteMeasure : Measure X) := by
    have hη_eq : (η.toHKMeasure.toFiniteMeasure : Measure X) =
        (((ν.toProbabilityMeasure (s n))⁻¹ : ℝ≥0) : ℝ≥0∞) •
          ((ν.toProbabilityMeasure : Measure X).restrict (s n)) := by
      have h := congrArg FiniteMeasure.toMeasure (ν.normalizedRestrict_toFiniteMeasure (hs_meas n) htail)
      simpa [η, SHKMeasure.toHKMeasure, FiniteMeasure.toMeasure_smul] using h
    rw [hη_eq]
    refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
    refine (integrable_const (n : ℝ)).mono' hV.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hs_meas n)] with x hx
    simpa [Real.norm_eq_abs, s] using hx
  have hdom : η ∈ dom (fun ζ : SHKMeasure X ↦ confinedNegPowerEnergy m q V ζ.toHKMeasure) :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int η.toHKMeasure).mpr hV_int
  exact ⟨η, by simpa [Metric.mem_ball, dist_comm] using hdist, hdom⟩

/-! ## Part 4: Exact Radial Scaling, Radial Derivative, and Canonical `Sec8.SL` (`[on actual measures]`) -/

omit [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [MetricSpace X] in
private theorem measureDensity_smul_ae (m : Measure X) [SigmaFinite m] (μ : HKMeasure X)
    (a : ℝ≥0) :
    measureDensity (⟨a • μ.toFiniteMeasure⟩ : HKMeasure X) m =ᵐ[m]
      fun x ↦ (a : ℝ) * measureDensity μ m x := by
  filter_upwards [Measure.rnDeriv_smul_left (μ.toFiniteMeasure : Measure X) m a] with x hx
  simpa only [measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx

/-- `[on actual measures]` **Exact radial scaling of `confinedNegPowerEnergy m q V` on `HKMeasure X`.**
For every `r > 0` and every `μ ∈ dom (confinedNegPowerEnergy m q V)`,
`confinedNegPowerEnergy m q V (HKMeasure.hkSpace.scale r μ) = ((r ^ 2 * ∫ V dμ - r ^ (2 * q) * ∫ ρ^q dm : ℝ) : EReal)`. -/
theorem confinedNegPowerEnergy_scale (m : Measure X) [SigmaFinite m]
    {q C0 : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {μ : HKMeasure X} (hμ : μ ∈ dom (confinedNegPowerEnergy m q V)) {r : ℝ} (hr : 0 < r) :
    confinedNegPowerEnergy m q V (HKMeasure.hkSpace.scale r μ) =
      ((r ^ 2 * ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) -
        r ^ (2 * q) * ∫ x, measureDensity μ m x ^ q ∂m : ℝ) : EReal) := by
  have hV_int : Integrable V (μ.toFiniteMeasure : Measure X) :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int μ).mp hμ
  obtain ⟨hρ_int, _, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := μ) hV_int
  let a : ℝ≥0 := (r ^ 2).toNNReal
  have ha_coe : (a : ℝ) = r ^ 2 := Real.coe_toNNReal _ (sq_nonneg r)
  have hscale_meas : ((HKMeasure.hkSpace.scale r μ).toFiniteMeasure : Measure X) =
      (a : ℝ≥0∞) • (μ.toFiniteMeasure : Measure X) := rfl
  have hV_scale : Integrable V ((HKMeasure.hkSpace.scale r μ).toFiniteMeasure : Measure X) := by
    rw [hscale_meas]
    exact hV_int.smul_measure ENNReal.coe_ne_top
  have hV_eq : ∫ x, V x ∂((HKMeasure.hkSpace.scale r μ).toFiniteMeasure : Measure X) =
      r ^ 2 * ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) := by
    rw [hscale_meas, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal, ha_coe]
  have hdens_ae := measureDensity_smul_ae m μ a
  have hpow_ae :
      (fun x ↦ measureDensity (HKMeasure.hkSpace.scale r μ) m x ^ q) =ᵐ[m]
        fun x ↦ r ^ (2 * q) * measureDensity μ m x ^ q := by
    filter_upwards [hdens_ae] with x hx
    change measureDensity (⟨a • μ.toFiniteMeasure⟩ : HKMeasure X) m x ^ q = _
    rw [hx, ha_coe, Real.mul_rpow (sq_nonneg r) (measureDensity_nonneg μ m x),
      ← Real.rpow_two r, ← Real.rpow_mul hr.le]
  have hρ_scale : Integrable (fun x ↦ measureDensity (HKMeasure.hkSpace.scale r μ) m x ^ q) m :=
    (hρ_int.const_mul (r ^ (2 * q))).congr hpow_ae.symm
  have hρ_eq : ∫ x, measureDensity (HKMeasure.hkSpace.scale r μ) m x ^ q ∂m =
      r ^ (2 * q) * ∫ x, measureDensity μ m x ^ q ∂m := by
    rw [integral_congr_ae hpow_ae, integral_const_mul]
  unfold confinedNegPowerEnergy
  rw [ite_eq_left ⟨hV_scale, hρ_scale⟩, hV_eq, hρ_eq]

/-- `[on actual measures]` **Upper bound `D_r 𝓔_{q, V}(μ) ≤ 2 ∫ V dμ` on the right radial derivative.** -/
theorem confinedNegPowerEnergy_rightDerivAtOne_le (m : Measure X) [SigmaFinite m]
    {q C0 : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {μ : HKMeasure X} (hμ : μ ∈ dom (confinedNegPowerEnergy m q V)) :
    rightDerivAtOne (fun r : ℝ ↦ confinedNegPowerEnergy m q V (HKMeasure.hkSpace.scale r μ)) ≤
      ((2 * ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) : ℝ) : EReal) := by
  let I_V : ℝ := ∫ x, V x ∂(μ.toFiniteMeasure : Measure X)
  let I_q : ℝ := ∫ x, measureDensity μ m x ^ q ∂m
  have hIq_nn : 0 ≤ I_q := integral_nonneg fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q
  have h1 : confinedNegPowerEnergy m q V (HKMeasure.hkSpace.scale 1 μ) = ((I_V - I_q : ℝ) : EReal) := by
    have h := confinedNegPowerEnergy_scale m hq0 hq1 hW_pos hW_int hμ one_pos
    simpa [I_V, I_q] using h
  refine rightDerivAtOne_le_of_tendsto (a := I_V - I_q) (c := fun h ↦ (2 + h) * I_V) h1 ?_ ?_
  · intro h hh
    rw [confinedNegPowerEnergy_scale m hq0 hq1 hW_pos hW_int hμ (by linarith : 0 < 1 + h),
      EReal.coe_le_coe_iff]
    have hpow : (1 : ℝ) ≤ (1 + h) ^ (2 * q) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hq_le : I_q ≤ (1 + h) ^ (2 * q) * I_q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hIq_nn
    dsimp only [I_V, I_q] at hq_le ⊢
    nlinarith
  · have hlim : Tendsto (fun h : ℝ ↦ (2 + h) * I_V) (𝓝[>] 0) (𝓝 ((2 + 0) * I_V)) :=
      ((tendsto_const_nhds.add (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)).mul_const I_V)
    simpa using hlim

/-- A fixed lower measure bound is closed under SHK convergence. -/
theorem shk_isClosed_measure_lowerBound (lower : Measure X) :
    IsClosed {ν : SHKMeasure X | lower ≤ (ν.toProbabilityMeasure : Measure X)} := by
  apply IsSeqClosed.isClosed
  intro u ν hu hlim
  let : IsFiniteMeasure lower :=
    isFiniteMeasure_of_le ((u 0).toProbabilityMeasure : Measure X) (hu 0)
  have hprob := (SHKMeasure.continuous_toProbabilityMeasure.tendsto ν).comp hlim
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top lower s)]
  refine iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦ ?_
  have hcomp : lower K ≤ limsup (fun n ↦ ((u n).toProbabilityMeasure : Measure X) K) atTop :=
    le_limsup_of_frequently_le' (Eventually.of_forall (fun n ↦ (hu n : lower ≤ _) K)).frequently
  exact hcomp.trans ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprob hK).trans
    (measure_mono hKs))

/-- A spatial lower bound for the density of the absolutely continuous part is SHK-closed.
The probability itself may have a singular part. -/
theorem shk_isClosed_density_lowerBound (m : Measure X) [SigmaFinite m] {f : X → ℝ}
    (hf : Measurable f) :
    IsClosed {ν : SHKMeasure X | ∀ᵐ x ∂m, f x ≤ measureDensity ν.toHKMeasure m x} := by
  let w := fun x ↦ ENNReal.ofReal (f x)
  have hw : Measurable w := hf.ennreal_ofReal
  convert shk_isClosed_measure_lowerBound (m.withDensity w) using 1
  ext ν
  change (∀ᵐ x ∂m, f x ≤ measureDensity ν.toHKMeasure m x) ↔
    m.withDensity w ≤ (ν.toProbabilityMeasure : Measure X)
  let μ := (ν.toProbabilityMeasure : Measure X)
  constructor
  · intro h
    refine (withDensity_mono ?_).trans (Measure.withDensity_rnDeriv_le μ m)
    filter_upwards [h] with x hx
    exact (ENNReal.ofReal_le_ofReal hx).trans (ENNReal.ofReal_toReal_le)
  · intro h
    have : IsFiniteMeasure (m.withDensity w) := isFiniteMeasure_of_le μ h
    have hsum : μ - m.withDensity w + m.withDensity w = μ := Measure.sub_add_cancel_of_le h
    have hadd := Measure.rnDeriv_add (μ - m.withDensity w) (m.withDensity w) m
    rw [hsum] at hadd
    filter_upwards [hadd, Measure.rnDeriv_withDensity m hw, Measure.rnDeriv_lt_top μ m]
      with x hsumx hweight hfinite
    have hle : w x ≤ μ.rnDeriv m x := by
      rw [hsumx]
      change w x ≤ (μ - m.withDensity w).rnDeriv m x + (m.withDensity w).rnDeriv m x
      rw [hweight]
      exact le_add_self
    by_cases hfx : 0 ≤ f x
    · change f x ≤ (μ.rnDeriv m x).toReal
      simpa only [w, ENNReal.toReal_ofReal hfx] using ENNReal.toReal_mono hfinite.ne hle
    · exact (le_of_not_ge hfx).trans (measureDensity_nonneg _ _ _)

end SHKTopologyAndJKO

end EVIPaper.E6
