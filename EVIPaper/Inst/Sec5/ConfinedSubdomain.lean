module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Found.R.SubdomainEnergy
public import EVIPaper.Sec2.MeasureGeometry
import Mathlib.Tactic

/-!
# Confined energies on HK measures of closed subdomains

Extension by zero preserves the confined negative-power energy. The EVI on
the subdomain corresponds to the ambient EVI with finite-energy observers
supported in that subdomain. The local cone Hessian bound gives strong HK
convexity on every closed ball in E6 Lemma 3.1.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4
open scoped ENNReal NNReal

/-- The ambient Young-bound constant also controls its value on every
measurable subdomain with the pulled-back reference measure. -/
theorem confinedWeight_subdomain_bound {X : Type*} [MeasurableSpace X] (m : Measure X)
    {B : Set X} (hB : MeasurableSet B) {q C₀ : ℝ} {V : X → ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hW : ∀ x, 0 < V x + C₀)
    (hint : Integrable (fun x ↦ (V x + C₀) ^ (-(q / (1 - q)))) m) :
    (1 - q) * (2*q) ^ (q/(1-q)) *
        (∫ x : B, (V x + C₀) ^ (-(q / (1-q))) ∂m.comap Subtype.val) ≤
      (1 - q) * (2*q) ^ (q/(1-q)) * ∫ x, (V x + C₀) ^ (-(q / (1-q))) ∂m := by
  have hpos := sub_pos.mpr hq₁
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [integral_subtype_comap hB (fun x ↦ (V x + C₀) ^ (-(q / (1-q))))]
  exact setIntegral_le_integral hint (Eventually.of_forall fun x ↦ rpow_nonneg (hW x).le _)

section ExtendEquality

variable {X : Type*} [MeasurableSpace X]

/-- `[on actual measures]` **Exact equality of `potentialEnergy` under extension by zero `HKMeasure.extend`.**
For any measurable subset `s ⊆ X`, potential `V : X → ℝ`, and `μ : HKMeasure s`,
`potentialEnergy V μ.extend = potentialEnergy (V ∘ Subtype.val) μ`. -/
theorem potentialEnergy_extend {s : Set X} (hs : MeasurableSet s) (V : X → ℝ) (μ : HKMeasure s) :
    potentialEnergy V μ.extend = potentialEnergy (V ∘ (Subtype.val : s → X)) μ := by
  have hemb : MeasurableEmbedding (Subtype.val : s → X) := MeasurableEmbedding.subtype_coe hs
  have hint_iff : Integrable V (μ.extend.toFiniteMeasure : Measure X) ↔
      Integrable (V ∘ (Subtype.val : s → X)) (μ.toFiniteMeasure : Measure s) :=
    hemb.integrable_map_iff
  have hint_eq : ∫ x, V x ∂(μ.extend.toFiniteMeasure : Measure X) =
      ∫ x : s, V x ∂(μ.toFiniteMeasure : Measure s) :=
    hemb.integral_map (g := V)
  unfold potentialEnergy
  by_cases h : Integrable V (μ.extend.toFiniteMeasure : Measure X)
  · rw [ite_eq_left h, ite_eq_left (hint_iff.mp h), hint_eq]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hint_iff.mpr h'))]

/-- `[on actual measures]` **Integrability equivalence and integral equality for `ρ^q` (`q > 0`)
under extension by zero `HKMeasure.extend`.** -/
theorem integrable_measureDensity_rpow_extend_iff (m : Measure X) [SigmaFinite m]
    {s : Set X} (hs : MeasurableSet s) [SigmaFinite (m.comap (Subtype.val : s → X))]
    {q : ℝ} (hq0 : 0 < q) (μ : HKMeasure s) :
    (Integrable (fun x ↦ measureDensity μ.extend m x ^ q) m ↔
      Integrable (fun x : s ↦ measureDensity μ (m.comap Subtype.val) x ^ q)
        (m.comap Subtype.val)) ∧
      ∫ x, measureDensity μ.extend m x ^ q ∂m =
        ∫ x : s, measureDensity μ (m.comap Subtype.val) x ^ q ∂(m.comap Subtype.val) := by
  let m_s : Measure s := m.comap (Subtype.val : s → X)
  have hlint :
      ∫⁻ x, ENNReal.ofReal (measureDensity μ.extend m x ^ q) ∂m =
        ∫⁻ x : s, ENNReal.ofReal (measureDensity μ m_s x ^ q) ∂m_s :=
    lintegral_measureDensity_extend m hs μ (fun c ↦ ENNReal.ofReal (c ^ q))
      (by simp [Real.zero_rpow hq0.ne'])
  have hmeas_ext : AEStronglyMeasurable (fun x ↦ measureDensity μ.extend m x ^ q) m :=
    ((measureDensity_measurable μ.extend m).pow_const q).aestronglyMeasurable
  have hmeas_sub : AEStronglyMeasurable (fun x : s ↦ measureDensity μ m_s x ^ q) m_s :=
    ((measureDensity_measurable μ m_s).pow_const q).aestronglyMeasurable
  have hnn_ext : ∀ x : X, 0 ≤ measureDensity μ.extend m x ^ q := fun x ↦
    Real.rpow_nonneg (measureDensity_nonneg μ.extend m x) q
  have hnn_sub : ∀ x : s, 0 ≤ measureDensity μ m_s x ^ q := fun x ↦
    Real.rpow_nonneg (measureDensity_nonneg μ m_s x) q
  have hint_iff :
      Integrable (fun x ↦ measureDensity μ.extend m x ^ q) m ↔
        Integrable (fun x : s ↦ measureDensity μ m_s x ^ q) m_s := by
    constructor
    · intro h
      refine ⟨hmeas_sub, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_sub)).mpr ?_⟩
      rw [← hlint]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_ext)).mp h.hasFiniteIntegral
    · intro h
      refine ⟨hmeas_ext, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_ext)).mpr ?_⟩
      rw [hlint]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_sub)).mp h.hasFiniteIntegral
  have hint_eq :
      ∫ x, measureDensity μ.extend m x ^ q ∂m =
        ∫ x : s, measureDensity μ m_s x ^ q ∂m_s := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_ext) hmeas_ext,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_sub) hmeas_sub, hlint]
  exact ⟨hint_iff, hint_eq⟩

/-- `[on actual measures]` **Exact equality of `confinedNegPowerEnergy` under extension by zero `HKMeasure.extend`.**
For any σ-finite reference `m`, measurable subset `s ⊆ X`, `0 < q`, potential `V : X → ℝ`, and
`μ : HKMeasure s`,
`confinedNegPowerEnergy m q V μ.extend = confinedNegPowerEnergy (m.comap Subtype.val) q (V ∘ Subtype.val) μ`. -/
theorem confinedNegPowerEnergy_extend (m : Measure X) [SigmaFinite m]
    {s : Set X} (hs : MeasurableSet s) [SigmaFinite (m.comap (Subtype.val : s → X))]
    {q : ℝ} (hq0 : 0 < q) (V : X → ℝ) (μ : HKMeasure s) :
    confinedNegPowerEnergy m q V μ.extend =
      confinedNegPowerEnergy (m.comap (Subtype.val : s → X)) q (V ∘ (Subtype.val : s → X)) μ := by
  have hemb : MeasurableEmbedding (Subtype.val : s → X) := MeasurableEmbedding.subtype_coe hs
  have hV_iff : Integrable V (μ.extend.toFiniteMeasure : Measure X) ↔
      Integrable (V ∘ (Subtype.val : s → X)) (μ.toFiniteMeasure : Measure s) :=
    hemb.integrable_map_iff
  have hV_eq : ∫ x, V x ∂(μ.extend.toFiniteMeasure : Measure X) =
      ∫ x : s, V x ∂(μ.toFiniteMeasure : Measure s) :=
    hemb.integral_map (g := V)
  obtain ⟨hρ_iff, hρ_eq⟩ := integrable_measureDensity_rpow_extend_iff m hs hq0 μ
  have hdom_iff :
      (Integrable V (μ.extend.toFiniteMeasure : Measure X) ∧
          Integrable (fun x ↦ measureDensity μ.extend m x ^ q) m) ↔
        (Integrable (V ∘ (Subtype.val : s → X)) (μ.toFiniteMeasure : Measure s) ∧
          Integrable (fun x : s ↦ measureDensity μ (m.comap Subtype.val) x ^ q)
            (m.comap Subtype.val)) :=
    and_congr hV_iff hρ_iff
  unfold confinedNegPowerEnergy
  by_cases h : Integrable V (μ.extend.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ.extend m x ^ q) m
  · rw [ite_eq_left h, ite_eq_left (hdom_iff.mp h), hV_eq, hρ_eq]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hdom_iff.mpr h'))]

end ExtendEquality

/-! ## Part 2: Isometry Pullback of Geodesic Convexity and EVI to Native `HKMeasure s` -/

private theorem isGeodesic_comp_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {i : A → B} (hi : Isometry i) {γ : ℝ → A} (hγ : IsGeodesic γ) :
    IsGeodesic (i ∘ γ) :=
  ⟨fun s hs t ht ↦ by
    simp only [Function.comp_apply, hi.dist_eq]
    exact hγ.dist_eq s hs t ht⟩

private theorem stronglyGeodesicallyConvex_comp_isometry {A B : Type*}
    [MetricSpace A] [MetricSpace B] {i : A → B} (hi : Isometry i)
    {φ : B → EReal} {lam : ℝ} (hφ : StronglyGeodesicallyConvex φ lam) :
    StronglyGeodesicallyConvex (φ ∘ i) lam := by
  rw [prelim_rem_convexity_i_endpoint_iff] at hφ ⊢
  intro γ hγ h0 h1 t ht
  have h := hφ (i ∘ γ) (isGeodesic_comp_isometry hi hγ) h0 h1 t ht
  simpa only [Function.comp_apply, hi.dist_eq] using h

section ClosedSubdomainTransfer

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **Global-to-closed-subdomain transfer of strong `HK` geodesic convexity.**
For ANY closed subset `s ⊆ X` (not necessarily convex), if `confinedNegPowerEnergy m q V` is
`StronglyGeodesicallyConvex` with constant `lam` on ambient `HKMeasure X`, then
`confinedNegPowerEnergy (m.comap Subtype.val) q (V ∘ Subtype.val)` is `StronglyGeodesicallyConvex`
with the same constant `lam` on the native space `HKMeasure s`. -/
theorem confinedNegPowerEnergy_stronglyGeodesicallyConvex_of_extend
    (m : Measure X) [SigmaFinite m] {s : Set X} (hs : IsClosed s)
    {q lam : ℝ} (hq0 : 0 < q) {V : X → ℝ}
    (hconv : StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) lam) :
    letI := hs.completeSpace_coe
    letI := sigmaFinite_subdomainReference hs.measurableSet m
    StronglyGeodesicallyConvex
      (confinedNegPowerEnergy (m.comap (Subtype.val : s → X)) q (V ∘ (Subtype.val : s → X))) lam := by
  let _ := hs.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hs.measurableSet m
  have heq :
      confinedNegPowerEnergy (m.comap (Subtype.val : s → X)) q (V ∘ (Subtype.val : s → X)) =
        (confinedNegPowerEnergy m q V) ∘ (HKMeasure.extend (s := s)) := by
    funext μ
    exact (confinedNegPowerEnergy_extend m hs.measurableSet hq0 V μ).symm
  rw [heq]
  exact stronglyGeodesicallyConvex_comp_isometry (HKMeasure.isometry_extend hs.measurableSet) hconv

/-- `[on actual measures]` **EVI equivalence under extension by zero for `confinedNegPowerEnergy`.**
Intrinsic `IsEVISolution` of `confinedNegPowerEnergy (m.comap Subtype.val) q (V ∘ Subtype.val)`
on `HKMeasure s` is equivalent to ambient `IsEVISolutionOn` of `confinedNegPowerEnergy m q V`
observed against all finite-energy ambient measures carried by `s` (direct analogue of
`Sec2.prelim_normalise_hk_evi` for §3.2 exhaustion). -/
theorem confinedNegPowerEnergy_extend_evi_iff
    (m : Measure X) [SigmaFinite m] {s : Set X} (hs : IsClosed s)
    {q lam : ℝ} (hq0 : 0 < q) (V : X → ℝ)
    (u : ℝ → HKMeasure s) :
    letI := hs.completeSpace_coe
    letI := sigmaFinite_subdomainReference hs.measurableSet m
    let φ := confinedNegPowerEnergy m q V
    let ψ := confinedNegPowerEnergy (m.comap (Subtype.val : s → X)) q (V ∘ (Subtype.val : s → X))
    IsEVISolution ψ lam u ↔
      IsEVISolutionOn φ lam
        ({μ : HKMeasure X | (μ.toFiniteMeasure : Measure X) sᶜ = 0} ∩ dom φ)
        (HKMeasure.extend ∘ u) := by
  let _ := hs.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hs.measurableSet m
  intro φ ψ
  have heq : ψ = φ ∘ (HKMeasure.extend (s := s)) := by
    funext μ
    exact (confinedNegPowerEnergy_extend m hs.measurableSet hq0 V μ).symm
  rw [heq, ← HKMeasure.range_extend hs.measurableSet]
  exact isEVISolution_isometry_iff (HKMeasure.isometry_extend hs.measurableSet) φ lam u

end ClosedSubdomainTransfer

/-! ## Part 3: Local Closed-Convex-Subdomain and Closed-Ball Lemma 3.1(2)–(3) on Native `HKMeasure S` -/

section ClosedConvexAndBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem ae_mem_of_extend {S : Set E} (hS : MeasurableSet S) (μ : HKMeasure S) :
    ∀ᵐ y ∂(μ.extend.toFiniteMeasure : Measure E), y ∈ S := by
  rw [ae_iff]
  have hmem : μ.extend ∈ range (HKMeasure.extend (s := S)) := ⟨μ, rfl⟩
  rw [HKMeasure.range_extend hS] at hmem
  exact hmem

/-- `[on actual measures]` **Lemma 3.1(2) on native `HKMeasure S` for any closed convex `S ⊆ U`.**
Requires `V` to be `C²` only on an open `U ⊇ S` with `ConeHessianLowerBound S V lam`; no global
condition on `V` outside `U`. Covers every closed ball `S = Metric.closedBall x₀ R`. -/
theorem potentialEnergy_stronglyGeodesicallyConvex_closed_convex
    {S U : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hU : IsOpen U) (hSU : S ⊆ U)
    {V : E → ℝ} {lam : ℝ} (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound S V lam) :
    letI := hS_closed.completeSpace_coe
    StronglyGeodesicallyConvex (potentialEnergy (V ∘ (Subtype.val : S → E))) lam := by
  let _ := hS_closed.completeSpace_coe
  have hiso := HKMeasure.isometry_extend (X := E) hS_closed.measurableSet
  rw [prelim_rem_convexity_i_endpoint_iff]
  intro γ hγ h0 h1 t ht
  have hγ_ext : IsGeodesic (HKMeasure.extend ∘ γ) := isGeodesic_comp_isometry hiso hγ
  have heq (r : ℝ) : potentialEnergy (V ∘ (Subtype.val : S → E)) (γ r) =
      potentialEnergy V (γ r).extend :=
    (potentialEnergy_extend hS_closed.measurableSet V (γ r)).symm
  have hI0 : Integrable V ((γ 0).extend.toFiniteMeasure : Measure E) := by
    rw [← mem_dom_potentialEnergy_iff]
    change potentialEnergy V (γ 0).extend < ⊤
    rw [← heq 0]
    exact h0
  have hI1 : Integrable V ((γ 1).extend.toFiniteMeasure : Measure E) := by
    rw [← mem_dom_potentialEnergy_iff]
    change potentialEnergy V (γ 1).extend < ⊤
    rw [← heq 1]
    exact h1
  obtain ⟨hIt, hineq⟩ := potentialEnergy_endpointInequality_of_coneHessian
    hS_conv hU hSU hV hH hγ_ext
    (ae_mem_of_extend hS_closed.measurableSet (γ 0))
    (ae_mem_of_extend hS_closed.measurableSet (γ 1))
    hI0 hI1 ht
  have hval (r : ℝ) (hIr : Integrable V ((γ r).extend.toFiniteMeasure : Measure E)) :
      potentialEnergy (V ∘ (Subtype.val : S → E)) (γ r) =
        ((∫ x, V x ∂((γ r).extend.toFiniteMeasure : Measure E) : ℝ) : EReal) := by
    rw [heq r]
    unfold potentialEnergy
    exact ite_eq_left hIr
  rw [hval t hIt, hval 0 hI0, hval 1 hI1, EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
  simpa only [Function.comp_apply, hiso.dist_eq] using hineq

/-- `[on actual measures]` **Purely local Lemma 3.1(3) on native `HKMeasure S` for any closed convex
`S ⊆ U` with induced Haar reference `m.comap Subtype.val`.**
Requires `V` to be `C²` only on an open `U ⊇ S`, `ConeHessianLowerBound S V lam`, and
`(V + C0)^{-(q/(1-q))} ∈ L¹(m.comap Subtype.val)` on `S` (no global hypothesis off `U`). -/
theorem confinedNegPowerEnergy_stronglyGeodesicallyConvex_closed_convex
    (m : Measure E) [m.IsAddHaarMeasure]
    {S U : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hU : IsOpen U) (hSU : S ⊆ U)
    {q lam C0 : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound S V lam)
    (hW_pos : ∀ x : S, 0 < V x + C0)
    (hW_int : Integrable (fun x : S ↦ (V x + C0) ^ (-(q / (1 - q))))
      (m.comap (Subtype.val : S → E))) :
    letI := hS_closed.completeSpace_coe
    letI := sigmaFinite_subdomainReference hS_closed.measurableSet m
    StronglyGeodesicallyConvex
      (confinedNegPowerEnergy (m.comap (Subtype.val : S → E)) q (V ∘ (Subtype.val : S → E))) lam := by
  let _ := hS_closed.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hS_closed.measurableSet m
  let m_S : Measure S := m.comap (Subtype.val : S → E)
  let V_S : S → ℝ := V ∘ (Subtype.val : S → E)
  obtain ⟨hd, hq0, hq1, hLMS⟩ := qRange_admissible_params hr
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hiso := HKMeasure.isometry_extend (X := E) hS_closed.measurableSet
  rw [prelim_rem_convexity_i_endpoint_iff]
  intro γ hγ h0 h1 t ht
  obtain ⟨hVS0, hρS0⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m_S h0
  obtain ⟨hVS1, hρS1⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m_S h1
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [confinedNegPowerEnergy_of_dom m_S q V_S (γ 0) ⟨hVS0, hρS0⟩, confinedNegPowerEnergy_of_dom m_S q V_S (γ 1) ⟨hVS1, hρS1⟩,
      EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [confinedNegPowerEnergy_of_dom m_S q V_S (γ 0) ⟨hVS0, hρS0⟩, confinedNegPowerEnergy_of_dom m_S q V_S (γ 1) ⟨hVS1, hρS1⟩,
      EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  have hemb : MeasurableEmbedding (Subtype.val : S → E) :=
    MeasurableEmbedding.subtype_coe hS_closed.measurableSet
  have hV_ext_iff (μ : HKMeasure S) :
      Integrable V (μ.extend.toFiniteMeasure : Measure E) ↔
        Integrable V_S (μ.toFiniteMeasure : Measure S) :=
    hemb.integrable_map_iff
  have hV_ext_eq (μ : HKMeasure S) :
      ∫ x, V x ∂(μ.extend.toFiniteMeasure : Measure E) =
        ∫ x : S, V_S x ∂(μ.toFiniteMeasure : Measure S) :=
    hemb.integral_map (g := V)
  have hγ_ext : IsGeodesic (HKMeasure.extend ∘ γ) := isGeodesic_comp_isometry hiso hγ
  obtain ⟨hVt_ext, hV_ineq⟩ := potentialEnergy_endpointInequality_of_coneHessian
    hS_conv hU hSU hV hH hγ_ext
    (ae_mem_of_extend hS_closed.measurableSet (γ 0))
    (ae_mem_of_extend hS_closed.measurableSet (γ 1))
    ((hV_ext_iff (γ 0)).mpr hVS0) ((hV_ext_iff (γ 1)).mpr hVS1) ht
  have hVSt : Integrable V_S ((γ t).toFiniteMeasure : Measure S) := (hV_ext_iff (γ t)).mp hVt_ext
  obtain ⟨_, hnS0, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m_S hq0 hq1 hW_pos hW_int (μ := γ 0) hVS0
  obtain ⟨_, hnS1, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m_S hq0 hq1 hW_pos hW_int (μ := γ 1) hVS1
  obtain ⟨hρSt, hnSt, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m_S hq0 hq1 hW_pos hW_int (μ := γ t) hVSt
  have hn_ext (μ : HKMeasure S) (hnS : energyNegative (negPow q) m_S μ ≠ ⊤) :
      energyNegative (negPow q) m μ.extend ≠ ⊤ := by
    rwa [energyNegative_extend m hE.map_zero hS_closed.measurableSet μ]
  have hn0 : energyNegative (negPow q) m (γ 0).extend ≠ ⊤ := hn_ext (γ 0) hnS0
  have hn1 : energyNegative (negPow q) m (γ 1).extend ≠ ⊤ := hn_ext (γ 1) hnS1
  have hnt : energyNegative (negPow q) m (γ t).extend ≠ ⊤ := hn_ext (γ t) hnSt
  have hrel_eq (μ : HKMeasure S)
      (hρS : Integrable (fun x : S ↦ measureDensity μ m_S x ^ q) m_S)
      (hn : energyNegative (negPow q) m μ.extend ≠ ⊤) :
      relaxedEnergy (negPow q) hE m μ.extend hn =
        ((-(∫ x : S, measureDensity μ m_S x ^ q ∂m_S) : ℝ) : EReal) := by
    obtain ⟨hρ_iff, hρ_eq⟩ :=
      integrable_measureDensity_rpow_extend_iff m hS_closed.measurableSet hq0 μ
    have hρ_ext : Integrable (fun x ↦ measureDensity μ.extend m x ^ q) m := hρ_iff.mpr hρS
    rw [relaxedEnergy_negPow_of_integrable m hq0 hq1 μ.extend hρ_ext hn, hρ_eq]
  have h0_lt : relaxedEnergy (negPow q) hE m (γ 0).extend hn0 < ⊤ := by
    rw [hrel_eq (γ 0) hρS0 hn0]; exact EReal.coe_lt_top _
  have h1_lt : relaxedEnergy (negPow q) hE m (γ 1).extend hn1 < ⊤ := by
    rw [hrel_eq (γ 1) hρS1 hn1]; exact EReal.coe_lt_top _
  have hchord := relaxedEnergy_geodesic_chord m hγ_ext hE (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    hLMS ht0 ht1 hn0 hn1 hnt h0_lt h1_lt
  simp only [Function.comp_apply] at hchord
  rw [hrel_eq (γ t) hρSt hnt, hrel_eq (γ 0) hρS0 hn0, hrel_eq (γ 1) hρS1 hn1,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hchord
  rw [confinedNegPowerEnergy_of_dom m_S q V_S (γ t) ⟨hVSt, hρSt⟩, confinedNegPowerEnergy_of_dom m_S q V_S (γ 0) ⟨hVS0, hρS0⟩, confinedNegPowerEnergy_of_dom m_S q V_S (γ 1) ⟨hVS1, hρS1⟩,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
  simp only [Function.comp_apply, hiso.dist_eq, hV_ext_eq] at hV_ineq
  linarith

/-- `[on actual measures]` **Lemma 3.1(3) on EVERY closed ball `Metric.closedBall x₀ R` with NO
shift `C0` and NO integrability hypothesis.**
Because `Metric.closedBall x₀ R` is compact with finite Haar measure, any `V` that is `C²` on an
open `U ⊇ closedBall x₀ R` with `ConeHessianLowerBound (closedBall x₀ R) V lam` automatically
yields strong `HK` geodesic `lam`-convexity of `confinedNegPowerEnergy` on
`HKMeasure (Metric.closedBall x₀ R)` for every admissible `(finrank ℝ E, q) ∈ QRange`. -/
theorem confinedNegPowerEnergy_closedBall_stronglyConvex
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) (R : ℝ) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    StronglyGeodesicallyConvex
      (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E))) lam := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hV_cont_B : ContinuousOn V B := hV.continuousOn.mono hBU
  obtain ⟨b, hb⟩ := (isCompact_closedBall x₀ R).bddBelow_image hV_cont_B
  let C0 : ℝ := 1 - b
  have hW_ge1 : ∀ x : B, (1 : ℝ) ≤ V x + C0 := fun x ↦ by
    have hbx : b ≤ V x := hb ⟨x.1, x.2, rfl⟩
    dsimp only [C0]
    linarith
  have hW_pos : ∀ x : B, 0 < V x + C0 := fun x ↦ zero_lt_one.trans_le (hW_ge1 x)
  have hfin_B : IsFiniteMeasure (m.comap (Subtype.val : B → E)) := by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet]
    have himg : (Subtype.val : B → E) '' Set.univ = B := by
      ext y; simp
    rw [himg]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hW_cont_sub : Continuous (fun x : B ↦ V x + C0) :=
    (continuousOn_iff_continuous_domRestrict.mp hV_cont_B).add continuous_const
  have hW_pow_meas : AEStronglyMeasurable (fun x : B ↦ (V x + C0) ^ (-(q / (1 - q))))
      (m.comap (Subtype.val : B → E)) :=
    (hW_cont_sub.rpow_const fun x ↦ Or.inl (hW_pos x).ne').aestronglyMeasurable
  have hW_int : Integrable (fun x : B ↦ (V x + C0) ^ (-(q / (1 - q))))
      (m.comap (Subtype.val : B → E)) := by
    refine (integrable_const (1 : ℝ)).mono' hW_pow_meas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_pos x).le _)]
    calc
      (V x + C0) ^ (-(q / (1 - q))) ≤ (1 : ℝ) ^ (-(q / (1 - q))) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (hW_ge1 x) (neg_nonpos.mpr (div_nonneg hq0.le h1q.le))
      _ = 1 := Real.one_rpow _
  exact confinedNegPowerEnergy_stronglyGeodesicallyConvex_closed_convex m
    (Metric.isClosed_closedBall (x := x₀) (ε := R)) (convex_closedBall x₀ R) hU hBU hr hV hH
    hW_pos hW_int

/-- `[on actual measures]` **Concrete Lemma 3.1(3) on EVERY closed ball `Metric.closedBall x₀ R`
for `V(x) = α + β (1 + ‖x‖²)^{p/2}` (`β ≥ 0`, `p ≥ 0`, constant `2 α`).**
Covers all admissible `(finrank ℝ E, q) ∈ QRange` including both critical endpoints
`(d = 1, q = 1/3)` and `(d = 2, q = 1/2)`. -/
theorem confinedNegPowerEnergy_smoothPower_closedBall_stronglyConvex
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (x₀ : E) (R : ℝ) :
    let B : Set E := Metric.closedBall x₀ R
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    StronglyGeodesicallyConvex
      (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)))
      (2 * α) := by
  intro B V
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp hβ
  have hH_B : ConeHessianLowerBound B V (2 * α) := fun x _ v a ↦ hV_H x (mem_univ x) v a
  exact confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R isOpen_univ (subset_univ B)
    hr hV_c2.contDiffOn hH_B

end ClosedConvexAndBall

end EVIPaper.E6
