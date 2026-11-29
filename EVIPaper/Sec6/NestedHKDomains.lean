module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.HKMeasureExhaustion
public import EVIPaper.Found.R.SubdomainEnergy

/-!
# Transport between the two descriptions of a truncated Euclidean domain

The intersection of a closed domain with an ambient ball and the corresponding
norm sublevel inside the domain produce the same ambient extensions of finite measures.
This identifies the intrinsic HK metrics, energies, EVI flows and tail estimates.

Author: codex
-/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory Set Metric Sec2

/-- Flows from all truncated data imply density of the ambient energy domain.
First evolve each truncated datum for positive time, then send the truncation radius to infinity. -/
theorem Exhaustion.closure_dom_eq_univ {Z : Type*} [MetricSpace Z] {φ : Z → EReal} {lam : ℝ}
    (J : Exhaustion φ lam) : closure (dom φ) = univ := by
  apply eq_univ_of_forall
  intro x
  apply isClosed_closure.mem_of_tendsto (J.tendsto_P x)
  filter_upwards [Filter.eventually_ge_atTop J.Rmin] with R hR
  have hflow := J.flow R hR
  have hmem := J.P_mem R hR x
  apply mem_closure_of_tendsto (hflow.startsAt (J.P R x) hmem)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hdom := (hflow.solution _ hmem).mem_dom t ht
  rw [dom_restrictTo] at hdom
  exact hdom.2

/-- For closed height sublevels, concentration is equivalent to containment of the
topological support. -/
theorem hkExhaustionXR_iff_support {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {g : X → ℝ} (hg : Continuous g) {R : ℝ} {μ : HKMeasure X} :
    μ ∈ hkExhaustionXR g R ↔ μ.toFiniteMeasure.toMeasure.support ⊆ hkExhaustionSet g R :=
  ⟨Measure.support_subset_of_isClosed (isClosed_hkExhaustionSet hg R),
    fun h ↦ Filter.mem_of_superset μ.toFiniteMeasure.toMeasure.support_mem_ae h⟩

/-- Once the closed ball contains the support, restriction leaves the measure unchanged. -/
theorem hkExhaustionP_eq_self_of_mem {X : Type*} [MeasurableSpace X] {g : X → ℝ} {R : ℝ}
    {μ : HKMeasure X} (h : μ ∈ hkExhaustionXR g R) : hkExhaustionP g R μ = μ := by
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  exact Measure.restrict_eq_self_of_ae_mem h

/-- The two-ball comparison at a prescribed radius. Explicit energy and tail bounds keep
their constants and thresholds through the comparison estimate. -/
theorem Exhaustion.dist_le_of_tail_energy {Z : Type*} [MetricSpace Z] {φ : Z → EReal}
    {lam : ℝ} (J : Exhaustion φ lam) (hlsc : LowerSemicontinuous φ) {x : Z}
    {R R' T D C : ℝ} (hmin : J.Rmin ≤ R) (hR : 1 ≤ R) (hRR : R ≤ R')
    (hx : x ∈ J.XR R ∩ dom φ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hen : ∀ Q : ℝ, R ≤ Q → ∀ t ∈ Icc (0 : ℝ) T, (φ x).toReal - D ≤ (φ (J.S Q t x)).toReal)
    (htail : ∀ s ∈ Icc (0 : ℝ) T, J.tail R (J.S R' s x) ≤ C / R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (J.S R t x) (J.S R' t x) ≤
      √(compConst T lam |J.δ| J.K * (5 * C + D)) * R ^ (-(1 / 6) : ℝ) := by
  have hx' := J.mono R R' hRR hx.1
  have hS := J.flow R hmin
  have hS' := J.flow R' (hmin.trans hRR)
  have hband (Q : ℝ) (hQ : R ≤ Q) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      (φ x).toReal - D ≤ (φ (J.S Q s x)).toReal ∧
        (φ (J.S Q s x)).toReal ≤ (φ x).toReal - D + D := by
    have hQx := J.mono R Q hQ hx.1
    have hF := J.flow Q (hmin.trans hQ)
    have h := restrictedFlow_energy_mono hF (J.closed Q) J.neverBot hlsc hQx hx.2 le_rfl hs.1
    simpa only [hF.map_zero x hQx, sub_add_cancel] using And.intro (hen Q hQ s hs) h
  apply hk_comparison_rate (φ := φ) (P := J.P R) (c₀ := (φ x).toReal - D) hD hR hC J.K_nonneg
    (u := fun r ↦ J.S R r x) (v := fun r ↦ J.S R' r x) _ (hband R le_rfl) (hband R' hRR) _ _ _ _ _ ht
  · rw [hS.map_zero x hx.1, hS'.map_zero x hx']
  · exact fun _ _ hs hst _ ↦ restrictedFlow_energy_mono hS' (J.closed R') J.neverBot hlsc hx' hx.2 hs hst
  · intro s hs
    exact (J.dist_P_le hmin _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail s hs)) (abs_nonneg _))
  · intro s hs
    have hm := restrictedFlow_mem hS' hx' hx.2 hs.1
    exact (toReal_le_of_le_add_coe J.neverBot hm.2 (J.trunc_energy R hmin _ hm.2)).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (htail s hs) J.K_nonneg) _)
  · intro s r hs hsr _
    exact restrictedFlow_expEVI hS (J.closed R) J.neverBot hlsc hx.1
      (J.P_dom hmin (restrictedFlow_mem hS' hx' hx.2 hs).2) hs hsr
  · intro s r hs hsr _
    have hm := restrictedFlow_mem hS hx.1 hx.2 (hs.trans hsr.le)
    exact restrictedFlow_expEVI hS' (J.closed R') J.neverBot hlsc hx'
      ⟨J.mono R R' hRR hm.1, hm.2⟩ hs hsr

/-- The two-ball constant depends only on the horizon, convexity constant, slope bound,
initial energy and initial mass. -/
noncomputable def hkExhaustionRateConstant (T lam e E₀ M : ℝ) : ℝ :=
  √(compConst T lam 1 (max (-e) 0) *
    (5 * hkExhaustionTailConstant e T E₀ M + (|E₀| + max (-e) 0 * (hkTightK e T * M))))

/-- Concrete mass and tail constants imply the pairwise HK estimate at this radius. -/
theorem HKExhaustion.dist_le_of_mass_tail {Z : Type*} [MetricSpace Z] {H : HKSpace Z}
    {φ : Z → EReal} {lam e : ℝ} (I : HKExhaustion H φ lam e) (hlsc : LowerSemicontinuous φ)
    {x : Z} {R R' T : ℝ} (hmin : I.Rmin ≤ R) (hR : 1 ≤ R) (hRR : R ≤ R')
    (hx : x ∈ I.XR R ∩ dom φ)
    (hmass : ∀ Q : ℝ, R ≤ Q → ∀ s ∈ Icc (0 : ℝ) T, H.mass (I.S Q s x) ≤ hkTightK e T * H.mass x)
    (htail : ∀ s ∈ Icc (0 : ℝ) T,
      I.tail R (I.S R' s x) ≤ hkExhaustionTailConstant e T (φ x).toReal (H.mass x) / R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (I.S R t x) (I.S R' t x) ≤
      hkExhaustionRateConstant T lam e (φ x).toReal (H.mass x) * R ^ (-(1 / 6) : ℝ) := by
  let D := |(φ x).toReal| + max (-e) 0 * (hkTightK e T * H.mass x)
  let C := hkExhaustionTailConstant e T (φ x).toReal (H.mass x)
  have hk : 0 ≤ hkTightK e T := (Real.exp_pos _).le
  have hD : 0 ≤ D := by dsimp [D]; positivity [H.mass_nonneg x]
  have hC : 0 ≤ C := by dsimp [C, hkExhaustionTailConstant]; positivity
  have hen (Q : ℝ) (hQ : R ≤ Q) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      (φ x).toReal - D ≤ (φ (I.S Q s x)).toReal := by
    let y := I.S Q s x
    have hy := (restrictedFlow_mem (I.flow Q (hmin.trans hQ)) (I.mono R Q hQ hx.1) hx.2 hs.1).2
    have hlow := coe_le_toReal (I.energy_ge y) hy
    have he : -max (-e) 0 ≤ e := by linarith [le_max_left (-e) 0]
    have hmul := mul_le_mul_of_nonneg_right he (H.mass_nonneg y)
    have hM := mul_le_mul_of_nonneg_left (hmass Q hQ s hs) (le_max_right (-e) 0)
    change (φ x).toReal - D ≤ (φ y).toReal
    change max (-e) 0 * H.mass y ≤ _ at hM
    dsimp only [D]
    linarith [le_abs_self (φ x).toReal]
  have h := I.toExhaustion.dist_le_of_tail_energy hlsc hmin hR hRR hx hD hC hen htail ht
  change dist (I.S R t x) (I.S R' t x) ≤
    √(compConst T lam |(1 : ℝ)| (max (-e) 0) * (5 * C + D)) * R ^ (-(1 / 6) : ℝ) at h
  simpa only [abs_one, D, C, hkExhaustionRateConstant] using h

variable {V : Type*} [NormedAddCommGroup V] (Ω : Set V) (R : ℝ)

local notation "K" => (Ω ∩ closedBall (0 : V) R : Set V)
local notation "A" => hkExhaustionSet (fun z : Ω ↦ ‖(z : V)‖) R

/-- The pointwise identification between the intersection in the ambient space and the
intrinsic norm sublevel in the domain. -/
def hkNestedBaseEquiv : K ≃ A where
  toFun x := ⟨⟨x, x.2.1⟩, by
    change ‖(x : V)‖ ≤ R
    simpa only [mem_closedBall, dist_zero_right] using x.2.2⟩
  invFun x := ⟨(x.1 : V), x.1.2, by
    simpa only [mem_closedBall, dist_zero_right] using (show ‖(x.1 : V)‖ ≤ R from x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "j" => hkNestedBaseEquiv Ω R

theorem hkNestedBaseEquiv_isometry : Isometry (j : K → A) := fun _ _ ↦ rfl

variable [MeasurableSpace V] [BorelSpace V]

private theorem measurable_nested : Measurable (j : K → A) :=
  (hkNestedBaseEquiv_isometry Ω R).continuous.measurable

private theorem measurable_nested_symm : Measurable ((j).symm : A → K) :=
  (show Isometry ((j).symm : A → K) from fun _ _ ↦ rfl).continuous.measurable

/-- Push a finite measure to the nested subtype, keeping all its mass. -/
noncomputable def hkNestedMap (μ : HKMeasure K) : HKMeasure A :=
  ⟨μ.toFiniteMeasure.map j⟩

local notation "I" => hkNestedMap Ω R

theorem hkNestedMap_surjective : Function.Surjective I := by
  intro μ
  refine ⟨⟨μ.toFiniteMeasure.map (j).symm⟩, HKMeasure.equiv.injective ?_⟩
  apply FiniteMeasure.toMeasure_injective
  change ((μ.toFiniteMeasure.toMeasure.map (j).symm).map j) = μ.toFiniteMeasure.toMeasure
  rw [Measure.map_map (measurable_nested Ω R) (measurable_nested_symm Ω R)]
  simp [Function.comp_def]

/-- Extending first to the domain and then to the ambient space gives the same measure
as extending the compact intersection directly. -/
theorem hkNestedMap_extend (μ : HKMeasure K) :
    ((I μ).extend : HKMeasure Ω).extend = μ.extend := by
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change (((μ.toFiniteMeasure.toMeasure.map j).map (Subtype.val : A → Ω)).map
    (Subtype.val : Ω → V)) = μ.toFiniteMeasure.toMeasure.map Subtype.val
  rw [Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map (measurable_subtype_coe.comp measurable_subtype_coe) (measurable_nested Ω R)]
  rfl

private theorem mass_nested (μ : HKMeasure K) :
    (I μ).toFiniteMeasure.mass = μ.toFiniteMeasure.mass := by
  change (μ.toFiniteMeasure.map j) univ = μ.toFiniteMeasure univ
  rw [FiniteMeasure.map_apply _ (measurable_nested Ω R) MeasurableSet.univ, preimage_univ]

omit [MeasurableSpace V] [BorelSpace V] in
theorem hkNestedSet_isClosed : IsClosed A :=
  isClosed_hkExhaustionSet (continuous_norm.comp continuous_subtype_val) R

variable [CompleteSpace V] [SecondCountableTopology V] [hΩ : IsClosed Ω]

/-- The intrinsic HK distance is preserved by the change of subtype. -/
theorem hkNestedMap_isometry :
    let : IsClosed K := hΩ.inter isClosed_closedBall
    let : IsClosed A := hkNestedSet_isClosed Ω R
    Isometry I := by
  let : IsClosed K := hΩ.inter isClosed_closedBall
  let : IsClosed A := hkNestedSet_isClosed Ω R
  apply Isometry.of_dist_eq
  intro μ ν
  rw [← (HKMeasure.isometry_extend (hkNestedSet_isClosed Ω R).measurableSet).dist_eq,
    ← (HKMeasure.isometry_extend hΩ.measurableSet).dist_eq,
    hkNestedMap_extend, hkNestedMap_extend,
    (HKMeasure.isometry_extend (hΩ.inter isClosed_closedBall).measurableSet).dist_eq]

/-- Transport the bounds from Proposition 6.3, including the almost-everywhere support
hypothesis and the exact real mass of the outer level set of an arbitrary Lipschitz height. -/
private theorem tight_nested {φ : HKMeasure A → EReal} {e : ℝ}
    {S : ℝ → HKMeasure K → HKMeasure K} (h : HKFlowTightBounds (φ ∘ I) e S) :
    HKFlowTightBounds φ e (extendFlow I S) := by
  let : IsClosed K := hΩ.inter isClosed_closedBall
  let : IsClosed A := hkNestedSet_isClosed Ω R
  intro y hy T t ht
  obtain ⟨x, rfl⟩ := hkNestedMap_surjective Ω R y
  have hI := hkNestedMap_isometry Ω R
  have hres := h x hy T t ht
  dsimp only [Function.comp_apply] at hres ⊢
  rw [extendFlow_apply_image hI.injective, mass_nested, mass_nested]
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
  intro g hg R₀ ρ hρ hlarge hinner
  have hmeas := measurable_nested Ω R
  have hg' : LipschitzWith 1 (g ∘ j) := by
    simpa only [one_mul] using hg.comp (hkNestedBaseEquiv_isometry Ω R).lipschitzWith
  have hin : ∀ᵐ z ∂x.toFiniteMeasure.toMeasure, (g ∘ j) z ≤ R₀ := by
    exact (ae_map_iff hmeas.aemeasurable (measurableSet_le hg.continuous.measurable
      measurable_const)).mp hinner
  have hout := hres.2.2.2 (g ∘ j) hg' R₀ ρ hρ hlarge hin
  change ((S t x).toFiniteMeasure.map j).toMeasure.real {z | ρ ≤ g z} ≤ _
  rw [measureReal_def, FiniteMeasure.map_apply' _ hmeas.aemeasurable
    (measurableSet_le measurable_const hg.continuous.measurable)]
  exact hout

omit [CompleteSpace V] [SecondCountableTopology V] in
/-- The restricted energies agree after identifying the nested subtype with the ambient
intersection, using the same lower bound on the slope at zero. -/
theorem hkNestedMap_energy (m : Measure V) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ slopeZero E) (μ : HKMeasure K) :
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mK := m.comap (Subtype.val : K → V)
    let : SigmaFinite mΩ := sigmaFinite_subdomainReference hΩ.measurableSet m
    let : SigmaFinite mK := sigmaFinite_subdomainReference (hΩ.inter isClosed_closedBall).measurableSet m
    relaxedEnergy E hE mΩ (I μ).extend (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) =
      relaxedEnergy E hE mK μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) := by
  intro mΩ mK _ _
  have hamb := relaxedEnergy_extend m hE hΩ.measurableSet (I μ).extend
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  have hsmall := relaxedEnergy_extend m hE (hΩ.inter isClosed_closedBall).measurableSet μ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  exact hamb.symm.trans ((congrArg (fun z ↦ relaxedEnergy E hE m z
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m z he)) (hkNestedMap_extend Ω R μ)).trans hsmall)

/-- A compact flow on the ambient intersection yields an EVI flow with all the same
height bounds on the exhaustion region viewed inside the original domain. -/
theorem hk_nested_flow_of_compact (m : Measure V) [SigmaFinite m] {E : ℝ → ℝ}
    (hE : IsEnergyDensity E) {e lam : ℝ} (he : (e : EReal) ≤ slopeZero E) :
    let : IsClosed K := hΩ.inter isClosed_closedBall
    let : IsClosed A := hkNestedSet_isClosed Ω R
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mK := m.comap (Subtype.val : K → V)
    let : SigmaFinite mΩ := sigmaFinite_subdomainReference hΩ.measurableSet m
    let : SigmaFinite mK := sigmaFinite_subdomainReference (hΩ.inter isClosed_closedBall).measurableSet m
    let φ := fun z : HKMeasure K ↦ relaxedEnergy E hE mK z
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
    let ψ := (fun z : HKMeasure Ω ↦ relaxedEnergy E hE mΩ z
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)) ∘ HKMeasure.extend (s := A)
    (∃ S, IsEVIFlow φ lam univ S ∧ HKFlowTightBounds φ e S) →
      ∃ F, IsEVIFlow ψ lam univ F ∧ HKFlowTightBounds ψ e F := by
  intro _ _ mΩ mK _ _ φ ψ
  have hI := hkNestedMap_isometry Ω R
  have heq : φ = ψ ∘ I := funext fun μ ↦ (hkNestedMap_energy Ω R m hE he μ).symm
  rw [heq]
  rintro ⟨S, hS, htight⟩
  refine ⟨extendFlow I S, ?_, tight_nested Ω R htight⟩
  have h := isEVIFlow_extendFlow hI hS
  have hrange := (hkNestedMap_surjective Ω R).range_eq
  have hrestrict : restrictTo ψ univ = ψ := funext (fun z ↦ restrictTo_of_mem (mem_univ z))
  simpa only [image_univ, hrange, hrestrict] using h

end EVIPaper.Sec6
