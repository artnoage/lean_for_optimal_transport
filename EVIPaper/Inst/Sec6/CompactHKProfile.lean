module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.ProfileMarginalComparison
public import EVIPaper.Found.M.AffineMinorants
public import EVIPaper.Inst.Sec5.ProfileOccupiedTarget
public import EVIPaper.Inst.Sec5.ProfileSingularTarget
public import EVIPaper.Inst.Sec5.ProfileVacantTarget
public import EVIPaper.Sec5.LaM22Normalization
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-!
# One-step HK comparison with a stationary density profile

The proof joins the occupied, vacant and singular target conditions and
integrates them along an optimal ordinary plan. The common reference adds
the singular part of the target to the original reference; the source may
have additional singular mass. Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory Set Filter EVIPaper.Sec2 EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

private theorem restrict_to_diffuse (θ : HKMeasure X) (m : Measure X) [IsFiniteMeasure m]
    {T : Set X} (hm : ∀ᵐ x ∂m, x ∈ T) (hσ : (θ.toFiniteMeasure.toMeasure.singularPart m) T = 0) :
    θ.toFiniteMeasure.toMeasure.restrict T = m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity θ m x)) := by
  have hd := congrArg (fun η : Measure X ↦ η.restrict T) (measureDensity_decomposition θ m)
  simpa only [Measure.restrict_add, Measure.restrict_eq_zero.mpr hσ, zero_add,
    Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous m _).ae_le hm)] using hd

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

private theorem label_on_reference_null (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V b : X → ℝ} (hV : Continuous V)
    {K τ : ℝ} (hτ : 0 < τ) (hb : ∀ᵐ x ∂m, 0 ≤ b x)
    (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K-V x))
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {N : Set X} (hN : MeasurableSet N) (hn : m N = 0) :
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure.restrict N, 1+2*τ*K ≤ (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal := by
  by_cases htop : slopeInf E = ⊤
  · have hac := relaxedEnergyWithPotential_ac_of_infinite_slope hE m hV htop hfinite
    rw [Measure.restrict_eq_zero.mpr (hac hn)]
    simp
  have hL := (EReal.coe_toReal htop (bot_lt_slopeInf E).ne').symm
  have h0 : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  have hac := (marginals_ac_of_objective_ne_top h0).2
  let v := fun x ↦ (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal
  let k := 1+2*τ*K
  have hi : Integrable v ν.toFiniteMeasure.toMeasure := Measure.integrable_toReal_rnDeriv
  have H : 0 ≤ᵐ[ν.toFiniteMeasure.toMeasure.restrict N] fun x ↦ v x - k := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hi.integrableOn.sub (integrable_const _))
    intro B hB _
    let A := B ∩ N
    rw [Measure.restrict_restrict hB]
    change 0 ≤ ∫ x in A, v x - k ∂ν.toFiniteMeasure.toMeasure
    rw [integral_sub hi.integrableOn (integrable_const _), integral_const, measureReal_restrict_apply_univ]
    have he : (∫ x in A, v x ∂ν.toFiniteMeasure.toMeasure) = γ.toMeasure.snd.real A :=
      Measure.setIntegral_toReal_rnDeriv hac A
    rw [he, smul_eq_mul, mul_comm]
    exact sub_nonneg.mpr (hkStep_singular_profile_bound hE m hV hL hτ hb hp hstep hopt
      (hB.inter hN) (measure_mono_null inter_subset_right hn))
  exact H.mono fun _ hx ↦ sub_nonneg.mp hx

private theorem profile_comparison_measurable (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V b : X → ℝ} (hV : Continuous V)
    (hb : Measurable b) (hib : Integrable b m) (hbnn : ∀ᵐ x ∂m, 0 ≤ b x)
    {K τ : ℝ} (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K-V x))
    (hτ : 0 < τ) (hk : 0 < 1+2*τ*K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let k := ENNReal.ofReal (1+2*τ*K)
    (k^2 • β ≤ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) ∧
    (μ.toFiniteMeasure.toMeasure ≤ k^2 • β → ν.toFiniteMeasure.toMeasure ≤ β) := by
  classical
  intro β _
  let k := 1+2*τ*K
  let ρ := measureDensity ν m
  let w := fun x ↦ ENNReal.ofReal (ρ x)
  let p := fun x ↦ ENNReal.ofReal (b x)
  let T := LSC.carrier μ.toFiniteMeasure.toMeasure m ∩ LSC.carrier ν.toFiniteMeasure.toMeasure m
  have hT : MeasurableSet T := (LSC.measurableSet_carrier _ _).inter (LSC.measurableSet_carrier _ _)
  have hmT : ∀ᵐ x ∂m, x ∈ T := (LSC.ae_mem_carrier _ _).and (LSC.ae_mem_carrier _ _)
  have hμT : μ.toFiniteMeasure.toMeasure.restrict T ≪ m := by
    rw [restrict_to_diffuse μ m hmT (measure_mono_null inter_subset_left
      (Measure.mutuallySingular_singularPart μ.toFiniteMeasure.toMeasure m).measure_nullSet)]
    exact withDensity_absolutelyContinuous _ _
  have hνT : ν.toFiniteMeasure.toMeasure.restrict T = m.withDensity w :=
    restrict_to_diffuse ν m hmT (measure_mono_null inter_subset_right
      (Measure.mutuallySingular_singularPart ν.toFiniteMeasure.toMeasure m).measure_nullSet)
  let σ := ν.toFiniteMeasure.toMeasure.restrict Tᶜ
  have hσT : ∀ᵐ x ∂σ, x ∉ T := ae_restrict_mem hT.compl
  let ω := m + σ
  let s := T.piecewise w (fun _ ↦ 1)
  let B := T.indicator p
  have hw : Measurable w := (measureDensity_measurable ν m).ennreal_ofReal
  have hs : Measurable s := Measurable.piecewise hT hw measurable_const
  have hB : Measurable B := hb.ennreal_ofReal.indicator hT
  have hν : ν.toFiniteMeasure.toMeasure = ω.withDensity s := by
    have hs₁ : s =ᵐ[m] w := hmT.mono fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx
    have hs₂ : s =ᵐ[σ] (1 : X → ℝ≥0∞) := hσT.mono fun _ hx ↦ piecewise_eq_of_notMem _ _ _ hx
    rw [show ω = m+σ from rfl, withDensity_add_measure, withDensity_congr_ae hs₁,
      withDensity_congr_ae hs₂, withDensity_one, ← hνT]
    exact (Measure.restrict_add_restrict_compl hT).symm
  have hβ : ω.withDensity B = β := by
    have hB₁ : B =ᵐ[m] p := hmT.mono fun _ hx ↦ indicator_of_mem hx _
    have hB₂ : B =ᵐ[σ] (0 : X → ℝ≥0∞) := hσT.mono fun _ hx ↦ indicator_of_notMem hx _
    rw [show ω = m+σ from rfl, withDensity_add_measure, withDensity_congr_ae hB₁,
      withDensity_congr_ae hB₂, withDensity_zero, add_zero]
  let _ : IsFiniteMeasure β := isFiniteMeasure_withDensity_ofReal hib.hasFiniteIntegral
  let _ : IsFiniteMeasure (ω.withDensity B) := hβ.symm ▸ inferInstanceAs (IsFiniteMeasure β)
  obtain ⟨γ, hopt, hmin⟩ := exists_ordinaryPlan_minimizes μ.toFiniteMeasure ν.toFiniteMeasure
  let u := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal
  let v₀ := fun x ↦ (γ.1.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal
  obtain ⟨S, C, _, hC, hS0, hC0, hpolar⟩ := exists_conull_rnDeriv_product_of_minimizes γ (fun π ↦ hmin π.1)
  let Q := C ∩ (Tᶜ ∪ {x | 0 < ρ x})
  have hQ : MeasurableSet Q := hC.inter (hT.compl.union (measurableSet_lt measurable_const (measureDensity_measurable ν m)))
  have hpos : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ T → 0 < ρ x := by
    rw [← ae_restrict_iff' hT, hνT]
    exact (ae_withDensity_iff hw).mpr (.of_forall fun _ hx ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx))
  have hQν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ Q := by
    filter_upwards [show ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ C from mem_ae_iff.mpr hC0, hpos] with x hx hr
    exact ⟨hx, or_iff_not_imp_left.mpr fun ht ↦ hr (by simpa using ht)⟩
  let D := T ∩ {x | ρ x < b x}
  have hD : MeasurableSet D := hT.inter (measurableSet_lt (measureDensity_measurable ν m) hb)
  have hDμ : μ.toFiniteMeasure.toMeasure.restrict D ≪ m :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ inter_subset_left)).trans hμT
  let h := (1 / k).toNNReal
  have hcoe : (h : ℝ) = 1 / k := Real.coe_toNNReal _ (one_div_pos.mpr hk).le
  have hprice : 2 * (h : ℝ) - k * (h : ℝ) ^ 2 = 1 / k := by
    rw [hcoe]
    field_simp [show k ≠ 0 from hk.ne']
    ring
  have hvac := (ae_restrict_iff' hD).mp (hkStep_deficit_source_bound hE m hV hb hbnn hp
    hτ h hstep hfinite hopt hD (.of_forall fun _ hx ↦ hx.2) hDμ)
  let v := Q.piecewise v₀ (D.piecewise (fun _ ↦ k) (fun x ↦ max (k+1) (u x)⁻¹))
  have hu : Measurable u := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hv : Measurable v := Measurable.piecewise hQ (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (Measurable.piecewise hD measurable_const (measurable_const.max hu.inv))
  have hrep : v =ᵐ[ν.toFiniteMeasure.toMeasure] v₀ := hQν.mono fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx
  have hdiag : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure,
      (0 < u x → 1 ≤ u x * v x) ∧ (v x ≤ k → 0 < u x) := by
    filter_upwards [show ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, x ∈ S from mem_ae_iff.mpr hS0, hvac] with x hx hbound
    by_cases hxQ : x ∈ Q
    · have H : 1 ≤ u x * v x := by
        simpa only [v, piecewise_eq_of_mem _ _ _ hxQ, dist_self, hopfLaxCos_zero, one_pow, u, v₀]
          using hpolar x hx x hxQ.1
      refine ⟨fun _ ↦ H, fun _ ↦ ?_⟩
      by_contra! hn
      rw [le_antisymm hn ENNReal.toReal_nonneg, zero_mul] at H
      norm_num at H
    simp only [v, piecewise_eq_of_notMem _ _ _ hxQ]
    by_cases hxD : x ∈ D
    · rw [piecewise_eq_of_mem _ _ _ hxD]
      have hh : 1/k ≤ u x := hprice ▸ hbound hxD
      exact ⟨fun _ ↦ (div_le_iff₀ hk).mp hh, fun _ ↦ (one_div_pos.mpr hk).trans_le hh⟩
    · rw [piecewise_eq_of_notMem _ _ _ hxD]
      refine ⟨fun hux ↦ ?_, fun hh ↦ False.elim ((lt_add_one k).not_ge ((le_max_left _ _).trans hh))⟩
      calc 1 = u x * (u x)⁻¹ := (mul_inv_cancel₀ hux.ne').symm
           _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hux.le
  have hlabel : ∀ᵐ x ∂ω, (s x < B x → v x ≤ k) ∧ (B x < s x → k ≤ v x) := by
    apply ae_add_measure_iff.mpr
    constructor
    · filter_upwards [hmT, hkStep_occupied_profile_bounds hE m hV hτ hstep hfinite hopt
        hbnn hp] with x hx H
      simp only [s, B, piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx, w, p]
      by_cases hxQ : x ∈ Q
      · have hρ : 0 < ρ x := hxQ.2.resolve_left (by simpa using hx)
        rw [show v x = v₀ x from piecewise_eq_of_mem _ _ _ hxQ]
        obtain ⟨hlo, hhi⟩ := H hρ
        exact ⟨fun h ↦ hlo (lt_of_not_ge (fun hn ↦ h.not_ge (ENNReal.ofReal_le_ofReal hn))),
          fun h ↦ hhi (lt_of_not_ge (fun hn ↦ h.not_ge (ENNReal.ofReal_le_ofReal hn)))⟩
      · by_cases hxD : x ∈ D
        · simp [v, hxQ, hxD]
        · have hle : b x ≤ ρ x := le_of_not_gt fun hlt ↦ hxD ⟨hx, hlt⟩
          simp only [v, piecewise_eq_of_notMem _ _ _ hxQ, piecewise_eq_of_notMem _ _ _ hxD]
          exact ⟨fun hlt ↦ (hlt.not_ge (ENNReal.ofReal_le_ofReal hle)).elim,
            fun _ ↦ (lt_add_one k).le.trans (le_max_left _ _)⟩
    · have hbound := label_on_reference_null hE m hV hτ hbnn hp
        hstep hfinite hopt hT.compl (mem_ae_iff.mp hmT)
      filter_upwards [hσT, ae_restrict_of_ae hrep, hbound] with x hx he hr
      simp only [s, B, piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx, he]
      exact ⟨fun h ↦ False.elim ((not_lt_of_ge zero_le_one) h), fun _ ↦ hr⟩
  have H := profile_comparison_of_ordinary_minimizer γ (fun π ↦ hmin π.1) hν hs hB hv
    hrep (hdiag.mono fun _ h ↦ h.1) hk hlabel
  rw [hβ] at H
  exact ⟨H.1 (hdiag.mono fun _ h ↦ h.2), H.2⟩

/-- Both measure comparisons also hold where the prescribed profile vanishes. -/
theorem hkStep_profile_comparison_nonneg (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V b : X → ℝ} (hV : Continuous V)
    (hib : Integrable b m) (hnn : ∀ᵐ x ∂m, 0 ≤ b x) {K τ : ℝ}
    (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x))
    (hτ : 0 < τ) (hk : 0 < 1 + 2 * τ * K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let k := ENNReal.ofReal (1 + 2 * τ * K)
    (k ^ 2 • β ≤ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) ∧
    (μ.toFiniteMeasure.toMeasure ≤ k ^ 2 • β → ν.toFiniteMeasure.toMeasure ≤ β) := by
  let b' := hib.aemeasurable.mk b
  have he : b =ᵐ[m] b' := hib.aemeasurable.ae_eq_mk
  have hnn' : ∀ᵐ x ∂m, 0 ≤ b' x := hnn.congr (he.mono fun _ h ↦ by rw [h])
  have hp' : ∀ᵐ x ∂m, IsEnergySubgradient E (b' x) (K - V x) :=
    hp.congr (he.mono fun _ h ↦ by rw [h])
  dsimp only
  rw [withDensity_congr_ae (he.mono fun _ h ↦ congrArg ENNReal.ofReal h)]
  exact profile_comparison_measurable hE m hV hib.aemeasurable.measurable_mk
    (hib.congr he) hnn' hp' hτ hk hstep hfinite

/-- An exact finite-energy HK step preserves lower and upper comparison with
a positive integrable profile of constant chemical potential. The inequalities
are between full measures, including their singular parts. -/
theorem hkStep_profile_comparison (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V b : X → ℝ} (hV : Continuous V)
    (hib : Integrable b m) (hpos : ∀ᵐ x ∂m, 0 < b x) {K τ : ℝ}
    (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x))
    (hτ : 0 < τ) (hk : 0 < 1 + 2 * τ * K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let k := ENNReal.ofReal (1 + 2 * τ * K)
    (k ^ 2 • β ≤ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) ∧
    (μ.toFiniteMeasure.toMeasure ≤ k ^ 2 • β → ν.toFiniteMeasure.toMeasure ≤ β) :=
  hkStep_profile_comparison_nonneg hE m hV hib (hpos.mono fun _ hx ↦ hx.le) hp hτ hk hstep hfinite

/-- At a nonpositive threshold, absolute continuity of the profile measure with respect
to the source suffices for the lower comparison, even with common vacuum. -/
theorem hkStep_profile_floor_of_nonpos_ac (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) (hb : AEMeasurable b m)
    (hbnn : ∀ᵐ x ∂m, 0 ≤ b x) {K τ : ℝ}
    (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x))
    (hτ : 0 < τ) (hk : 1 + 2 * τ * K ≤ 0) {μ ν : HKMeasure X}
    (hsource : m.withDensity (fun x ↦ ENNReal.ofReal (b x)) ≪ μ.toFiniteMeasure.toMeasure)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    m.withDensity (fun x ↦ ENNReal.ofReal (b x)) ≤ ν.toFiniteMeasure.toMeasure := by
  let b' := hb.mk b
  have he : b =ᵐ[m] b' := hb.ae_eq_mk
  have hb' : Measurable b' := hb.measurable_mk
  have hnn : ∀ᵐ x ∂m, 0 ≤ b' x := hbnn.congr (he.mono fun _ h ↦ by rw [h])
  have hp' : ∀ᵐ x ∂m, IsEnergySubgradient E (b' x) (K - V x) :=
    hp.congr (he.mono fun _ h ↦ by rw [h])
  let T := LSC.carrier μ.toFiniteMeasure.toMeasure m
  let A := T ∩ {x | measureDensity ν m x < b' x}
  have hT := LSC.ae_mem_carrier μ.toFiniteMeasure.toMeasure m
  have hA : MeasurableSet A := (LSC.measurableSet_carrier _ _).inter
    (measurableSet_lt (measureDensity_measurable ν m) hb')
  have hμT : μ.toFiniteMeasure.toMeasure.restrict T ≪ m := by
    rw [restrict_to_diffuse μ m hT (Measure.mutuallySingular_singularPart _ _).measure_nullSet]
    exact withDensity_absolutelyContinuous _ _
  have hμA : μ.toFiniteMeasure.toMeasure.restrict A ≪ m :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ inter_subset_left)).trans hμT
  obtain ⟨γ, hopt, _⟩ := exists_ordinaryPlan_minimizes μ.toFiniteMeasure ν.toFiniteMeasure
  let u := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal
  have bound (n : ℕ) : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict A,
      2 * (n : ℝ) - (1 + 2 * τ * K) * (n : ℝ) ^ 2 ≤ u x := by
    simpa only [NNReal.coe_natCast] using hkStep_deficit_source_bound hE m hV hb' hnn
      hp' hτ (n : ℝ≥0) hstep hfinite hopt hA (.of_forall fun _ hx ↦ hx.2) hμA
  have hempty : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict A, False := by
    filter_upwards [ae_all_iff.mpr bound] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (u x)
    linarith only [hx n, hn, Nat.cast_nonneg (α := ℝ) n,
      mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg (n : ℝ))]
  have hle : ∀ᵐ x ∂m, b x ≤ measureDensity ν m x := by
    have hβ := hsource.ae_le ((ae_restrict_iff' hA).mp hempty)
    rw [withDensity_congr_ae (he.mono fun _ h ↦ congrArg ENNReal.ofReal h)] at hβ
    filter_upwards [he, hT, (ae_withDensity_iff hb'.ennreal_ofReal).mp hβ] with x h hx hn
    rw [h]
    apply le_of_not_gt
    intro hlt
    exact hn (ENNReal.ofReal_pos.mpr ((measureDensity_nonneg ν m x).trans_lt hlt)).ne' ⟨hx, hlt⟩
  calc
    _ ≤ m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity ν m x)) :=
      withDensity_mono (hle.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
    _ ≤ _ := by
      rw [withDensity_congr_ae (measureDensity_ae ν m)]
      exact Measure.withDensity_rnDeriv_le _ _

/-- At a nonpositive threshold every finite-energy minimizing step dominates
the profile if its source charges every set of positive reference measure. -/
theorem hkStep_profile_floor_of_nonpos (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) (hb : AEMeasurable b m)
    (hbnn : ∀ᵐ x ∂m, 0 ≤ b x) {K τ : ℝ}
    (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x))
    (hτ : 0 < τ) (hk : 1 + 2 * τ * K ≤ 0) {μ ν : HKMeasure X}
    (hsource : m ≪ μ.toFiniteMeasure.toMeasure)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    m.withDensity (fun x ↦ ENNReal.ofReal (b x)) ≤ ν.toFiniteMeasure.toMeasure :=
  hkStep_profile_floor_of_nonpos_ac hE m hV hb hbnn hp hτ hk
    ((withDensity_absolutelyContinuous m _).trans hsource) hstep hfinite

/-- The comparison and its nonpositive-threshold boundary for restricted
Lebesgue measure on the compact convex body in the manuscript. -/
theorem hkStep_profile_comparison_compactConvex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (hc : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hE : IsEnergyDensity E) {V b : Ω → ℝ} (hV : Continuous V)
    {K τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure Ω} :
    let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    let m := volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin d))
    let _ : IsFiniteMeasure m := (LaM22Normalization.compactLebesgue_conditions hΩ hc hint).1
    let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let k := 1 + 2 * τ * K
    Integrable b m → (∀ᵐ x ∂m, 0 < b x) →
    (∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x)) →
    IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν →
    relaxedEnergyWithPotential hE m V ν < ⊤ →
    (0 < k → ((ENNReal.ofReal k) ^ 2 • β ≤ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) ∧
      (μ.toFiniteMeasure.toMeasure ≤ (ENNReal.ofReal k) ^ 2 • β → ν.toFiniteMeasure.toMeasure ≤ β)) ∧
    (k ≤ 0 → m ≪ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) := by
  intro _ m _ β k hib hpos hp hstep hfinite
  let _ : m.IsOpenPosMeasure := (LaM22Normalization.compactLebesgue_conditions hΩ hc hint).2
  exact ⟨fun hk ↦ hkStep_profile_comparison hE m hV hib hpos hp hτ hk hstep hfinite,
    fun hk hs ↦ hkStep_profile_floor_of_nonpos hE m hV hib.aemeasurable
      (hpos.mono fun _ h ↦ h.le) hp hτ hk hs hstep hfinite⟩

end EVIPaper.Sec5
