module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.InteriorDensityEnergy
public import EVIPaper.Found.E.InteriorReservoir
public import EVIPaper.Sec3.SphericalCenterTransfer
public import EVIPaper.Sec3.SphericalConvexityScalar
import Mathlib.Tactic

/-! codex. Local necessity for HK and SHK convexity on closed Euclidean subdomains.
These are Theorems 4.7 and 4.9 of antigravity's A1 draft. -/

@[expose] public section

namespace EVIPaper

open Sec2 Sec3.SHKCharacterisation Sec3.RigidityDilution QuadraticTest
open MeasureTheory Metric Set Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The scalar perturbation of the identity has the same center Jacobians in
the HK and SHK midpoint tests. -/
theorem isotropic_center_data (F : ℝ → ℝ) (c α β : ℝ) (hβ : |β| ≤ 1 / 4) :
    let M : V →L[ℝ] V := β • ContinuousLinearMap.id ℝ V
    let a := exp (-2 * α)
    let p := a / (a + 1)
    let J₀ := (1 - β) ^ Module.finrank ℝ V
    let Jₘ := (1 - β * p) ^ Module.finrank ℝ V
    M.toLinearMap.IsSymmetric ∧ ‖M‖ ≤ 1 / 4 ∧
      (∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det) ∧
      centerEnergyTerm F M α c 0 = F (c * a ^ 2 / J₀) * J₀ ∧
      centerEnergyTerm F M α c (1 / 2) = F (c * ((a + 1) / 2) ^ 2 / Jₘ) * Jₘ := by
  intro M a p J₀ Jₘ
  have hsymm : M.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.smul (c := β) (by simp) LinearMap.IsSymmetric.id
  have hnorm : ‖M‖ ≤ 1 / 4 := by
    calc
      ‖M‖ = |β| * ‖ContinuousLinearMap.id ℝ V‖ := norm_smul _ _
      _ ≤ |β| := mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      _ ≤ 1 / 4 := hβ
  let J (s : ℝ) := (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det
  have det_eq (s : ℝ) : J s = (1 - fraction M α s 0 * β) ^ Module.finrank ℝ V := by
    have heq : ContinuousLinearMap.id ℝ V - fraction M α s 0 • M =
        (1 - fraction M α s 0 * β) • ContinuousLinearMap.id ℝ V := by
      rw [sub_smul, one_smul, ← smul_smul]
    dsimp only [J]
    rw [heq]
    change LinearMap.det (_ • (LinearMap.id : V →ₗ[ℝ] V)) = _
    simp [LinearMap.det_smul]
  have hdet (s : ℝ) (hs : s ∈ sampleTimes) : 0 < J s := by
    rw [det_eq]
    apply pow_pos
    have hp := fraction_mem M α (sampleTimes_mem_unit hs) 0
    linarith [mul_le_mul_of_nonneg_left ((abs_le.mp hβ).2) hp.1, hp.2]
  have hhalf : (1 - (1 / 2 : ℝ)) * a + 1 / 2 = (a + 1) / 2 := by ring
  have hfhalf : fraction M α (1/2) 0 = p := by
    rw [fraction, horizontal, scale_center]
    change (1 - (1 / 2 : ℝ)) * a / ((1 - 1/2) * a + 1/2) = a / (a+1)
    rw [hhalf]
    have ha : 0 < a := exp_pos _
    field_simp [show a + 1 ≠ 0 by linarith]
    ring
  have hJ₀ : J 0 = J₀ := by simp [det_eq, J₀]
  have hJₘ : J (1/2) = Jₘ := by rw [det_eq, hfhalf, mul_comm p]
  have hterm (s : ℝ) : centerEnergyTerm F M α c s =
      F (c * ((1 - s) * a + s) ^ 2 / J s) * J s := rfl
  refine ⟨hsymm, hnorm, hdet, ?_, ?_⟩
  · rw [hterm, hJ₀]
    simp
  · rw [hterm, hJₘ, hhalf]

variable [MeasurableSpace V] [BorelSpace V]

/-- A1 Theorem 4.9 on finite HK measures. Testing weak convexity on interior
densities forces the LMS condition and continuity at zero for a finite convex
density. The domain may be nonconvex and have arbitrarily small interior. -/
theorem hkchar_nec (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0) (Φ : HKMeasure Ω → EReal)
    (hagrees : CalibratedGraph.AgreesOnInteriorDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    WeaklyGeodesicallyConvex Φ lam →
      LMSCondition (Module.finrank ℝ V) lam F ∧ ContinuousWithinAt F (Ici 0) 0 := by
  let _ := hΩ.completeSpace_coe
  intro hw
  have hF : ContinuousOn F (Ioi 0) :=
    (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  obtain ⟨x,r,hr,hπ,hx⟩ := exists_center_test_ball hi
  have hN : ConvexOn ℝ positiveQuadrant (Nfun (Module.finrank ℝ V) lam F) := by
    apply convexOn_Nfun_of_local_midpoint (αmax := 1) one_pos hF
    apply midpoint_Nfun_of_center_defect
    intro c hc α β _ hβ a p J₀ Jₘ u₀ uₘ
    let M : V →L[ℝ] V := β • ContinuousLinearMap.id ℝ V
    obtain ⟨hsymm,hnorm,hdet,hterm₀,htermₘ⟩ := isotropic_center_data (V := V) F c α β hβ
    have hband (s : ℝ) (hs : s ∈ sampleTimes) :
        c * ((1 - s) * a + s) ^ 2 / (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈
          Ioi 0 := by
      have ht := sampleTimes_mem_unit hs
      have ha : 0 < a := exp_pos _
      have hsum : 0 < (1 - s) * a + s := by
        rcases lt_or_eq_of_le ht.1 with hs' | rfl
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) hs'
        · simpa using ha
      exact div_pos (mul_pos hc (sq_pos_of_pos hsum)) (hdet s hs)
    by_contra! hneg
    apply (nc_center_contradiction m hΩ x hr hπ hx M hsymm hnorm α c lam hc (Ioi 0)
      isOpen_Ioi Ioi_subset_Ici_self hdet hband (fun u ↦ (F u : EReal)) Φ
      (by simp [hzero]) (by simp) (by simpa using hF) hagrees ?_) hw
    simp only [EReal.toReal_coe]
    rw [hterm₀, htermₘ]
    simpa only [mul_assoc] using hneg
  exact ⟨⟨hN, fun _ hγ ↦ antitone_Nfun_of_convex hd lam hconv hzero hγ⟩,
    continuousWithinAt_zero_of_Nfun_convex hd hconv hzero hN⟩

/-- The endpoint-geodesic form of Theorem 4.7. On a closed, positive-dimensional
domain with interior, agreement on compactly supported positive test densities
suffices for finiteness of the recession slope, the shifted LMS criterion, continuity
at zero, and the finite lower-slope bound. -/
theorem shkchar_nec_of_endpoint_geodesics (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0) (Φ : SHKMeasure Ω → EReal)
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    HasEndpointGeodesics Φ lam →
      slopeInf F < ⊤ ∧ LMSCondition (Module.finrank ℝ V) (lam + 2 * (slopeInf F).toReal) F ∧
      ContinuousWithinAt F (Ici 0) 0 ∧
      ∀ e0 : ℝ, (e0 : EReal) = slopeZero F → lam ≤ 2 * (e0 - (slopeInf F).toReal) := by
  let _ := hΩ.completeSpace_coe
  intro hweak
  have hF : ContinuousOn F (Ioi 0) :=
    (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  obtain ⟨x,y,R,αmax,hR,hπ,hx,hy,hsep,hαmax,hrange⟩ := exists_separated_interior_test_balls hi hd
  obtain ⟨ρmin,hρmin,hreservoir⟩ := exists_reservoir_volume_threshold m hd y hR
  apply lmsCondition_of_shk_defect_family hd (ρmin := ρmin) hαmax hconv hzero
  intro ρ hρ L hL c hc α β hα hβ a p J₀ Jₘ u₀ uₘ
  obtain ⟨U,hU,hUb,hvol⟩ := hreservoir ρ hρ
  by_cases hjet : α = 0 ∧ β = 0
  · obtain ⟨rfl,rfl⟩ := hjet
    norm_num [u₀, uₘ, J₀, Jₘ, p, a]
    linarith
  let M : V →L[ℝ] V := β • ContinuousLinearMap.id ℝ V
  obtain ⟨hsymm,hnorm,hdet,hterm₀,htermₘ⟩ := isotropic_center_data (V := V) F c α β hβ
  have hnonzero : α ≠ 0 ∨ M ≠ 0 := by
    by_cases h : α = 0
    · right
      have : Nontrivial V := Module.finrank_pos_iff.mp hd
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      intro hM
      exact smul_ne_zero (fun hβ' ↦ hjet ⟨h,hβ'⟩) hv (DFunLike.congr_fun hM v)
    · exact Or.inl h
  have hcenter := shk_center_transfer m hΩ hd x y hR hπ hx hy hsep hU hUb (hρmin.trans hρ) hvol
    hzero hF hL Φ hagrees lam M hsymm hnorm α c hc (hrange α hα) hdet hnonzero hweak
  rw [centerEnergyTerm_one, hterm₀, htermₘ] at hcenter
  simpa only [u₀,uₘ,mul_assoc] using hcenter

/-- Weak geodesic convexity of an actual spherical functional gives the four
conclusions of the A1 necessity theorem at every positive diameter. -/
theorem shkchar_nec (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0) (Φ : SHKMeasure Ω → EReal)
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    WeaklyGeodesicallyConvex Φ lam →
      slopeInf F < ⊤ ∧ LMSCondition (Module.finrank ℝ V) (lam + 2 * (slopeInf F).toReal) F ∧
      ContinuousWithinAt F (Ici 0) 0 ∧
      ∀ e0 : ℝ, (e0 : EReal) = slopeZero F → lam ≤ 2 * (e0 - (slopeInf F).toReal) := by
  let _ := hΩ.completeSpace_coe
  intro hw
  exact shkchar_nec_of_endpoint_geodesics m hΩ hi hd hconv hzero Φ hagrees lam
    (hasEndpointGeodesics_of_weak hw)

/-- The relaxed internal energy with its actual restricted Haar reference satisfies the
same necessity statement whenever it is defined on the whole measure space. -/
theorem shkchar_nec_relaxedEnergy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) ν.toHKMeasure
        (rayEnergy_negative_ne_top _ hF hdom ν.toHKMeasure)) lam →
      slopeInf F < ⊤ ∧ LMSCondition (Module.finrank ℝ V) (lam + 2 * (slopeInf F).toReal) F ∧
      ∀ e0 : ℝ, (e0 : EReal) = slopeZero F → lam ≤ 2 * (e0 - (slopeInf F).toReal) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro hw
  obtain ⟨hrec,hLMS,_,hbound⟩ := shkchar_nec m hΩ hi hd hF.convexOn hF.map_zero _
    (relaxedEnergy_agreesOnInteriorDensities m hΩ hF hdom (Ioi 0)).toProbability lam hw
  exact ⟨hrec,hLMS,hbound⟩

/-- The necessary curvature bound of Theorem `tr:necessary` for the actual relaxed energy.
The local necessity theorem yields the bound on every closed positive-dimensional domain
with nonempty interior. Equality at zero curvature forces a linear density. (codex) -/
theorem SHKMeasure.necessary_on_closed_domain
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (hzero : slopeZero E ≠ ⊥) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    WeaklyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦
      relaxedEnergy E hE (m.comap Subtype.val) ν.toHKMeasure
        (rayEnergy_negative_ne_top _ hE (.inr hzero) ν.toHKMeasure)) lam →
      slopeInf E < ⊤ ∧ lam ≤ 2 * ((slopeZero E).toReal - (slopeInf E).toReal) ∧
      2 * ((slopeZero E).toReal - (slopeInf E).toReal) ≤ 0 ∧
      (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = (slopeZero E).toReal * c) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro hweak
  obtain ⟨hrec, _, hbound⟩ := shkchar_nec_relaxedEnergy m hΩ hi hd hE (.inr hzero) lam hweak
  have h0 := EReal.coe_toReal (slopeZero_lt_top E).ne hzero
  have hInfReal := EReal.coe_toReal hrec.ne (bot_lt_slopeInf E).ne'
  have hs := EReal.coe_le_coe_iff.mp (h0.le.trans ((slopeZero_le_slopeInf E).trans hInfReal.ge))
  have hk := hbound _ h0
  refine ⟨hrec, hk, by linarith, ?_⟩
  rintro rfl c hc
  have hu : (slopeInf E).toReal ≤ (slopeZero E).toReal := by linarith
  exact le_antisymm
    (le_mul_of_slopeInf_le hE.map_zero (hInfReal.ge.trans (EReal.coe_le_coe_iff.mpr hu)) hc)
    (mul_le_of_le_slopeZero hE.map_zero h0.le hc)

end EVIPaper
