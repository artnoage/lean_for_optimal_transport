module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec3.RadialEnergy
public import EVIPaper.Inst.Sec6.ConvexHKTightFlow
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Sec2.ZeroDimensionalConvexity
public import EVIPaper.Sec7.CompactSHKTightness
public import EVIPaper.Sec7.NestedSHKDomains

/-! # Proposition 7.4 for spherical HK on compact truncations

The LMS condition on the density supplies strong HK convexity. Projecting unit-endpoint
HK geodesics and transferring the energy to the sphere gives the compact spherical flow
with the common constant Λ − 2 E'∞.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Metric Set Sec2 Sec3 Sec5 Sec6

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {E : ℝ → ℝ} {e L lam Λ : ℝ}

/-- The same compact spherical flow satisfies the finite-energy convergence theorem and
the uniform tail estimate for every initial probability. -/
theorem shk_tight_compact_measure {K : Set V} [CompactSpace K] (m : Measure K)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] (hE : IsEnergyDensity E)
    (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))
    (hw : WeaklyGeodesicallyConvex (boundedSlopeSHKEnergy hE m he) lam) :
    ∃ F, FiniteEnergyMMFlow (boundedSlopeSHKEnergy hE m he) lam F ∧ SHKFlowTightBounds (L - e) F := by
  obtain ⟨⟨F, hF⟩, hs⟩ := cp_main_shk_finite_energy m hE hw
  refine ⟨F, hF, shk_tight_of_finiteEnergyMMFlow m hE he hL hF ?_⟩
  intro τ hτ x hx
  obtain ⟨U, hu, hU, _⟩ := hs hτ x hx
  exact ⟨U, hu, hU⟩

/-- The compact spherical flow and its tails on an actual convex body with Haar reference,
from the printed scalar LMS hypothesis, including a zero-dimensional body. -/
theorem shk_tight_compact_subdomain (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hL : slopeInf E ≤ (L : EReal))
    (hLMS : LMSCondition (Module.finrank ℝ V) Λ E) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ∃ F, FiniteEnergyMMFlow (boundedSlopeSHKEnergy hE ref he)
      (Λ - 2 * (slopeInf E).toReal) F ∧ SHKFlowTightBounds (L - e) F := by
  intro space ref fin
  let : ref.IsOpenPosMeasure := isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  apply shk_tight_compact_measure ref hE he hL
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hzero | hd
  · let : Subsingleton V := Module.finrank_zero_iff.mp hzero
    exact weaklyGeodesicallyConvex_shk_of_subsingleton _ _
  apply prelim_rem_convexity_i_strong_weak
  apply tr_global_relaxedEnergy_finite ref hE (hL.trans_lt (EReal.coe_lt_top _)).ne
  exact lmsSufficiency_relaxedEnergy_subdomain m hK.isClosed hE (Or.inl fin) Λ hE hd hLMS

/-- Proposition 7.4 on Ω_R for any time in the closed time interval, with the boundary
sphere included. The constant π K² √(Tω) works for every R and every initial probability. -/
theorem shk_tight_ball_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hL : slopeInf E ≤ (L : EReal))
    (hLMS : LMSCondition (Module.finrank ℝ V) Λ E) :
    let K := Ω ∩ closedBall 0 R
    let hK : IsCompact K := (hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ∃ F, FiniteEnergyMMFlow (boundedSlopeSHKEnergy hE ref he) (Λ - 2 * (slopeInf E).toReal) F ∧
      ∀ (x : SHKMeasure K) (T t : ℝ), t ∈ Icc 0 T → ∀ R₀ : ℝ,
        (x.toProbabilityMeasure : Measure K).support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀ →
        ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
        ((F t x).toProbabilityMeasure : Measure K).real ((Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ) ≤
          Real.pi * shkTightK (L - e) T ^ 2 * Real.sqrt (T * (L - e)) / ρ := by
  intro K hK space ref fin
  obtain ⟨_, hconv, hint⟩ := hk_ball_subdomain_geometry hΩ hc hi hR
  obtain ⟨F, hF, hb⟩ := shk_tight_compact_subdomain m hK hconv hint hE he hL hLMS
  refine ⟨F, hF, ?_⟩
  intro x T t ht R₀ hs ρ hρ hlarge
  rw [← hk_subdomain_norm_outer_eq]
  apply hb x T t ht _ (hk_subdomain_norm_lipschitz K) R₀ ρ hρ hlarge
  filter_upwards [(x.toProbabilityMeasure : Measure K).support_mem_ae] with z hz
  simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hs hz

section Unbounded

open Topology

variable {Ω : Set V} [hΩ : IsClosed Ω] (m : Measure V) [m.IsAddHaarMeasure]
  (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))
  (hLMS : LMSCondition (Module.finrank ℝ V) Λ E)

local notation "gΩ" => (fun z : Ω ↦ ‖(z : V)‖)
local notation "λΩ" => (Λ - 2 * EReal.toReal (slopeInf E))

/-- The spherical energy on the original closed domain, with induced Haar reference. -/
noncomputable def shkEuclideanEnergy (ν : SHKMeasure Ω) : EReal :=
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  boundedSlopeSHKEnergy hE ref he ν

local notation "ΦΩ" => shkEuclideanEnergy (Ω := Ω) m hE he

theorem lowerSemicontinuous_shkEuclideanEnergy : LowerSemicontinuous ΦΩ := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hE he).2

include hL hLMS in
/-- The same transfer constant applies on the ambient, possibly unbounded domain. -/
theorem stronglyConvex_shkEuclideanEnergy : StronglyGeodesicallyConvex ΦΩ λΩ := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hzero | hd
  · let : Subsingleton V := Module.finrank_zero_iff.mp hzero
    exact stronglyGeodesicallyConvex_shk_of_subsingleton _ _
  have h₀ : slopeZero E ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe e) he).ne'
  apply tr_global_relaxedEnergy_ball ref hE (subdomainReference_closedBall_ne_top m hΩ)
    h₀ (hL.trans_lt (EReal.coe_lt_top _)).ne
  exact lmsSufficiency_relaxedEnergy_subdomain m hΩ hE (Or.inr h₀) Λ hE hd hLMS

include hc hL hLMS in
/-- A compact spherical flow on each intrinsic subdomain, with the same slope and tail
constants at every admissible radius. -/
theorem shk_intrinsic_ball_family {Rmin : ℝ}
    (hiMin : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) :
    ∃ F : (R : ℝ) → ℝ → SHKMeasure (hkExhaustionSet gΩ R) → SHKMeasure (hkExhaustionSet gΩ R),
      ∀ R : ℝ, Rmin ≤ R →
        let : IsClosed (hkExhaustionSet gΩ R) := hkNestedSet_isClosed Ω R
        IsEVIFlow (ΦΩ ∘ SHKMeasure.extend) λΩ univ (F R) ∧ SHKFlowTightBounds (L - e) (F R) := by
  classical
  have hex (R : ℝ) :
      ∃ F : ℝ → SHKMeasure (hkExhaustionSet gΩ R) → SHKMeasure (hkExhaustionSet gΩ R),
        Rmin ≤ R →
          let : IsClosed (hkExhaustionSet gΩ R) := hkNestedSet_isClosed Ω R
          IsEVIFlow (ΦΩ ∘ SHKMeasure.extend) λΩ univ F ∧ SHKFlowTightBounds (L - e) F := by
    by_cases hR : Rmin ≤ R
    · obtain ⟨hK, hcK, hiK⟩ := hk_ball_subdomain_geometry hΩ hc hiMin hR
      let : CompactSpace (Ω ∩ closedBall (0 : V) R : Set V) := isCompact_iff_compactSpace.mp hK
      let : IsClosed (Ω ∩ closedBall (0 : V) R : Set V) := hK.isClosed
      obtain ⟨S, hS, ht⟩ := shk_tight_compact_subdomain m hK hcK hiK hE he hL hLMS
      obtain ⟨F, hF⟩ := shk_nested_flow_of_compact Ω R m hE he ⟨S, hS.flow, ht⟩
      exact ⟨F, fun _ ↦ hF⟩
    · exact ⟨fun _ z ↦ z, fun h ↦ (hR h).elim⟩
  choose F hF using hex
  exact ⟨F, hF⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] hΩ in
/-- One anchor in the first truncation suffices for all zero-retained-mass fallbacks. -/
theorem shk_first_ball_nonempty : (hkExhaustionSet gΩ (hkEuclideanRmin hi)).Nonempty := by
  obtain ⟨x, hx⟩ := (hkEuclideanRmin_spec hi).2
  have hx' := interior_subset hx
  refine ⟨⟨x, hx'.1⟩, ?_⟩
  change ‖x‖ ≤ hkEuclideanRmin hi
  simpa only [mem_closedBall, dist_zero_right] using hx'.2

/-- The spherical exhaustion on the original domain, built from its compact ball flows
and the normalized restrictions of the actual probabilities. -/
noncomputable def shkEuclideanExhaustion : SHKExhaustion SHKMeasure.sphere ΦΩ λΩ e L := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h := shk_intrinsic_ball_family m hc hE he hL hLMS (hkEuclideanRmin_spec hi).2
  exact shkMeasureExhaustion_of_intrinsic ref hE he hL gΩ (hk_subdomain_norm_lipschitz Ω)
    h.choose (hkEuclideanRmin hi) (shk_first_ball_nonempty hi) h.choose_spec

local notation "JΩ" => shkEuclideanExhaustion m hc hi hE he hL hLMS

/-- The fields are the closed-ball support sets, discarded probability masses and
conditional probabilities. The first admissible radius depends only on the domain. -/
theorem shkEuclideanExhaustion_parameters :
    (JΩ).XR = shkExhaustionXR gΩ ∧ (JΩ).tail = shkExhaustionTail gΩ ∧
      (JΩ).cutM = shkExhaustionCut gΩ ∧ (JΩ).Rmin = hkEuclideanRmin hi ∧
      (JΩ).trunc = shkExhaustionTrunc (hk_subdomain_norm_lipschitz Ω).continuous.measurable
        (shk_first_ball_nonempty hi).choose :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- For any initial probability the truncation is exactly its normalized restriction at
all sufficiently large radii. -/
theorem shkEuclideanExhaustion_eventually_normalized (ν : SHKMeasure Ω) :
    ∀ᶠ R : ℝ in Filter.atTop,
      ∃ h : (ν.toProbabilityMeasure : Measure Ω) (hkExhaustionSet gΩ R)ᶜ < 1,
        (JΩ).trunc R ν = ν.normalizedRestrict
          (measurableSet_le (hk_subdomain_norm_lipschitz Ω).continuous.measurable measurable_const) h := by
  have ht := (JΩ).tail_tendsto ν
  filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one] with R hR
  have h : shkExhaustionTail gΩ R ν < 1 := hR
  exact ⟨(shkExhaustionTail_lt_one_iff gΩ R ν).mp h,
    shkExhaustionTrunc_of_tail_lt_one (hk_subdomain_norm_lipschitz Ω).continuous.measurable
      (shk_first_ball_nonempty hi).choose R ν h⟩

/-- The constant in the spherical two-ball comparison depends only on the time horizon,
convexity and slope gap. -/
noncomputable def shkExhaustionRateConstant (T lam ω : ℝ) : ℝ :=
  √(compConst T lam (Real.pi / 2) ω * (5 * (Real.pi * shkTightK ω T ^ 2 * √(T * ω)) + ω))

/-- Proposition 7.5 for the spherical flows on the actual balls. The normalized
restriction has a supported fallback at zero retained mass, so the displayed threshold
works without further dependence on the horizon or the slope gap. -/
theorem shk_cauchy_euclidean {ν₀ : SHKMeasure Ω} {R₀ R R' T t : ℝ}
    (hsupp : (ν₀.toProbabilityMeasure : Measure Ω).support ⊆ hkExhaustionSet gΩ R₀)
    (hR : max (2 * R₀) (max 1 (hkEuclideanRmin hi)) ≤ R) (hRR : R ≤ R') (ht : t ∈ Icc 0 T) :
    dist ((JΩ).flowS R t ν₀) ((JΩ).flowS R' t ν₀) ≤
      shkExhaustionRateConstant T λΩ (L - e) * R ^ (-(1 / 6) : ℝ) := by
  have hmin := (le_max_right 1 (hkEuclideanRmin hi)).trans ((le_max_right _ _).trans hR)
  have h₁ := (le_max_left 1 (hkEuclideanRmin hi)).trans ((le_max_right _ _).trans hR)
  have h₂ : 2 * R₀ ≤ R := (le_max_left _ _).trans hR
  have hinner : R₀ ≤ R := by linarith
  have hmem : ν₀ ∈ shkExhaustionXR gΩ R₀ :=
    (hkExhaustionXR_iff_support (hk_subdomain_norm_lipschitz Ω).continuous).2 hsupp
  have h := shk_intrinsic_ball_family m hc hE he hL hLMS (hkEuclideanRmin_spec hi).2
  let C := Real.pi * shkTightK (L - e) T ^ 2 * √(T * (L - e))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgap : 0 ≤ L - e := sub_nonneg.mpr (JΩ).slopes
  have hdom : ν₀ ∈ dom ΦΩ := (JΩ).dom_eq.symm ▸ mem_univ ν₀
  have hbound := (JΩ).toExhaustion.dist_le_of_tail_energy
    (lowerSemicontinuous_shkEuclideanEnergy m hE he) hmin h₁ hRR
    ⟨shkExhaustionXR_mono gΩ hinner hmem, hdom⟩ hgap hC
    (fun Q _ s _ ↦ by
      have ha := ((JΩ).toReal_mem ν₀).2
      have hb := ((JΩ).toReal_mem ((JΩ).flowS Q s ν₀)).1
      change (ΦΩ ν₀).toReal - (L - e) ≤ (ΦΩ ((JΩ).flowS Q s ν₀)).toReal
      linarith)
    (fun s hs ↦ shkExhaustion_bounds_of_intrinsic (hk_subdomain_norm_lipschitz Ω) (hinner.trans hRR)
      (h.choose_spec R' (hmin.trans hRR)).2 hmem hs (zero_lt_one.trans_le h₁) h₂) ht
  change dist ((JΩ).flowS R t ν₀) ((JΩ).flowS R' t ν₀) ≤
    √(compConst T λΩ |Real.pi / 2| (L - e) * (5 * C + (L - e))) * _ at hbound
  simpa only [abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity), C, shkExhaustionRateConstant]
    using hbound

/-- Theorem 7.1 on an arbitrary closed convex Euclidean body with nonempty interior.
It gives the EVI flow, uniqueness, contraction, uniform approximation by compact balls,
and the uniform rate for compactly supported initial probabilities. -/
theorem shk_main_euclidean :
    ∃ S : ℝ → SHKMeasure Ω → SHKMeasure Ω, IsEVIFlow ΦΩ λΩ univ S ∧
      (∀ (ν₀ : SHKMeasure Ω) (u : ℝ → SHKMeasure Ω), IsEVISolution ΦΩ λΩ u → StartsAt u ν₀ →
        ∀ t : ℝ, 0 < t → u t = S t ν₀) ∧
      (∀ ν₀ ν₁ : SHKMeasure Ω, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-λΩ * t) * dist ν₀ ν₁) ∧
      (∀ ν₀ : SHKMeasure Ω, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist ((JΩ).flowS R t ((JΩ).trunc R ν₀)) (S t ν₀) ≤ η) ∧
      ∀ (R₀ : ℝ) (ν₀ : SHKMeasure Ω),
        (ν₀.toProbabilityMeasure : Measure Ω).support ⊆ hkExhaustionSet gΩ R₀ →
        ∀ T : ℝ, 0 < T → ∀ R : ℝ, max (2 * R₀) (max 1 (hkEuclideanRmin hi)) ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist ((JΩ).flowS R t ν₀) (S t ν₀) ≤
          shkExhaustionRateConstant T λΩ (L - e) * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨S, hS, hu, hcontr, hconv, _⟩ := shk_main JΩ (lowerSemicontinuous_shkEuclideanEnergy m hE he)
  refine ⟨S, hS, hu, hcontr, hconv, ?_⟩
  intro R₀ ν₀ hsupp T hT R hR t ht
  have hmem : ν₀ ∈ shkExhaustionXR gΩ R₀ :=
    (hkExhaustionXR_iff_support (hk_subdomain_norm_lipschitz Ω).continuous).2 hsupp
  have hlim : Filter.Tendsto (fun Q : ℝ ↦ (JΩ).flowS Q t ν₀) Filter.atTop (𝓝 (S t ν₀)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨Rs, hRs⟩ := hconv ν₀ T hT (ε / 2) (by positivity)
    refine ⟨max (max Rs (hkEuclideanRmin hi)) R₀, fun Q hQ ↦ ?_⟩
    have hm := shkExhaustionXR_mono gΩ ((le_max_right _ _).trans hQ) hmem
    have hzero : (JΩ).tail Q ν₀ = 0 := by
      change ((ν₀.toProbabilityMeasure : Measure Ω) (hkExhaustionSet gΩ Q)ᶜ).toReal = 0
      change (ν₀.toProbabilityMeasure : Measure Ω) (hkExhaustionSet gΩ Q)ᶜ = 0 at hm
      rw [hm, ENNReal.toReal_zero]
    have hcut := (JΩ).trunc_dist ((le_max_right _ _).trans ((le_max_left _ _).trans hQ)) ν₀
    rw [hzero, mul_zero] at hcut
    have heq : (JΩ).trunc Q ν₀ = ν₀ := dist_eq_zero.mp (by nlinarith only [hcut, (dist_nonneg : 0 ≤ dist ((JΩ).trunc Q ν₀) ν₀)])
    have hv := hRs Q ((le_max_left _ _).trans ((le_max_left _ _).trans hQ)) t ht
    rw [heq] at hv
    exact hv.trans_lt (half_lt_self hε)
  apply le_of_tendsto (tendsto_const_nhds.dist hlim)
  filter_upwards [Filter.eventually_ge_atTop R] with Q hQ
  exact shk_cauchy_euclidean m hc hi hE he hL hLMS hsupp hR hQ ht

end Unbounded

end EVIPaper.Sec7
