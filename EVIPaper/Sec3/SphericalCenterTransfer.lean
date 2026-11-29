module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticShortSeparation
public import EVIPaper.Found.E.QuadraticIsotropicCost
public import EVIPaper.Found.E.SphericalTestEnergy
public import EVIPaper.Found.E.SphericalTestLimits
public import EVIPaper.Found.R.SphericalReservoirLimit
public import EVIPaper.Sec3.SphericalReservoirChord
import Mathlib.Tactic

/-! codex. The shrinking-ball center inequality for a weakly convex spherical
internal energy. The proof uses the common midpoint of genuine HK geodesics and
the density of each normalized probability. -/

@[expose] public section

namespace EVIPaper.Sec3.SHKCharacterisation

open EVIPaper.QuadraticTest EVIPaper.Sec2 EVIPaper.Sec3.RigidityDilution
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Finite real densities and nonzero tests in Proposition 3.2 of the A1 draft. Shrinking the moving ball at fixed reservoir
density gives the precise shift by twice the left derivative at that density. -/
theorem shk_center_transfer (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (hd : 1 ≤ Module.finrank ℝ V) (x y : V) {R : ℝ} (hR : 0 < R)
    (hπ : 9*R < 2*π) (hx : ball x (2*R) ⊆ interior Ω) (hy : ball y R ⊆ interior Ω)
    (hsep : 4*R ≤ dist x y) {U : Set V} (hU : IsCompact U) (hUb : U ⊆ ball y R)
    {ρ L : ℝ} (hρ : 0 < ρ) (hvol : m.real U = 1/ρ)
    {F : ℝ → ℝ} (hzero : F 0 = 0) (hF : ContinuousOn F (Ioi 0))
    (hL : HasDerivWithinAt F L (Iic ρ) ρ) (Φ : SHKMeasure Ω → EReal)
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) (lam : ℝ)
    (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1/4)
    (α c : ℝ) (hc : 0 < c) (hα : cos (min (dist x y - 3*R) (π/2)) < exp (-|α|))
    (hJ : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hjet : α ≠ 0 ∨ M ≠ 0) :
    letI := hΩ.completeSpace_coe
    HasEndpointGeodesics Φ lam →
      0 ≤ 1/2 * centerEnergyTerm F M α c 0 + 1/2 * centerEnergyTerm F M α c 1 -
        centerEnergyTerm F M α c (1/2) - (lam + 2*L)/8 * (c * (exp (-2*α)-1)^2) := by
  let _ := hΩ.completeSpace_coe
  intro hweak
  have hx' : x ∈ interior Ω := hx (mem_ball_self (by positivity))
  let o : Ω := ⟨x, interior_subset hx'⟩
  let _ : Nonempty Ω := ⟨o⟩
  have hUΩ := hUb.trans hy
  let η := uniformReservoir m hΩ hU hUΩ ρ hρ hvol
  let S := (Subtype.val : Ω → V) ⁻¹' U
  have hS : MeasurableSet S := measurable_subtype_coe hU.measurableSet
  have hη : η S = 1 := uniformReservoir_apply_self m hΩ hU hUΩ ρ hρ hvol
  have hcar : ∀ᵐ z ∂η.toMeasure, z ∈ S := (mem_ae_iff_prob_eq_one hS).2 (by
    change (η.toMeasure S).toNNReal = 1 at hη
    rw [← ENNReal.coe_toNNReal (measure_ne_top η.toMeasure S), hη, ENNReal.coe_one])
  let μ (s r : ℝ) := (graphMeasure m Ω M α c s x r).toFiniteMeasure
  let mass (s r : ℝ) : ℝ := (μ s r).mass
  let A (s r : ℝ) := ∫ z in closedBall x r, F (densityRatio M α c s x z / (1+mass s r)) *
    jacobian M α s x z ∂m
  let value (s r : ℝ) := F (ρ/(1+mass s r))/ρ + A s r
  let ν (s r : ℝ) : SHKMeasure Ω := ⟨(η.toFiniteMeasure + μ s r).normalize⟩
  let δ (r : ℝ) := dist (ν 0 r) (ν 1 r)
  let D (r : ℝ) := c * ∫ z in closedBall x r, (scale M α (z-x)-1)^2 +
    scale M α (z-x)^2 * ‖M (z-x)‖^2 ∂m
  let t (r : ℝ) := midpointTime (√(1+mass 0 r)) (√(1+mass 1 r)) (δ r)
  have hband (s : ℝ) (hs : s ∈ sampleTimes) :
      c * ((1-s)*exp (-2*α)+s)^2 /
        (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ Ioi 0 := by
    have hp := horizontal_pos M α (sampleTimes_mem_unit hs) (0 : V)
    rw [horizontal, scale_center] at hp
    exact div_pos (mul_pos hc (sq_pos_of_pos hp)) (hJ s hs)
  obtain ⟨r₀, _, hr₀, _, _, _, hall⟩ := nc_engine_short_separation m hΩ x y R hR hπ hx hsep
    M hsymm hM α c hc (Ioi 0) isOpen_Ioi Ioi_subset_Ici_self hα hJ hband
  have hs₀ : (0:ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hs₁ : (1:ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hsₘ : (1/2:ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hcostpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < D r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact integrated_cost_pos_of_nonzero m M x hr hc hjet
  have hchord : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < δ r ∧ δ r ≤ π/2 ∧
      (1+mass 0 r)+(1+mass 1 r)-2*√(1+mass 0 r)*√(1+mass 1 r)*cos (δ r) = D r ∧
      mass 0 r / 2 + mass 1 r / 2 - mass (1/2) r = D r / 4 ∧
      value (1/2) r ≤ (1-t r)*value 0 r + t r*value 1 r - lam/2*t r*(1-t r)*δ r^2 := by
    filter_upwards [Ioc_mem_nhdsGT hr₀, hcostpos] with r hr hD
    obtain ⟨hout, slices, tests⟩ := hall r hr
    obtain ⟨hG, _⟩ := tests o η.toFiniteMeasure 1 S hS hcar (fun _ hz ↦ hUb hz)
    have hdis (s : ℝ) (hs : s ∈ sampleTimes) : Disjoint U (transport M α s x '' closedBall x r) := by
      apply disjoint_left.mpr
      intro z hzU hzK
      have hzx := mem_ball.mp (hout ((slices s hs).image_subset hzK))
      have hzy := mem_ball.mp (hUb hzU)
      have := dist_triangle x z y
      rw [dist_comm x z] at this
      linarith
    have hz (s : ℝ) (hs : s ∈ sampleTimes) : μ s r S = 0 :=
      (slices s hs).measure_disjoint_image hU.measurableSet (hdis s hs).symm
    have he (s : ℝ) (hs : s ∈ sampleTimes) : Φ (ν s r) = (value s r : EReal) :=
      normalized_reservoir_energy_real m hΩ (slices s hs) hU hUΩ (hdis s hs)
        ρ hρ hvol η rfl F Φ hzero hF hagrees
    have hc' : hkDistance (⟨η.toFiniteMeasure + μ 0 r⟩ : HKMeasure Ω)
        ⟨η.toFiniteMeasure + μ 1 r⟩ ^ 2 = D r := by
      simpa only [graphWithReservoir, one_smul, NNReal.coe_one, one_mul, μ, D] using hG.2.2.1
    have hm' : ∀ γ : ℝ → HKMeasure Ω,
        IsGeodesicBetween γ ⟨η.toFiniteMeasure + μ 0 r⟩ ⟨η.toFiniteMeasure + μ 1 r⟩ →
        γ (1/2) = ⟨η.toFiniteMeasure + μ (1/2) r⟩ := by
      simpa only [graphWithReservoir, one_smul, μ] using hG.2.2.2.2.2
    obtain ⟨hp, hb, heq, hmass, _, hineq⟩ :=
      reservoir_midpoint_chord Φ lam hweak η (μ 0 r) (μ 1 r) (μ (1/2) r) S hη
        (hz 0 hs₀) (hz 1 hs₁) hD hc' hm' (he 0 hs₀) (he 1 hs₁) (he (1/2) hsₘ)
    exact ⟨hp, hb, heq, hmass, hineq⟩
  have hm (s : ℝ) (hs : s ∈ sampleTimes) := graphMeasure_mass_limits m hΩ.measurableSet
    M α c (sampleTimes_mem_unit hs) hc x hx' hd
  have ha (s : ℝ) (hs : s ∈ sampleTimes) := testEnergy_div_volume_tendsto m M α c
    (sampleTimes_mem_unit hs) x F isOpen_Ioi hF (hJ s hs) (hband s hs) (hm s hs).2.2
  refine shrinking_ball_reservoir_limit (v1 := fun r ↦ m.real (closedBall x r))
    (m0 := mass 0) (m1 := mass 1) (m12 := mass (1/2)) (D2 := D) (δ := δ)
    (A0 := A 0) (A1 := A 1) (A12 := A (1/2)) hρ hL
    ?_ (testBall_volume_tendsto_zero m x hd) ?_ (hm 0 hs₀).1 (hm 1 hs₁).1 (hm (1/2) hsₘ).1
    (testCost_div_volume_tendsto m M α c x) ?_ ?_ ?_ (ha 0 hs₀) (ha 1 hs₁) (ha (1/2) hsₘ) ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using testBall_volume_pos m x hr
  · exact (hm 0 hs₀).2.1.and ((hm 1 hs₁).2.1.and (hm (1/2) hsₘ).2.1)
  · filter_upwards [hchord] with r h
    linarith only [h.2.2.2.1]
  · exact hchord.mono fun _ h ↦ ⟨h.1,h.2.1⟩
  · exact hchord.mono fun _ h ↦ h.2.2.1
  · filter_upwards [hchord] with r h
    change 0 ≤ (1-t r)*value 0 r+t r*value 1 r-value (1/2) r-lam/2*t r*(1-t r)*δ r^2
    linarith only [h.2.2.2.2]

end EVIPaper.Sec3.SHKCharacterisation
