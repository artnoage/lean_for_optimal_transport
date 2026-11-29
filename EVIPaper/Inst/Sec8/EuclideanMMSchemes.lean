module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec6.ConvexHKTightFlow
public import EVIPaper.Inst.Sec6.ProperMinimiser
public import EVIPaper.Inst.Sec7.ConvexSHKTightFlow
public import EVIPaper.Inst.Sec7.SharpFarCut
public import EVIPaper.Sec2.LMSZeroSlope
public import EVIPaper.Sec5.PreparedMMSchemes
public import EVIPaper.Sec6.MSDischarge
public import EVIPaper.Sec7.MSDischarge

/-!
# Exact minimizing movements on closed Euclidean domains

The HK and SHK step minimizers yield global exact schemes. The same flow appearing in
the unbounded-domain EVI theorem controls the piecewise-constant and geodesic interpolants.
The endpoint statements also include zero-dimensional Euclidean domains.

Author: codex
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter Topology Real Sec2 Sec5

namespace Sec6

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e lam : ℝ} (he : (e : EReal) ≤ slopeZero E)
  (hLMS : LMSCondition (Module.finrank ℝ V) lam E)

local notation "Φ" => hkEuclideanEnergy (Ω := Ω) m hE he

include hc in
/-- An exact HK scheme and a geodesic interpolant for every finite-energy initial measure.
The time-step condition uses the actual zero slope. -/
theorem hk_exists_scheme_euclidean {τ : ℝ} (hτ : 0 < τ)
    (hstep : 0 < 1 + 2 * τ * (slopeZero E).toReal) {x : HKMeasure Ω} (hx : x ∈ dom Φ) :
    ∃ U : ℕ → HKMeasure Ω, U 0 = x ∧ IsMMScheme Φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  have h₀ := ((EReal.bot_lt_coe e).trans_le he).ne'
  have hmin (y : HKMeasure Ω) : ∃ z, IsMMStep Φ τ y z :=
    hk_minimiser_measure_subdomain (hE := hE) m hΩ h₀ hτ hstep y
  let U := schemeRec Φ τ x
  exact ⟨U, rfl, ⟨hx, fun _ ↦ schemeRec_step (hmin _)⟩, exists_isGeodesicInterpolant U hτ⟩

include hLMS in
/-- The Moreau envelope converges for every initial measure, including infinite energy.
At every positive integrated scale the mass bounds above and below are finite, even
when the initial energy is infinite. -/
theorem hk_envelope_euclidean (x : HKMeasure Ω) :
    Tendsto (fun σ : ℝ ↦ moreauYosida Φ σ x) (𝓝[>] 0) (𝓝 (Φ x)) ∧
      ∀ s : ℝ, 0 < s →
        let σ := mmIntegratedTime (min lam 0) s
        let e₀ := (slopeZero E).toReal
        0 < 1 + 2 * σ * e₀ ∧
          ((e₀ * (x.toFiniteMeasure.mass : ℝ) / (1 + 2 * σ * e₀) : ℝ) : EReal) ≤
            moreauYosida Φ σ x ∧
          moreauYosida Φ σ x ≤ (((x.toFiniteMeasure.mass : ℝ) / (2 * σ) : ℝ) : EReal) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h₀ := ((EReal.bot_lt_coe e).trans_le he).ne'
  let e₀ := (slopeZero E).toReal
  have he₀ : (e₀ : EReal) ≤ slopeZero E := EReal.coe_toReal_le h₀
  have hmass (μ : HKMeasure Ω) : ((e₀ * HKMeasure.hkSpace.mass μ : ℝ) : EReal) ≤ Φ μ :=
    relaxedEnergy_mass_lower hE ref μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he) he₀
  refine ⟨hk_envelope_tendsto HKMeasure.hkSpace (lowerSemicontinuous_hkEuclideanEnergy m hE he)
    hmass x, ?_⟩
  intro s hs
  let σ := mmIntegratedTime (min lam 0) s
  have hlam : lam ≤ 2 * e₀ := by
    have h := half_lms_le_slopeZero hE he hLMS
    rw [← EReal.coe_toReal (slopeZero_lt_top E).ne h₀, EReal.coe_le_coe_iff] at h
    dsimp only [e₀]
    linarith
  have hσ := mmIntegratedTime_pos (min lam 0) hs
  have hp : 0 < 1 + 2 * σ * e₀ := (exp_pos _).trans_le
    (sigma_scale_pos (min_le_right lam 0) ((min_le_left lam 0).trans hlam) hσ.le le_rfl)
  refine ⟨hp, hk_moreauYosida_ge HKMeasure.hkSpace hmass hσ hp x, ?_⟩
  refine (moreauYosida_le_mmFunctional Φ σ x (⟨0⟩ : HKMeasure Ω) hσ.ne').trans_eq ?_
  change relaxedEnergy E hE ref (⟨0⟩ : HKMeasure Ω)
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref _ he) +
    ((hkDistance x ⟨0⟩ ^ 2 / (2 * σ) : ℝ) : EReal) = _
  rw [relaxedEnergy_zero ref hE, zero_add, hkDistance_zero_right_sq,
    ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

include hc hi hLMS in
/-- Theorem `hk:mm` for the actual Euclidean relaxed energy. The two pointwise estimates
allow distinct flow and scheme data. Finite-energy data have locally uniform convergence
of both interpolants, and every initial measure has a single finite-energy preparation. -/
theorem hk_mm_euclidean :
    ∃ F : ℝ → HKMeasure Ω → HKMeasure Ω, FiniteEnergyMMFlow Φ lam F ∧
      ExactMMSchemeBounds Φ lam F ∧ (∀ x : HKMeasure Ω, PreparedMMData Φ F x) ∧
      ∀ τ : ℝ, 0 < τ → 0 < 1 + 2 * τ * (slopeZero E).toReal →
        ∀ x ∈ dom Φ, ∃ U : ℕ → HKMeasure Ω, U 0 = x ∧ IsMMScheme Φ τ U ∧
          ∃ u, IsGeodesicInterpolant τ U u := by
  obtain ⟨F, hF, _⟩ := hk_main_euclidean m hc hi hE he hLMS
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hbot : NeverBot Φ := fun μ ↦ relaxedEnergy_ne_bot E hE ref μ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)
  have hlsc := lowerSemicontinuous_hkEuclideanEnergy (Ω := Ω) m hE he
  have hw := prelim_rem_convexity_i_strong_weak (stronglyGeodesicallyConvex_of_univ_flow hbot hlsc hF)
  have hfull := finiteEnergyMMFlow_of_flow hbot hlsc hw hF
  exact ⟨F, hfull, exactMMSchemeBounds_of_flow hbot hlsc hw hF, hfull.prepared,
    fun _ hτ hstep _ hx ↦ hk_exists_scheme_euclidean m hc hE he hτ hstep hx⟩

include hc hi hLMS in
/-- A uniform quarter-power constant for every admissible exact HK scheme from the same
finite-energy datum, for the full printed spectral range. -/
theorem hk_mm_quarter_bound_euclidean {F : ℝ → HKMeasure Ω → HKMeasure Ω}
    (hF : IsEVIFlow Φ lam univ F) {x : HKMeasure Ω} (hx : x ∈ dom Φ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ (τ : ℝ) (U : ℕ → HKMeasure Ω), 0 < τ → τ < 1 → -12 * min lam 0 * τ ≤ 1 →
      IsMMScheme Φ τ U → U 0 = x → ∀ t ∈ Icc (0 : ℝ) T,
        dist (F t x) (piecewiseConstant τ U t) ≤ C * τ ^ (1 / 4 : ℝ) := by
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h₀ := ((EReal.bot_lt_coe e).trans_le he).ne'
  have hneg (μ : HKMeasure Ω) := energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he
  have hmass (μ : HKMeasure Ω) : (((slopeZero E).toReal * HKMeasure.hkSpace.mass μ : ℝ) : EReal) ≤
      Φ μ := relaxedEnergy_mass_lower hE ref μ (hneg μ) (EReal.coe_toReal_le h₀)
  have hbot : NeverBot Φ := fun μ ↦ relaxedEnergy_ne_bot E hE ref μ (hneg μ)
  have hlsc := lowerSemicontinuous_hkEuclideanEnergy (Ω := Ω) m hE he
  have hlam := half_lms_le_slopeZero hE he hLMS
  rw [← EReal.coe_toReal (slopeZero_lt_top E).ne h₀, EReal.coe_le_coe_iff] at hlam
  apply hk_mm' hmass hlsc (stronglyGeodesicallyConvex_of_univ_flow hbot hlsc hF)
    (by linarith) _ hx hT
  rwa [(hkEuclideanExhaustion m hc hi hE he hLMS).toExhaustion.closure_dom_eq_univ]

end Sec6

namespace Sec7

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L Λ : ℝ} (he : (e : EReal) ≤ slopeZero E)
  (hL : slopeInf E ≤ (L : EReal))
  (hLMS : LMSCondition (Module.finrank ℝ V) Λ E)

local notation "Ψ" => shkEuclideanEnergy (Ω := Ω) m hE he
local notation "ω" => (EReal.toReal (slopeInf E) - EReal.toReal (slopeZero E))
local notation "λΩ" => (Λ - 2 * EReal.toReal (slopeInf E))

include hL in
/-- Every probability has finite energy between the two actual endpoint slopes. -/
theorem shkEuclideanEnergy_bounds (x : SHKMeasure Ω) :
    ((slopeZero E).toReal : EReal) ≤ Ψ x ∧ Ψ x ≤ ((slopeInf E).toReal : EReal) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact shk_energy_bounds_of_bounded_slopes hE ref (EReal.coe_toReal_le
    ((EReal.bot_lt_coe e).trans_le he).ne') (EReal.le_coe_toReal (hL.trans_lt (EReal.coe_lt_top _)).ne) x

include hc hL in
/-- Spherical exact schemes, with a geodesic interpolant, start at every probability. -/
theorem shk_exists_scheme_euclidean {τ : ℝ} (hτ : 0 < τ) (hstep : 3 * τ * ω < 1)
    (x : SHKMeasure Ω) :
    ∃ U : ℕ → SHKMeasure Ω, U 0 = x ∧ IsMMScheme Ψ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  have hmin (z : SHKMeasure Ω) : ∃ z', IsMMStep Ψ τ z z' :=
    shk_minimiser_measure_subdomain m hΩ hE ((EReal.bot_lt_coe e).trans_le he).ne'
      (hL.trans_lt (EReal.coe_lt_top _)).ne hτ hstep z
  obtain ⟨U, h₀, hU⟩ := shk_exists_scheme hmin
    (fun z ↦ (shkEuclideanEnergy_bounds m hE he hL z).2.trans_lt (EReal.coe_lt_top _)) x
  exact ⟨U, h₀, hU, exists_isGeodesicInterpolant U hτ⟩

include hL in
/-- For all positive parameters the spherical envelope gap is in `[0,ω]`, and the real gap
tends to zero at the origin. -/
theorem shk_envelope_euclidean (x : SHKMeasure Ω) :
    (∀ σ : ℝ, 0 < σ → (Ψ x).toReal - (moreauYosida Ψ σ x).toReal ∈ Icc 0 ω) ∧
      Tendsto (fun σ : ℝ ↦ (Ψ x).toReal - (moreauYosida Ψ σ x).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hb := shkEuclideanEnergy_bounds (Ω := Ω) m hE he hL
  have hlim := shk_envelope_tendsto (lowerSemicontinuous_shkEuclideanEnergy m hE he) (fun z ↦ (hb z).1) x
  have hreal := (EReal.tendsto_toReal ((hb x).2.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le (hb x).1).ne').comp hlim
  refine ⟨fun _ hσ ↦ shk_envelope_bounds (fun z ↦ (hb z).1) (fun z ↦ (hb z).2) hσ x, ?_⟩
  simpa only [Function.comp_apply, sub_self] using (tendsto_const_nhds (x := (Ψ x).toReal)).sub hreal

include hc hL in
/-- Both sharp pointwise bounds for any spherical EVI flow on the full probability space. -/
theorem shk_mm_euclidean_of_flow {lam : ℝ} {F : ℝ → SHKMeasure Ω → SHKMeasure Ω}
    (hF : IsEVIFlow Ψ lam univ F) : FiniteEnergyMMFlow Ψ lam F ∧ ExactMMSchemeBounds Ψ lam F := by
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  have hbot : NeverBot Ψ := fun x ↦ ((EReal.bot_lt_coe _).trans_le
    (shkEuclideanEnergy_bounds m hE he hL x).1).ne'
  have hlsc := lowerSemicontinuous_shkEuclideanEnergy (Ω := Ω) m hE he
  have hw := prelim_rem_convexity_i_strong_weak (stronglyGeodesicallyConvex_of_univ_flow hbot hlsc hF)
  exact ⟨finiteEnergyMMFlow_of_flow hbot hlsc hw hF, exactMMSchemeBounds_of_flow hbot hlsc hw hF⟩

include hc hL in
/-- The quarter-power error on the sphere has a common constant for every initial probability. -/
theorem shk_mm_quarter_bound_euclidean {lam : ℝ} {F : ℝ → SHKMeasure Ω → SHKMeasure Ω}
    (hF : IsEVIFlow Ψ lam univ F) {τ : ℝ} {U : ℕ → SHKMeasure Ω} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hsmall : -12 * min lam 0 * τ ≤ 1) (hU : IsMMScheme Ψ τ U) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (F t (U 0)) (piecewiseConstant τ U t) ≤
      10 * (T + 1) ^ (1 / 4 : ℝ) * exp (-6 * min lam 0 * (T + 1)) * √ω * τ ^ (1 / 4 : ℝ) := by
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  have hb := shkEuclideanEnergy_bounds (Ω := Ω) m hE he hL
  have hbot : NeverBot Ψ := fun z ↦ ((EReal.bot_lt_coe _).trans_le (hb z).1).ne'
  have hlsc := lowerSemicontinuous_shkEuclideanEnergy (Ω := Ω) m hE he
  exact shk_mm' (fun z ↦ (hb z).1) (fun z ↦ (hb z).2) hlsc
    (stronglyGeodesicallyConvex_of_univ_flow hbot hlsc hF) hF hτ hτ₁ hsmall hU (ht.1.trans ht.2) t ht

include hc hi hL hLMS in
/-- Theorem `shk:mm` from the scalar LMS hypotheses on a possibly unbounded domain, with
the exact endpoint slope gap and without preparation of the initial probability. -/
theorem shk_mm_euclidean :
    ∃ F : ℝ → SHKMeasure Ω → SHKMeasure Ω, FiniteEnergyMMFlow Ψ λΩ F ∧
      ExactMMSchemeBounds Ψ λΩ F ∧
      (∀ τ : ℝ, 0 < τ → 3 * τ * ω < 1 → ∀ x : SHKMeasure Ω,
        ∃ U : ℕ → SHKMeasure Ω, U 0 = x ∧ IsMMScheme Ψ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u) ∧
      ∀ (τ : ℝ) (U : ℕ → SHKMeasure Ω), 0 < τ → τ < 1 → -12 * min λΩ 0 * τ ≤ 1 →
        IsMMScheme Ψ τ U → ∀ T : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
          dist (F t (U 0)) (piecewiseConstant τ U t) ≤
            10 * (T + 1) ^ (1 / 4 : ℝ) * exp (-6 * min λΩ 0 * (T + 1)) * √ω * τ ^ (1 / 4 : ℝ) := by
  obtain ⟨F, hF, _⟩ := shk_main_euclidean m hc hi hE he hL hLMS
  obtain ⟨hfull, herr⟩ := shk_mm_euclidean_of_flow m hc hE he hL hF
  exact ⟨F, hfull, herr, fun _ hτ hs ↦ shk_exists_scheme_euclidean m hc hE he hL hτ hs,
    fun _ _ hτ hτ₁ hs hU _ _ ht ↦ shk_mm_quarter_bound_euclidean m hc hE he hL hF hτ hτ₁ hs hU ht⟩

end Sec7

end EVIPaper
