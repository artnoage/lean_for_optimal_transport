module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Inst.Sec5.ActualCompactFlow
public import EVIPaper.Sec6.CompactHKTightness
public import EVIPaper.Sec6.NestedHKDomains
public import EVIPaper.Sec2.ZeroDimensionalConvexity
public import EVIPaper.Inst.Sec2.LMSSufficiency
public import EVIPaper.Found.M.ConvexSupport

/-!
# Euclidean compact subdomains in Proposition `hk:tight`

The restricted Haar reference of a convex body has full support. The LMS condition gives
weak geodesic convexity for the same relaxed energy used in the scheme estimates. Closed-ball
exhaustions retain these properties once the first body has interior. Their cutoff is the
ambient norm, including when the origin lies outside the domain.

Author: codex
-/

@[expose] public section

namespace EVIPaper.Sec6

open MeasureTheory Metric Set Sec2 Sec5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
/-- Restriction of a measure positive on ambient open sets is positive on every relatively
open nonempty subset of a measurable convex body with nonempty interior. -/
theorem isOpenPosMeasure_comap_convex (m : Measure V) [m.IsOpenPosMeasure] {K : Set V}
    (hK : MeasurableSet K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    (m.comap (Subtype.val : K → V)).IsOpenPosMeasure :=
  EVIPaper.isOpenPosMeasure_comap_convex m hK hc hi

variable [FiniteDimensional ℝ V] {E : ℝ → ℝ} {e lam : ℝ}

/-- Proposition `hk:tight` on a compact Euclidean subdomain with a finite reference positive on
open sets. The same flow satisfies the quantitative minimizing-movement and tightness estimates. -/
theorem hk_tight_compact_measure {K : Set V} [CompactSpace K] (m : Measure K)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] (hE : IsEnergyDensity E)
    (he : (e : EReal) ≤ slopeZero E) :
    let φ := fun μ : HKMeasure K ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he)
    WeaklyGeodesicallyConvex φ lam →
      ∃ F, FiniteEnergyMMFlow φ lam F ∧ HKFlowTightBounds φ e F := by
  intro φ hw
  obtain ⟨⟨F, hF⟩, τe, hτe, hex⟩ := cp_main_hk_finite_energy m hE hw
  refine ⟨F, hF, hk_tight_of_finiteEnergyMMFlow m hE he hF
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE) hτe ?_⟩
  intro τ hτ hτs x hx
  obtain ⟨U, hU₀, hU, _⟩ := hex hτ hτs x hx
  exact ⟨U, hU₀, hU⟩

/-- Compact-domain hypotheses for Proposition `hk:tight` with an arbitrary ambient Haar
normalization. The scalar LMS sufficiency theorem is stated in positive ambient dimension. -/
theorem hk_compact_subdomain_hypotheses (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hd : 0 < Module.finrank ℝ V) (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ref.IsOpenPosMeasure ∧ WeaklyGeodesicallyConvex (fun μ : HKMeasure K ↦
      relaxedEnergy E hE ref μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)) lam := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  refine ⟨isOpenPosMeasure_comap_convex m hK.measurableSet hc hi, ?_⟩
  let : GeodesicSpace (HKMeasure K) := hk_geodesicSpace_closed_convex hK.isClosed hc
  exact prelim_rem_convexity_i_strong_weak
    (lmsSufficiency_relaxedEnergy_subdomain m hK.isClosed hE (Or.inl inferInstance) lam hE hd hLMS)

/-- Compact-domain hypotheses for Proposition `hk:tight` with an arbitrary ambient Haar
normalization. In dimension zero, the reference with positive mass generates the entire HK ray. -/
theorem hk_compact_subdomain_hypotheses_all_dimensions (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ref.IsOpenPosMeasure ∧ WeaklyGeodesicallyConvex (fun μ : HKMeasure K ↦
      relaxedEnergy E hE ref μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)) lam := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hzero | hpos
  · let : Subsingleton V := Module.finrank_zero_iff.mp hzero
    let : Nonempty K := (hi.mono interior_subset).to_subtype
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let : ref.IsOpenPosMeasure := isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
    let : GeodesicSpace (HKMeasure K) := hk_geodesicSpace_closed_convex hK.isClosed hc
    refine ⟨inferInstance, prelim_rem_convexity_i_strong_weak ?_⟩
    exact stronglyGeodesicallyConvex_hk_of_subsingleton ref (NeZero.ne ref) hE (hzero ▸ hLMS)
  · exact hk_compact_subdomain_hypotheses m hK hc hi hE he hpos hLMS

/-- Proposition `hk:tight` on a compact convex body with its restricted Haar reference. -/
theorem hk_tight_compact_subdomain (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hd : 0 < Module.finrank ℝ V) (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := fun μ : HKMeasure K ↦ relaxedEnergy E hE ref μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)
    ∃ F, FiniteEnergyMMFlow φ lam F ∧ HKFlowTightBounds φ e F := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  obtain ⟨hopen, hw⟩ := hk_compact_subdomain_hypotheses m hK hc hi hE he hd hLMS
  let : ref.IsOpenPosMeasure := hopen
  exact hk_tight_compact_measure ref hE he hw

/-- Proposition `hk:tight` on a compact convex body with its restricted Haar reference,
including ambient dimension zero. -/
theorem hk_tight_compact_subdomain_all_dimensions (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := fun μ : HKMeasure K ↦ relaxedEnergy E hE ref μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)
    ∃ F, FiniteEnergyMMFlow φ lam F ∧ HKFlowTightBounds φ e F := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  obtain ⟨hopen, hw⟩ := hk_compact_subdomain_hypotheses_all_dimensions m hK hc hi hE he hLMS
  let : ref.IsOpenPosMeasure := hopen
  exact hk_tight_compact_measure ref hE he hw

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
/-- Any set with interior has a positive first exhaustion radius with interior. -/
theorem exists_hk_ball_subdomain_interior {Ω : Set V} (hi : (interior Ω).Nonempty) :
    ∃ Rmin : ℝ, 0 < Rmin ∧ (interior (Ω ∩ closedBall 0 Rmin)).Nonempty := by
  obtain ⟨x, hx⟩ := hi
  refine ⟨‖x‖ + 1, by positivity, x, ?_⟩
  rw [interior_inter]
  exact ⟨hx, ball_subset_interior_closedBall (by simp [mem_ball])⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- Compactness, convexity and interior for every truncation beyond the first radius with
interior. No assumption on the location of the origin is needed. -/
theorem hk_ball_subdomain_geometry {Ω : Set V} (hΩ : IsClosed Ω) (hc : Convex ℝ Ω)
    {Rmin R : ℝ} (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R) :
    IsCompact (Ω ∩ closedBall 0 R) ∧ Convex ℝ (Ω ∩ closedBall 0 R) ∧
      (interior (Ω ∩ closedBall 0 R)).Nonempty :=
  ⟨(isCompact_closedBall _ _).inter_left hΩ, hc.inter (convex_closedBall _ _),
    hi.mono (interior_mono (inter_subset_inter_right Ω (closedBall_subset_closedBall hR)))⟩

/-- The LMS and reference hypotheses for the actual ball exhaustion `Ω_R`. -/
theorem hk_ball_subdomain_hypotheses (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hd : 0 < Module.finrank ℝ V) (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let K := Ω ∩ closedBall 0 R
    let hK : IsCompact K := (hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ref.IsOpenPosMeasure ∧ WeaklyGeodesicallyConvex (fun μ : HKMeasure K ↦
      relaxedEnergy E hE ref μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)) lam := by
  obtain ⟨hK, hcv, hinterior⟩ := hk_ball_subdomain_geometry hΩ hc hi hR
  exact hk_compact_subdomain_hypotheses m hK hcv hinterior hE he hd hLMS

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The height used on an intrinsic subdomain is the norm in the ambient vector space. -/
theorem hk_subdomain_norm_lipschitz (K : Set V) : LipschitzWith 1 (fun x : K ↦ ‖(x : V)‖) := by
  simpa only [one_mul, Function.comp_def] using
    (lipschitzWith_one_norm (E := V)).comp (isometry_subtype_coe (s := K)).lipschitzWith

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The outer tail includes the boundary sphere, as in `hk:eq-tail`. -/
theorem hk_subdomain_norm_outer_eq (K : Set V) (ρ : ℝ) :
    {x : K | ρ ≤ ‖(x : V)‖} = (Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_ball, dist_zero_right, not_lt]

omit [BorelSpace V] in
/-- A measure supported on the closed ambient ball has zero integral against the norm cutoff
at all radii `ρ ≥ 2R₀` with `ρ > 0`. -/
theorem hk_subdomain_norm_cutoff_zero {K : Set V} (μ : Measure K) {R₀ ρ : ℝ} (hρ : 0 < ρ)
    (hlarge : 2 * R₀ ≤ ρ) (hs : μ.support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀) :
    (∫ x, radialTailCutoff ρ (fun y : K ↦ ‖(y : V)‖) x ∂μ) = 0 := by
  apply integral_radialTailCutoff_eq_zero_of_ae μ hρ
  filter_upwards [μ.support_mem_ae] with x hx
  have hn : ‖(x : V)‖ ≤ R₀ := by simpa [mem_closedBall] using hs hx
  linarith

/-- Proposition 6.3 in every dimension for the printed exhaustion by `Ω ∩ closedBall 0 R`. The initial support
can meet the inner sphere, and the outer mass includes the sphere of radius `ρ`. The constants
in all three estimates depend only on the initial mass, initial energy, time horizon and slope. -/
theorem hk_tight_ball_subdomain_all_dimensions (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let K := Ω ∩ closedBall 0 R
    let hK : IsCompact K := (hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := fun μ : HKMeasure K ↦ relaxedEnergy E hE ref μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)
    ∃ F, FiniteEnergyMMFlow φ lam F ∧ ∀ x ∈ dom φ, ∀ T t : ℝ, t ∈ Icc 0 T →
      let M : ℝ := x.toFiniteMeasure.mass
      let k := hkTightK e T
      let D := hkTightD e T (φ x).toReal M
      let y := F t x
      (y.toFiniteMeasure.mass : ℝ) ≤ k * M ∧
        ((-max (-e) 0 * k * M : ℝ) : EReal) ≤ φ y ∧ φ y ≤ φ x ∧
        ∀ R₀ : ℝ, x.toFiniteMeasure.toMeasure.support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀ →
          ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
            y.toFiniteMeasure.toMeasure.real ((Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ) ≤
              Real.pi * (k ^ 2 * Real.sqrt k) * Real.sqrt (M * T * D) / ρ := by
  intro K hK hspace ref hfin φ
  obtain ⟨_, hcv, hinterior⟩ := hk_ball_subdomain_geometry hΩ hc hi hR
  obtain ⟨F, hF, htight⟩ := hk_tight_compact_subdomain_all_dimensions m hK hcv hinterior hE he hLMS
  refine ⟨F, hF, ?_⟩
  intro x hx T t ht
  obtain ⟨hm, hlo, hup, htail⟩ := htight x hx T t ht
  refine ⟨hm, hlo, hup, fun R₀ hs ρ hρ hlarge ↦ ?_⟩
  rw [← hk_subdomain_norm_outer_eq]
  apply htail _ (hk_subdomain_norm_lipschitz K) R₀ ρ hρ hlarge
  filter_upwards [x.toFiniteMeasure.toMeasure.support_mem_ae] with z hz
  simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hs hz

/-- Proposition 6.3 for the printed exhaustion by `Ω ∩ closedBall 0 R`. The initial support
can meet the inner sphere, and the outer mass includes the sphere of radius `ρ`. The constants
in all three estimates depend only on the initial mass, initial energy, time horizon and slope. -/
theorem hk_tight_ball_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
    (hd : 0 < Module.finrank ℝ V) (hLMS : LMSCondition (Module.finrank ℝ V) lam E) :
    let K := Ω ∩ closedBall 0 R
    let hK : IsCompact K := (hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := fun μ : HKMeasure K ↦ relaxedEnergy E hE ref μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)
    ∃ F, FiniteEnergyMMFlow φ lam F ∧ ∀ x ∈ dom φ, ∀ T t : ℝ, t ∈ Icc 0 T →
      let M : ℝ := x.toFiniteMeasure.mass
      let k := hkTightK e T
      let D := hkTightD e T (φ x).toReal M
      let y := F t x
      (y.toFiniteMeasure.mass : ℝ) ≤ k * M ∧
        ((-max (-e) 0 * k * M : ℝ) : EReal) ≤ φ y ∧ φ y ≤ φ x ∧
        ∀ R₀ : ℝ, x.toFiniteMeasure.toMeasure.support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀ →
          ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
            y.toFiniteMeasure.toMeasure.real ((Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ) ≤
              Real.pi * (k ^ 2 * Real.sqrt k) * Real.sqrt (M * T * D) / ρ := by
  intro K hK hspace ref hfin φ
  obtain ⟨_, hcv, hinterior⟩ := hk_ball_subdomain_geometry hΩ hc hi hR
  obtain ⟨F, hF, htight⟩ := hk_tight_compact_subdomain m hK hcv hinterior hE he hd hLMS
  refine ⟨F, hF, ?_⟩
  intro x hx T t ht
  obtain ⟨hm, hlo, hup, htail⟩ := htight x hx T t ht
  refine ⟨hm, hlo, hup, fun R₀ hs ρ hρ hlarge ↦ ?_⟩
  rw [← hk_subdomain_norm_outer_eq]
  apply htail _ (hk_subdomain_norm_lipschitz K) R₀ ρ hρ hlarge
  filter_upwards [x.toFiniteMeasure.toMeasure.support_mem_ae] with z hz
  simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hs hz

section Unbounded

open Topology

variable {Ω : Set V} [hΩ : IsClosed Ω] (m : Measure V) [m.IsAddHaarMeasure]
  (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  (hE : IsEnergyDensity E) (he : (e : EReal) ≤ slopeZero E)
  (hLMS : LMSCondition (Module.finrank ℝ V) lam E)

local notation "gΩ" => (fun z : Ω ↦ ‖(z : V)‖)

/-- The relaxed internal energy on a closed domain with the induced ambient Haar reference. -/
noncomputable def hkEuclideanEnergy (μ : HKMeasure Ω) : EReal :=
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  relaxedEnergy E hE ref μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ref μ he)

local notation "ΦΩ" => hkEuclideanEnergy (Ω := Ω) m hE he

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V]
  [IsClosed Ω] in
/-- One plus the distance from the origin to the interior. The greatest-lower-bound
description selects the same value for every witness of nonempty interior. -/
noncomputable def hkEuclideanRmin : ℝ :=
  let d : {r : ℝ // IsGLB ((dist (0 : V) ·) '' interior Ω) r} :=
    ⟨infDist 0 (interior Ω), Metric.isGLB_infDist hi⟩
  d.1 + 1

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V]
  [IsClosed Ω] in
theorem hkEuclideanRmin_spec :
    0 < hkEuclideanRmin hi ∧ (interior (Ω ∩ closedBall 0 (hkEuclideanRmin hi))).Nonempty := by
  have hd : 0 ≤ infDist (0 : V) (interior Ω) := infDist_nonneg
  have hlt : infDist (0 : V) (interior Ω) < hkEuclideanRmin hi := by
    simp [hkEuclideanRmin]
  obtain ⟨x, hx, hdist⟩ := (infDist_lt_iff hi).mp hlt
  refine ⟨hd.trans_lt hlt, x, ?_⟩
  rw [interior_inter]
  exact ⟨hx, ball_subset_interior_closedBall (by simpa only [mem_ball, dist_comm x 0] using hdist)⟩

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [IsClosed Ω] in
include hc in
/-- If the domain meets the closed ball of radius R₀, its first admissible exhaustion
radius is at most R₀ + 1. The point may lie on either boundary. -/
theorem hkEuclideanRmin_le_of_nonempty_ball {R₀ : ℝ} (hx : ∃ x ∈ Ω, ‖x‖ ≤ R₀) :
    hkEuclideanRmin hi ≤ R₀ + 1 := by
  obtain ⟨x, hx, hnorm⟩ := hx
  have hclose : x ∈ closure (interior Ω) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  have hd := infDist_le_dist_of_mem (x := (0 : V)) hclose
  rw [infDist_closure, dist_zero_left] at hd
  exact add_le_add (hd.trans hnorm) (le_refl 1)

include hc hLMS in
/-- All sufficiently large intrinsic subdomains carry their compact EVI flows and the same
quantitative mass, energy and tail bounds. The exterior height is the ambient Euclidean norm. -/
theorem hk_intrinsic_ball_family {Rmin : ℝ}
    (hiMin : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) :
    ∃ F : (R : ℝ) → ℝ → HKMeasure (hkExhaustionSet gΩ R) → HKMeasure (hkExhaustionSet gΩ R),
      ∀ R : ℝ, Rmin ≤ R →
        let : IsClosed (hkExhaustionSet gΩ R) := hkNestedSet_isClosed Ω R
        IsEVIFlow (ΦΩ ∘ HKMeasure.extend) lam univ (F R) ∧
          HKFlowTightBounds (ΦΩ ∘ HKMeasure.extend) e (F R) := by
  classical
  have hex (R : ℝ) :
      ∃ F : ℝ → HKMeasure (hkExhaustionSet gΩ R) → HKMeasure (hkExhaustionSet gΩ R),
        Rmin ≤ R →
          let : IsClosed (hkExhaustionSet gΩ R) := hkNestedSet_isClosed Ω R
          IsEVIFlow (ΦΩ ∘ HKMeasure.extend) lam univ F ∧
            HKFlowTightBounds (ΦΩ ∘ HKMeasure.extend) e F := by
    by_cases hR : Rmin ≤ R
    · obtain ⟨hK, hcK, hiK⟩ := hk_ball_subdomain_geometry hΩ hc hiMin hR
      let : CompactSpace (Ω ∩ closedBall (0 : V) R : Set V) := isCompact_iff_compactSpace.mp hK
      let : IsClosed (Ω ∩ closedBall (0 : V) R : Set V) := hK.isClosed
      obtain ⟨S, hS, ht⟩ := hk_tight_compact_subdomain_all_dimensions m hK hcK hiK hE he hLMS
      obtain ⟨F, hF⟩ := hk_nested_flow_of_compact Ω R m hE he ⟨S, hS.flow, ht⟩
      exact ⟨F, fun _ ↦ hF⟩
    · exact ⟨fun _ z ↦ z, fun h ↦ (hR h).elim⟩
  choose F hF using hex
  exact ⟨F, hF⟩

/-- The actual exhaustion of `HKMeasure Ω` by the compact Euclidean ball domains, constructed
from the scalar LMS condition and the real slope bound at zero. -/
noncomputable def hkEuclideanExhaustion : HKExhaustion HKMeasure.hkSpace ΦΩ lam e := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have h := hk_intrinsic_ball_family m hc hE he hLMS (hkEuclideanRmin_spec hi).2
  exact hkMeasureExhaustion_of_intrinsic ref hE he gΩ (hk_subdomain_norm_lipschitz Ω)
    h.choose (hkEuclideanRmin hi) h.choose_spec

local notation "JΩ" => hkEuclideanExhaustion m hc hi hE he hLMS

/-- This exhaustion uses the closed norm balls, restriction without normalization, and the
mass outside the ball. -/
theorem hkEuclideanExhaustion_parameters :
    (JΩ).XR = hkExhaustionXR gΩ ∧ (JΩ).P = hkExhaustionP gΩ ∧
      (JΩ).tail = hkExhaustionTail gΩ ∧ (JΩ).Rmin = hkEuclideanRmin hi :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lowerSemicontinuous_hkEuclideanEnergy : LowerSemicontinuous ΦΩ := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hE he).1

/-- Proposition `hk:cauchy` with the printed radius threshold and a uniform constant
depending only on the time horizon, convexity, slope, initial energy and initial mass. -/
theorem hk_cauchy_euclidean {μ₀ : HKMeasure Ω} {R₀ R R' T t : ℝ}
    (hsupp : μ₀.toFiniteMeasure.toMeasure.support ⊆ hkExhaustionSet gΩ R₀) (hμ : μ₀ ∈ dom ΦΩ)
    (hR : max (2 * R₀) (max 1 (hkEuclideanRmin hi)) ≤ R) (hRR : R ≤ R') (ht : t ∈ Icc 0 T) :
    dist ((JΩ).S R t μ₀) ((JΩ).S R' t μ₀) ≤
      hkExhaustionRateConstant T lam e (ΦΩ μ₀).toReal μ₀.toFiniteMeasure.mass *
        R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨hXR, _, htail, hstart⟩ := hkEuclideanExhaustion_parameters m hc hi hE he hLMS
  have hmin := (le_max_right 1 (hkEuclideanRmin hi)).trans ((le_max_right _ _).trans hR)
  have h₁ := (le_max_left 1 (hkEuclideanRmin hi)).trans ((le_max_right _ _).trans hR)
  have h₂ : 2 * R₀ ≤ R := (le_max_left _ _).trans hR
  have hinner : R₀ ≤ R := by linarith
  have hmem := (hkExhaustionXR_iff_support (hk_subdomain_norm_lipschitz Ω).continuous).2 hsupp
  have h := hk_intrinsic_ball_family m hc hE he hLMS (hkEuclideanRmin_spec hi).2
  let F := h.choose
  have hS (Q : ℝ) : (JΩ).S Q = extendFlow (HKMeasure.extend (s := hkExhaustionSet gΩ Q)) (F Q) := rfl
  have hbounds (Q : ℝ) (hQ : R ≤ Q) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :=
    hkExhaustion_bounds_of_intrinsic (hk_subdomain_norm_lipschitz Ω) (hinner.trans hQ)
      (h.choose_spec Q (hmin.trans hQ)).2 hmem hμ hs
  apply (JΩ).dist_le_of_mass_tail (lowerSemicontinuous_hkEuclideanEnergy m hE he)
    (hstart ▸ hmin) h₁ hRR ⟨hXR ▸ hkExhaustionXR_mono gΩ hinner hmem, hμ⟩ _ _ ht
  · intro Q hQ s hs
    rw [hS]
    exact (hbounds Q hQ s hs).1
  · intro s hs
    rw [htail, hS]
    exact (hbounds R' hRR s hs).2 R (zero_lt_one.trans_le h₁) h₂

/-- Theorem `hk:main` on a possibly unbounded Euclidean convex body. The flow and the
uniform-in-time ball approximation exist for every finite measure. Compactly supported
finite-energy data have the specified rate for every radius above the displayed threshold. -/
theorem hk_main_euclidean :
    ∃ S : ℝ → HKMeasure Ω → HKMeasure Ω, IsEVIFlow ΦΩ lam univ S ∧
      (∀ μ₀ : HKMeasure Ω, ∀ u : ℝ → HKMeasure Ω, IsEVISolution ΦΩ lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ μ₀ ν₀ : HKMeasure Ω, ∀ t : ℝ, 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀) ∧
      (∀ μ₀ : HKMeasure Ω, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist ((JΩ).S R t (hkExhaustionP gΩ R μ₀)) (S t μ₀) ≤ η) ∧
      ∀ (R₀ : ℝ) (μ₀ : HKMeasure Ω), μ₀.toFiniteMeasure.toMeasure.support ⊆ hkExhaustionSet gΩ R₀ →
        μ₀ ∈ dom ΦΩ → ∀ T : ℝ, 0 < T → ∀ R : ℝ, max (2 * R₀) (max 1 (hkEuclideanRmin hi)) ≤ R →
          ∀ t ∈ Icc (0 : ℝ) T, dist ((JΩ).S R t μ₀) (S t μ₀) ≤
            hkExhaustionRateConstant T lam e (ΦΩ μ₀).toReal μ₀.toFiniteMeasure.mass *
              R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨S, hS, hu, hcS, hconv, _⟩ :=
    hk_main JΩ (lowerSemicontinuous_hkEuclideanEnergy m hE he)
  obtain ⟨_, hP, _, _⟩ := hkEuclideanExhaustion_parameters m hc hi hE he hLMS
  simp only [(JΩ).toExhaustion.closure_dom_eq_univ, mem_univ, forall_true_left, hP] at hS hu hcS hconv
  refine ⟨S, hS, hu, hcS, hconv, ?_⟩
  intro R₀ μ₀ hsupp hμ T hT R hR t ht
  have hmem := (hkExhaustionXR_iff_support (hk_subdomain_norm_lipschitz Ω).continuous).2 hsupp
  have hlim : Filter.Tendsto (fun Q : ℝ ↦ (JΩ).S Q t μ₀) Filter.atTop (𝓝 (S t μ₀)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨Rs, hRs⟩ := hconv μ₀ T hT (ε / 2) (by positivity)
    refine ⟨max Rs R₀, fun Q hQ ↦ ?_⟩
    have hp := hkExhaustionP_eq_self_of_mem (hkExhaustionXR_mono gΩ ((le_max_right _ _).trans hQ) hmem)
    have hdist := hRs Q ((le_max_left _ _).trans hQ) t ht
    rw [hp] at hdist
    exact hdist.trans_lt (half_lt_self hε)
  apply le_of_tendsto (tendsto_const_nhds.dist hlim)
  filter_upwards [Filter.eventually_ge_atTop R] with Q hQ
  exact hk_cauchy_euclidean m hc hi hE he hLMS hsupp hμ hR hQ ht

end Unbounded

end EVIPaper.Sec6
