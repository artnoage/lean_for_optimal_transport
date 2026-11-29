module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicBallMass
public import EVIPaper.Found.E.HKBallSemiconcavity
public import EVIPaper.Found.E.HKLocalAngles
public import EVIPaper.Found.G.SphereAngleGram
public import EVIPaper.Sec5.RegularSetInvariance
public import EVIPaper.Found.E.LETBallDensityBounds
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec5.CompactBallDensityClass
public import EVIPaper.Found.G.Geometry
public import EVIPaper.Found.G.SphericalObserverTransfer
public import EVIPaper.Sec5.SphericalDensityClass

/-! codex. Uniform ball masses on compact HK density classes yield squared-distance
semiconcavity for observers throughout their geodesic cover. The unit-radius cone
transfer yields the corresponding observer estimate on spherical density classes. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set Metric Sec2 LogEntropyTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} [CompactSpace S]

/-- The zero extension of an intrinsic HK geodesic is an ambient HK geodesic. -/
theorem isGeodesic_extend_compact {γ : ℝ → HKMeasure S} (hγ : IsGeodesic γ) :
    IsGeodesic (fun t ↦ (γ t).extend) := by
  have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed
  have hd (μ ν : HKMeasure S) : dist μ.extend ν.extend = dist μ ν :=
    hkDistance_extend hS.measurableSet μ ν
  exact ⟨fun a ha b hb ↦ by simpa only [hd] using hγ.dist_eq a ha b hb⟩

variable (m : Measure S) [IsFiniteMeasure m]

/-- Explicit ball-mass and total-mass bounds along every given geodesic. The displacement
angle at the endpoints follows from their ball masses at radius π/4. -/
theorem ballMassBoundsOn_geodesic_of_symmetricDensityClass {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → HKMeasure S} (hγ : IsGeodesic γ)
    (h₀ : γ 0 ∈ symmetricDensityClass m δ) (h₁ : γ 1 ∈ symmetricDensityClass m δ)
    (hc : 0 < δ * ballMassInf m (Real.pi / 4)) (hM : 0 < δ⁻¹ * m.real univ)
    (ρ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let D := Real.arccos (ballDensityLower (Real.pi / 4) (δ * ballMassInf m (Real.pi / 4))
      (δ⁻¹ * m.real univ))
    BallMassBoundsOn (γ t).toFiniteMeasure.toMeasure univ (ρ + D)
      (δ * ballMassInf m ρ / 4) (δ⁻¹ * m.real univ) := by
  intro D
  let Γ := fun a ↦ (γ a).extend
  have hΓ : IsGeodesic Γ := isGeodesic_extend_compact hγ
  have hS : IsClosed S := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hr : 0 < Real.pi / 4 := by positivity
  have hrπ : Real.pi / 4 < Real.pi / 2 := by linarith only [Real.pi_pos]
  have hD : D < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (ballDensityLower_pos hr hrπ hc hM)
  have hB₀ := ballMassBoundsOn_of_symmetricDensityClass m hδ.le h₀ (Real.pi / 4)
  have hB₁ := ballMassBoundsOn_of_symmetricDensityClass m hδ.le h₁ (Real.pi / 4)
  have hends (η : OrdinaryPlan (Γ 0).toFiniteMeasure (Γ 1).toFiniteMeasure)
      (hp : ∀ π : OrdinaryPlan (Γ 0).toFiniteMeasure (Γ 1).toFiniteMeasure,
        objective (Γ 0).toFiniteMeasure (Γ 1).toFiniteMeasure η.1 ≤
          objective (Γ 0).toFiniteMeasure (Γ 1).toFiniteMeasure π.1) :=
    (optimalDensityBounds_of_ballMass η hp hr hrπ hc hM hB₀.extend hB₁.extend
      ((γ 0).support_extend_subset hS) ((γ 1).support_extend_subset hS)).zeroResiduals_displacement
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (Γ 0).toFiniteMeasure (Γ 1).toFiniteMeasure zero_lt_one
  constructor
  · rw [show (γ t).toFiniteMeasure.toMeasure.real univ = _ from prelim_eq_mass_measures hγ ht]
    have hlin := add_le_add
      (mul_le_mul_of_nonneg_left hB₀.mass_le (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hB₁.mass_le ht.1)
    have hq := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sq_nonneg (hkDistance (γ 0) (γ 1)))
    simp only [measureReal_def] at hlin ⊢
    linarith only [hlin, hq]
  · intro y _
    have hb (a : ℝ) (ha : γ a ∈ symmetricDensityClass m δ) :=
      (ballMassBoundsOn_of_symmetricDensityClass m hδ.le ha ρ).le_ball y trivial
    rcases le_total t (1 / 2) with he | he
    · have hl := h.ball_mass_left hΓ hD.le hends (y : E) ρ ⟨ht.1, he⟩
      change (γ 0).extend.toFiniteMeasure.toMeasure.real _ / 4 ≤
        (γ t).extend.toFiniteMeasure.toMeasure.real _ at hl
      rw [(γ 0).extend_real_ball y ρ, (γ t).extend_real_ball y (ρ + D)] at hl
      linarith only [hl, hb 0 h₀]
    · have hl := h.ball_mass_right hΓ hD.le hends (y : E) ρ ⟨he, ht.2⟩
      change (γ 1).extend.toFiniteMeasure.toMeasure.real _ / 4 ≤
        (γ t).extend.toFiniteMeasure.toMeasure.real _ at hl
      rw [(γ 1).extend_real_ball y ρ, (γ t).extend_real_ball y (ρ + D)] at hl
      linarith only [hl, hb 1 h₁]

/-- C2. A single ball radius below the cutoff, a positive mass floor and a total-mass
cap work for the entire geodesic cover of a symmetric density class. -/
theorem exists_ballMassBoundsOn_geodCover_symmetricDensityClass [m.IsOpenPosMeasure]
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ r c M : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ 0 < c ∧ c ≤ M ∧
      ∀ w ∈ geodCover (symmetricDensityClass m δ),
        BallMassBoundsOn w.toFiniteMeasure.toMeasure univ r c M := by
  cases isEmpty_or_nonempty S with
  | inl empty =>
    refine ⟨Real.pi / 4, 1, 1, by positivity, by linarith only [Real.pi_pos], one_pos, le_rfl, ?_⟩
    intro w _
    have hz : w.toFiniteMeasure.toMeasure = 0 := Subsingleton.elim _ _
    exact ⟨by simp [hz, measureReal_def], fun x ↦ isEmptyElim x⟩
  | inr nonempty =>
    let M := δ⁻¹ * m.real univ
    let c₀ := δ * ballMassInf m (Real.pi / 4)
    let D := Real.arccos (ballDensityLower (Real.pi / 4) c₀ M)
    let ρ := (Real.pi / 2 - D) / 2
    have hc₀ : 0 < c₀ := mul_pos hδ (ballMassInf_pos m (by positivity))
    have hmass : 0 < m.real univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos m univ_nonempty).ne' (measure_ne_top _ _)
    have hM : 0 < M := mul_pos (inv_pos.mpr hδ) hmass
    have hD : D < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr
      (ballDensityLower_pos (by positivity) (by linarith only [Real.pi_pos]) hc₀ hM)
    have hρ : 0 < ρ := half_pos (sub_pos.mpr hD)
    have hα := ballMassInf_pos m hρ
    have hαM : ballMassInf m ρ ≤ m.real univ :=
      (ballMassInf_le m (Classical.choice nonempty) ρ).trans (measureReal_mono (subset_univ _))
    have hcap : δ * ballMassInf m ρ ≤ M :=
      mul_le_mul (hδ₁.trans ((one_le_inv₀ hδ).mpr hδ₁)) hαM hα.le (inv_pos.mpr hδ).le
    refine ⟨ρ + D, δ * ballMassInf m ρ / 4, M, add_pos_of_pos_of_nonneg hρ (Real.arccos_nonneg _),
      ?_, by positivity, ?_, ?_⟩
    · dsimp only [ρ]
      linarith only [hD]
    · linarith only [hcap, hM]
    · rintro _ ⟨γ, hγ, h₀, h₁, t, ht, rfl⟩
      exact ballMassBoundsOn_geodesic_of_symmetricDensityClass m hδ hγ h₀ h₁ hc₀ hM ρ ht

/-- The HK semiconcavity assertion of Proposition 5.20(a), for every observer in the
geodesic cover. The reference is any finite measure positive on nonempty open sets.
The constant depends only on the reference, the compact subdomain, and δ. -/
theorem cp_semiconc_hk_observers [m.IsOpenPosMeasure] {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ → HKMeasure S, IsGeodesic γ →
      γ 0 ∈ symmetricDensityClass m δ → γ 1 ∈ symmetricDensityClass m δ →
      ∀ w ∈ geodCover (symmetricDensityClass m δ),
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
        K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  cases isEmpty_or_nonempty S with
  | inl empty =>
    refine ⟨0, le_rfl, ?_⟩
    intro γ _ _ _ w _
    have he (t : ℝ) : γ t = w :=
      HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))
    simpa only [he, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, zero_mul, sub_zero] using
      (concaveOn_const (c := (0 : ℝ)) (convex_Icc (0 : ℝ) 1))
  | inr nonempty =>
    obtain ⟨r, c, M, hr, hrπ, hc, hcM, hcover⟩ :=
      exists_ballMassBoundsOn_geodCover_symmetricDensityClass m hδ hδ₁
    have hM := hc.trans_le hcM
    have hC := ballDensityLower_pos hr hrπ hc hM
    refine ⟨1 + 2 / ballDensityLower r c M ^ 3, by positivity, ?_⟩
    intro γ hγ h₀ h₁ w hw
    have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed
    have h := concaveOn_half_hkDistance_sq_of_ballMass (isGeodesic_extend_compact hγ) w.extend
      hr hrπ hc hM (fun t ht ↦ (hcover _ (mem_geodCover hγ h₀ h₁ ht)).extend)
      (fun t _ ↦ (γ t).support_extend_subset hS) (hcover w hw).extend (w.support_extend_subset hS)
    have hd (μ ν : HKMeasure S) : dist μ.extend ν.extend = dist μ ν :=
      hkDistance_extend hS.measurableSet μ ν
    simpa only [hd] using h

/-- The same concrete observer estimate on each indexed density class used by the
compact minimizing-movement argument. -/
theorem cp_semiconc_hk_recovery_observers [m.IsOpenPosMeasure] (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ → HKMeasure S, IsGeodesic γ →
      recoveryDensityClass m j (γ 0) → recoveryDensityClass m j (γ 1) →
      ∀ w ∈ geodCover {μ | recoveryDensityClass m j μ},
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
        K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  have hb : 1 / ((j : ℝ) + 2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hset : symmetricDensityClass m (1 / ((j : ℝ) + 2)) =
      {μ | recoveryDensityClass m j μ} := by
    ext μ
    exact mem_symmetricDensityClass_iff_recovery m j μ
  have h := cp_semiconc_hk_observers m (by positivity : 0 < 1 / ((j : ℝ) + 2)) hb
  simpa only [hset, mem_ofPred_eq] using h

end EVIPaper.Sec5

namespace EVIPaper.Sec5

open MeasureTheory Set Sec2 Real

section SphericalCover

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] (m : Measure X) [SigmaFinite m]

/-- Every spherical observer from the δ-cover, embedded at unit radius, belongs to the
HK cover of the δ/2 class. This uses the geodesic actually witnessing membership. -/
theorem toHK_mem_geodCover_half_sphericalDensityClass {δ : ℝ} (hδ : 0 < δ)
    {w : SHKMeasure X} (hw : w ∈ geodCover (sphericalDensityClass m δ)) :
    w.toHKMeasure ∈ geodCover (symmetricDensityClass m (δ / 2)) := by
  let : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨w⟩
  have hscale (r : ℝ) (hr : 0 ≤ r) (ν : SHKMeasure X) :
      SHKMeasure.metricCone.scale r ν = ν.toHKMeasure.scaleRadius r.toNNReal := by
    simp only [SHKMeasure.metricCone_scale, HKMeasure.scaleRadius, Real.toNNReal_pow hr]
  have h := UnitChord.unit_mem_geodCover_of_endpoint_radii SHKMeasure.metricCone
    SHKMeasure.sphere.baseDiamLeHalfPi (A := sphericalDensityClass m δ)
    (B := symmetricDensityClass m (δ / 2)) (fun ν hν r hr hr₂ ↦ by
      rw [hscale r (zero_le_one.trans hr)]
      exact scaleRadius_mem_half_symmetricDensityClass m hδ hν hr hr₂) hw
  simpa only [hscale 1 zero_le_one, Real.toNNReal_one, HKMeasure.scaleRadius_one] using h

/-- An HK estimate on the widened density band gives an SHK estimate with the
explicit π/2 transfer constant on the original band. -/
theorem cp_semiconc_shk_observers_of_hk {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (hHK : ∀ γ : ℝ → HKMeasure X, IsGeodesic γ →
      γ 0 ∈ symmetricDensityClass m (δ / 2) → γ 1 ∈ symmetricDensityClass m (δ / 2) →
      ∀ w ∈ geodCover (symmetricDensityClass m (δ / 2)),
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
        k / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2))
    {σ : ℝ → SHKMeasure X} (hσ : IsGeodesic σ) (h₀ : σ 0 ∈ sphericalDensityClass m δ)
    (h₁ : σ 1 ∈ sphericalDensityClass m δ) (w : SHKMeasure X)
    (hw : w ∈ geodCover (sphericalDensityClass m δ)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (σ t) w ^ 2 -
      UnitChord.observerBound (π / 2) k / 2 * dist (σ 0) (σ 1) ^ 2 * t ^ 2) := by
  let : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨w⟩
  have hπ : π / 2 < π := by linarith only [pi_pos]
  have hone (ν : SHKMeasure X) : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by
    simp [SHKMeasure.metricCone_scale]
  have hLD := SHKMeasure.sphere.dist_le_pi_div_two (σ 0) (σ 1)
  apply UnitChord.concaveOn_half_sq_of_cone SHKMeasure.metricCone hσ w (half_pos pi_pos) hπ hk
    hLD (fun t _ ↦ SHKMeasure.sphere.dist_le_pi_div_two (σ t) w)
  intro hL
  have hh := UnitChord.isGeodesicBetween_lift_equal SHKMeasure.metricCone hσ hL
    (hLD.trans_lt hπ) zero_lt_one
  have he₀ := symmetricDensityClass_subset_half m hδ h₀
  have he₁ := symmetricDensityClass_subset_half m hδ h₁
  have hcone := hHK _ hh.1 (by rw [hh.2.1, hone]; exact he₀) (by rw [hh.2.2, hone]; exact he₁)
    w.toHKMeasure (toHK_mem_geodCover_half_sphericalDensityClass m hδ hw)
  simpa only [UnitChord.coneProfile, hone] using hcone

end SphericalCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} [CompactSpace S]
  (m : Measure S) [IsFiniteMeasure m] [m.IsOpenPosMeasure]

/-- Proposition 5.20(b), squared-distance clause, for actual SHK probability measures
on compact Euclidean subdomains and a finite reference positive on nonempty open sets. -/
theorem cp_semiconc_shk_observers {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ → SHKMeasure S, IsGeodesic σ →
      σ 0 ∈ sphericalDensityClass m δ → σ 1 ∈ sphericalDensityClass m δ →
      ∀ w ∈ geodCover (sphericalDensityClass m δ),
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (σ t) w ^ 2 -
        K / 2 * dist (σ 0) (σ 1) ^ 2 * t ^ 2) := by
  obtain ⟨k, hk, hHK⟩ := cp_semiconc_hk_observers m (half_pos hδ) (by linarith only [hδ₁])
  refine ⟨UnitChord.observerBound (π / 2) k, (UnitChord.observerBound_pos (half_pos pi_pos)
    (by linarith only [pi_pos]) hk).le, fun _ hσ h₀ h₁ w hw ↦ ?_⟩
  exact cp_semiconc_shk_observers_of_hk m hδ hk hHK hσ h₀ h₁ w hw

/-- The spherical observer inequality on each compact minimizing-movement recovery class. -/
theorem cp_semiconc_shk_recovery_observers (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ → SHKMeasure S, IsGeodesic σ →
      recoveryDensityClass m j (σ 0).toHKMeasure → recoveryDensityClass m j (σ 1).toHKMeasure →
      ∀ w ∈ geodCover {ν : SHKMeasure S | recoveryDensityClass m j ν.toHKMeasure},
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (σ t) w ^ 2 -
        K / 2 * dist (σ 0) (σ 1) ^ 2 * t ^ 2) := by
  let δ : ℝ := 1 / ((j : ℝ) + 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hset : sphericalDensityClass m δ =
      {ν : SHKMeasure S | recoveryDensityClass m j ν.toHKMeasure} := by
    ext ν
    exact mem_symmetricDensityClass_iff_recovery m j ν.toHKMeasure
  have hhalf : symmetricDensityClass m (δ / 2) =
      {μ | recoveryDensityClass m (2 * j + 2) μ} :=
    Set.ext (mem_half_symmetricDensityClass_iff_recovery m j)
  obtain ⟨k, hk, hHK⟩ := cp_semiconc_hk_recovery_observers m (2 * j + 2)
  refine ⟨UnitChord.observerBound (π / 2) k, (UnitChord.observerBound_pos (half_pos pi_pos)
    (by linarith only [pi_pos]) hk).le, fun σ hσ h₀ h₁ w hw ↦ ?_⟩
  apply cp_semiconc_shk_observers_of_hk m hδ hk ?_ hσ (by simpa only [hset, mem_ofPred_eq] using h₀)
    (by simpa only [hset, mem_ofPred_eq] using h₁) w (by simpa only [hset] using hw)
  simpa only [hhalf, mem_ofPred_eq] using hHK

end EVIPaper.Sec5

/-! codex. Local angles and the geometric hypothesis in Proposition 5.20. -/

namespace EVIPaper.Sec5

open MeasureTheory Set Sec2

/-- The actual HK/SHK cone transfers the finite Gram condition to a probability.
The probability itself gives nonemptiness of the underlying space. -/
theorem gramLAC_shk_of_hk {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (ν : SHKMeasure X) {n : ℕ}
    (hg : GramLAC n ν.toHKMeasure) : GramLAC n ν := by
  let : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨ν⟩
  apply SphereAngle.gramLAC_base_of_cone SHKMeasure.metricCone
  simpa [SHKMeasure.metricCone_scale] using hg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E}

/-- Every probability on a closed Euclidean subdomain satisfies Gram m-LAC for any finite m. -/
theorem gramLAC_shk_subdomain [CompleteSpace S] (hS : MeasurableSet S)
    (ν : SHKMeasure S) (n : ℕ) : GramLAC n ν :=
  gramLAC_shk_of_hk ν (gramLAC_hk_subdomain hS ν.toHKMeasure n)

/-- The Section 5 local angle condition holds globally for SHK on each closed Euclidean subdomain. -/
theorem lac_shk_subdomain [CompleteSpace S] (hS : MeasurableSet S)
    (ν : SHKMeasure S) : LAC ν := (gramLAC_shk_subdomain hS ν 3).lac

variable [CompactSpace S] (m : Measure S) [IsFiniteMeasure m] [m.IsOpenPosMeasure]

/-- Proposition 5.20(a) on actual finite measures, including LAC at every ambient point. -/
theorem cp_semiconc_hk {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∃ K, GeomHyp K (symmetricDensityClass m δ)) ∧ ∀ μ : HKMeasure S, LAC μ := by
  have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed.measurableSet
  have hl := lac_hk_subdomain hS
  obtain ⟨k, hk, hsc⟩ := cp_semiconc_hk_observers m hδ hδ₁
  exact ⟨⟨k, hk, fun μ _ ↦ hl μ, hsc⟩, hl⟩

/-- Proposition 5.20(b) on actual probabilities, including LAC at every ambient point. -/
theorem cp_semiconc_shk {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∃ K, GeomHyp K (sphericalDensityClass m δ)) ∧ ∀ ν : SHKMeasure S, LAC ν := by
  have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed.measurableSet
  have hl := lac_shk_subdomain hS
  obtain ⟨k, hk, hsc⟩ := cp_semiconc_shk_observers m hδ hδ₁
  exact ⟨⟨k, hk, fun ν _ ↦ hl ν, hsc⟩, hl⟩

/-- The same HK constants give the Section 5 geometric field on each indexed density class
and (A1) on its finite-slope subset for every choice of energy. -/
theorem cp_semiconc_hk_indexed :
    ∃ κ : ℕ → ℝ, ∀ j, let D := fun k ↦ {μ : HKMeasure S | recoveryDensityClass m k μ}
      GeomHyp (κ j) (D j) ∧ ∀ φ : HKMeasure S → EReal, GeomHyp (κ j) (regularSet φ D j) := by
  choose κ hk hc using cp_semiconc_hk_recovery_observers m
  refine ⟨κ, fun j ↦ ?_⟩
  have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed.measurableSet
  have h : GeomHyp (κ j) {μ : HKMeasure S | recoveryDensityClass m j μ} :=
    ⟨hk j, fun μ _ ↦ lac_hk_subdomain hS μ, hc j⟩
  exact ⟨h, fun _ ↦ h.mono (fun _ hx ↦ hx.1)⟩

/-- On the probability density classes and the corresponding finite-slope subsets,
the same indexed SHK constants give the geometric field and (A1). -/
theorem cp_semiconc_shk_indexed :
    ∃ κ : ℕ → ℝ, ∀ j, let D := fun k ↦ {ν : SHKMeasure S | recoveryDensityClass m k ν.toHKMeasure}
      GeomHyp (κ j) (D j) ∧ ∀ φ : SHKMeasure S → EReal, GeomHyp (κ j) (regularSet φ D j) := by
  choose κ hk hc using cp_semiconc_shk_recovery_observers m
  refine ⟨κ, fun j ↦ ?_⟩
  have hS := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed.measurableSet
  have h : GeomHyp (κ j) {ν : SHKMeasure S | recoveryDensityClass m j ν.toHKMeasure} :=
    ⟨hk j, fun ν _ ↦ lac_shk_subdomain hS ν, hc j⟩
  exact ⟨h, fun _ ↦ h.mono (fun _ hx ↦ hx.1)⟩

end EVIPaper.Sec5
