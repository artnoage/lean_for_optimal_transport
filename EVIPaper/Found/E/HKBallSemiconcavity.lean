module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.HopfLaxCharacteristicObserverGeometry
public import EVIPaper.Found.E.HopfLaxObserverMarginals
public import EVIPaper.Found.G.GeodesicObserverConcavity

/-! codex. Integrating the physical-cone bound along characteristics gives squared
HK observer semiconcavity on the one-sided class of measures with uniform ball masses. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set PhysicalCone LogEntropyTransport Sec2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The three-time HK inequality from a common ball class, with the middle comparison
time strictly interior. The two endpoint comparison times can be in either order. -/
theorem hkDistance_sq_interpolation_of_ballMass {γ : ℝ → HKMeasure E} (hγ : IsGeodesic γ)
    (w : HKMeasure E) {S : Set E} {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hc : 0 < c) (hM : 0 < M)
    (hclass : ∀ t ∈ Icc (0 : ℝ) 1, BallMassBoundsOn (γ t).toFiniteMeasure.toMeasure S r c M)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).toFiniteMeasure.toMeasure.support ⊆ S)
    (hw : BallMassBoundsOn w.toFiniteMeasure.toMeasure S r c M)
    (sw : w.toFiniteMeasure.toMeasure.support ⊆ S)
    {a b θ : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1)
    (hs : (1 - θ) * a + θ * b ∈ Ioo 0 1) :
    (1 - θ) * hkDistance (γ a) w ^ 2 + θ * hkDistance (γ b) w ^ 2 ≤
      hkDistance (γ ((1 - θ) * a + θ * b)) w ^ 2 +
        (1 + 2 / ballDensityLower r c M ^ 3) * θ * (1 - θ) * hkDistance (γ a) (γ b) ^ 2 := by
  let s := (1 - θ) * a + θ * b
  let C := ballDensityLower r c M
  have hC : 0 < C := ballDensityLower_pos hr hrπ hc hM
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  let v := fun x ↦ dualSourcePotential 1 (f x)
  have hv (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ v x := half_floor_le_dualSourcePotential_one (f x)
  obtain ⟨η, _, hmin⟩ := exists_ordinaryPlan_minimizes (γ s).toFiniteMeasure w.toFiniteMeasure
  have hm := (minimizes_on_ordinaryPlans_iff η).mpr hmin
  have hd := optimalDensityBounds_of_ballMass η hm hr hrπ hc hM (hclass s hs') hw (hsupp s hs') sw
  obtain ⟨P, _, _⟩ := exists_unitObserverPlan_of_minimizes η hm hC
    hd.source_density hd.target_density hd.displacement
  let point := fun (t : ℝ) (z : E × E) ↦ hopfLaxCharacteristicConePoint s t v z.1
  have hmeas (t : ℝ) : Measurable (point t) :=
    measurable_hopfLaxCharacteristicConePoint_fst hs.1 hs.2 hv t
  have hg := h.ae_characteristic_observer_interpolation_of_ballMass hγ hs.1 hs.2 hr hrπ hc hM
    (hclass s hs') (hclass 0 zero_mem_unit) (hclass 1 one_mem_unit)
    (hsupp s hs') (hsupp 0 zero_mem_unit) (hsupp 1 one_mem_unit)
  rw [← P.first] at hg
  have hx := ae_of_ae_map (f := @Prod.fst E E) measurable_fst.aemeasurable hg
  have hpair := P.characteristicPlan_optimal h hγ hs.1 hs.2 ha hb
  apply hkDistance_sq_interpolation_of_integral_label_inequality P.labels (hmeas a) (hmeas b)
    (hmeas s) P.measurable_observer (P.homogeneous_characteristic h hγ hs.1 hs.2 ha)
    (P.homogeneous_characteristic h hγ hs.1 hs.2 hb)
    (P.homogeneous_characteristic h hγ hs.1 hs.2 hs') P.homogeneous_observer
    hpair.2 (P.characteristic_self_cost (γ := γ) (s := s) v) hθ
  filter_upwards [hx, P.bounds] with z hgeom hobs
  exact hgeom z.2 (P.radius z) hobs.2.2 ⟨hobs.1, hobs.2.1⟩ a ha b hb θ hθ

/-- The corrected half-squared HK distance to every observer in the one-sided ball
class is concave along a geodesic in the class, with the explicit constant 1+2/C³. -/
theorem concaveOn_half_hkDistance_sq_of_ballMass {γ : ℝ → HKMeasure E} (hγ : IsGeodesic γ)
    (w : HKMeasure E) {S : Set E} {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hc : 0 < c) (hM : 0 < M)
    (hclass : ∀ t ∈ Icc (0 : ℝ) 1, BallMassBoundsOn (γ t).toFiniteMeasure.toMeasure S r c M)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).toFiniteMeasure.toMeasure.support ⊆ S)
    (hw : BallMassBoundsOn w.toFiniteMeasure.toMeasure S r c M)
    (sw : w.toFiniteMeasure.toMeasure.support ⊆ S) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
      (1 + 2 / ballDensityLower r c M ^ 3) / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) :=
  hγ.concaveOn_of_interior_observer_bounds w _ (fun _ ha _ hb _ hθ hs ↦
    hkDistance_sq_interpolation_of_ballMass hγ w hr hrπ hc hM hclass hsupp hw sw ha hb hθ hs)

end EVIPaper
