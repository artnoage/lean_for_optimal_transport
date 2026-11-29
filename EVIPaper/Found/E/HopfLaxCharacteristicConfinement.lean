module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicEndpoints
public import EVIPaper.Found.E.LETTightOptimality
public import EVIPaper.Found.M.DensityTransportNull
public import EVIPaper.Found.Defs.Subdomain
public import Mathlib.MeasureTheory.Measure.Support

/-! Author: codex. Confinement of the deterministic physical-cone lift of a given
HK geodesic on one Borel set of labels for the entire closed time interval (R8). -/

@[expose] public section

namespace EVIPaper.CharacteristicConfinement

open MeasureTheory Set PhysicalCone LogEntropyTransport ConeCoordinates
open scoped NNReal

private theorem project_mem_subcone {X : Type*} {S : Set X} {x : X} (hx : x ∈ S)
    (r : ℝ≥0) : project (x, r) ∈ range (PhysicalCone.subtypeInclusion (s := S)) := by
  refine ⟨project (⟨x, hx⟩, r), ?_⟩
  rcases (NNReal.coe_nonneg r).eq_or_lt with h | h
  · simp only [project, ← h, scale_zero]
    rfl
  · simp only [project, unitLift, scale_positive h]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a contact label, membership of the surviving endpoint bases suffices.
When the gradient vanishes the base is fixed, and at least one endpoint survives. -/
private theorem targets_mem_convex {S : Set E} (hS : Convex ℝ S)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v)
    (h₀ : 0 < hopfLaxCharacteristicGrowth s 0 u x → hopfLaxCharacteristicMap s 0 u x ∈ S)
    (h₁ : 0 < hopfLaxCharacteristicGrowth s 1 u x → hopfLaxCharacteristicMap s 1 u x ∈ S)
    {t : ℝ} (ht : t ∈ Icc 0 1) : hopfLaxCharacteristicMap s t u x ∈ S := by
  by_cases hg : hopfLaxContactGradient s u x = 0
  · have fixed (i : ℝ) : hopfLaxCharacteristicMap s i u x = x := by
      simp [hopfLaxCharacteristicMap, hg]
    have survives : 0 < hopfLaxCharacteristicGrowth s 0 u x ∨
        0 < hopfLaxCharacteristicGrowth s 1 u x := by
      by_contra! h
      apply hopfLaxCharacteristicConePoint_endpoints_not_both_zero ⟨hs.le, hs'.le⟩ u x
      simpa only [radius_hopfLaxCharacteristicConePoint] using
        And.intro (le_antisymm h.1 (hopfLaxCharGrowth_nonneg _ _ _))
          (le_antisymm h.2 (hopfLaxCharGrowth_nonneg _ _ _))
    rw [fixed] at h₀ h₁ ⊢
    exact survives.elim h₀ h₁
  · have factor {i : ℝ} (hi : i ∈ Icc 0 1) :
        0 < hopfLaxCharFactor (i - s) (forwardHopfLax s u x).toReal :=
      (hopfLaxCharFactor_forward_nonneg hs hs' hi hu x).lt_of_ne fun hz ↦
        hg (hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' hi hu hls hus huv hx hz.symm)
    have hf₀ := factor Sec2.zero_mem_unit
    have hf₁ := factor Sec2.one_mem_unit
    exact hopfLaxCharTarget_mem_convex hS (hopfLaxContactGradient s u x) x
      ⟨sub_le_sub_right ht.1 s, sub_le_sub_right ht.2 s⟩ hf₀ hf₁
      (h₀ (hopfLaxCharGrowth_pos _ hf₀)) (h₁ (hopfLaxCharGrowth_pos _ hf₁))

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E}

/-- One conull Borel label set for every time, assuming only that each endpoint
measure is carried by the convex set. No absolute continuity or positive-mass
hypothesis is imposed on the measures. -/
theorem exists_confined_labels {f g : E → EReal}
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {S : Set E} (hS : Convex ℝ S)
    (h₀ : ∀ᵐ y ∂(γ 0).toFiniteMeasure.toMeasure, y ∈ S)
    (h₁ : ∀ᵐ y ∂(γ 1).toFiniteMeasure.toMeasure, y ∈ S) :
    let u := fun y ↦ dualSourcePotential 1 (f y)
    ∃ Y : Set E, MeasurableSet Y ∧ (γ s).toFiniteMeasure.toMeasure Yᶜ = 0 ∧
      ∀ x ∈ Y, Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t u x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, hopfLaxCharacteristicConePoint s t u x ∈
          range (PhysicalCone.subtypeInclusion (s := S)) := by
  intro u
  let v := fun y ↦ dualTargetPotential 1 (g y)
  have hu y : ((-1 / 2 : ℝ) : EReal) ≤ u y := half_floor_le_dualSourcePotential_one _
  have hls : LowerSemicontinuous u := lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1
  have hus : UpperSemicontinuous v := upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have surviving {i : ℝ} (hi : i ∈ Icc 0 1)
      (hc : ∀ᵐ y ∂(γ i).toFiniteMeasure.toMeasure, y ∈ S) :
      ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, 0 < hopfLaxCharacteristicGrowth s i u x →
        hopfLaxCharacteristicMap s i u x ∈ S := by
    have hpull := transportGrowthMeasure_ae_pullback (measurable_hopfLaxCharacteristicMap hs hs' hu i)
      (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu i)
      ((h.characteristic_monge hγ hs hs' hi).weightedImage) hc
    filter_upwards [hpull] with x hx hpos
    exact hx (Real.toNNReal_pos.mpr hpos).ne'
  let Good (x : E) := Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t u x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, hopfLaxCharacteristicConePoint s t u x ∈
      range (PhysicalCone.subtypeInclusion (s := S))
  have conull : ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, Good x := by
    filter_upwards [h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩,
      surviving Sec2.zero_mem_unit h₀, surviving Sec2.one_mem_unit h₁] with x hx hx₀ hx₁
    refine ⟨(hopfLaxCharacteristicConePoint_isGeodesic hs hs' hu hls hus huv hx).1, ?_⟩
    intro t ht
    exact project_mem_subcone (targets_mem_convex hS hs hs' hu hls hus huv hx hx₀ hx₁ ht) _
  obtain ⟨N, hN, hNm, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp conull)
  refine ⟨Nᶜ, hNm.compl, by simpa using hNnull, ?_⟩
  intro x hx
  exact Classical.byContradiction (fun hbad ↦ hx (hN hbad))

/-- Full deterministic representation for a given geodesic with supported endpoints.
Evaluation is jointly Borel in time and label on the good labels. One potential
represents every marginal and produces an optimal plan for each pair of times. -/
theorem exists_confined_characteristic_lift (hγ : Sec2.IsGeodesic γ)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {S : Set E} (hS : Convex ℝ S)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure.support ⊆ S)
    (h₁ : (γ 1).toFiniteMeasure.toMeasure.support ⊆ S) :
    ∃ (u : E → EReal) (Y : Set E), MeasurableSet Y ∧ (γ s).toFiniteMeasure.toMeasure Yᶜ = 0 ∧
      (∀ x ∈ Y, Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t u x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, hopfLaxCharacteristicConePoint s t u x ∈
          range (PhysicalCone.subtypeInclusion (s := S))) ∧
      Measurable (fun p : (Icc (0 : ℝ) 1) × Y ↦ hopfLaxCharacteristicConePoint s p.1 u p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, homogeneousMarginal
        ((γ s).toFiniteMeasure.toMeasure.map (hopfLaxCharacteristicConePoint s t u)) =
          (γ t).toFiniteMeasure.toMeasure) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        let α := hopfLaxCharacteristicPlan (γ s) s a b u
        AdmissiblePlan (γ a) (γ b) α ∧
          conePlanCost α = ENNReal.ofReal (hkDistance (γ a) (γ b) ^ 2) := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair (γ 0).toFiniteMeasure
    (γ 1).toFiniteMeasure zero_lt_one
  let u := fun y ↦ dualSourcePotential 1 (f y)
  have hu y : ((-1 / 2 : ℝ) : EReal) ≤ u y := half_floor_le_dualSourcePotential_one _
  obtain ⟨Y, hY, hfull, hpaths⟩ := exists_confined_labels h hγ hs hs' hS
    (Filter.mem_of_superset Measure.support_mem_ae h₀)
    (Filter.mem_of_superset Measure.support_mem_ae h₁)
  refine ⟨u, Y, hY, hfull, hpaths, ?_, ?_, fun _ ha _ hb ↦ h.characteristicPlan_optimal hγ hs hs' ha hb⟩
  · apply measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : Icc (0 : ℝ) 1) (x : Y) ↦ hopfLaxCharacteristicConePoint s t u x)
    · intro x
      exact continuousOn_iff_continuous_domRestrict.mp (hpaths x x.2).1.continuousOn
    · intro t
      exact (measurable_hopfLaxCharacteristicConePoint hs hs' hu t).comp measurable_subtype_coe
  · intro t ht
    let T := hopfLaxCharacteristicMap s t u
    let q := fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal
    have hT : Measurable T := measurable_hopfLaxCharacteristicMap hs hs' hu t
    have hq : Measurable q := measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t
    change homogeneousMarginal ((γ s).toFiniteMeasure.toMeasure.map (project ∘ fun x ↦ (T x, q x))) = _
    rw [← Measure.map_map measurable_project (hT.prodMk hq), homogeneousMarginal_project,
      radialMarginal_transportGrowthMeasure _ hT hq]
    exact (h.characteristic_monge hγ hs hs' ht).weightedImage

end EVIPaper.CharacteristicConfinement
