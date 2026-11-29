module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxMongeBorel
public import EVIPaper.Found.E.HopfLaxMongeDiagonal
public import EVIPaper.Found.E.HopfLaxMongeRegular
public import EVIPaper.Found.E.HopfLaxMongeSubinterval
public import EVIPaper.Found.E.HopfLaxCharacteristicReflection

/-! codex. LMS23, Theorem 5.2 (FIX.t52). From every interior time of a given HK
geodesic the characteristic is the unique cone-valued Monge solution to every other time.
This includes transport to either endpoint, where a positive source mass can collapse. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- Transport to a later time uses the backward potential. Its factor is positive on the
active source and the characteristic has zero radius on the remaining contact fibres. -/
theorem IsTightOptimalDualPair.characteristic_monge_later
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    IsUniqueMongeSolution (γ s).toFiniteMeasure (γ t).toFiniteMeasure
      (hopfLaxCharacteristicMap s t u) (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hv (x : E) := dualTargetPotential_one_le_half_cap (g x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hs' := hst.trans_le ht
  have hC : ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v :=
    h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩
  have hstep := h.backward_stepLog_optimal hγ hs hst ht
  obtain ⟨hactive, hfar⟩ := hstep.step_active_and_far (sub_pos.mpr hst) hC
    (backwardHopfLax_monge_target_lt_cap hs hst ht hv)
  have hsol := hstep.uniqueMongeSolution_logMonge (sub_pos.mpr hst)
    (measurableSet_stepMongeDomain t hs hs' hu hv) hactive
    (logMongeRegularOn_stepSourceLog hs hs' hst hu huv) hfar
  have hcoord := fun {x : E} (hx : x ∈ hopfLaxContactSet s u v) ↦
    logMonge_eq_characteristic_later hs hst ht hu
      (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
      (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv hx
  apply hsol.of_congr_ae
  · exact hC.mono fun _ hx ↦ (hcoord hx).1
  · filter_upwards [hC] with x hx
    simpa only [Real.toNNReal_coe] using congrArg Real.toNNReal (hcoord hx).2

/-- LMS23, Theorem 5.2, with cone-valued uniqueness. The ordinary LET minimizer is unique
and equals the graph image of its first marginal. Competitors may be measurable for the
completed source measure. No density or differentiability hypothesis on the measures is used. -/
theorem IsTightOptimalDualPair.characteristic_monge
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    IsUniqueMongeSolution (γ s).toFiniteMeasure (γ t).toFiniteMeasure
      (hopfLaxCharacteristicMap s t u) (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  rcases lt_trichotomy t s with hts | heq | hst
  · have hrev := h.reflect_geodesicEndpoints.characteristic_monge_later
      (γ := fun r ↦ γ (1 - r)) hγ.reverse (s := 1 - s) (t := 1 - t)
      (sub_pos.mpr hs') (sub_lt_sub_left hts 1) (sub_le_self 1 ht.1)
    simp only [sub_sub_cancel, dualSourcePotential_neg_fun] at hrev
    have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
    have huv : v ≤ forwardHopfLax 1 u :=
      ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
    have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
    apply hrev.of_congr_ae
    · exact hC.mono fun _ hx ↦ (hopfLaxCharacteristic_reflect t hs hs' hu huv hx).1
    · exact hC.mono fun _ hx ↦ congrArg Real.toNNReal
        (hopfLaxCharacteristic_reflect t hs hs' hu huv hx).2
  · subst t
    apply (uniqueMongeSolution_self (γ s).toFiniteMeasure).of_congr_ae
    · exact .of_forall fun x ↦ (hopfLaxCharacteristicMap_self s u x).symm
    · exact .of_forall fun x ↦ by simp [hopfLaxCharacteristicGrowth_self]
  · exact h.characteristic_monge_later hγ hs hst ht.2

/-- The weighted pushforward recovers the time-t measure. The cost integral can be
restricted to the contact set, which has full source measure. -/
theorem IsTightOptimalDualPair.characteristic_weightedImage_and_cost
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun x ↦ dualTargetPotential 1 (g x)
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    transportGrowthMeasure (γ s).toFiniteMeasure.toMeasure T (fun x ↦ (q x).toNNReal) =
      (γ t).toFiniteMeasure.toMeasure ∧
    hkDistance (γ s) (γ t) ^ 2 = ∫ x in hopfLaxContactSet s u v,
      1 + q x ^ 2 - 2 * q x * hopfLaxCos (dist x (T x)) ∂(γ s).toFiniteMeasure.toMeasure := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have sol := h.characteristic_monge hγ hs hs' ht
  have hC : ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v :=
    h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩
  refine ⟨sol.weightedImage, ?_⟩
  rw [Measure.restrict_eq_self_of_ae_mem hC]
  simpa only [mongeCost, hopfLaxCharacteristicGrowth,
    Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg _ _ _)]
    using sol.cost_eq.symm

open Classical in
/-- Extending the characteristic by the identity and zero growth outside the closed
contact set gives a Borel representative with the same transport and uniqueness properties. -/
theorem IsTightOptimalDualPair.characteristic_monge_on_contact
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun x ↦ dualTargetPotential 1 (g x)
    let C := hopfLaxContactSet s u v
    let T := C.piecewise (hopfLaxCharacteristicMap s t u) id
    let q := C.indicator (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal)
    Measurable T ∧ Measurable q ∧
      IsUniqueMongeSolution (γ s).toFiniteMeasure (γ t).toFiniteMeasure T q := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hv (x : E) := dualTargetPotential_one_le_half_cap (g x)
  have mC : MeasurableSet (hopfLaxContactSet s u v) :=
    (isClosed_hopfLaxContactSet hs hs' hu hv).measurableSet
  have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
  refine ⟨Measurable.piecewise mC (measurable_hopfLaxCharacteristicMap hs hs' hu t) measurable_id,
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).indicator mC, ?_⟩
  apply (h.characteristic_monge hγ hs hs' ht).of_congr_ae
  · filter_upwards [hC] with x hx
    exact (Set.piecewise_eq_of_mem (hopfLaxContactSet s u v) (hopfLaxCharacteristicMap s t u) id hx).symm
  · filter_upwards [hC] with x hx
    exact (Set.indicator_of_mem hx (fun z ↦ (hopfLaxCharacteristicGrowth s t u z).toNNReal)).symm

end EVIPaper.LogEntropyTransport
