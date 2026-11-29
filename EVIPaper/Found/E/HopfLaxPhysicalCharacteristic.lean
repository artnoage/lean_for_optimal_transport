module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicChord
public import EVIPaper.Found.E.HopfLaxEnergyGrowth
import Mathlib.Tactic

/-! codex. The physical cone characteristic through a contact point has constant speed,
including at a collapsed endpoint. One full-measure contact set works for the whole curve. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The physical cone point with the characteristic base and its unscaled radius. -/
noncomputable def hopfLaxCharacteristicConePoint (s t : ℝ) (u : E → EReal) (x : E) :
    PhysicalCone E :=
  hopfLaxCharConePoint (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x) x

/-- The physical cone distance along a contact characteristic for any two closed-interval times. -/
theorem dist_sq_hopfLaxCharacteristicConePoint {s a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    dist (hopfLaxCharacteristicConePoint s a u x) (hopfLaxCharacteristicConePoint s b u x) ^ 2 =
      (b - a) ^ 2 * (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) := by
  simpa only [hopfLaxCharacteristicConePoint, sub_sub_sub_cancel_right] using
    dist_sq_hopfLaxCharConePoint (hopfLaxContactGradient s u x) x
      (hopfLaxCharFactor_forward_nonneg hs hs' ha hu x) (hopfLaxCharFactor_forward_nonneg hs hs' hb hu x)
      (hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ha hu hls hus huv hx)
      (hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' hb hu hls hus huv hx)

/-- A contact point specifies one constant-speed physical cone geodesic on the full closed interval. -/
theorem hopfLaxCharacteristicConePoint_isGeodesic {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t u x) ∧
      dist (hopfLaxCharacteristicConePoint s 0 u x) (hopfLaxCharacteristicConePoint s 1 u x) ^ 2 =
        4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2 := by
  apply Sec2.isGeodesic_of_dist_sq_bounds (by positivity)
  · exact fun _ ha _ hb ↦ (dist_sq_hopfLaxCharacteristicConePoint hs hs' ha hb hu hls hus huv hx).le
  · intro a b ha hab hb
    exact (dist_sq_hopfLaxCharacteristicConePoint hs hs' ⟨ha.le, (hab.trans hb).le⟩
      ⟨(ha.trans hab).le, hb.le⟩ hu hls hus huv hx).ge

namespace LogEntropyTransport.IsTightOptimalDualPair

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- For a tight optimal pair of an actual HK geodesic, almost every starting point at
an interior time gives an entire physical cone geodesic with the stated squared speed. -/
theorem ae_characteristicConePoint_isGeodesic
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure,
      Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t u x) ∧
        dist (hopfLaxCharacteristicConePoint s 0 u x) (hopfLaxCharacteristicConePoint s 1 u x) ^ 2 =
          4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2 := by
  intro u
  filter_upwards [h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩] with x hx
  exact hopfLaxCharacteristicConePoint_isGeodesic hs hs'
    (fun y ↦ half_floor_le_dualSourcePotential_one (f y))
    (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2)
    (((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le) hx

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
