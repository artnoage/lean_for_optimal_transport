module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicComposition
public import EVIPaper.Found.E.HopfLaxCharacteristicFlow
public import EVIPaper.Found.E.HopfLaxContactMeasurable
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A common differentiability domain at rational times

codex, 2026-11-21. The almost-everywhere characteristic calculation of LMS23 Theorem 4.8
uses the same initial point for all four quantities. The domain below imposes
relative differentiability at every interior rational time along that characteristic.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory MeasureTheory.Measure Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Interior rational times viewed in the physical time interval. -/
abbrev HopfLaxRationalTime := {q : ℚ // (q : ℝ) ∈ Ioo 0 1}

/-- Source points whose characteristic meets the differentiability set at every rational time. -/
def hopfLaxRationalDifferentiabilitySet (μ : Measure E) (s : ℝ) (u v : E → EReal) : Set E :=
  {x ∈ hopfLaxDifferentiabilitySet μ s u v | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 →
    hopfLaxCharacteristicMap s q u x ∈ hopfLaxDifferentiabilitySet μ q u v}

variable {μ : Measure E}

/-- The characteristic at each interior rational time belongs to its own differentiability set. -/
theorem hopfLaxCharacteristicMap_mem_differentiabilitySet_of_rational {s : ℝ}
    {u v : E → EReal} {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {q : ℚ} (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) :
    hopfLaxCharacteristicMap s q u x ∈ hopfLaxDifferentiabilitySet μ q u v :=
  hx.2 q hq hq'

/-- Pulling differentiability back along the forward characteristic is the same as
intersecting the images under the reverse characteristics. -/
theorem hopfLaxRationalDifferentiabilitySet_eq_iInter_image {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxRationalDifferentiabilitySet μ s u v = hopfLaxDifferentiabilitySet μ s u v ∩
      ⋂ q : HopfLaxRationalTime, hopfLaxCharacteristicMap (q.1 : ℝ) s u ''
        hopfLaxDifferentiabilitySet μ (q.1 : ℝ) u v := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, mem_iInter.mpr fun q ↦ ?_⟩
    exact ⟨hopfLaxCharacteristicMap s (q.1 : ℝ) u x, hx.2 q.1 q.2.1 q.2.2,
      (hopfLaxCharacteristic_inverse hs hs' q.2.1 q.2.2 hu huv hx.1.1.1).1⟩
  · rintro ⟨hx, him⟩
    refine ⟨hx, fun q hq hq' ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_iInter.mp him (⟨q, hq, hq'⟩ : HopfLaxRationalTime)
    rwa [(hopfLaxCharacteristic_inverse hq hq' hs hs' hu huv hy.1.1).1]

/-- At any interior rational time the characteristic still satisfies the simultaneous
rational-time differentiability condition. -/
theorem hopfLaxCharacteristicMap_mem_rationalDifferentiabilitySet {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {q : ℚ} (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) :
    hopfLaxCharacteristicMap s q u x ∈ hopfLaxRationalDifferentiabilitySet μ q u v := by
  refine ⟨hx.2 q hq hq', fun r hr hr' ↦ ?_⟩
  rw [(hopfLaxCharacteristic_comp_interior hs hs' hq hq' hr hr' hu huv hx.1.1.1).1]
  exact hx.2 r hr hr'

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- The simultaneous rational-time domain is Borel in the ambient space. -/
theorem measurableSet_hopfLaxRationalDifferentiabilitySet (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    MeasurableSet (hopfLaxRationalDifferentiabilitySet μ s u v) := by
  rw [hopfLaxRationalDifferentiabilitySet_eq_iInter_image hs hs' hu huv]
  apply (measurableSet_hopfLaxDifferentiabilitySet μ hs hs' hu huv).inter
  refine MeasurableSet.iInter fun q ↦ ?_
  have hL := lipschitzOnWith_hopfLaxCharacteristicMap q.2.1 q.2.2 hs hs' hu huv
  apply (measurableSet_hopfLaxDifferentiabilitySet μ q.2.1 q.2.2 hu huv).image_of_continuousOn_injOn
  · exact hL.continuousOn.mono fun _ hy ↦ hy.1.1
  · intro y hy z hz he
    have hinv := fun w (hw : w ∈ hopfLaxContactSet (q.1 : ℝ) u v) ↦
      (hopfLaxCharacteristic_inverse q.2.1 q.2.2 hs hs' hu huv hw).1
    exact (hinv y hy.1.1).symm.trans ((congrArg (hopfLaxCharacteristicMap s (q.1 : ℝ) u) he).trans
      (hinv z hz.1.1))

/-- Lipschitz maps carry Haar-null subsets of a finite-dimensional real space to Haar-null sets. -/
theorem measure_image_eq_zero_of_lipschitzOnWith (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} {f : E → E} {K : NNReal} (hf : LipschitzOnWith K f S) (hS : μ S = 0) :
    μ (f '' S) = 0 := by
  have hs : μH[(Module.finrank ℝ E : ℝ)] S = 0 := (absolutelyContinuous_isAddHaarMeasure _ μ) hS
  apply absolutelyContinuous_isAddHaarMeasure μ μH[(Module.finrank ℝ E : ℝ)]
  have hle := hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  simpa [hs] using hle

/-- The excluded source points form a Haar-null set. -/
theorem measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    μ (hopfLaxContactSet s u v \ hopfLaxRationalDifferentiabilitySet μ s u v) = 0 := by
  have hbad (q : HopfLaxRationalTime) : μ (hopfLaxContactSet s u v \
      hopfLaxCharacteristicMap (q.1 : ℝ) s u '' hopfLaxDifferentiabilitySet μ (q.1 : ℝ) u v) = 0 := by
    have hL := lipschitzOnWith_hopfLaxCharacteristicMap q.2.1 q.2.2 hs hs' hu huv
    have hnull := measure_hopfLaxContactSet_sdiff_differentiabilitySet μ q.2.1 q.2.2 hu huv
    apply measure_mono_null _ (measure_image_eq_zero_of_lipschitzOnWith μ (hL.mono sdiff_subset) hnull)
    rintro x ⟨hxs, him⟩
    have hxq := hopfLaxCharacteristicMap_mem_contactSet hs hs' q.2.1 q.2.2 hu huv hxs
    have hinv := (hopfLaxCharacteristic_inverse hs hs' q.2.1 q.2.2 hu huv hxs).1
    exact ⟨_, ⟨hxq, fun h ↦ him ⟨_, h, hinv⟩⟩, hinv⟩
  rw [hopfLaxRationalDifferentiabilitySet_eq_iInter_image hs hs' hu huv]
  apply measure_mono_null _ (measure_union_null
    (measure_hopfLaxContactSet_sdiff_differentiabilitySet μ hs hs' hu huv) (measure_iUnion_null hbad))
  intro x hx
  by_cases hd : x ∈ hopfLaxDifferentiabilitySet μ s u v
  · right
    by_contra hn
    exact hx.2 ⟨hd, mem_iInter.mpr fun q ↦ by
      by_contra hq
      exact hn (mem_iUnion.mpr ⟨q, hx.1, hq⟩)⟩
  · exact Or.inl ⟨hx.1, hd⟩

end EVIPaper
