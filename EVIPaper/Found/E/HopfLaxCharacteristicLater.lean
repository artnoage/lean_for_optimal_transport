module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicEarlier
public import EVIPaper.Found.E.HopfLaxCharacteristicReflection
import Mathlib.Tactic

/-! codex. Later-time optimality follows by time reversal, including time one.
The same signed factors occur in both time directions. -/

@[expose] public section

namespace EVIPaper

open Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The contact and radius identities for one forward-in-physical-time characteristic. -/
structure IsLaterHopfLaxCharacteristic (s t : ℝ) (u v : E → EReal) (x y : E) (q : ℝ) :
    Prop where
  argmax_eq : backwardHopfLaxArgmax (t - s) (backwardHopfLax (1 - t) v) x = {y}
  contact : y ∈ hopfLaxContactSet t u v
  reverse_mem : x ∈ forwardHopfLaxArgmin (t - s) (forwardHopfLax s u) y
  finite : forwardHopfLax t u y = ((forwardHopfLax t u y).toReal : EReal)
  short : dist x y < π / 2
  sourceFactor_pos : 0 < hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal
  growth_pos : 0 < q
  product : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal *
      hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal = hopfLaxCos (dist x y) ^ 2
  growth_sq : q ^ 2 = hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal /
      hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal

/-- The later-time target is the unique backward optimizer. The earlier point is a
forward optimizer, and the signed product and radius quotient hold through regular time one. -/
theorem hopfLaxCharacteristic_later [FiniteDimensional ℝ E] {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hus : t = 1 → UpperSemicontinuous v)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet s u v)
    (hA : 0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal) :
    IsLaterHopfLaxCharacteristic s t u v x (hopfLaxCharacteristicMap s t u x)
      (hopfLaxCharacteristicGrowth s t u x) := by
  let y := hopfLaxCharacteristicMap s t u x
  have href (r : ℝ) {z : E} (hz : z ∈ hopfLaxContactSet r u v) :
      forwardHopfLax (1 - r) (-v) z = -forwardHopfLax r u z := by
    rw [← mem_hopfLaxContactSet.mp hz, backwardHopfLax, neg_neg]
  have hfactor (a b r : ℝ) :
      hopfLaxCharFactor (1 - a - (1 - b)) (-r) = hopfLaxCharFactor (a - b) r := by
    unfold hopfLaxCharFactor
    ring
  obtain ⟨hv, hvu⟩ := hopfLax_reflected_admissible hu huv
  have h := hopfLaxCharacteristic_earlier (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_lt_self 1 hs) hv (fun h ↦ lowerSemicontinuous_neg_terminal (hus (by linarith))) hvu
    (by rwa [hopfLaxContactSet_reflect]) (by rwa [href s hx, EReal.toReal_neg_eq, hfactor])
  obtain ⟨hT, hq⟩ := hopfLaxCharacteristic_reflect t hs (hst.trans_le ht) hu huv hx
  rw [hT, hq] at h
  have hy : y ∈ hopfLaxContactSet t u v := by
    simpa only [hopfLaxContactSet_reflect] using h.contact
  have hopt : 1 - s - (1 - t) = t - s := by ring
  refine ⟨?_, hy, ?_, ?_, h.short, ?_, h.growth_pos, ?_, ?_⟩
  · simpa only [backwardHopfLaxArgmax, neg_backwardHopfLax, hopt] using h.argmin_eq
  · simpa only [backwardHopfLaxArgmax, neg_backwardHopfLax, neg_neg, sub_sub_cancel, hopt]
      using h.reverse_mem
  · have hf := h.finite
    change forwardHopfLax (1 - t) (-v) y = ((forwardHopfLax (1 - t) (-v) y).toReal : EReal) at hf
    rw [href t hy, EReal.toReal_neg_eq, EReal.coe_neg] at hf
    exact neg_injective hf
  · simpa only [← show y = hopfLaxCharacteristicMap s t u x from rfl, href t hy,
      EReal.toReal_neg_eq, hfactor] using h.sourceFactor_pos
  · simpa only [← show y = hopfLaxCharacteristicMap s t u x from rfl, href t hy, href s hx,
      EReal.toReal_neg_eq, hfactor] using h.product
  · simpa only [← show y = hopfLaxCharacteristicMap s t u x from rfl, href t hy, href s hx,
      EReal.toReal_neg_eq, hfactor] using h.growth_sq

end EVIPaper
