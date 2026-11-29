module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicEarlier
public import EVIPaper.Found.E.HopfLaxCharacteristicLater
public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import EVIPaper.Found.E.HopfLaxConcat
import Mathlib.Tactic

/-! codex. Inverse and ordered composition laws for interior Hopf–Lax characteristics. -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- On an earlier contact the characteristic radius agrees with the forward minimizer ratio. -/
theorem IsEarlierHopfLaxCharacteristic.growth_sq_eq_radialRatio {s t q : ℝ}
    {u v : E → EReal} {x y : E} (H : IsEarlierHopfLaxCharacteristic s t u v x y q) :
    q ^ 2 = hopfLaxRadialRatio (s - t) (forwardHopfLax t u y) (forwardHopfLax s u x).toReal := by
  have hfinite := H.finite.trans_ne (EReal.coe_ne_top _)
  rw [H.growth_sq, hopfLaxRadialRatio, ite_eq_right hfinite]
  apply congrArg (· / hopfLaxCharFactor (s - t) (forwardHopfLax t u y).toReal)
  unfold hopfLaxCharFactor
  ring

variable [FiniteDimensional ℝ E]

private theorem interior_earlier {s t : ℝ} (ht : 0 < t) (hts : t < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    IsEarlierHopfLaxCharacteristic s t u v x (hopfLaxCharacteristicMap s t u x)
      (hopfLaxCharacteristicGrowth s t u x) :=
  hopfLaxCharacteristic_earlier ht.le hts hs' hu (fun h ↦ (ht.ne' h).elim) huv hx
    (hopfLaxCharFactor_forward_pos (ht.trans hts) hs' ht (hts.trans hs') hu x)

/-- Concatenation in decreasing physical time, including multiplicativity of the radius. -/
theorem hopfLaxCharacteristic_ordered_decreasing {s t r : ℝ} (hs : 0 < s)
    (hst : s < t) (htr : t < r) (hr' : r < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet r u v) :
    hopfLaxCharacteristicMap t s u (hopfLaxCharacteristicMap r t u x) =
      hopfLaxCharacteristicMap r s u x ∧
    hopfLaxCharacteristicGrowth t s u (hopfLaxCharacteristicMap r t u x) *
      hopfLaxCharacteristicGrowth r t u x = hopfLaxCharacteristicGrowth r s u x := by
  let y := hopfLaxCharacteristicMap r t u x
  let z := hopfLaxCharacteristicMap t s u y
  have Hrt := interior_earlier (hs.trans hst) htr hr' hu huv hx
  have Hts := interior_earlier hs hst (htr.trans hr') hu huv Hrt.contact
  have Hrs := interior_earlier hs (hst.trans htr) hr' hu huv hx
  have htmem : y ∈ forwardHopfLaxArgmin (r - t) (forwardHopfLax t u) x := by
    rw [Hrt.argmin_eq]
    exact mem_singleton _
  have hsmem : z ∈ forwardHopfLaxArgmin (t - s) (forwardHopfLax s u) y := by
    rw [Hts.argmin_eq]
    exact mem_singleton _
  obtain ⟨hz, hratio⟩ := forwardHopfLaxArgmin_concat hs.le hst htr hr' hu hsmem htmem
  rw [Hrs.argmin_eq, mem_singleton_iff] at hz
  refine ⟨hz, (sq_eq_sq₀ (mul_nonneg Hts.growth_pos.le Hrt.growth_pos.le) Hrs.growth_pos.le).mp ?_⟩
  rw [mul_pow, Hts.growth_sq_eq_radialRatio, Hrt.growth_sq_eq_radialRatio,
    Hrs.growth_sq_eq_radialRatio]
  change _ * _ = hopfLaxRadialRatio (r - s) (forwardHopfLax s u _) (forwardHopfLax r u x).toReal
  rw [← hz]
  exact hratio.symm

private theorem interior_later {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht' : t < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    IsLaterHopfLaxCharacteristic s t u v x (hopfLaxCharacteristicMap s t u x)
      (hopfLaxCharacteristicGrowth s t u x) :=
  hopfLaxCharacteristic_later hs hst ht'.le hu (fun h ↦ (ht'.ne h).elim) huv hx
    (hopfLaxCharFactor_forward_pos hs (hst.trans ht') (hs.trans hst) ht' hu x)

/-- The characteristic at any interior time belongs to that time's contact set. -/
theorem hopfLaxCharacteristicMap_mem_contactSet {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicMap s t u x ∈ hopfLaxContactSet t u v := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (interior_later hs hst ht' hu huv hx).contact
  · simpa only [hopfLaxCharacteristicMap_self] using hx
  · exact (interior_earlier ht hts hs' hu huv hx).contact

private theorem inverse_growth_of_ratios {a b q r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (h₁ : q ^ 2 = a / b) (h₂ : r ^ 2 = b / a) : r * q = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg hr hq) zero_le_one).mp
  rw [mul_pow, h₁, h₂, one_pow]
  field_simp

/-- Reversing an interior characteristic recovers the original point. The radius of
the reverse step is the reciprocal of the forward radius. -/
theorem hopfLaxCharacteristic_inverse {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicMap t s u (hopfLaxCharacteristicMap s t u x) = x ∧
      hopfLaxCharacteristicGrowth t s u (hopfLaxCharacteristicMap s t u x) *
        hopfLaxCharacteristicGrowth s t u x = 1 := by
  have hfactor := hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x
  rcases lt_trichotomy s t with hst | rfl | hts
  · have H := interior_later hs hst ht' hu huv hx
    have R := interior_earlier hs hst ht' hu huv H.contact
    have hm := H.reverse_mem
    rw [R.argmin_eq, mem_singleton_iff] at hm
    refine ⟨hm.symm, inverse_growth_of_ratios hfactor H.sourceFactor_pos
      H.growth_pos.le R.growth_pos.le H.growth_sq ?_⟩
    simpa only [← hm] using R.growth_sq
  · simp only [hopfLaxCharacteristicMap_self, hopfLaxCharacteristicGrowth_self, mul_one,
      and_self]
  · have H := interior_earlier ht hts hs' hu huv hx
    have R := interior_later ht hts hs' hu huv H.contact
    have hm := H.reverse_mem
    rw [R.argmax_eq, mem_singleton_iff] at hm
    refine ⟨hm.symm, inverse_growth_of_ratios hfactor H.sourceFactor_pos
      H.growth_pos.le R.growth_pos.le H.growth_sq ?_⟩
    simpa only [← hm] using R.growth_sq

end EVIPaper
