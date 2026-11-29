module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicOrdered
public import EVIPaper.Found.E.HopfLaxCharacteristicSpatial
import Mathlib.Tactic

/-! codex. The characteristic maps contact to contact, including at zero radius.
Interior contact fibres are bi-Lipschitz equivalent. -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At all target times the characteristic maps the entire initial contact fibre into the
target contact fibre, including both collapsed endpoints. -/
theorem hopfLaxCharacteristicMap_mapsTo {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) :
    MapsTo (hopfLaxCharacteristicMap s t u) (hopfLaxContactSet s u v) (hopfLaxContactSet t u v) := by
  intro x hx
  rcases (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x).eq_or_lt with hz | hp
  · have hg := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu hls hus huv hx hz.symm
    rw [(hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hg).1]
    rcases (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx).mp hz.symm with h | h
    · exact hopfLaxCreationSet_subset_contactSet ht hu huv h.2
    · exact hopfLaxAnnihilationSet_subset_contactSet ht hu huv h.2
  · rcases lt_trichotomy t s with h | rfl | h
    · exact (hopfLaxCharacteristic_earlier ht.1 h hs' hu (fun _ ↦ hls) huv hx hp).contact
    · simpa only [hopfLaxCharacteristicMap_self] using hx
    · exact (hopfLaxCharacteristic_later hs h ht.2 hu (fun _ ↦ hus) huv hx hp).contact

/-- The radius vanishes exactly on the two collapsed endpoint fibres. -/
theorem hopfLaxCharacteristicGrowth_zero_iff {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicGrowth s t u x = 0 ↔
      (t = 0 ∧ x ∈ hopfLaxCreationSet v) ∨ (t = 1 ∧ x ∈ hopfLaxAnnihilationSet u) := by
  rw [← hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx]
  constructor
  · intro h
    by_contra hne
    have hp := (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x).lt_of_ne (Ne.symm hne)
    exact (hopfLaxCharGrowth_pos (hopfLaxContactGradient s u x) hp).ne' h
  · intro hz
    have hg := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu hls hus huv hx hz
    exact (hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hg).2.trans hz

/-- The interior characteristic as an equivalence of its two actual contact fibres.
Its inverse is obtained by interchanging the two times. -/
noncomputable def hopfLaxCharacteristicEquiv {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxContactSet s u v ≃ hopfLaxContactSet t u v where
  toFun x := ⟨hopfLaxCharacteristicMap s t u x, hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv x.2⟩
  invFun y := ⟨hopfLaxCharacteristicMap t s u y, hopfLaxCharacteristicMap_mem_contactSet ht ht' hs hs' hu huv y.2⟩
  left_inv x := Subtype.ext (hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv x.2).1
  right_inv y := Subtype.ext (hopfLaxCharacteristic_inverse ht ht' hs hs' hu huv y.2).1

/-- Both directions of the interior equivalence are Lipschitz, with explicit time-only bounds. -/
theorem lipschitzWith_hopfLaxCharacteristicEquiv {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    let e := hopfLaxCharacteristicEquiv hs hs' ht ht' hu huv
    LipschitzWith (hopfLaxCharacteristicMapLipBound s (t - s) (min ((1 - t) / (1 - s)) (t / s))) e ∧
    LipschitzWith (hopfLaxCharacteristicMapLipBound t (s - t) (min ((1 - s) / (1 - t)) (s / t))) e.symm := by
  exact ⟨fun x y ↦ lipschitzOnWith_hopfLaxCharacteristicMap hs hs' ht ht' hu huv x.2 y.2,
    fun x y ↦ lipschitzOnWith_hopfLaxCharacteristicMap ht ht' hs hs' hu huv x.2 y.2⟩

end EVIPaper
