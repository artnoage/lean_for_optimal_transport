module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicMaps
import Mathlib.Tactic

/-! codex. The regular and collapsed branches of the LMS23 characteristics. -/

@[expose] public section

namespace EVIPaper

open Set

section Bounds

variable {X : Type*} [PseudoMetricSpace X]

/-- The real representative of the interior forward profile lies between the two physical caps. -/
theorem forwardHopfLax_toReal_bounds {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    -1 / (2 * (1 - s)) ≤ (forwardHopfLax s u x).toReal ∧
      (forwardHopfLax s u x).toReal ≤ 1 / (2 * s) := by
  obtain ⟨hn, hb⟩ := forwardHopfLax_ne_top_and_ne_bot hs hs' hu x
  have h := forwardHopfLax_real_bounds hs hs' hu x
  rwa [← EReal.coe_toReal hn hb, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at h

theorem min_le_hopfLaxCharFactor_forward (t : ℝ) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    min ((1 - t) / (1 - s)) (t / s) ≤ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal :=
  min_le_hopfLaxCharFactor hs hs' (forwardHopfLax_toReal_bounds hs hs' hu x).1
    (forwardHopfLax_toReal_bounds hs hs' hu x).2

theorem hopfLaxCharFactor_forward_nonneg {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    0 ≤ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal :=
  (le_min (div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hs').le)
    (div_nonneg ht.1 hs.le)).trans (min_le_hopfLaxCharFactor_forward t hs hs' hu x)

theorem hopfLaxCharFactor_forward_pos {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (x : X) : 0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal :=
  (lt_min (div_pos (sub_pos.mpr ht') (sub_pos.mpr hs')) (div_pos ht hs)).trans_le
    (min_le_hopfLaxCharFactor_forward t hs hs' hu x)

end Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem coe_eq_iff_toReal_eq {z : EReal} {a : ℝ} (hz : z ≠ ⊤ ∧ z ≠ ⊥) :
    z = (a : EReal) ↔ z.toReal = a := by
  constructor
  · intro h
    rw [h, EReal.toReal_coe]
  · intro h
    exact (EReal.coe_toReal hz.1 hz.2).symm.trans (congrArg (fun r : ℝ ↦ (r : EReal)) h)

/-- The characteristic factor at an interior contact can vanish only at the corresponding
static endpoint. At those endpoints it vanishes exactly on the indicated static set. -/
theorem hopfLaxCharFactor_zero_iff_static {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal = 0 ↔
      (t = 0 ∧ x ∈ hopfLaxCreationSet v) ∨ (t = 1 ∧ x ∈ hopfLaxAnnihilationSet u) := by
  have hfin := forwardHopfLax_ne_top_and_ne_bot hs hs' hu x
  have hc := mem_hopfLaxContactSet.mp hx
  rw [hopfLaxCreationSet_eq_contact_ceiling hs hs' hus hu huv,
    hopfLaxAnnihilationSet_eq_contact_floor hs hs' hls hu huv]
  simp only [mem_inter_iff, mem_ofPred_eq, hx, true_and, hc, coe_eq_iff_toReal_eq hfin]
  obtain rfl | ht₀ := ht.1.eq_or_lt
  · simp only [true_and, zero_ne_one, false_and, or_false, hopfLaxCharFactor, zero_sub]
    rw [eq_div_iff (by positivity : 2 * s ≠ 0)]
    constructor <;> intro h <;> linarith
  obtain h₁ | rfl := ht.2.lt_or_eq
  · have hp := hopfLaxCharFactor_forward_pos hs hs' ht₀ h₁ hu x
    simp [hp.ne', ht₀.ne', h₁.ne]
  · simp only [one_ne_zero, false_and, true_and, false_or, hopfLaxCharFactor]
    rw [eq_div_iff (by positivity : 2 * (1 - s) ≠ 0)]
    constructor <;> intro h <;> linarith

theorem hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero {s t : ℝ} (hs : 0 < s)
    (hs' : s < 1) (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v)
    (hzero : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal = 0) :
    hopfLaxContactGradient s u x = 0 := by
  apply hopfLaxContactGradient_eq_zero_on_static hs hs' hu hus huv
  rcases (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx).mp hzero with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

/-- Critical contact points stay fixed, with the signed affine radius on the whole interval. -/
theorem hopfLaxCharacteristic_of_zero_gradient {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    {x : E} (hx : hopfLaxContactGradient s u x = 0) :
    hopfLaxCharacteristicMap s t u x = x ∧
      hopfLaxCharacteristicGrowth s t u x = hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal := by
  simp [hopfLaxCharacteristicMap, hopfLaxCharacteristicGrowth, hx, hopfLaxCharGrowth_zero_gradient,
    abs_of_nonneg (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x)]

/-- The static creation and annihilation fibres carry the two explicit linear radii of (4.44). -/
theorem hopfLaxCharacteristic_static_fibres {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) (x : E) :
    (x ∈ hopfLaxCreationSet v → hopfLaxCharacteristicMap s t u x = x ∧
      hopfLaxCharacteristicGrowth s t u x = t / s) ∧
    (x ∈ hopfLaxAnnihilationSet u → hopfLaxCharacteristicMap s t u x = x ∧
      hopfLaxCharacteristicGrowth s t u x = (1 - t) / (1 - s)) := by
  constructor
  · intro hx
    have hp := hopfLaxContactGradient_eq_zero_on_static hs hs' hu hus huv (Or.inr hx)
    obtain ⟨hT, hq⟩ := hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hp
    rw [hopfLaxCreationSet_eq_contact_ceiling hs hs' hus hu huv] at hx
    have hF := (mem_hopfLaxContactSet.mp hx.1).symm.trans hx.2
    refine ⟨hT, ?_⟩
    rw [hq, hF, EReal.toReal_coe, hopfLaxCharFactor]
    field_simp [hs.ne']; ring
  · intro hx
    have hp := hopfLaxContactGradient_eq_zero_on_static hs hs' hu hus huv (Or.inl hx)
    obtain ⟨hT, hq⟩ := hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hp
    refine ⟨hT, ?_⟩
    rw [hq, forwardHopfLax_of_mem_annihilationSet hu hx hs.le hs', EReal.toReal_coe,
      hopfLaxCharFactor]
    field_simp [(sub_pos.mpr hs').ne']; ring

end EVIPaper
