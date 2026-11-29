module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicMaps
import Mathlib.Tactic

/-! codex. Time reversal swaps the endpoint potentials and negates the common
gradient. The signed characteristic has the same base point and radius. -/

@[expose] public section

namespace EVIPaper

variable {E : Type*} [NormedAddCommGroup E]

/-- Reversing time and negating both endpoint potentials preserves each contact fibre. -/
theorem hopfLaxContactSet_reflect (s : ℝ) (u v : E → EReal) :
    hopfLaxContactSet (1 - s) (-v) (-u) = hopfLaxContactSet s u v := by
  ext x
  simp only [mem_hopfLaxContactSet, sub_sub_cancel, backwardHopfLax, neg_neg]
  constructor <;> intro h <;> simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- The reflected pair has the same endpoint admissibility. -/
theorem hopfLax_reflected_admissible {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    (∀ z, ((-1 / 2 : ℝ) : EReal) ≤ (-v) z) ∧ -u ≤ forwardHopfLax 1 (-v) := by
  have hv (z : E) : v z ≤ ((1 / 2 : ℝ) : EReal) :=
    (huv z).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u z)
  exact ⟨neg_terminal_ge_half hv, fun z ↦ EReal.neg_le.mp
    (backwardHopfLax_le_of_le_forwardHopfLax zero_lt_one (by simpa only [mul_one] using hu) huv z)⟩

private theorem reflected_value {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    (forwardHopfLax (1 - s) (-v) x).toReal = -(forwardHopfLax s u x).toReal := by
  rw [← mem_hopfLaxContactSet.mp hx, backwardHopfLax, EReal.toReal_neg_eq, neg_neg]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a contact point the gradient of the reflected evolution is the negative common gradient. -/
theorem hopfLaxContactGradient_reflect {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxContactGradient (1 - s) (-v) x = -hopfLaxContactGradient s u x := by
  have hv (z : E) : v z ≤ ((1 / 2 : ℝ) : EReal) :=
    (huv z).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u z)
  have hb := (hopfLaxContactGradient_spec hs hs' le_rfl le_rfl hu
    (fun z ↦ by simpa only [neg_div, EReal.coe_neg, neg_neg] using hv z) huv hx).2.2.1
  have hn : HasGradientAt (fun z ↦ (forwardHopfLax (1 - s) (-v) z).toReal)
      (-hopfLaxContactGradient s u x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    convert hb.hasFDerivAt.neg using 1
    ext z
    simp only [Pi.neg_apply, backwardHopfLax, EReal.toReal_neg_eq, neg_neg]
  exact hn.gradient

/-- The signed base and radius formulas commute with time reflection, including at collapse. -/
theorem hopfLaxCharacteristic_reflect {s : ℝ} (t : ℝ) (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicMap (1 - s) (1 - t) (-v) x = hopfLaxCharacteristicMap s t u x ∧
    hopfLaxCharacteristicGrowth (1 - s) (1 - t) (-v) x = hopfLaxCharacteristicGrowth s t u x := by
  simp only [hopfLaxCharacteristicMap, hopfLaxCharacteristicGrowth, hopfLaxCharTarget,
    hopfLaxCharGrowth, hopfLaxCharFactor, reflected_value hx, norm_neg,
    hopfLaxContactGradient_reflect hs hs' hu huv hx, show 1 - t - (1 - s) = -(t - s) by ring,
    mul_neg, neg_mul, neg_neg, neg_div, neg_smul, smul_neg, neg_sq, norm_neg, and_self]

end EVIPaper
