module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactDifferential
public import EVIPaper.Found.G.ContactDifferentialSymmetry
import Mathlib.Tactic

/-! codex. Pointwise symmetry of the actual relative differential in LMS23 (4.55a). -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding the quadratic curvature correction to the lower contact profile gives
a supporting field. This identity holds for every comparison point. -/
theorem ContactSandwichAt.shifted_lower_support {F G : E → ℝ} {a b : ℝ} {x p : E}
    (h : ContactSandwichAt F G a b x p) (y : E) :
    ⟪p + b • x, y - x⟫_ℝ ≤ (G y + b / 2 * ‖y‖ ^ 2) - (G x + b / 2 * ‖x‖ ^ 2) := by
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
  rw [inner_add_left, real_inner_smul_left, hnorm]
  linarith only [(h y).2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Any within-derivative of the contact gradient is symmetric at a full-density contact.
No choice of ambient extension is needed. -/
theorem isSymmetric_of_hasFDerivWithinAt_hopfLaxContactGradient {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDensitySet μ s u v) {A : E →L[ℝ] E}
    (hA : HasFDerivWithinAt (hopfLaxContactGradient s u) A (hopfLaxContactSet s u v) x) :
    A.toLinearMap.IsSymmetric := by
  let b : EReal := ((-1 / 2 : ℝ) : EReal)
  let B := hopfLaxExtendedLambda (1 - s) b
  let G := fun z : E ↦ (backwardHopfLax (1 - s) v z).toReal
  have hv : ∀ z, v z ≤ -b := fun z ↦ (huv z).trans (by
    simpa only [b, neg_div, EReal.coe_neg, neg_neg, mul_one] using forwardHopfLax_le_cap zero_lt_one u z)
  have hsupp : ∀ z ∈ hopfLaxContactSet s u v, ∀ y ∈ hopfLaxContactSet s u v,
      ⟪hopfLaxContactGradient s u z + B • z, y - z⟫_ℝ ≤
        (G y + B / 2 * ‖y‖ ^ 2) - (G z + B / 2 * ‖z‖ ^ 2) :=
    fun _ hz y _ ↦ ((hopfLaxContactGradient_spec hs hs' (a := b) (b := b)
      le_rfl le_rfl hu hv huv hz).1).shifted_lower_support y
  have hd := hA.add ((hasFDerivWithinAt_id (𝕜 := ℝ) x (hopfLaxContactSet s u v)).const_smul B)
  have hsym := hx.2.isSymmetric_fderivWithin_of_support hd hsupp
  intro p q
  have h := hsym p q
  change ⟪A p + B • p, q⟫_ℝ = ⟪p, A q + B • q⟫_ℝ at h
  change ⟪A p, q⟫_ℝ = ⟪p, A q⟫_ℝ
  simpa only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    add_left_inj] using h

/-- LMS23 (4.55a) holds at every point of the domain (4.57). -/
theorem isSymmetric_hopfLaxContactDifferential {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    (hopfLaxContactDifferential s u v x).toLinearMap.IsSymmetric :=
  isSymmetric_of_hasFDerivWithinAt_hopfLaxContactGradient hs hs' hu huv hx.1
    (hasFDerivWithinAt_hopfLaxContactGradient hx)

end EVIPaper
