module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicDifferential
public import EVIPaper.Found.G.SmoothDeterminant
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! codex. Time regularity of the relative spatial differential of the characteristic.
The explicit formula applies on the open set where its scalar factor is nonzero. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator in (4.59a) is smooth as a function of elapsed time wherever its
denominator is nonzero. -/
theorem contDiffAt_hopfLaxJacobianOperator {τ a : ℝ} (p : E) (A : E →L[ℝ] E)
    (hF : hopfLaxCharFactor τ a ≠ 0) :
    ContDiffAt ℝ ∞ (fun h ↦ hopfLaxJacobianOperator h a p A) τ := by
  have hfac : ContDiffAt ℝ ∞ (fun h : ℝ ↦ hopfLaxCharFactor h a) τ := by
    unfold hopfLaxCharFactor
    fun_prop
  have hscale : ContDiffAt ℝ ∞ (fun h : ℝ ↦ h / hopfLaxCharFactor h a) τ :=
    contDiffAt_id.div hfac hF
  have hsq : ContDiffAt ℝ ∞ (fun h : ℝ ↦ 2 * h ^ 2 / (hopfLaxCharFactor h a) ^ 2) τ :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).div (hfac.pow 2) (pow_ne_zero 2 hF)
  have hrad : ContDiff ℝ ∞ (fderiv ℝ (radialArctan : E → E)) :=
    contDiff_radialArctan.fderiv_right (by simp)
  exact contDiffAt_const.add (((hrad.contDiffAt).comp τ (hscale.smul contDiffAt_const)).clm_comp
    ((hscale.smul contDiffAt_const).sub (hsq.smul contDiffAt_const)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The Jacobian determinant of the actual characteristic relative to its contact fibre. -/
noncomputable def hopfLaxCharacteristicJacobian (s t : ℝ) (u v : E → EReal) (x : E) : ℝ :=
  (hopfLaxCharacteristicDifferential s t u v x).det

/-- At the starting time the derivative is the identity at every full-density contact. -/
theorem hopfLaxCharacteristicDifferential_self {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxDensitySet μ s u v) :
    hopfLaxCharacteristicDifferential s s u v x = ContinuousLinearMap.id ℝ E := by
  have hid : hopfLaxCharacteristicMap s s u = id := funext (hopfLaxCharacteristicMap_self s u)
  rw [hopfLaxCharacteristicDifferential, hid]
  exact (hasFDerivWithinAt_id x _).fderivWithin hx.2.uniqueDiffWithinAt

/-- The determinant is one at the starting time, also in dimension zero. -/
theorem hopfLaxCharacteristicJacobian_self {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxDensitySet μ s u v) : hopfLaxCharacteristicJacobian s s u v x = 1 := by
  rw [hopfLaxCharacteristicJacobian, hopfLaxCharacteristicDifferential_self hx]
  exact LinearMap.det_id

/-- At each point of (4.57), the actual relative derivative and its determinant depend
smoothly on the target time throughout the nonzero-factor locus. -/
theorem contDiffAt_hopfLaxCharacteristicDifferential {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0) :
    ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicDifferential s r u v x) t ∧
      ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicJacobian s r u v x) t := by
  let a := (forwardHopfLax s u x).toReal
  have hfac : Continuous (fun r : ℝ ↦ hopfLaxCharFactor (r - s) a) := by
    unfold hopfLaxCharFactor
    fun_prop
  have ht : ContDiffAt ℝ ∞ (fun r : ℝ ↦ r - s) t := contDiffAt_id.sub contDiffAt_const
  have hJ : ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicDifferential s r u v x) t := by
    apply ((contDiffAt_hopfLaxJacobianOperator (hopfLaxContactGradient s u x)
      (hopfLaxContactDifferential s u v x) hF).comp t ht).congr_of_eventuallyEq
    filter_upwards [hfac.continuousAt.eventually_ne hF] with r hr
    exact hopfLaxCharacteristicDifferential_eq_jacobianOperator hs hs' hu huv hx hr
  exact ⟨hJ, (contDiff_det_endomorphism E).contDiffAt.comp t hJ⟩

/-- In particular both time paths are smooth throughout the open physical interval. -/
theorem contDiffOn_hopfLaxCharacteristicDifferential {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    ContDiffOn ℝ ∞ (fun r ↦ hopfLaxCharacteristicDifferential s r u v x) (Ioo 0 1) ∧
      ContDiffOn ℝ ∞ (fun r ↦ hopfLaxCharacteristicJacobian s r u v x) (Ioo 0 1) := by
  have h (t : ℝ) (ht : t ∈ Ioo 0 1) := contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (t := t) (hopfLaxCharFactor_forward_pos hs hs' ht.1 ht.2 hu x).ne'
  exact ⟨fun t ht ↦ (h t ht).1.contDiffWithinAt, fun t ht ↦ (h t ht).2.contDiffWithinAt⟩

end EVIPaper
