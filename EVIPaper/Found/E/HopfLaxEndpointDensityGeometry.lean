module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.E.HopfLaxMongeBorel
import Mathlib.Tactic

/-! codex. The regular part of an endpoint characteristic is Borel. The proof
represents its actual relative differential by a measurable operator-valued map
wherever the characteristic factor is nonzero. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The regular points in a supplied source set, selected by the characteristic factor
and the determinant of the actual relative differential. -/
def hopfLaxRegularDensitySet (G : Set E) (s t : ℝ) (u v : E → EReal) : Set E :=
  {x | x ∈ G ∧ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0 ∧
    0 < hopfLaxCharacteristicJacobian s t u v x}

variable [MeasurableSpace E] [BorelSpace E] {s t : ℝ} {u v : E → EReal}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurable_density_charFactor (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (t : ℝ) :
    Measurable (fun x ↦ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal) := by
  have ha := (lipschitzWith_forwardHopfLax (a := -1 / 2) hs (by linarith) hu).continuous.measurable
  exact measurable_const.add (measurable_const.mul ha)

private theorem measurable_jacobianOperator_at_data (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (t : ℝ) {A : E → E →L[ℝ] E} (hA : Measurable A) :
    Measurable (fun x ↦ hopfLaxJacobianOperator (t - s) (forwardHopfLax s u x).toReal
      (hopfLaxContactGradient s u x) (A x)) := by
  let p := hopfLaxContactGradient s u
  let F := fun x ↦ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal
  have hF := measurable_density_charFactor hs hs' hu t
  have hp : Measurable p := measurable_hopfLaxContactGradient s u
  have hscale : Measurable (fun x ↦ (t - s) / F x) := measurable_const.div hF
  have hsq : Measurable (fun x ↦ 2 * (t - s) ^ 2 / F x ^ 2) :=
    measurable_const.div (hF.pow_const 2)
  have hrank : Measurable (fun x ↦ (innerSL ℝ (p x)).smulRight (p x)) :=
    isBoundedBilinearMap_smulRight.continuous.measurable.comp
      ((((innerSL ℝ (E := E)).continuous.measurable).comp hp).prodMk hp)
  have hrad := (measurable_fderiv ℝ (radialArctan : E → E)).comp (hscale.smul hp)
  have hsub := (hscale.smul hA).sub (hsq.smul hrank)
  exact measurable_const.add
    (isBoundedBilinearMap_comp.continuous.measurable.comp (hrad.prodMk hsub))

variable (m : Measure E) [m.IsAddHaarMeasure]

/-- A globally Borel operator agrees with the actual differential at every differentiability
point with nonzero factor, including either endpoint time. -/
theorem exists_measurable_hopfLaxCharacteristicDifferential (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u) (t : ℝ) :
    ∃ J : E → E →L[ℝ] E, Measurable J ∧ EqOn J (hopfLaxCharacteristicDifferential s t u v)
      (hopfLaxDifferentiabilitySet m s u v ∩
        {x | hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0}) := by
  obtain ⟨A, hA, heq⟩ := exists_measurable_hopfLaxContactDifferential m hs hs' hu huv
  refine ⟨_, measurable_jacobianOperator_at_data hs hs' hu t hA, ?_⟩
  intro x hx
  rw [hopfLaxCharacteristicDifferential_eq_jacobianOperator hs hs' hu huv hx.1 hx.2, ← heq hx.1]

/-- Taking determinants preserves the Borel representative on the noncollapsed
differentiability set. -/
theorem exists_measurable_hopfLaxCharacteristicJacobian (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u) (t : ℝ) :
    ∃ J : E → ℝ, Measurable J ∧ EqOn J (hopfLaxCharacteristicJacobian s t u v)
      (hopfLaxDifferentiabilitySet m s u v ∩
        {x | hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0}) := by
  obtain ⟨A, hA, heq⟩ := exists_measurable_hopfLaxCharacteristicDifferential m hs hs' hu huv t
  exact ⟨fun x ↦ (A x).det, ContinuousLinearMap.continuous_det.measurable.comp hA,
    fun _ hx ↦ congrArg (fun B : E →L[ℝ] E ↦ B.det) (heq hx)⟩

variable {G : Set E}

/-- On the common rational-time domain, selecting positive Jacobian and nonzero factor
from a Borel source set yields a Borel set at every target time. -/
theorem measurableSet_hopfLaxRegularDensitySet (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u)
    (hG : MeasurableSet G) (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) :
    MeasurableSet (hopfLaxRegularDensitySet G s t u v) := by
  obtain ⟨J, hJ, heq⟩ := exists_measurable_hopfLaxCharacteristicJacobian m hs hs' hu huv t
  have hF := measurable_density_charFactor hs hs' hu t
  have hset : hopfLaxRegularDensitySet G s t u v =
      (G ∩ {x | hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0}) ∩ {x | 0 < J x} := by
    ext x
    constructor
    · rintro ⟨hx, hf, hj⟩
      refine ⟨⟨hx, hf⟩, ?_⟩
      change 0 < J x
      rwa [heq ⟨(hsub hx).1, hf⟩]
    · rintro ⟨⟨hx, hf⟩, hj⟩
      exact ⟨hx, hf, (show 0 < J x from hj).trans_eq (heq ⟨(hsub hx).1, hf⟩)⟩
  rw [hset]
  exact (hG.inter ((measurableSet_eq_fun hF measurable_const).compl)).inter
    (measurableSet_lt measurable_const hJ)

/-- Formula (5.6a) defines a Borel weight on the regular endpoint domain for every
Borel choice of the source density. -/
theorem measurable_hopfLaxTransportedDensity_regularSet (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u)
    (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) {c : E → ℝ≥0∞} (hc : Measurable c) :
    Measurable (fun x : hopfLaxRegularDensitySet G s t u v ↦ hopfLaxTransportedDensity s t u v c x) := by
  obtain ⟨J, hJ, heq⟩ := exists_measurable_hopfLaxCharacteristicJacobian m hs hs' hu huv t
  have he : (fun x : hopfLaxRegularDensitySet G s t u v ↦ hopfLaxCharacteristicJacobian s t u v x) =
      fun x : hopfLaxRegularDensitySet G s t u v ↦ J x :=
    funext fun x ↦ (heq ⟨(hsub x.2.1).1, x.2.2.1⟩).symm
  have hdet : Measurable (fun x : hopfLaxRegularDensitySet G s t u v ↦
      hopfLaxCharacteristicJacobian s t u v x) := by
    rw [he]
    exact hJ.comp measurable_subtype_coe
  have hq := ((measurable_hopfLaxCharacteristicGrowth hs hs' hu t).pow_const 2).ennreal_ofReal
  exact ((hc.comp measurable_subtype_coe).mul (hq.comp measurable_subtype_coe)).div hdet.ennreal_ofReal

end EVIPaper
