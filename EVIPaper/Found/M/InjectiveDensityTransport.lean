module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Densities under a map injective on a full-measure set

codex. Testing the weighted pushforward on images of Borel subsets of the source
recovers the density times the absolute Jacobian on its differentiability domain.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

/-- An injective differentiable map taking one density to another identifies their
pullbacks on its source domain. The derivative need only exist relative to the domain. -/
theorem density_mul_abs_det_of_map_withDensity {D : Set E} (hD : MeasurableSet D)
    {T : E → E} {A : E → E →L[ℝ] E} (hT : Measurable T)
    (hA : ∀ x ∈ D, HasFDerivWithinAt T (A x) D x) (hinj : InjOn T D)
    {a b : E → ℝ≥0∞} (ma : Measurable a) (mb : Measurable b)
    (hfull : ∀ᵐ x ∂m.withDensity a, x ∈ D) (hmap : (m.withDensity a).map T = m.withDensity b) :
    (fun x ↦ ENNReal.ofReal |(A x).det| * b (T x)) =ᵐ[m.restrict D] a := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    ((aemeasurable_ofReal_abs_det_fderivWithin m hD hA).mul (mb.comp hT).aemeasurable)
    ma.aemeasurable
  intro S hS _
  rw [Measure.restrict_restrict hS]
  let d := S ∩ D
  have hd : MeasurableSet d := hS.inter hD
  have hdD : d ⊆ D := inter_subset_right
  have hd' (x : E) (hx : x ∈ d) := (hA x (hdD hx)).mono hdD
  have him := measurable_image_of_fderivWithin hd hd' (hinj.mono hdD)
  have hpre : T ⁻¹' (T '' d) =ᵐ[m.withDensity a] d := by
    filter_upwards [hfull] with x hx
    apply propext
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact (hinj (hdD hz) hx hzx) ▸ hz
    · exact fun hx' ↦ ⟨x, hx', rfl⟩
  calc
    ∫⁻ x in d, ENNReal.ofReal |(A x).det| * b (T x) ∂m =
        ∫⁻ y in T '' d, b y ∂m :=
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul m hd hd' (hinj.mono hdD) b).symm
    _ = (m.withDensity b) (T '' d) := (withDensity_apply _ him).symm
    _ = (m.withDensity a) (T ⁻¹' (T '' d)) := by rw [← hmap, Measure.map_apply hT him]
    _ = (m.withDensity a) d := measure_congr hpre
    _ = ∫⁻ x in d, a x ∂m := withDensity_apply _ hd

end EVIPaper
