module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.QuadraticTestChart
public import EVIPaper.Found.M.CalibratedGraphDensity
import Mathlib.Tactic

/-! codex. Compact carriers, physical densities and the two energy integrals for each
test measure of Appendix B, Proposition B.5(1–2). -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Set Metric
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The density evaluated in source coordinates. -/
noncomputable def densityRatio (M : V →L[ℝ] V) (α c s : ℝ) (x y : V) : ℝ :=
  c * growthSq M α s (y - x) / jacobian M α s x y

/-- The density on the target, extended by zero off the transported closed ball. -/
noncomputable def sliceDensity (M : V →L[ℝ] V) (α c s : ℝ) (x : V) (r : ℝ) : V → ℝ :=
  CalibratedGraph.imageDensity (closedBall x r) (transport M α s x) (densityRatio M α c s x)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The geometric, measure and energy conclusions for one of the three sampled times. -/
structure SlicePropertiesOn (m : Measure V) (Ω : Set V) (M : V →L[ℝ] V) (α c s : ℝ)
    (x : V) (r : ℝ) (band : Set ℝ) (Γ : HKMeasure Ω) : Prop where
  compact_image : IsCompact (transport M α s x '' closedBall x r)
  image_subset : transport M α s x '' closedBall x r ⊆ closedBall x (3 / 2 * r)
  interior_subset_domain : closedBall x (3 / 2 * r) ⊆ interior Ω
  continuous_density : ContinuousOn (sliceDensity M α c s x r) (transport M α s x '' closedBall x r)
  density_on : ∀ y ∈ closedBall x r,
    sliceDensity M α c s x r (transport M α s x y) = densityRatio M α c s x y
  density_off : ∀ y ∉ transport M α s x '' closedBall x r, sliceDensity M α c s x r y = 0
  compact_values : IsCompact (sliceDensity M α c s x r '' (transport M α s x '' closedBall x r))
  values_in_band : sliceDensity M α c s x r '' (transport M α s x '' closedBall x r) ⊆ band
  measure_eq : Γ.toFiniteMeasure.toMeasure = (m.comap (Subtype.val : Ω → V)).withDensity
    (fun y ↦ ENNReal.ofReal (sliceDensity M α c s x r y))
  energy : ∀ (E : ℝ → EReal) (Φ : HKMeasure Ω → EReal), E 0 = 0 →
    (∀ u ∈ band, ((E u).toReal : EReal) = E u) →
    Measurable (band.domRestrict (fun u ↦ (E u).toReal)) →
    CalibratedGraph.LocallyBoundedOn (fun u ↦ (E u).toReal) band →
    CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ →
    (∀ y : Ω, ((E (sliceDensity M α c s x r y)).toReal : EReal) = E (sliceDensity M α c s x r y)) ∧
    Integrable (fun y : Ω ↦ (E (sliceDensity M α c s x r y)).toReal) (m.comap Subtype.val) ∧
    IntegrableOn (fun y ↦ (E (densityRatio M α c s x y)).toReal * jacobian M α s x y)
      (closedBall x r) m ∧
    Φ Γ = ((∫ y in transport M α s x '' closedBall x r, (E (sliceDensity M α c s x r y)).toReal
      ∂m : ℝ) : EReal) ∧
    Φ Γ = ((∫ y in closedBall x r, (E (densityRatio M α c s x y)).toReal * jacobian M α s x y
      ∂m : ℝ) : EReal)

/-- Density and energy conclusions for a bounded open interval. -/
abbrev SliceProperties (m : Measure V) (Ω : Set V) (M : V →L[ℝ] V) (α c s : ℝ)
    (x : V) (r lo hi : ℝ) (Γ : HKMeasure Ω) : Prop :=
  SlicePropertiesOn m Ω M α c s x r (Ioo lo hi) Γ

/-- Positive Jacobian and the strict density range on an injective chart give the density
and energy formulas on the closed ball, with no continuity required across its boundary. -/
theorem slice_properties (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (M : V →L[ℝ] V) (hM : ‖M‖ ≤ 1 / 4) (α c s : ℝ) (hs : s ∈ Icc 0 1)
    (x : V) (r : ℝ) (band : Set ℝ) (hpos : band ⊆ Ici 0)
    (hinside : closedBall x (3 / 2 * r) ⊆ interior Ω)
    (hinj : InjOn (transport M α s x) (closedBall x r))
    (hJ : ∀ y ∈ closedBall x r, 0 < jacobian M α s x y)
    (hband : MapsTo (densityRatio M α c s x) (closedBall x r) band)
    (hw : IntegrableOn (fun y ↦ c * growthSq M α s (y - x)) (closedBall x r) m) :
    SlicePropertiesOn m Ω M α c s x r band
      (CalibratedGraph.weightedImageOn m Ω (closedBall x r) (transport M α s x)
        (fun y ↦ c * growthSq M α s (y - x)) hw) := by
  let T := transport M α s x
  let A := fderiv ℝ T
  let K := closedBall x r
  have hd := contDiff_transport M α hs x
  have hA (y : V) (_ : y ∈ K) : HasFDerivWithinAt T (A y) K y :=
    (hd.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  have hcompact : IsCompact K := isCompact_closedBall x r
  have hcarrier : T '' K ⊆ closedBall x (3 / 2 * r) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_closedBall.2 ((dist_transport_center_le M hM α hs x y).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) (by norm_num)))
  have hcont : ContinuousOn (densityRatio M α c s x) K := by
    intro y hy
    exact ((continuousAt_const.mul ((continuous_growthSq M α s).comp
      (continuous_id.sub continuous_const)).continuousAt).div
        (continuous_jacobian M α hs x).continuousAt (hJ y hy).ne').continuousWithinAt
  obtain ⟨hρ, hon, hoff, hvalues, hsubset, heq⟩ :=
    CalibratedGraph.weightedImageOn_density m hΩ.measurableSet hcompact hA hinj hJ hw hcont hband
  refine ⟨hcompact.image hd.continuous, hcarrier, hinside, hρ, hon, hoff, hvalues, hsubset, heq, ?_⟩
  intro E Φ hzero hfinite hBorel hlocal hagrees
  exact CalibratedGraph.weightedImageOn_energy m hΩ.measurableSet hcompact hA hinj hJ hw hcont
    (hcarrier.trans hinside) hpos hband hzero hfinite hBorel hlocal hagrees

end EVIPaper.QuadraticTest
