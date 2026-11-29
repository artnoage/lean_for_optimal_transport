module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticGraphRealization
public import EVIPaper.Found.G.QuadraticTestUniform
public import EVIPaper.Found.M.QuadraticTestSlice
import Mathlib.Tactic

/-! codex. Appendix B, Proposition B.5 (`nc:engine`) on finite Borel measures.
The common neighborhood is chosen before the ball of integration, reservoir and energy.
The reference measure can be Lebesgue measure or any additive Haar measure. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

/-- The endpoints and midpoint used in the proposition. -/
noncomputable def sampleTimes : Finset ℝ := by
  classical
  exact {0, 1 / 2, 1}

theorem sampleTimes_mem_unit {s : ℝ} (hs : s ∈ sampleTimes) : s ∈ Icc 0 1 := by
  simp only [sampleTimes, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> constructor <;> norm_num

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem growthSq_center (M : V →L[ℝ] V) (α s : ℝ) :
    growthSq M α s 0 = ((1 - s) * Real.exp (-2 * α) + s) ^ 2 := by
  simp [growthSq, horizontal]

/-- A single open ball controls the whole time interval and gives local diffeomorphisms
with a positive Jacobian at the three times where the densities are sampled. -/
structure ChartPropertiesOn (M : V →L[ℝ] V) (α c : ℝ) (band : Set ℝ) (x : V) (R rStar : ℝ) : Prop where
  smooth : ∀ s ∈ Icc 0 1, ContDiff ℝ 1 (transport M α s x)
  center : ∀ s ∈ Icc 0 1, HasFDerivAt (transport M α s x)
    (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M) x
  derivative_bound : ∀ s ∈ Icc 0 1, ∀ y ∈ ball x R,
    ‖fderiv ℝ (fun z ↦ transport M α s x z - z) y‖ ≤ 1 / 2
  positive_band : ∀ s ∈ sampleTimes, ∀ y ∈ ball x R,
    0 < jacobian M α s x y ∧ densityRatio M α c s x y ∈ band
  diffeomorph : ∀ s ∈ sampleTimes, ∃ e : OpenPartialHomeomorph V V,
    ⇑e = transport M α s x ∧ e.source = ball x R ∧
    e.target ⊆ ball x (2 * rStar) ∧ ContDiffOn ℝ 1 e.symm e.target

abbrev ChartProperties (M : V →L[ℝ] V) (α c lo hi : ℝ) (x : V) (R rStar : ℝ) : Prop :=
  ChartPropertiesOn M α c (Ioo lo hi) x R rStar

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Proposition B.5. The quadratic transport yields actual density pushforwards with
the printed energy integrals, exact physical HK distance, classification of every
optimal finite cone plan and the same midpoint on every geodesic. The zero reservoir
is allowed. The same radius works for every permitted energy and separated reservoir. -/
theorem nc_engine_openBand (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (x : V) (rStar : ℝ) (hrStar : 0 < rStar) (hrπ : 9 * rStar < 2 * Real.pi)
    (hinside : ball x (2 * rStar) ⊆ interior Ω)
    (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c : ℝ) (hc : 0 < c) (band : Set ℝ) (hopen : IsOpen band) (hpos : band ⊆ Ici 0)
    (hdet : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hband : ∀ s ∈ sampleTimes, c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ band) :
    letI := hΩ.completeSpace_coe
    ∃ r₀ R : ℝ, 0 < r₀ ∧ r₀ < R ∧ R ≤ rStar ∧ ChartPropertiesOn M α c band x R rStar ∧
      ∀ r ∈ Ioc 0 r₀, closedBall x (3 / 2 * r) ⊆ ball x (2 * rStar) ∧
        (∀ s ∈ sampleTimes, SlicePropertiesOn m Ω M α c s x r band (graphMeasure m Ω M α c s x r)) ∧
        (∀ (o : Ω) (η : FiniteMeasure Ω) (ε : ℝ≥0) (U : Set Ω), MeasurableSet U →
          (∀ᵐ z ∂η.toMeasure, z ∈ U) →
          (∀ y ∈ ball x (2 * rStar), ∀ z ∈ U, Real.pi / 2 ≤ dist y (z : V)) →
          GraphConclusions m Ω M α c x r η ε U o ∧
          let Γ := graphWithReservoir m Ω M α c x r η ε
          ∀ z, (hkDistance (Γ 0) z = hkDistance (Γ 0) (Γ 1) / 2 ∧
            hkDistance z (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2) ↔ z = Γ (1 / 2)) := by
  classical
  let _ := hΩ.completeSpace_coe
  obtain ⟨δ, hδ, hδr, huniform⟩ := exists_uniform_transport_fderiv_bound M hM α x hrStar
  obtain ⟨R, hR, hRδ, hcharts⟩ := exists_common_chart M hM α c band hopen x hδ sampleTimes
    (fun _ ↦ sampleTimes_mem_unit)
    (fun s hs ↦ by rw [jacobian_center M α (sampleTimes_mem_unit hs) x]; exact hdet s hs)
    (fun s hs ↦ by rw [jacobian_center M α (sampleTimes_mem_unit hs) x, growthSq_center]; exact hband s hs)
  have hRr := hRδ.trans hδr
  have charts : ChartPropertiesOn M α c band x R rStar := by
    refine ⟨fun s hs ↦ (contDiff_transport M α hs x).of_le (by simp),
      fun _ hs ↦ hasFDerivAt_transport_center M α hs x, ?_, ?_, ?_⟩
    · intro s hs y hy
      rw [fderiv_transport_sub_id M α hs]
      exact huniform s hs y (ball_subset_ball hRδ hy)
    · exact fun s hs y hy ↦ ((hcharts s hs).1 y hy).2
    · intro s hs
      obtain ⟨e, he, hsrc, him, hinv⟩ := (hcharts s hs).2
      exact ⟨e, he, hsrc, him.trans (ball_subset_ball (by linarith)), hinv⟩
  refine ⟨R / 2, R, by linarith, by linarith, hRr, charts, ?_⟩
  intro r hr
  have hrR : r < R := by linarith [hr.2]
  have hK : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have houter : closedBall x (3 / 2 * r) ⊆ ball x (2 * rStar) :=
    closedBall_subset_ball (by linarith)
  have hinj (s : ℝ) (hs : s ∈ sampleTimes) : InjOn (transport M α s x) (closedBall x r) := by
    obtain ⟨e, he, hsrc, _, _⟩ := charts.diffeomorph s hs
    rw [← he]
    exact e.injOn.mono (hsrc.symm ▸ hK)
  have slices (s : ℝ) (hs : s ∈ sampleTimes) :
      SlicePropertiesOn m Ω M α c s x r band (graphMeasure m Ω M α c s x r) :=
    slice_properties m hΩ M hM α c s (sampleTimes_mem_unit hs) x r band hpos
      (houter.trans hinside) (hinj s hs)
      (fun y hy ↦ (charts.positive_band s hs y (hK hy)).1)
      (fun y hy ↦ (charts.positive_band s hs y (hK hy)).2)
      (graphWeight_integrableOn m M α c s x r)
  refine ⟨houter, slices, ?_⟩
  intro o η ε U mU hη hsep
  have hzero : (0 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hhalf : (1 / 2 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hKbig : closedBall x r ⊆ ball x (2 * rStar) := hK.trans (ball_subset_ball (by linarith))
  have him (s : ℝ) (hs : s ∈ sampleTimes) :
      transport M α s x '' closedBall x r ⊆ ball x (2 * rStar) := (slices s hs).image_subset.trans houter
  have hmap (s : ℝ) (hs : s ∈ sampleTimes) : MapsTo (transport M α s x) (closedBall x r) Ω :=
    fun y hy ↦ interior_subset (hinside (him s hs (mem_image_of_mem _ hy)))
  have hrπ' : 9 * r < 2 * Real.pi := by linarith
  have hKΩ := hKbig.trans (hinside.trans interior_subset)
  have hG := graph_conclusions m hΩ o M hsymm hM α c hc.le x r hrπ' hKΩ
    (hinj 0 hzero) (hmap 0 hzero) (hmap (1/2) hhalf) η ε U mU hη
    (fun p hp z hz ↦ hsep p (him 0 hzero hp) z hz) (fun p hp z hz ↦ hsep p (hKbig hp) z hz)
  have hmid := GraphConclusions.midpoint_realized m hΩ o M hsymm hM α c hc.le x r hrπ' hKΩ
    (hinj 0 hzero) (hmap 0 hzero) (hmap (1/2) hhalf) η ε U hG
  exact ⟨hG, fun z ↦ ⟨fun hz ↦ hG.2.2.2.2.1 z hz.1 hz.2, fun he ↦ he ▸ hmid⟩⟩

/-- Proposition B.5 with the interval written in the paper's endpoint notation.
For the interval `(0,∞)` in Appendix D, use `nc_engine_openBand` with `Ioi 0`. -/
theorem nc_engine (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    (x : V) (rStar : ℝ) (hrStar : 0 < rStar) (hrπ : 9 * rStar < 2 * Real.pi)
    (hinside : ball x (2 * rStar) ⊆ interior Ω)
    (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c lo hi : ℝ) (hc : 0 < c) (hlo : 0 ≤ lo)
    (hdet : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hband : ∀ s ∈ sampleTimes, c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ Ioo lo hi) :
    letI := hΩ.completeSpace_coe
    ∃ r₀ R : ℝ, 0 < r₀ ∧ r₀ < R ∧ R ≤ rStar ∧ ChartProperties M α c lo hi x R rStar ∧
      ∀ r ∈ Ioc 0 r₀, closedBall x (3 / 2 * r) ⊆ ball x (2 * rStar) ∧
        (∀ s ∈ sampleTimes, SliceProperties m Ω M α c s x r lo hi (graphMeasure m Ω M α c s x r)) ∧
        (∀ (o : Ω) (η : FiniteMeasure Ω) (ε : ℝ≥0) (U : Set Ω), MeasurableSet U →
          (∀ᵐ z ∂η.toMeasure, z ∈ U) →
          (∀ y ∈ ball x (2 * rStar), ∀ z ∈ U, Real.pi / 2 ≤ dist y (z : V)) →
          GraphConclusions m Ω M α c x r η ε U o) := by
  let _ := hΩ.completeSpace_coe
  obtain ⟨r₀, R, hr₀, hr₀R, hR, chart, h⟩ := nc_engine_openBand m hΩ x rStar hrStar hrπ hinside M
    hsymm hM α c hc (Ioo lo hi) isOpen_Ioo (fun _ hu ↦ hlo.trans hu.1.le) hdet hband
  refine ⟨r₀, R, hr₀, hr₀R, hR, chart, ?_⟩
  intro r hr
  obtain ⟨hgeom, hslices, hgraphs⟩ := h r hr
  exact ⟨hgeom, hslices, fun o η ε U mU hη hsep ↦ (hgraphs o η ε U mU hη hsep).1⟩

end EVIPaper.QuadraticTest
