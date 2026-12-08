module

public import CurvatureSign.Transport.MeanPotentialSteps
public import GradientFlows.Ch7.WassersteinMoments

/-!
# Bounded particle laws and measurable plans of exact steps

A probability law of particles in a fixed ball defines a quadratic Wasserstein
law in the same ball about the Dirac mass. For a continuous potential the set
of exact source-output pairs is closed, so pointwise minimizers on any particle
space push forward to a plan concentrated on exact steps.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows EVIPaper.Sec2 TopologicalSpace

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every measurable law uniformly bounded about one point has finite second moment. -/
noncomputable def boundedParticleLaw (m : ProbabilityMeasure Ω) {f : Ω → Y} (hf : Measurable f)
    (o : Y) {R : ℝ} (B : ∀ p, dist (f p) o ≤ R) : Wasserstein Y 2 := by
  refine ⟨m.map f,hasFiniteMoment_of_mapped_radius m hf o ?_⟩
  apply (integrable_const (R^2)).mono' ((hf.dist measurable_const).pow_const (2:ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  simpa only [Real.norm_eq_abs,abs_sq] using pow_le_pow_left₀ dist_nonneg (B p) 2

theorem boundedParticleLaw_dist_dirac [CompleteSpace Y] (m : ProbabilityMeasure Ω)
    {f : Ω → Y} (hf : Measurable f) (o : Y) {R : ℝ} (B : ∀ p, dist (f p) o ≤ R) :
    dist (boundedParticleLaw m hf o B) (Wasserstein.dirac 2 o) ≤ R := by
  obtain ⟨p⟩ := m.nonempty
  have hR := dist_nonneg.trans (B p)
  have D : m.map (fun _ ↦ o) = (Wasserstein.dirac 2 o).toProbabilityMeasure := by
    apply Subtype.ext
    change m.toMeasure.map (fun _ ↦ o) = Measure.dirac o
    simp
  let μ := boundedParticleLaw m hf o B
  have H := wasserstein_sq_le_particle_cost m hf measurable_const
    (μ := μ) (ν := Wasserstein.dirac 2 o) rfl D
  have I := integrable_mapped_radius m hf μ.hasFiniteMoment o
  have K := integral_mono_ae I (integrable_const (R^2))
    (ae_of_all m.toMeasure fun v ↦ pow_le_pow_left₀ dist_nonneg (B v) 2)
  rw [integral_const,probReal_univ,one_smul] at K
  exact (sq_le_sq₀ dist_nonneg hR).mp (H.trans K)

omit [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] in
private theorem closed_particle_steps {V : Y → ℝ} (hV : Continuous V) (s : ℝ) :
    IsClosed {p : Y × Y | IsMMStep (fun y ↦ (V y : EReal)) s p.1 p.2} := by
  have eq : {p : Y × Y | IsMMStep (fun y ↦ (V y : EReal)) s p.1 p.2} =
      ⋂ y : Y, {p : Y × Y | V p.2+dist p.1 p.2^2/(2*s) ≤ V y+dist p.1 y^2/(2*s)} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,IsMMStep,mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff]
  rw [eq]
  exact isClosed_iInter fun y ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- A pair of measurable source and output maps gives a coupling with the
specified marginals, and almost sure particle minimality holds on that coupling. -/
theorem mapped_exact_particle_plan {V : Y → ℝ} (hV : Continuous V) (m : ProbabilityMeasure Ω)
    {a f : Ω → Y} (ha : Measurable a) (hf : Measurable f) {s : ℝ}
    (steps : ∀ᵐ p ∂m.toMeasure, IsMMStep (fun y ↦ (V y : EReal)) s (a p) (f p)) :
    let π := m.map fun p ↦ (a p,f p)
    π ∈ transportPlans (m.map a) (m.map f) ∧
      ∀ᵐ q ∂π.toMeasure, IsMMStep (fun y ↦ (V y : EReal)) s q.1 q.2 :=
  ⟨⟨Measure.fst_map_prodMk ha hf,Measure.snd_map_prodMk ha hf⟩,
    (ae_map_iff (ha.prodMk hf).aemeasurable (closed_particle_steps hV s).measurableSet).mpr steps⟩

end CurvatureSign.Transport
