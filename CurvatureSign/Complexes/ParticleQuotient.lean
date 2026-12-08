module

public import CurvatureSign.Complexes.ParticleRepresentation

/-!
# Comparing quadratic cosine quotients under a joint path law

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter MeasureTheory GradientFlows EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X]

/-- At each fixed real time, evaluation of an endpoint-extended particle path
is continuous in the uniform topology on paths. -/
theorem continuous_particlePath (t : ℝ) :
    Continuous (fun p : particleGeodesics X ↦ particlePath p t) :=
  continuous_particleEval (projIcc 0 1 zero_le_one t)

/-- The quadratic cosine quotient at fixed times is continuous in the pair of paths. -/
theorem continuous_particle_Theta (s t : ℝ) :
    Continuous (fun z : particleGeodesics X × particleGeodesics X ↦
      Theta (particlePath z.1) (particlePath z.2) s t) := by
  have left (a : ℝ) : Continuous (fun z : particleGeodesics X × particleGeodesics X ↦ particlePath z.1 a) :=
    (continuous_particlePath a).comp continuous_fst
  have right (a : ℝ) : Continuous (fun z : particleGeodesics X × particleGeodesics X ↦ particlePath z.2 a) :=
    (continuous_particlePath a).comp continuous_snd
  have radial := (((left 0).dist (left s)).pow 2).add (((right 0).dist (right t)).pow 2)
  exact (radial.sub (((left s).dist (right t)).pow 2)).div_const _

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two evaluations of a joint path law provide a transport plan between
their respective measures, whether or not the two arms start together. -/
theorem particle_cross_cost_bound {α β : ProbabilityMeasure (particleGeodesics X)}
    {ξ η : ℝ → Wasserstein X 2} (hα : IsParticleLift α ξ) (hβ : IsParticleLift β η)
    (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q) (lp : ν.map p = α) (lq : ν.map q = β)
    (s t : unitInterval) :
    dist (ξ s) (η t)^2 ≤ ∫ ω, dist (particlePath (p ω) s) (particlePath (q ω) t)^2 ∂ν.toMeasure := by
  have H := particle_cost_bound ν ((continuous_particleEval s).measurable.comp hp)
    ((continuous_particleEval t).measurable.comp hq)
  simp only [Function.comp_def] at H
  rw [(hα.marginals_and_speed ν hp lp).1 s,(hβ.marginals_and_speed ν hq lq).1 t] at H
  simpa only [particlePath_at,compactWassersteinLaw] using H

/-- At positive times the Wasserstein quotient dominates the expectation of the
particle quotient. The two radial costs are exact. The mixed cost uses the given
joint law as a competitor in the quadratic transport problem. -/
theorem integral_particle_Theta_le {α β : ProbabilityMeasure (particleGeodesics X)}
    {ξ η : ℝ → Wasserstein X 2} (hα : IsParticleLift α ξ) (hβ : IsParticleLift β η)
    (gξ : IsGeodesic ξ) (gη : IsGeodesic η)
    (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q) (lp : ν.map p = α) (lq : ν.map q = β)
    {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ ω, Theta (particlePath (p ω)) (particlePath (q ω)) s t ∂ν.toMeasure) ≤
      Theta ξ η s t := by
  let a : unitInterval := ⟨s,hs.1.le,hs.2⟩
  let b : unitInterval := ⟨t,ht.1.le,ht.2⟩
  have ml (u : ℝ) := (continuous_particlePath (X := X) u).measurable.comp hp
  have mr (u : ℝ) := (continuous_particlePath (X := X) u).measurable.comp hq
  have radial {ρ : ProbabilityMeasure (particleGeodesics X)} {γ : ℝ → Wasserstein X 2}
      (h : IsParticleLift ρ γ) (g : IsGeodesic γ) {r : Ω → particleGeodesics X}
      (hr : Measurable r) (law : ν.map r = ρ) (u : unitInterval) :
      dist (γ 0) (γ u)^2 = ∫ ω, dist (particlePath (r ω) 0) (particlePath (r ω) u)^2 ∂ν.toMeasure := by
    simpa only [← particlePath_at, show ((0:unitInterval):ℝ) = 0 by rfl] using h.cost_between_times g ν hr law 0 u
  have L := radial hα gξ hp lp a
  have R := radial hβ gη hq lq b
  have cross := particle_cross_cost_bound hα hβ ν hp hq lp lq a b
  have ha := integrable_particle_sq_dist ν (ml 0) (ml s)
  have hb := integrable_particle_sq_dist ν (mr 0) (mr t)
  have hc := integrable_particle_sq_dist ν (ml s) (mr t)
  simp only [Function.comp_def] at ha hb hc
  unfold Theta
  have hsub := integral_sub (ha.add hb) hc
  simp only [Pi.add_apply] at hsub
  rw [integral_div,hsub,integral_add ha hb]
  exact div_le_div_of_nonneg_right (by dsimp only [a,b] at L R cross; linarith only [L,R,cross])
    (mul_nonneg (mul_nonneg (by norm_num) hs.1.le) ht.1.le)

end CurvatureSign
