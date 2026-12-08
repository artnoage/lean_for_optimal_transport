module

public import CurvatureSign.Complexes.ParticleAlignment

/-!
# Restricting and concatenating particle geodesics

The restriction map to the two subintervals is continuous for the uniform
metric. Its image contains every pair meeting at the dividing time with the
two correct proportions of the endpoint distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- Affine parametrization of the interval from a to b on the unit interval. -/
noncomputable def particleTime (a b s : unitInterval) : unitInterval :=
  ⟨(a:ℝ) + (s:ℝ)*((b:ℝ)-a), affine_mem_unit a.property b.property s.property⟩

/-- A particle path on real time, held at its endpoints outside the unit interval. -/
noncomputable def particlePath (p : particleGeodesics X) (s : ℝ) : X :=
  particleEval (projIcc 0 1 zero_le_one s) p

theorem particlePath_at (p : particleGeodesics X) (s : unitInterval) :
    particlePath p s = particleEval s p := by
  simp only [particlePath,projIcc_val]

theorem particlePath_geodesic (p : particleGeodesics X) : IsGeodesic (particlePath p) := by
  constructor
  intro s hs t ht
  have H := p.property ⟨s,hs⟩ ⟨t,ht⟩
  have num : dist (⟨s,hs⟩ : unitInterval) ⟨t,ht⟩ = |t-s| := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm]
  rw [num] at H
  have h₀ : projIcc 0 1 zero_le_one (0:ℝ) = 0 := projIcc_of_mem zero_le_one zero_mem_unit
  have h₁ : projIcc 0 1 zero_le_one (1:ℝ) = 1 := projIcc_of_mem zero_le_one one_mem_unit
  simpa only [particlePath, h₀, h₁, projIcc_of_mem zero_le_one hs,
    projIcc_of_mem zero_le_one ht, particleEval] using H

/-- Restrict a real-time geodesic to the closed unit interval. -/
noncomputable def particleOfGeodesic {γ : ℝ → X} (hγ : IsGeodesic γ) : particleGeodesics X := by
  let f : C(unitInterval,X) := ⟨fun s ↦ γ s, continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact f,?_⟩
  intro s t
  change dist (γ s) (γ t) = dist s t * dist (γ 0) (γ 1)
  rw [hγ.dist_eq s s.property t t.property, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]

/-- The subpath of a particle geodesic on an affine time interval. -/
noncomputable def particleSubpath (a b : unitInterval) (p : particleGeodesics X) : particleGeodesics X :=
  particleOfGeodesic ((particlePath_geodesic p).reparam a.property b.property)

theorem particleSubpath_eval (a b s : unitInterval) (p : particleGeodesics X) :
    particleEval s (particleSubpath a b p) = particleEval (particleTime a b s) p :=
  particlePath_at p (particleTime a b s)

/-- Restricting and rescaling a particle path is nonexpanding in the uniform metric. -/
theorem particleSubpath_lipschitz (a b : unitInterval) :
    LipschitzWith 1 (particleSubpath (X := X) a b) := by
  apply LipschitzWith.mk_one
  intro p q
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro s
  change dist (particleEval s (particleSubpath a b p)) (particleEval s (particleSubpath a b q)) ≤ dist p q
  rw [particleSubpath_eval,particleSubpath_eval]
  exact BoundedContinuousFunction.dist_coe_le_dist (particleTime a b s)

private theorem exists_real_join {f g : ℝ → X} (hf : IsGeodesic f) (hg : IsGeodesic g)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (meet : f 1 = g 0)
    (left : dist (f 0) (f 1) = r * dist (f 0) (g 1))
    (right : dist (g 0) (g 1) = (1-r) * dist (f 0) (g 1)) :
    ∃ j : ℝ → X, IsGeodesic j ∧
      (∀ s ∈ Icc (0:ℝ) 1, j (r*s) = f s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, j (r+(1-r)*s) = g s := by
  let j (s : ℝ) := if s ≤ r then f (s/r) else g ((s-r)/(1-r))
  let D := dist (f 0) (g 1)
  have hq : 0 < 1-r := sub_pos.mpr hr'
  have jl {s : ℝ} (h : s ≤ r) : j s = f (s/r) := ite_eq_left h
  have jr {s : ℝ} (h : r ≤ s) : j s = g ((s-r)/(1-r)) := by
    rcases h.eq_or_lt with rfl | h
    · rw [jl le_rfl, div_self hr.ne', sub_self, zero_div, meet]
    · exact ite_eq_right h.not_ge
  have j₀ : j 0 = f 0 := by rw [jl hr.le, zero_div]
  have j₁ : j 1 = g 1 := by rw [jr hr'.le, div_self hq.ne']
  have memL {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ r) : s/r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs hr.le, (div_le_one hr).mpr hs'⟩
  have memR {s : ℝ} (hs : r ≤ s) (hs' : s ≤ 1) : (s-r)/(1-r) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs) hq.le, (div_le_one hq).mpr (sub_le_sub_right hs' r)⟩
  have leftDist {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ r) (huv : u ≤ v) :
      dist (j u) (j v) = (v-u)*D := by
    rw [jl (huv.trans hv), jl hv, hf.dist_eq _ (memL hu (huv.trans hv)) _ (memL (hu.trans huv) hv),
      abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right huv hr.le)), left]
    dsimp [D]
    field_simp
  have rightDist {u v : ℝ} (hu : r ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
      dist (j u) (j v) = (v-u)*D := by
    rw [jr hu, jr (hu.trans huv), hg.dist_eq _ (memR hu (huv.trans hv)) _ (memR (hu.trans huv) hv),
      abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right (sub_le_sub_right huv r) hq.le)), right]
    dsimp [D]
    field_simp
    ring
  have ordered {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
      dist (j u) (j v) ≤ (v-u)*D := by
    rcases le_total v r with h | h
    · exact (leftDist hu h huv).le
    rcases le_total r u with k | k
    · exact (rightDist k hv huv).le
    calc dist (j u) (j v) ≤ dist (j u) (j r) + dist (j r) (j v) := dist_triangle _ _ _
      _ = (v-u)*D := by rw [leftDist hu le_rfl k, rightDist le_rfl hv h]; ring
  refine ⟨j,IsGeodesic.of_dist_le ?_,?_,?_⟩
  · intro s hs t ht
    rw [j₀,j₁]
    rcases le_total s t with le | le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      exact ordered hs.1 ht.2 le
    · rw [dist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
      exact ordered ht.1 hs.2 le
  · intro s hs
    rw [jl (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hs.2)] : r*s ≤ r)]
    congr 1
    field_simp
  · intro s hs
    rw [jr (by linarith only [mul_nonneg hq.le hs.1] : r ≤ r+(1-r)*s)]
    congr 1
    field_simp
    ring

/-- Two consecutive particle geodesics with the prescribed relative lengths
are restrictions of a single constant-speed particle geodesic. -/
theorem exists_particle_join (u : unitInterval) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    (p q : particleGeodesics X) (meet : particleEval 1 p = particleEval 0 q)
    (left : dist (particleEval 0 p) (particleEval 1 p) = (u:ℝ)*dist (particleEval 0 p) (particleEval 1 q))
    (right : dist (particleEval 0 q) (particleEval 1 q) = (1-(u:ℝ))*dist (particleEval 0 p) (particleEval 1 q)) :
    ∃ γ : particleGeodesics X, particleSubpath 0 u γ = p ∧ particleSubpath u 1 γ = q := by
  have at0 (g : particleGeodesics X) : particlePath g 0 = particleEval 0 g := particlePath_at g 0
  have at1 (g : particleGeodesics X) : particlePath g 1 = particleEval 1 g := particlePath_at g 1
  obtain ⟨j,hj,hL,hR⟩ := exists_real_join (particlePath_geodesic p) (particlePath_geodesic q) hu hu'
    (by simpa only [at0,at1] using meet) (by simpa only [at0,at1] using left)
    (by simpa only [at0,at1] using right)
  refine ⟨particleOfGeodesic hj,?_,?_⟩
  · apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro s
    change particleEval s (particleSubpath 0 u (particleOfGeodesic hj)) = particleEval s p
    rw [particleSubpath_eval]
    change j (0+(s:ℝ)*((u:ℝ)-0)) = _
    rw [sub_zero,zero_add,mul_comm,hL s s.property,particlePath_at]
  · apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro s
    change particleEval s (particleSubpath u 1 (particleOfGeodesic hj)) = particleEval s q
    rw [particleSubpath_eval]
    change j ((u:ℝ)+(s:ℝ)*(1-(u:ℝ))) = _
    rw [mul_comm (s:ℝ),hR s s.property,particlePath_at]

/-- A law concentrated on the image of a continuous map from a compact metric
space has a lift to that space. -/
theorem exists_probability_lift_of_ae_range {A Y : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : A → Y} (hf : Continuous f) (μ : ProbabilityMeasure Y)
    (supported : ∀ᵐ y ∂μ.toMeasure, y ∈ range f) :
    ∃ ν : ProbabilityMeasure A, ν.map f = μ := by
  have hc := isCompact_range hf
  let : CompactSpace (range f) := isCompact_iff_compactSpace.mp hc
  have hm := hc.isClosed.measurableSet
  let inc := ((↑) : range f → Y)
  let m := μ.toMeasure.comap inc
  have prob : IsProbabilityMeasure m :=
    (MeasurableEmbedding.subtype_coe hm).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using supported)
  obtain ⟨ν,hν⟩ := probabilityMap_surjective_of_compact hf.rangeFactorization
    (rangeFactorization_surjective (f := f)) (⟨m,prob⟩ : ProbabilityMeasure (range f))
  refine ⟨ν,Subtype.ext ?_⟩
  have H := congrArg (fun law : ProbabilityMeasure (range f) ↦ law.toMeasure.map inc) hν
  change (ν.toMeasure.map (rangeFactorization f)).map inc = (μ.toMeasure.comap inc).map inc at H
  rw [Measure.map_map measurable_subtype_coe hf.rangeFactorization.measurable,
    map_comap_subtype_coe hm, Measure.restrict_eq_self_of_ae_mem supported] at H
  exact H

/-- An almost surely aligned joint law of two complete particle paths can be
realized as the joint law of the two restrictions of a single particle path. -/
theorem exists_particle_law_of_aligned_pair [CompactSpace X]
    [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]
    (u : unitInterval) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    (ν : ProbabilityMeasure (particleGeodesics X × particleGeodesics X))
    (aligned : ∀ᵐ q ∂ν.toMeasure,
      particleEval 1 q.1 = particleEval 0 q.2 ∧
      dist (particleEval 0 q.1) (particleEval 1 q.1) =
        (u:ℝ)*dist (particleEval 0 q.1) (particleEval 1 q.2) ∧
      dist (particleEval 0 q.2) (particleEval 1 q.2) =
        (1-(u:ℝ))*dist (particleEval 0 q.1) (particleEval 1 q.2)) :
    ∃ ρ : ProbabilityMeasure (particleGeodesics X),
      ρ.map (fun p ↦ (particleSubpath 0 u p,particleSubpath u 1 p)) = ν := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  apply exists_probability_lift_of_ae_range
    ((particleSubpath_lipschitz 0 u).continuous.prodMk (particleSubpath_lipschitz u 1).continuous)
  filter_upwards [aligned] with q h
  obtain ⟨p,hp,hq⟩ := exists_particle_join u hu hu' q.1 q.2 h.1 h.2.1 h.2.2
  exact ⟨p,Prod.ext hp hq⟩

end CurvatureSign
