module

public import CurvatureSign.Complexes.OptimalParticleSubpaths

/-!
# Dynamical representation of a prescribed Wasserstein geodesic

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]

omit [CompactSpace X] in
private theorem left_subpath_marginal {ρ α : ProbabilityMeasure (particleGeodesics X)}
    (u : unitInterval) (h : ρ.map (particleSubpath 0 u) = α)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ρ.map (fun p ↦ particlePath p ((u:ℝ)*s)) = α.map (fun p ↦ particlePath p s) := by
  let v : unitInterval := ⟨s,hs⟩
  let w := particleTime 0 u v
  have hw : (w:ℝ) = (u:ℝ)*s := by simp [w,particleTime,v,mul_comm]
  have hL := particle_map_comp (particleSubpath_lipschitz (X := X) 0 u).continuous.measurable h
    (continuous_particleEval v).measurable
  simp only [Function.comp_def,particleSubpath_eval] at hL
  calc ρ.map (fun p ↦ particlePath p ((u:ℝ)*s)) = ρ.map (particleEval w) := by
         rw [← hw]
         exact congrArg ρ.map (funext fun p ↦ particlePath_at p w)
       _ = α.map (particleEval v) := hL
       _ = α.map (fun p ↦ particlePath p s) := congrArg α.map (funext fun p ↦ (particlePath_at p v).symm)

private theorem finite_interior_marginals (g : GeodesicSpace X) (n : ℕ) :
    ∀ (T : Finset ℝ), T.card = n → ∀ (ξ : ℝ → Wasserstein X 2), IsGeodesic ξ →
      (∀ s ∈ T, s ∈ Ioo (0:ℝ) 1) →
      ∃ ρ : ProbabilityMeasure (particleGeodesics X), OptimalParticleEndpoints ρ (ξ 0) (ξ 1) ∧
        ∀ s ∈ T, ρ.map (fun p ↦ particlePath p s) = (ξ s).toProbabilityMeasure := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn ξ hξ hT
    by_cases ne : T.Nonempty
    · let r := T.max' ne
      have hrT : r ∈ T := T.max'_mem ne
      obtain ⟨hr,hr'⟩ := hT r hrT
      let u : unitInterval := ⟨r,hr.le,hr'.le⟩
      let A := (T.erase r).image (fun s : ℝ ↦ s/r)
      have smaller : A.card < n := Finset.card_image_le.trans_lt ((Finset.card_erase_lt_of_mem hrT).trans_eq hn)
      have hAint : ∀ s ∈ A, s ∈ Ioo (0:ℝ) 1 := by
        intro s hs
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hne,hvT⟩ := Finset.mem_erase.mp hv
        exact ⟨div_pos (hT v hvT).1 hr,(div_lt_one hr).mpr (lt_of_le_of_ne (T.le_max' v hvT) hne)⟩
      let ζ (t : ℝ) := ξ (r*t)
      have hg : IsGeodesic ζ := by
        simpa [ζ,mul_comm] using hξ.reparam zero_mem_unit u.property
      obtain ⟨α,hα,hA⟩ := ih A.card smaller A rfl ζ hg hAint
      have first : OptimalParticleEndpoints α (ξ 0) (ξ r) := by simpa [ζ] using hα
      obtain ⟨β,second⟩ := exists_optimal_particle_endpoints g (ξ r) (ξ 1)
      obtain ⟨ρ,ho,hL,_⟩ := exists_joined_optimal_particle_law u hr hr'
        (hξ.dist_zero_left u.property) (hξ.dist_one_right u.property) first second
      refine ⟨ρ,ho,?_⟩
      intro s hs
      by_cases last : s = r
      · subst s
        have h := left_subpath_marginal u hL 1 one_mem_unit
        have endFun : (fun p : particleGeodesics X ↦ particlePath p 1) = particleEval 1 :=
          funext fun p ↦ particlePath_at p 1
        simpa only [mul_one,endFun] using h.trans (endFun ▸ first.marginals.2)
      · have member : s/r ∈ A := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨last,hs⟩)
        have hm := left_subpath_marginal u hL (s/r) ⟨(hAint _ member).1.le,(hAint _ member).2.le⟩
        have cancel : r*(s/r) = s := by field_simp
        simpa only [ζ,show (u:ℝ) = r from rfl,cancel] using hm.trans (hA _ member)
    · obtain ⟨ρ,ho⟩ := exists_optimal_particle_endpoints g (ξ 0) (ξ 1)
      exact ⟨ρ,ho,fun s hs ↦ (ne ⟨s,hs⟩).elim⟩

/-- A single optimal particle law represents a prescribed Wasserstein geodesic
at every time in an arbitrary finite collection. -/
theorem exists_particle_law_on_finset (g : GeodesicSpace X) {ξ : ℝ → Wasserstein X 2}
    (hξ : IsGeodesic ξ) (T : Finset unitInterval) :
    ∃ ρ : ProbabilityMeasure (particleGeodesics X), OptimalParticleEndpoints ρ (ξ 0) (ξ 1) ∧
      ∀ t ∈ T, ρ.map (particleEval t) = (ξ t).toProbabilityMeasure := by
  classical
  let A := (T.image (fun t : unitInterval ↦ (t:ℝ))).filter fun s ↦ s ∈ Ioo (0:ℝ) 1
  obtain ⟨ρ,ho,hA⟩ := finite_interior_marginals g A.card A rfl ξ hξ
    (fun s hs ↦ (Finset.mem_filter.mp hs).2)
  refine ⟨ρ,ho,?_⟩
  intro t ht
  rcases t.property.1.eq_or_lt with h₀ | h₀
  · have eq : t = 0 := Subtype.ext h₀.symm
    subst t
    exact ho.marginals.1
  rcases t.property.2.eq_or_lt with h₁ | h₁
  · have eq : t = 1 := Subtype.ext h₁
    subst t
    exact ho.marginals.2
  have mem : (t:ℝ) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (fun v : unitInterval ↦ (v:ℝ)) ht,h₀,h₁⟩
  exact (congrArg ρ.map (funext fun p ↦ (particlePath_at p t).symm)).trans (hA t mem)

/-- Every prescribed Wasserstein geodesic on a compact geodesic metric base
admits one optimal law of particle geodesics with its specified marginal at
every time in the closed interval. -/
theorem exists_particle_lift (g : GeodesicSpace X) {ξ : ℝ → Wasserstein X 2}
    (hξ : IsGeodesic ξ) : ∃ ρ : ProbabilityMeasure (particleGeodesics X), IsParticleLift ρ ξ := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  have he (t : unitInterval) := continuous_particleEval (X := X) t
  let cost : particleGeodesics X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ dist (particleEval 0 p) (particleEval 1 p)^2, ((he 0).dist (he 1)).pow 2⟩
  let S : Set (ProbabilityMeasure (particleGeodesics X)) :=
    {ρ | (∫ p, cost p ∂ρ.toMeasure) = dist (ξ 0) (ξ 1)^2}
  let C (t : unitInterval) : Set (ProbabilityMeasure (particleGeodesics X)) :=
    {ρ | ρ.map (particleEval t) = (ξ t).toProbabilityMeasure}
  have closedS : IsClosed S := isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction cost)
    continuous_const
  have closedC (t : unitInterval) : IsClosed (C t) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (he t)) continuous_const
  obtain ⟨ρ,hs,hc⟩ := closedS.isCompact.inter_iInter_nonempty C closedC (by
    intro T
    obtain ⟨m,ho,hT⟩ := exists_particle_law_on_finset g hξ T
    exact ⟨m,(particle_cost_eq m (he 0).measurable (he 1).measurable ho).symm,mem_iInter₂.mpr hT⟩)
  have marg : ∀ t : unitInterval, ρ.map (particleEval t) = (ξ t).toProbabilityMeasure := mem_iInter.mp hc
  exact ⟨ρ,marg,particle_optimal_of_cost_eq ρ (he 0).measurable (he 1).measurable (marg 0) (marg 1)
    (show (∫ p, cost p ∂ρ.toMeasure) = dist (ξ 0) (ξ 1)^2 from hs).symm⟩

/-- Three prescribed Wasserstein geodesics from one point have a simultaneous
particle representation with almost surely equal origins and the full optimal
path law of each arm as its marginal. -/
theorem exists_three_prescribed_particle_lifts (g : GeodesicSpace X) {ξ η ζ : ℝ → Wasserstein X 2}
    (hξ : IsGeodesic ξ) (hη : IsGeodesic η) (hζ : IsGeodesic ζ)
    (xy : ξ 0 = η 0) (xz : ξ 0 = ζ 0) :
    ∃ (α β θ : ProbabilityMeasure (particleGeodesics X))
      (ν : ProbabilityMeasure ((particleGeodesics X × particleGeodesics X) × particleGeodesics X)),
      IsParticleLift α ξ ∧ IsParticleLift β η ∧ IsParticleLift θ ζ ∧
      ν.map (fun v ↦ v.1.1) = α ∧ ν.map (fun v ↦ v.1.2) = β ∧ ν.map Prod.snd = θ ∧
      ∀ᵐ v ∂ν.toMeasure, particleEval 0 v.1.1 = particleEval 0 v.1.2 ∧
        particleEval 0 v.1.1 = particleEval 0 v.2 := by
  obtain ⟨α,hα⟩ := exists_particle_lift g hξ
  obtain ⟨β,hβ⟩ := exists_particle_lift g hη
  obtain ⟨θ,hθ⟩ := exists_particle_lift g hζ
  obtain ⟨ν,hν⟩ := exists_common_origin_particle_law α β θ
    (by rw [hα.1 0,hβ.1 0]; exact congrArg Wasserstein.toProbabilityMeasure xy)
    (by rw [hα.1 0,hθ.1 0]; exact congrArg Wasserstein.toProbabilityMeasure xz)
  exact ⟨α,β,θ,ν,hα,hβ,hθ,hν⟩

end CurvatureSign
