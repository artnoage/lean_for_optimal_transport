module

public import CurvatureSign.Complexes.WassersteinCompact
public import GradientFlows.Ch5.RationalDirac
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Lifting endpoint laws to the space of particle geodesics

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Each probability law on a compact metric target lifts across a continuous
surjection from a compact metric source. Finite Dirac mixtures lift pointwise
and the image of the pushforward on probability laws is closed. -/
theorem probabilityMap_surjective_of_compact {A Y : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : A → Y} (hf : Continuous f) (hs : Function.Surjective f) :
    Function.Surjective (fun ρ : ProbabilityMeasure A ↦ ρ.map f) := by
  intro μ
  have hd := dense_rationalConvexCombinations_diracProba (X := Y) (D := univ) dense_univ μ
  apply closure_minimal _ (isCompact_range (ProbabilityMeasure.continuous_map hf)).isClosed hd
  rintro ν ⟨m, q, atom, hq, hsum, hν⟩
  have hp (i : Fin m) : ∃ a : A, diracProba (f a) = (atom i).val := by
    obtain ⟨y, _, hy⟩ := (atom i).property
    obtain ⟨a, rfl⟩ := hs y
    exact ⟨a, hy⟩
  choose a ha using hp
  have hw (i : Fin m) : 0 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hw₁ : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hsum
  let ρ : ProbabilityMeasure A := ⟨_, isProbabilityMeasure_sum hw hw₁ (fun i ↦ diracProba (a i))⟩
  refine ⟨ρ, Subtype.ext ?_⟩
  change (∑ i, ENNReal.ofReal (q i : ℝ) • Measure.dirac (a i)).map f = ν.toMeasure
  rw [hν, Measure.map_finset_sum' hf.measurable.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ hf.measurable.aemeasurable, Measure.map_dirac' hf.measurable]
  exact congrArg (fun p : ProbabilityMeasure Y ↦ ENNReal.ofReal (q i : ℝ) • p.toMeasure) (ha i)

variable (X : Type*) [MetricSpace X]

/-- Constant-speed geodesics on the closed unit interval, with the uniform metric. -/
def particleGeodesics : Set (unitInterval →ᵇ X) :=
  {γ | ∀ s t : unitInterval, dist (γ s) (γ t) = dist s t * dist (γ 0) (γ 1)}

theorem isCompact_particleGeodesics [CompactSpace X] : IsCompact (particleGeodesics X) := by
  have he (t : unitInterval) : Continuous (fun γ : unitInterval →ᵇ X ↦ γ t) :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  apply BoundedContinuousFunction.arzela_ascoli₁
  · simp only [particleGeodesics, ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_eq ((he s).dist (he t)) (continuous_const.mul ((he 0).dist (he 1)))
  · let D := Metric.diam (univ : Set X)
    apply Metric.equicontinuous_of_continuity_modulus (fun u : ℝ ↦ u*D)
      (by simpa using (continuousAt_id (x := (0:ℝ))).tendsto.mul_const D)
    intro s t γ
    rw [γ.property s t]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ _) (mem_univ _)) dist_nonneg

variable {X}

/-- Evaluation of a particle geodesic at a specified time. -/
def particleEval (t : unitInterval) (γ : particleGeodesics X) : X := γ.val t

theorem continuous_particleEval (t : unitInterval) : Continuous (particleEval (X := X) t) :=
  (BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp continuous_subtype_val

theorem particleEndpoints_surjective (g : GeodesicSpace X) :
    Function.Surjective (fun γ : particleGeodesics X ↦ (particleEval 0 γ, particleEval 1 γ)) := by
  rintro ⟨a,b⟩
  obtain ⟨ξ, hξ⟩ := g.exists_geodesic a b
  let f : C(unitInterval, X) := ⟨fun t ↦ ξ t, continuousOn_iff_continuous_domRestrict.mp hξ.1.continuousOn⟩
  let γ := BoundedContinuousFunction.mkOfCompact f
  have hγ : γ ∈ particleGeodesics X := by
    intro s t
    change dist (ξ s) (ξ t) = dist s t * dist (ξ 0) (ξ 1)
    rw [hξ.1.dist_eq s s.property t t.property]
    congr 1
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact ⟨⟨γ,hγ⟩, Prod.ext hξ.2.1 hξ.2.2⟩

/-- Any law of endpoints lifts to a probability law on genuine constant-speed
particle geodesics, even at branching points. -/
theorem exists_particle_law [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]
    (g : GeodesicSpace X) (plan : ProbabilityMeasure (X × X)) :
    ∃ ρ : ProbabilityMeasure (particleGeodesics X),
      ρ.map (fun γ ↦ (particleEval 0 γ, particleEval 1 γ)) = plan := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  exact probabilityMap_surjective_of_compact
    ((continuous_particleEval 0).prodMk (continuous_particleEval 1)) (particleEndpoints_surjective g) plan

end CurvatureSign
