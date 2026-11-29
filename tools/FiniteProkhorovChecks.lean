/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.M.FiniteProkhorov
import EVIPaper.Inst.Sec2.HKMeasure  -- codex, completeness checks

/-! codex. Boundary checks for narrow compactness of finite measures. -/

namespace FiniteProkhorovChecks

open MeasureTheory Metric Set Filter Topology EVIPaper.FiniteMeasureOps
open scoped ENNReal NNReal

/-- Every sequence on an empty base satisfies the criterion with mass bound zero. -/
theorem empty_base {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [IsEmpty X] (μ : ℕ → FiniteMeasure X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 0) := by
  have zero (ν : FiniteMeasure X) : ν = 0 :=
    FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)
  have ht : IsTightMeasureSet (FiniteMeasure.toMeasure '' range μ) :=
    IsTightMeasureSet.of_compactSpace
  obtain ⟨ν, _, φ, hφ, hv⟩ := exists_tendsto_subseq_of_mass_le_of_tight μ 0
    (fun n ↦ by rw [zero (μ n), FiniteMeasure.zero_mass]) ht
  exact ⟨φ, hφ, zero ν ▸ hv⟩

/-- Perfectly tight measures at one point can have unbounded total mass. -/
theorem unbounded_masses :
    let m := fun n : ℕ ↦ (n : ℝ≥0) • pointMass (0 : ℝ)
    IsTightMeasureSet (FiniteMeasure.toMeasure '' range m) ∧ ¬ IsCompact (closure (range m)) := by
  intro m
  have hm (n : ℕ) : (m n).mass = (n : ℝ≥0) := by
    change ((n : ℝ≥0) • pointMass (0 : ℝ)) univ = (n : ℝ≥0)
    rw [FiniteMeasure.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp [pointMass]
  constructor
  · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    refine ⟨{0}, isCompact_singleton, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change ((n : ℝ≥0) • Measure.dirac (0 : ℝ)) {0}ᶜ ≤ ε
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  · intro hc
    obtain ⟨C, hC⟩ := ((isCompact_closure_iff_mass_bounded_and_tight _).mp hc).1
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact (not_lt_of_ge (hm n ▸ hC _ (mem_range_self n))) hn

private structure Site where
  index : ℕ
deriving DecidableEq, Countable

private noncomputable instance : MetricSpace Site where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero := by intro x y h; by_contra hne; simp [hne] at h

private theorem site_dist (x y : Site) : dist x y = if x = y then 0 else 1 := rfl

private instance : DiscreteTopology Site := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have h : ball x 1 = {x} := by ext y; by_cases hy : y = x <;> simp [mem_ball, site_dist, hy]
  exact h ▸ isOpen_ball

private instance : CompleteSpace Site := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra hne
  have h := hN N le_rfl n hn
  simp [site_dist, hne] at h

private instance : Infinite Site := Infinite.of_injective Site.mk (fun _ _ h ↦ congrArg Site.index h)
private noncomputable instance : MeasurableSpace Site := borel Site
private instance : BorelSpace Site := ⟨rfl⟩

/-- On the complete countable discrete space with distance one between distinct points, every
Dirac mass lies in a single closed unit ball, but their family has no compact narrow closure. -/
private theorem discrete_unit_ball :
    let o : Site := ⟨0⟩
    (∀ x : Site, (pointMass x).mass = 1 ∧ (pointMass x).toMeasure (closedBall o 1)ᶜ = 0) ∧
      ¬ IsCompact (closure (pointMass '' (univ : Set Site))) := by
  intro o
  have hball : closedBall o 1 = univ := by
    ext x
    by_cases hx : x = o <;> simp [Metric.mem_closedBall, site_dist, hx]
  constructor
  · intro x
    simp [hball, FiniteMeasure.mass, pointMass]
  · intro hc
    have h := (isCompact_closure_diracs_iff isClosed_univ).mp hc
    exact Set.infinite_univ (isCompact_iff_finite.mp h)

#print axioms empty_base
#print axioms unbounded_masses
#print axioms discrete_unit_ball

/-! codex. Boundary cases for compact-tail completeness. -/

open EVIPaper

/-- The two metric spaces are complete even when there are no probabilities. -/
theorem completeness_empty_base {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [IsEmpty X] :
    CompleteSpace (HKMeasure X) ∧ CompleteSpace (SHKMeasure X) ∧ IsEmpty (SHKMeasure X) :=
  ⟨inferInstance, inferInstance, ⟨fun ν ↦ isEmptyElim (SHKMeasure.nonempty_iff.mp ⟨ν⟩).some⟩⟩

/-- The closed unit thickening of a compact singleton can be noncompact, although both
measure metrics on this base are complete. -/
private theorem complete_on_nonproper_base :
    CompleteSpace (HKMeasure Site) ∧ CompleteSpace (SHKMeasure Site) ∧
    ¬ IsCompact (cthickening 1 ({⟨0⟩} : Set Site)) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hall : cthickening 1 ({⟨0⟩} : Set Site) = univ := by
    apply eq_univ_of_forall
    intro x
    apply closedBall_subset_cthickening_singleton (⟨0⟩ : Site) 1
    by_cases hx : x = ⟨0⟩ <;> simp [Metric.mem_closedBall, site_dist, hx]
  rw [hall, isCompact_iff_finite]
  exact infinite_univ

/-- Vanishing weights allow the support points to move arbitrarily, even though the
measures form a uniformly tight, HK-Cauchy family with zero limit. -/
theorem vanishing_atoms {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [CompleteSpace X] (x : ℕ → X) (a : ℕ → ℝ≥0) (ha : Tendsto a atTop (𝓝 0)) :
    let u := fun n ↦ (⟨a n • pointMass (x n)⟩ : HKMeasure X)
    Tendsto u atTop (𝓝 ⟨0⟩) ∧
      IsTightMeasureSet (FiniteMeasure.toMeasure '' range (fun n ↦ (u n).toFiniteMeasure)) := by
  intro u
  have hdist (n) : dist (u n) (⟨0⟩ : HKMeasure X) = Real.sqrt (a n : ℝ) := by
    rw [HKMeasure.dist_eq_hkDistance, hkDistance_zero_right]
    change Real.sqrt ((((a n : ℝ≥0∞) • Measure.dirac (x n)) univ).toReal) = _
    simp [Measure.smul_apply]
  have h : Tendsto u atTop (𝓝 ⟨0⟩) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [hdist]
    simpa only [NNReal.coe_zero, Real.sqrt_zero] using (NNReal.tendsto_coe.mpr ha).sqrt
  exact ⟨h, isTightMeasureSet_of_cauchySeq_hk h.cauchySeq⟩

#print axioms completeness_empty_base
#print axioms complete_on_nonproper_base
#print axioms vanishing_atoms

end FiniteProkhorovChecks
