module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETFromCone
public import EVIPaper.Found.E.RelaxedCompletion
public import EVIPaper.Found.M.PlanMass
public import EVIPaper.Found.R.RelaxedEnergy

/-! Author: codex. Measurable selection of separated density bands for the no-uphill
comparison in Lemma 5.4. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]
  {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- On a plan cut whose selected base coordinate lies in `U`, the homogeneous marginal
is dominated by the restriction of the full homogeneous marginal to `U`. -/
theorem homogeneousMarginalAt_restrict_le_restrict (o : X) (i : Fin 2)
    {S : Set (PhysicalCone X × PhysicalCone X)} (hS : MeasurableSet S)
    {U : Set X} (hU : MeasurableSet U)
    (hloc : ∀ p ∈ S, baseWithDefault o (ConePair.coord i p) ∈ U) :
    homogeneousMarginalAt i (P.restrict S) ≤ (homogeneousMarginalAt i P).restrict U := by
  let x := fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o (ConePair.coord i p)
  let w := fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius (ConePair.coord i p) ^ 2)
  have hx : Measurable x := (LogEntropyTransport.measurable_baseWithDefault o).comp
    (ConePair.measurable_coord i)
  have hmap (Q : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
      homogeneousMarginalAt i Q = (Q.toMeasure.withDensity w).map x :=
    (LogEntropyTransport.map_radial_weight_eq_homogeneous Q.toMeasure o
      (ConePair.measurable_coord i)).symm
  rw [hmap, hmap, Measure.restrict_map hx hU, FiniteMeasure.restrict_measure_eq,
    ← restrict_withDensity hS]
  exact Measure.map_mono (Measure.restrict_mono_set _ (fun p hp ↦ hloc p hp)) hx

private theorem homogeneousMarginalAt_restrict_ne_zero (i : Fin 2)
    {S : Set (PhysicalCone X × PhysicalCone X)} (hS : P.toMeasure S ≠ 0)
    (hr : ∀ p ∈ S, 0 < radius (ConePair.coord i p)) :
    homogeneousMarginalAt i (P.restrict S) ≠ 0 := by
  intro hz
  obtain ⟨p, hp, hapex⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (ae_coord_apex_of_homogeneous_zero i (P.restrict S) hz)
  exact (hr p hp).ne' (by rw [hapex, radius_apex])

/-- Restricting an absolutely continuous finite measure to a set with density at most
`M` gives a measure dominated by `M` times the reference on any containing set. -/
theorem restrict_le_smul_of_density_le (m : Measure X) [IsFiniteMeasure m]
    {μ : FiniteMeasure X} (hac : μ.toMeasure ≪ m) {D L : Set X} (hD : MeasurableSet D)
    (hDL : D ⊆ L) (M : ℝ≥0) (hbound : ∀ x ∈ D, measureDensity ⟨μ⟩ m x ≤ M) :
    μ.toMeasure.restrict D ≤ M • m.restrict L := by
  have heq := measureDensity_decomposition ⟨μ⟩ m
  rw [Measure.singularPart_eq_zero_of_ac hac, zero_add] at heq
  calc
    μ.toMeasure.restrict D = (m.restrict D).withDensity
        (fun x ↦ ENNReal.ofReal (measureDensity ⟨μ⟩ m x)) :=
      (congrArg (fun θ : Measure X ↦ θ.restrict D) heq).trans (restrict_withDensity hD _)
    _ ≤ (m.restrict D).withDensity (fun _ ↦ (M : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hD] with x hx
      simpa using ENNReal.ofReal_le_ofReal (hbound x hx)
    _ = M • m.restrict D := withDensity_const _
    _ ≤ M • m.restrict L := by
      intro s
      exact mul_le_mul_right (Measure.restrict_mono_set m hDL s) (M : ℝ≥0∞)

/-- A positive amount of uphill transport between positive radii contains a measurable
piece with nonzero marginals in separated bands. The source marginal on this piece has
a bounded density relative to the reference. -/
theorem AdmissiblePlan.exists_uphill_bands {μ ν : FiniteMeasure X}
    (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P) (m : Measure X) [IsFiniteMeasure m]
    (hac : μ.toMeasure ≪ m) (o : X) {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hbad : ¬ ∀ᵐ p ∂P.toMeasure, 0 < radius p.1 → 0 < radius p.2 →
      f (baseWithDefault o p.2) ≤ f (baseWithDefault o p.1)) :
    ∃ (a b : ℝ) (M : ℝ≥0) (S : Set (PhysicalCone X × PhysicalCone X)),
      0 ≤ a ∧ a < b ∧ MeasurableSet S ∧ P.toMeasure S ≠ 0 ∧
      homogeneousMarginalAt 0 (P.restrict S) ≠ 0 ∧ homogeneousMarginalAt 1 (P.restrict S) ≠ 0 ∧
      homogeneousMarginalAt 0 (P.restrict S) ≤ M • m.restrict {x | f x ≤ a} ∧
      homogeneousMarginalAt 1 (P.restrict S) ≤ ν.toMeasure.restrict {x | b ≤ f x} := by
  let x := fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o p.1
  let y := fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o p.2
  have hx : Measurable x := (LogEntropyTransport.measurable_baseWithDefault o).comp measurable_fst
  have hy : Measurable y := (LogEntropyTransport.measurable_baseWithDefault o).comp measurable_snd
  let g := measureDensity ⟨μ⟩ m
  let low (a : ℚ) (n : ℕ) := {z | f z ≤ (a : ℝ)} ∩ {z | g z ≤ (n : ℝ)}
  let high (b : ℚ) := {z | (b : ℝ) ≤ f z}
  have hlow (a : ℚ) (n : ℕ) : MeasurableSet (low a n) :=
    (measurableSet_le hf measurable_const).inter
      (measurableSet_le (measureDensity_measurable ⟨μ⟩ m) measurable_const)
  have hhigh (b : ℚ) : MeasurableSet (high b) := measurableSet_le measurable_const hf
  let J := {q : ℚ × ℚ // 0 ≤ q.1 ∧ q.1 < q.2}
  let cut (j : J × ℕ) := ConePair.positivePairs X ∩
    (x ⁻¹' low j.1.1.1 j.2 ∩ y ⁻¹' high j.1.1.2)
  have hunion : P.toMeasure (⋃ j, cut j) ≠ 0 := by
    intro he
    apply hbad
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with p hp
    intro hr hs
    by_contra! hup
    obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hup
    obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
    obtain ⟨n, hn⟩ := exists_nat_ge (g (x p))
    have ha : 0 ≤ a := by exact_mod_cast (hf₀ (x p)).trans hxa.le
    have hab' : a < b := by exact_mod_cast hab
    apply hp
    exact mem_iUnion.mpr ⟨(⟨(a, b), ha, hab'⟩, n), ⟨hr, hs⟩, ⟨hxa.le, hn⟩, hby.le⟩
  obtain ⟨⟨j, n⟩, hpos⟩ := exists_measure_pos_of_not_measure_iUnion_null hunion
  let a := j.val.1
  let b := j.val.2
  let S := cut (j, n)
  have hS : MeasurableSet S := ConePair.measurableSet_positivePairs.inter
    ((hx (hlow a n)).inter (hy (hhigh b)))
  have hn : P.toMeasure S ≠ 0 := hpos.ne'
  refine ⟨a, b, n, S, ?_, ?_, hS, hn, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast j.property.1
  · exact_mod_cast j.property.2
  · exact homogeneousMarginalAt_restrict_ne_zero 0 hn (fun _ hp ↦ hp.1.1)
  · exact homogeneousMarginalAt_restrict_ne_zero 1 hn (fun _ hp ↦ hp.1.2)
  · have hloc := homogeneousMarginalAt_restrict_le_restrict (P := P) o 0 hS (hlow a n)
      (fun _ hp ↦ hp.2.1)
    rw [hP.1] at hloc
    exact hloc.trans (restrict_le_smul_of_density_le m hac (hlow a n) inter_subset_left n
      (fun _ hz ↦ hz.2))
  · have hloc := homogeneousMarginalAt_restrict_le_restrict (P := P) o 1 hS (hhigh b)
      (fun _ hp ↦ hp.2.2)
    rwa [hP.2] at hloc

end EVIPaper
