module

public import CurvatureSign.Transport.FiniteMatching

/-!
# Finite dual certificates for quadratic matching

Prices on the two finite label sets give lower bounds for every Borel coupling of their
site laws. Equality confines an optimal plan to the pairs where the price sum equals
the cost. Repeated sites and splitting of mass are allowed.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace GradientFlows

variable {ι Y : Type*} [Fintype ι]

private noncomputable def priceEnvelope [MetricSpace Y] [Nonempty ι] (y : ι → Y) (b : ι → ℝ) (z : Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ dist z (y j)^2 - b j

private theorem priceEnvelope_measurable [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty ι] (y : ι → Y) (b : ι → ℝ) :
    Measurable (priceEnvelope y b) :=
  (Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦
    (((continuous_id.dist (continuous_const (y := y j))).pow 2).sub continuous_const)).measurable

private theorem priceEnvelope_eq [MetricSpace Y] [Nonempty ι] {x y : ι → Y} {a b : ι → ℝ}
    (feasible : ∀ i j, a i + b j ≤ dist (x i) (y j)^2)
    (tight : ∀ i, a i + b i = dist (x i) (y i)^2) (i : ι) :
    priceEnvelope y b (x i) = a i := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by linarith only [tight i])
  · exact Finset.le_inf' _ _ fun j _ ↦ by linarith only [feasible i j]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]

private theorem coordinate_integral {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω)
    (m : ProbabilityMeasure ι) (x : ι → Y) {P : Ω → Y} (hP : Measurable P)
    (hmap : (π : Measure Ω).map P = (m : Measure ι).map x) {U : Y → ℝ} (hU : Measurable U) :
    Integrable (fun p ↦ U (P p)) (π : Measure Ω) ∧
      ∫ p, U (P p) ∂(π : Measure Ω) = ∫ i, U (x i) ∂(m : Measure ι) := by
  have hx := measurable_of_finite x
  constructor
  · apply (integrable_map_measure hU.aestronglyMeasurable hP.aemeasurable).mp
    rw [hmap]
    exact (integrable_map_measure hU.aestronglyMeasurable hx.aemeasurable).mpr Integrable.of_finite
  · rw [← integral_map hP.aemeasurable hU.aestronglyMeasurable, hmap,
      integral_map hx.aemeasurable hU.aestronglyMeasurable]

private theorem coordinate_in_range [MeasurableSingletonClass Y] {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω)
    (m : ProbabilityMeasure ι) (x : ι → Y) {P : Ω → Y} (hP : Measurable P)
    (hmap : (π : Measure Ω).map P = (m : Measure ι).map x) :
    ∀ᵐ p ∂(π : Measure Ω), P p ∈ range x := by
  apply ae_of_ae_map hP.aemeasurable
  rw [hmap]
  exact (ae_map_iff (measurable_of_finite x).aemeasurable (finite_range x).measurableSet).mpr
    (ae_of_all _ fun i ↦ mem_range_self i)

variable [MetricSpace Y] [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

/-- A finite feasible price pair with equality on matching labels certifies optimality.
Every optimal Borel coupling is concentrated on site pairs with equality in the certificate. -/
theorem labelPlan_optimal_of_prices (m : ProbabilityMeasure ι) (x y : ι → Y) (a b : ι → ℝ)
    (feasible : ∀ i j, a i + b j ≤ dist (x i) (y j)^2)
    (tight : ∀ i, a i + b i = dist (x i) (y i)^2) :
    let opts := optimalPlans (distPowCost 2) (labelLaw m x).toProbabilityMeasure
      (labelLaw m y).toProbabilityMeasure
    labelPlan m x y ∈ opts ∧ ∀ π ∈ opts, ∀ᵐ p ∂(π : Measure (Y × Y)),
      ∃ i j, p = (x i, y j) ∧ a i + b j = dist (x i) (y j)^2 := by
  let : Nonempty ι := m.nonempty
  let U := priceEnvelope y b
  let V := priceEnvelope x a
  let F := fun p : Y × Y ↦ U p.1 + V p.2
  let D := fun p : Y × Y ↦ dist p.1 p.2 ^ 2
  have hU (i : ι) : U (x i) = a i := priceEnvelope_eq feasible tight i
  have hV (j : ι) : V (y j) = b j := priceEnvelope_eq
    (fun j i ↦ by simpa only [add_comm, dist_comm] using feasible i j)
    (fun j ↦ by simpa only [add_comm, dist_comm] using tight j) j
  have data (π : ProbabilityMeasure (Y × Y)) (hπ : π ∈ transportPlans
      (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure) :
      Integrable F (π : Measure (Y × Y)) ∧ Integrable D (π : Measure (Y × Y)) ∧ F ≤ᵐ[(π : Measure (Y × Y))] D ∧
      (∫ p, F p ∂(π : Measure (Y × Y))) = labelCost m x y ∧
      ∀ᵐ p ∂(π : Measure (Y × Y)), p.1 ∈ range x ∧ p.2 ∈ range y := by
    have hu := coordinate_integral π m x measurable_fst hπ.1 (priceEnvelope_measurable y b)
    have hv := coordinate_integral π m y measurable_snd hπ.2 (priceEnvelope_measurable x a)
    have S := (coordinate_in_range π m x measurable_fst hπ.1).and
      (coordinate_in_range π m y measurable_snd hπ.2)
    have M₁ : π.map Prod.fst = (labelLaw m x).toProbabilityMeasure := Subtype.ext hπ.1
    have M₂ : π.map Prod.snd = (labelLaw m y).toProbabilityMeasure := Subtype.ext hπ.2
    refine ⟨hu.1.add hv.1, integrable_mapped_distance π measurable_fst measurable_snd
      (M₁.symm ▸ (labelLaw m x).hasFiniteMoment) (M₂.symm ▸ (labelLaw m y).hasFiniteMoment),
      ?_, ?_, S⟩
    · filter_upwards [S] with p hp
      obtain ⟨i,hi⟩ := hp.1
      obtain ⟨j,hj⟩ := hp.2
      simpa only [F,D,← hi,← hj,hU,hV] using feasible i j
    · rw [show (∫ p, F p ∂(π : Measure (Y × Y))) = _ from integral_add hu.1 hv.1,
        hu.2,hv.2,← integral_add Integrable.of_finite Integrable.of_finite]
      exact integral_congr_ae (ae_of_all _ fun i ↦ by change U (x i)+V (y i) = _; rw [hU,hV,tight])
  have R := (inferInstance : Fact (RadonSpace Y)).out
  obtain ⟨π₀,h₀⟩ := exists_mem_optimalPlans R R (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure
  obtain ⟨hF,hD,hFD,e,_⟩ := data π₀ h₀.1
  have value : labelCost m x y = dist (labelLaw m x) (labelLaw m y)^2 := by
    apply le_antisymm _ (wasserstein_sq_le_particle_cost m (measurable_of_finite x)
      (measurable_of_finite y) rfl rfl)
    exact e.symm.le.trans ((integral_mono_ae hF hD hFD).trans_eq
      ((optimal_iff_coupling_cost_eq h₀.1).mp h₀))
  refine ⟨(optimal_iff_coupling_cost_eq (labelPlan_mem m x y)).mpr
    ((labelPlan_real_cost m x y).trans value),?_⟩
  intro π hπ
  obtain ⟨hF,hD,hFD,e,S⟩ := data π hπ.1
  have eq := (integral_eq_iff_of_ae_le hF hD hFD).mp
    ((e.trans value).trans ((optimal_iff_coupling_cost_eq hπ.1).mp hπ).symm)
  filter_upwards [S,eq] with p hp he
  obtain ⟨i,hi⟩ := hp.1
  obtain ⟨j,hj⟩ := hp.2
  refine ⟨i,j,Prod.ext hi.symm hj.symm,?_⟩
  simpa only [F,D,← hi,← hj,hU,hV] using he

/-- If every equality pair in the certificate has the prescribed target site and the
source sites are distinct, the matching-label plan is the unique optimal coupling. -/
theorem unique_labelPlan_of_prices (m : ProbabilityMeasure ι) (x y : ι → Y) (a b : ι → ℝ)
    (hx : Function.Injective x) (feasible : ∀ i j, a i + b j ≤ dist (x i) (y j)^2)
    (tight : ∀ i, a i + b i = dist (x i) (y i)^2)
    (rigid : ∀ i j, a i + b j = dist (x i) (y j)^2 → y j = y i) :
    let opts := optimalPlans (distPowCost 2) (labelLaw m x).toProbabilityMeasure
      (labelLaw m y).toProbabilityMeasure
    labelPlan m x y ∈ opts ∧ ∀ π ∈ opts, π = labelPlan m x y := by
  obtain ⟨opt,supp⟩ := labelPlan_optimal_of_prices m x y a b feasible tight
  have emb : MeasurableEmbedding x := ⟨hx,measurable_of_finite x,
    fun s _ ↦ (s.toFinite.image x).measurableSet⟩
  obtain ⟨i₀⟩ := m.nonempty
  obtain ⟨T,hT,hxy⟩ := emb.exists_measurable_extend (g := y) (measurable_of_finite y)
    (fun _ ↦ ⟨y i₀⟩)
  have eg (π : ProbabilityMeasure (Y × Y)) (hπ : π ∈ optimalPlans (distPowCost 2)
      (labelLaw m x).toProbabilityMeasure (labelLaw m y).toProbabilityMeasure) :
      π = graphPlan (labelLaw m x).toProbabilityMeasure T := by
    have he : ∀ᵐ p ∂(π : Measure (Y × Y)), p.2 = T p.1 := by
      filter_upwards [supp π hπ] with p ⟨i,j,h,eq⟩
      exact h ▸ (rigid i j eq).trans (congrFun hxy i).symm
    have hm : π.map Prod.fst = (labelLaw m x).toProbabilityMeasure := Subtype.ext hπ.1.1
    simpa only [hm] using eq_graphPlan_of_ae hT.aemeasurable he
  exact ⟨opt,fun π h ↦ (eg π h).trans (eg _ opt).symm⟩

end CurvatureSign.Transport
