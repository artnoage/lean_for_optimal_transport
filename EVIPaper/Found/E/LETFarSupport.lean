module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConcentration
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Active and far support of ordinary LET marginals

codex. The strict π/2-neighborhood in LMS23 (2.12) determines the part of each endpoint that
can carry an ordinary plan of finite objective. A density product bound on a conull rectangle
gives the reverse absolute continuity in the repaired Theorem 2.14.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The active part of the first endpoint support, as in LMS23 (2.12). The open thickening
is empty when the opposite support is empty. -/
def activeSupport (μ ν : Measure X) : Set X :=
  μ.support ∩ Metric.thickening (Real.pi / 2) ν.support

/-- The far part of the first endpoint support. Distances equal to π/2 are far. -/
def farSupport (μ ν : Measure X) : Set X :=
  μ.support \ Metric.thickening (Real.pi / 2) ν.support

variable [BorelSpace X]

theorem measurableSet_activeSupport (μ ν : Measure X) : MeasurableSet (activeSupport μ ν) :=
  μ.isClosed_support.measurableSet.inter Metric.isOpen_thickening.measurableSet

theorem measurableSet_farSupport (μ ν : Measure X) : MeasurableSet (farSupport μ ν) :=
  μ.isClosed_support.measurableSet.diff Metric.isOpen_thickening.measurableSet

section FiniteObjective

variable [SecondCountableTopology X] {μ ν : FiniteMeasure X} {η : FiniteMeasure (X × X)}

/-- An ordinary plan of finite LET objective is carried by the two active supports. -/
theorem ae_mem_activeSupports_of_objective_ne_top (h : objective μ ν η ≠ ⊤) :
    ∀ᵐ z ∂(η : Measure (X × X)), z.1 ∈ activeSupport μ ν ∧ z.2 ∈ activeSupport ν μ := by
  obtain ⟨hμ, hν⟩ := marginals_ac_of_objective_ne_top h
  have hs : ∀ᵐ z ∂(η : Measure (X × X)), z.1 ∈ (μ : Measure X).support :=
    ae_of_ae_map measurable_fst.aemeasurable (hμ.ae_le (μ : Measure X).support_mem_ae)
  have ht : ∀ᵐ z ∂(η : Measure (X × X)), z.2 ∈ (ν : Measure X).support :=
    ae_of_ae_map measurable_snd.aemeasurable (hν.ae_le (ν : Measure X).support_mem_ae)
  filter_upwards [hs, ht, ae_dist_lt_of_objective_ne_top h] with z hz₀ hz₁ hd
  exact ⟨⟨hz₀, Metric.mem_thickening_iff.mpr ⟨z.2, hz₁, hd⟩⟩,
    ⟨hz₁, Metric.mem_thickening_iff.mpr ⟨z.1, hz₀, (dist_comm z.2 z.1).trans_lt hd⟩⟩⟩

/-- Both marginals are absolutely continuous with respect to the endpoint restricted to its
active support. This holds for every finite-objective plan. -/
theorem marginals_ac_activeSupport_of_objective_ne_top (h : objective μ ν η ≠ ⊤) :
    (η : Measure (X × X)).fst ≪ (μ : Measure X).restrict (activeSupport μ ν) ∧
      (η : Measure (X × X)).snd ≪ (ν : Measure X).restrict (activeSupport ν μ) := by
  have ha := ae_mem_activeSupports_of_objective_ne_top h
  obtain ⟨hμ, hν⟩ := marginals_ac_of_objective_ne_top h
  have h₀ : ∀ᵐ x ∂(η : Measure (X × X)).fst, x ∈ activeSupport μ ν :=
    (ae_map_iff (p := fun x : X ↦ x ∈ activeSupport (μ : Measure X) ν)
      measurable_fst.aemeasurable (measurableSet_activeSupport (μ : Measure X) ν)).mpr
      (ha.mono fun _ hz ↦ hz.1)
  have h₁ : ∀ᵐ y ∂(η : Measure (X × X)).snd, y ∈ activeSupport ν μ :=
    (ae_map_iff (p := fun y : X ↦ y ∈ activeSupport (ν : Measure X) μ)
      measurable_snd.aemeasurable (measurableSet_activeSupport (ν : Measure X) μ)).mpr
      (ha.mono fun _ hz ↦ hz.2)
  exact ⟨(Measure.restrict_eq_self_of_ae_mem h₀) ▸ hμ.restrict (activeSupport (μ : Measure X) ν),
    (Measure.restrict_eq_self_of_ae_mem h₁) ▸ hν.restrict (activeSupport (ν : Measure X) μ)⟩

/-- The forward absolute continuities for any optimizer of the ordinary LET problem. -/
theorem marginals_ac_activeSupport_of_minimizes (hmin : ∀ π, objective μ ν η ≤ objective μ ν π) :
    (η : Measure (X × X)).fst ≪ (μ : Measure X).restrict (activeSupport μ ν) ∧
      (η : Measure (X × X)).snd ≪ (ν : Measure X).restrict (activeSupport ν μ) :=
  marginals_ac_activeSupport_of_objective_ne_top (objective_ne_top_of_minimizes hmin)

/-- Each far support has zero mass under the corresponding ordinary marginal. -/
theorem marginals_null_farSupport_of_objective_ne_top (h : objective μ ν η ≠ ⊤) :
    (η : Measure (X × X)).fst (farSupport μ ν) = 0 ∧
      (η : Measure (X × X)).snd (farSupport ν μ) = 0 := by
  obtain ⟨hμ, hν⟩ := marginals_ac_activeSupport_of_objective_ne_top h
  have null_far (m n : Measure X) : m.restrict (activeSupport m n) (farSupport m n) = 0 := by
    have hempty : farSupport m n ∩ activeSupport m n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨_, hfar⟩, ⟨_, hnear⟩⟩
      exact hfar hnear
    rw [Measure.restrict_apply (measurableSet_farSupport m n), hempty, measure_empty]
  exact ⟨hμ (null_far μ ν), hν (null_far ν μ)⟩

end FiniteObjective

omit [BorelSpace X] in
private theorem exists_short_mem_of_conull {ν : Measure X} {B : Set X}
    (hB : ∀ᵐ y ∂ν, y ∈ B) {x : X} (hx : x ∈ Metric.thickening (Real.pi / 2) ν.support) :
    ∃ y ∈ B, dist x y < Real.pi / 2 := by
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
  have hyball : y ∈ Metric.ball x (Real.pi / 2) := by simpa [Metric.mem_ball, dist_comm] using hxy
  have hpos := (ν.mem_support_iff_forall y).mp hy _ (Metric.isOpen_ball.mem_nhds hyball)
  by_contra! hfar
  apply hpos.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hB] with z hz
  simpa only [Metric.mem_ball, dist_comm z x, not_lt] using hfar z hz

omit [BorelSpace X] in
private theorem factor_pos_of_product {ν : Measure X} {B : Set X} {g : X → ℝ≥0∞}
    {a : ℝ≥0∞} {x : X} (hB : ∀ᵐ y ∂ν, y ∈ B) (hx : x ∈ Metric.thickening (Real.pi / 2) ν.support)
    (hprod : ∀ y ∈ B, ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ a * g y) :
    0 < a := by
  obtain ⟨y, hy, hxy⟩ := exists_short_mem_of_conull hB hx
  have hcos : 0 < Real.cos (dist x y) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [show 0 ≤ dist x y from dist_nonneg, Real.pi_pos], hxy⟩
  have hle := hprod y hy
  rw [min_eq_left hxy.le] at hle
  apply pos_iff_ne_zero.mpr
  intro ha
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hcos)).not_ge
    (by simpa only [ha, zero_mul] using hle)

omit [BorelSpace X] in
/-- On a conull rectangle satisfying the density product inequality, the density at
every active point of its own factor is positive. Only the opposite conull set is used
to find a positive-measure ball of short pairs. -/
theorem density_pos_on_activeSupport_of_rectangle {μ ν : Measure X} {A B : Set X}
    {f g : X → ℝ≥0∞} (hA : ∀ᵐ x ∂μ, x ∈ A) (hB : ∀ᵐ y ∂ν, y ∈ B)
    (hprod : ∀ x ∈ A, ∀ y ∈ B,
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ f x * g y) :
    (∀ x ∈ A, x ∈ activeSupport μ ν → 0 < f x) ∧
      (∀ y ∈ B, y ∈ activeSupport ν μ → 0 < g y) := by
  refine ⟨fun x hx hs ↦ factor_pos_of_product hB hs.2 (hprod x hx), ?_⟩
  intro y hy hs
  apply factor_pos_of_product (g := f) hA hs.2
  intro x hx
  simpa only [dist_comm y x, mul_comm (g y) (f x)] using hprod x hx y hy

omit [PseudoMetricSpace X] [BorelSpace X] in
private theorem restrict_ac_density_of_pos {μ : Measure X} {A S : Set X} {f : X → ℝ≥0∞}
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hS : MeasurableSet S) (hf : Measurable f)
    (hpos : ∀ x ∈ A, x ∈ S → 0 < f x) : μ.restrict S ≪ μ.withDensity f := by
  have ha : μ.restrict S ≪ (μ.restrict S).withDensity f := by
    apply withDensity_absolutelyContinuous' hf.aemeasurable
    filter_upwards [ae_restrict_of_ae hA, ae_restrict_mem hS] with x hx hs using (hpos x hx hs).ne'
  rw [← restrict_withDensity hS] at ha
  exact ha.trans Measure.restrict_le_self.absolutelyContinuous

/-- The reverse absolute continuities for marginal density representatives satisfying the
product inequality on a conull rectangle. Together with the finite-objective implication
these yield equivalence of each marginal and its active endpoint restriction. -/
theorem activeSupport_ac_marginals_of_rectangle {μ ν : FiniteMeasure X}
    {η : FiniteMeasure (X × X)} {A B : Set X} {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (he₀ : (μ : Measure X).withDensity f = (η : Measure (X × X)).fst)
    (he₁ : (ν : Measure X).withDensity g = (η : Measure (X × X)).snd)
    (hA : ∀ᵐ x ∂(μ : Measure X), x ∈ A) (hB : ∀ᵐ y ∂(ν : Measure X), y ∈ B)
    (hprod : ∀ x ∈ A, ∀ y ∈ B,
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ f x * g y) :
    (μ : Measure X).restrict (activeSupport μ ν) ≪ (η : Measure (X × X)).fst ∧
      (ν : Measure X).restrict (activeSupport ν μ) ≪ (η : Measure (X × X)).snd := by
  obtain ⟨hp, hq⟩ := density_pos_on_activeSupport_of_rectangle hA hB hprod
  rw [← he₀, ← he₁]
  exact ⟨restrict_ac_density_of_pos hA (measurableSet_activeSupport (μ : Measure X) ν) hf hp,
    restrict_ac_density_of_pos hB (measurableSet_activeSupport (ν : Measure X) μ) hg hq⟩

/-- Inside a conull density-product rectangle, take the points of the endpoint support with
a finite density, retaining far points precisely where the density vanishes. -/
def densitySupportSet (μ ν : Measure X) (A : Set X) (f : X → ℝ≥0∞) : Set X :=
  {x | x ∈ A ∧ x ∈ μ.support ∧ f x < ⊤ ∧ (x ∈ farSupport μ ν → f x = 0)}

theorem measurableSet_densitySupportSet (μ ν : Measure X) {A : Set X} (hA : MeasurableSet A)
    {f : X → ℝ≥0∞} (hf : Measurable f) : MeasurableSet (densitySupportSet μ ν A f) :=
  hA.inter (μ.isClosed_support.measurableSet.inter
    ((measurableSet_lt hf measurable_const).inter ((measurableSet_farSupport μ ν).imp
      (measurableSet_eq_fun hf measurable_const))))

/-- A density representing a measure which vanishes on the far support is zero there
almost everywhere for the original endpoint. -/
theorem ae_density_zero_on_farSupport {μ ν m : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f)
    (he : μ.withDensity f = m) (hfar : m (farSupport μ ν) = 0) :
    ∀ᵐ x ∂μ, x ∈ farSupport μ ν → f x = 0 := by
  rw [← he, withDensity_apply f (measurableSet_farSupport μ ν), lintegral_eq_zero_iff hf] at hfar
  exact (ae_restrict_iff' (measurableSet_farSupport μ ν)).mp hfar

/-- The Borel refinement of a conull rectangle factor remains conull for the endpoint.
Finite ordinary marginals satisfy the two measure hypotheses by their density representation
and `marginals_null_farSupport_of_objective_ne_top`. -/
theorem ae_mem_densitySupportSet [SecondCountableTopology X] {μ ν m : Measure X}
    [IsFiniteMeasure m] {A : Set X} {f : X → ℝ≥0∞} (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hf : Measurable f) (he : μ.withDensity f = m) (hfar : m (farSupport μ ν) = 0) :
    ∀ᵐ x ∂μ, x ∈ densitySupportSet μ ν A f := by
  have hfin : ∫⁻ x, f x ∂μ ≠ ⊤ := by
    simpa only [← he, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] using
      measure_ne_top m univ
  filter_upwards [hA, μ.support_mem_ae, ae_lt_top hf hfin, ae_density_zero_on_farSupport hf he hfar]
    with x hx hs hfinite hzero using ⟨hx, hs, hfinite, hzero⟩

end EVIPaper.LogEntropyTransport
