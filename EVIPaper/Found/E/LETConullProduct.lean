module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxKernel
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-!
# Borel rectangles for the LET marginal optimality inequality

codex, 2026-11-22. A closed relation holding for the product of two image
measures holds on the product of their supports. Applying this to the graphs
of measurable marginal densities gives the pointwise inequality in the
conull-set formulation of LMS23 Theorem 2.14. The rectangular test below also
obtains that inequality directly from bounds on positive-measure competitors.
-/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The product of two support points belongs to the support of the product measure. -/
theorem mem_prod_measure_support {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure U} {ν : Measure V} [SFinite ν]
    {x : U} {y : V} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    (x, y) ∈ (μ.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro W hW
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hW
  apply lt_of_lt_of_le _ (measure_mono hST)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx S hS).ne'
    ((Measure.mem_support_iff_forall _).mp hy T hT).ne'

/-- Preimages of the two image-measure supports give measurable conull sets on
whose Cartesian product a product-almost-everywhere closed relation holds. -/
theorem exists_conull_rectangle_of_ae_closed_relation {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace U] [TopologicalSpace V]
    [SecondCountableTopology U] [SecondCountableTopology V]
    [MeasurableSpace U] [MeasurableSpace V] [BorelSpace U] [BorelSpace V]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {f : X → U} {g : Y → V}
    (hf : Measurable f) (hg : Measurable g) {C : Set (U × V)} (hC : IsClosed C)
    (h : ∀ᵐ p ∂μ.prod ν, (f p.1, g p.2) ∈ C) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, (f x, g y) ∈ C := by
  have he : C ∈ ae ((μ.map f).prod (ν.map g)) := by
    rw [Measure.map_prod_map μ ν hf hg, mem_ae_map_iff (hf.prodMap hg).aemeasurable hC.measurableSet]
    exact h
  refine ⟨f ⁻¹' (μ.map f).support, g ⁻¹' (ν.map g).support,
    Measure.isClosed_support.measurableSet.preimage hf, Measure.isClosed_support.measurableSet.preimage hg,
    ae_of_ae_map hf.aemeasurable Measure.support_mem_ae,
    ae_of_ae_map hg.aemeasurable Measure.support_mem_ae, fun x hx y hy ↦ ?_⟩
  exact Measure.support_subset_of_isClosed hC he (mem_prod_measure_support hx hy)

namespace LogEntropyTransport

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- A real-valued product density inequality upgrades to a conull Borel rectangle. -/
theorem exists_conull_cos_sq_le_mul_of_ae (μ ν : Measure X) [SFinite ν] {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (h : ∀ᵐ z ∂μ.prod ν, hopfLaxCos (dist z.1 z.2) ^ 2 ≤ a z.1 * b z.2) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y := by
  let C : Set ((X × ℝ) × X × ℝ) := {p | hopfLaxCos (dist p.1.1 p.2.1) ^ 2 ≤ p.1.2 * p.2.2}
  have hC : IsClosed C := by
    dsimp only [C, hopfLaxCos]
    apply isClosed_le <;> fun_prop
  exact exists_conull_rectangle_of_ae_closed_relation μ ν (measurable_id.prodMk ha)
    (measurable_id.prodMk hb) hC h

/-- Borel preimage of the support of the graph measure. -/
def densityGraphSupport (μ : Measure X) (a : X → ℝ) : Set X :=
  (fun x ↦ (x, a x)) ⁻¹' (μ.map fun x ↦ (x, a x)).support

omit [SecondCountableTopology X] in
theorem measurableSet_densityGraphSupport (μ : Measure X) {a : X → ℝ} (ha : Measurable a) :
    MeasurableSet (densityGraphSupport μ a) :=
  Measure.isClosed_support.measurableSet.preimage (measurable_id.prodMk ha)

omit [BorelSpace X] in
theorem measure_compl_densityGraphSupport (μ : Measure X) {a : X → ℝ} (ha : Measurable a) :
    μ (densityGraphSupport μ a)ᶜ = 0 :=
  ae_of_ae_map (measurable_id.prodMk ha).aemeasurable Measure.support_mem_ae

omit [SecondCountableTopology X] in
private theorem graph_patch {μ : Measure X} {a : X → ℝ} (ha : Measurable a) {x : X}
    (hx : x ∈ densityGraphSupport μ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧
      ∀ z ∈ S, dist z x < ε / 2 ∧ a z < a x + ε := by
  let U : Set (X × ℝ) := Metric.ball x (ε / 2) ×ˢ Iio (a x + ε)
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Iio
  have hmem : (x, a x) ∈ U := ⟨Metric.mem_ball_self (by positivity), by simp [hε]⟩
  have hpos := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hmem)
  rw [Measure.map_apply (show Measurable (fun z : X ↦ (z, a z)) from measurable_id.prodMk ha)
    hU.measurableSet] at hpos
  exact ⟨_, hU.measurableSet.preimage (measurable_id.prodMk ha), hpos, fun _ hz ↦ hz⟩

omit [SecondCountableTopology X] in
/-- A violation at two graph-support points supplies a Borel rectangle with
positive marginal masses, bounded densities and uniformly short transport distance. -/
theorem exists_violating_rectangle_of_graph_support {μ ν : Measure X} {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) {x y : X}
    (hx : x ∈ densityGraphSupport μ a) (hy : y ∈ densityGraphSupport ν b)
    (ha₀ : 0 ≤ a x) (hb₀ : 0 ≤ b y)
    (hbad : a x * b y < hopfLaxCos (dist x y) ^ 2) :
    ∃ (S T : Set X) (p q r : ℝ), MeasurableSet S ∧ MeasurableSet T ∧ 0 < μ S ∧ 0 < ν T ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ r < Real.pi / 2 ∧
      (∀ z ∈ S, a z ≤ p) ∧ (∀ w ∈ T, b w ≤ q) ∧
      (∀ z ∈ S, ∀ w ∈ T, dist z w ≤ r) ∧ p * q < Real.cos r ^ 2 := by
  have hd : dist x y < Real.pi / 2 := by
    by_contra! hd
    rw [hopfLaxCos_of_far hd, zero_pow (by decide)] at hbad
    exact (mul_nonneg ha₀ hb₀).not_gt hbad
  have hgap : a x * b y < Real.cos (dist x y) ^ 2 := by
    simpa only [hopfLaxCos, min_eq_left hd.le] using hbad
  have hev : ∀ᶠ e : ℝ in 𝓝 0, (a x + e) * (b y + e) < Real.cos (dist x y + e) ^ 2 :=
    (show ContinuousAt (fun e : ℝ ↦ (a x + e) * (b y + e)) 0 by fun_prop).eventually_lt
      (show ContinuousAt (fun e : ℝ ↦ Real.cos (dist x y + e) ^ 2) 0 by fun_prop) (by simpa)
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < Real.pi / 2 - dist x y :=
    (eventually_lt_nhds (sub_pos.mpr hd)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hshort, hviol⟩ := (hpos.and (hsmall.and (hev.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨S, hS, hμS, hSa⟩ := graph_patch ha hx hε
  obtain ⟨T, hT, hνT, hTb⟩ := graph_patch hb hy hε
  refine ⟨S, T, a x + ε, b y + ε, dist x y + ε, hS, hT, hμS, hνT,
    add_pos_of_nonneg_of_pos ha₀ hε, add_pos_of_nonneg_of_pos hb₀ hε,
    add_pos_of_nonneg_of_pos dist_nonneg hε, by linarith, fun z hz ↦ (hSa z hz).2.le,
    fun w hw ↦ (hTb w hw).2.le, ?_, hviol⟩
  intro z hz w hw
  have hzw := dist_triangle4 z x y w
  have h₁ := (hSa z hz).1
  have h₂ := (hTb w hw).1
  rw [dist_comm w y] at h₂
  linarith

/-- Testing arbitrary positive-measure rectangles suffices for the pointwise LET
inequality on a Borel conull product of the endpoints. -/
theorem exists_conull_cos_sq_le_mul_of_rectangles (μ ν : Measure X) {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ y, 0 ≤ b y)
    (hrect : ∀ (S T : Set X), MeasurableSet S → MeasurableSet T → 0 < μ S → 0 < ν T →
      ∀ (p q r : ℝ), 0 < p → 0 < q → 0 < r → r < Real.pi / 2 →
      (∀ x ∈ S, a x ≤ p) → (∀ y ∈ T, b y ≤ q) → (∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r) →
      Real.cos r ^ 2 ≤ p * q) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y := by
  refine ⟨_, _, measurableSet_densityGraphSupport μ ha, measurableSet_densityGraphSupport ν hb,
    measure_compl_densityGraphSupport μ ha, measure_compl_densityGraphSupport ν hb,
    fun x hx y hy ↦ ?_⟩
  by_contra! hbad
  obtain ⟨S, T, p, q, r, hS, hT, hμ, hν, hp, hq, hr, hπ, h₀, h₁, hd, hlt⟩ :=
    exists_violating_rectangle_of_graph_support ha hb hx hy (ha₀ x) (hb₀ y) hbad
  exact hlt.not_ge (hrect S T hS hT hμ hν p q r hp hq hr hπ h₀ h₁ hd)

/-- An inequality for the real representatives of almost-everywhere finite
densities gives one for the original extended densities on Borel conull
subsets of the marginal supports where both representatives are finite. -/
theorem exists_conull_finite_ennreal_cos_sq_le_mul_of_toReal (μ ν : Measure X)
    {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ᵐ x ∂μ, a x ≠ ⊤) (hb' : ∀ᵐ y ∂ν, b y ≠ ⊤)
    (h : ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, hopfLaxCos (dist x y) ^ 2 ≤ (a x).toReal * (b y).toReal) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      S ⊆ μ.support ∧ T ⊆ ν.support ∧ (∀ x ∈ S, a x ≠ ⊤) ∧ (∀ y ∈ T, b y ≠ ⊤) ∧
      ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤ a x * b y := by
  obtain ⟨S, T, hS, hT, hμ, hν, hle⟩ := h
  let A := S ∩ (μ.support ∩ {x | a x ≠ ⊤})
  let B := T ∩ (ν.support ∩ {y | b y ≠ ⊤})
  have hA : A ∈ ae μ := (show ∀ᵐ x ∂μ, x ∈ S from hμ).and
    ((show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).and ha')
  have hB : B ∈ ae ν := (show ∀ᵐ y ∂ν, y ∈ T from hν).and
    ((show ∀ᵐ y ∂ν, y ∈ ν.support from Measure.support_mem_ae).and hb')
  refine ⟨A, B, hS.inter (Measure.isClosed_support.measurableSet.inter
    ((measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage ha)),
    hT.inter (Measure.isClosed_support.measurableSet.inter
    ((measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage hb)), hA, hB, fun _ h ↦ h.2.1,
    fun _ h ↦ h.2.1, fun _ h ↦ h.2.2, fun _ h ↦ h.2.2, fun x hx y hy ↦ ?_⟩
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hx.2.2 hy.2.2), ENNReal.toReal_mul]
  exact hle x hx.1 y hy.1

/-- Extended marginal densities satisfy the pointwise bound on a conull product
of their supports whenever they are finite marginal-almost everywhere and the
bound holds product-almost everywhere. -/
theorem exists_conull_finite_ennreal_cos_sq_le_mul_of_ae (μ ν : Measure X) [SFinite ν]
    {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ᵐ x ∂μ, a x ≠ ⊤) (hb' : ∀ᵐ y ∂ν, b y ≠ ⊤)
    (h : ∀ᵐ z ∂μ.prod ν, ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) ≤ a z.1 * b z.2) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ Sᶜ = 0 ∧ ν Tᶜ = 0 ∧
      S ⊆ μ.support ∧ T ⊆ ν.support ∧ (∀ x ∈ S, a x ≠ ⊤) ∧ (∀ y ∈ T, b y ≠ ⊤) ∧
      ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤ a x * b y := by
  apply exists_conull_finite_ennreal_cos_sq_le_mul_of_toReal μ ν ha hb ha' hb'
  apply exists_conull_cos_sq_le_mul_of_ae μ ν ha.ennreal_toReal hb.ennreal_toReal
  filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae ha', Measure.quasiMeasurePreserving_snd.ae hb']
    with z hz h₀ h₁
  simpa only [ENNReal.toReal_mul] using
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top h₀ h₁)).mp hz

end LogEntropyTransport

end EVIPaper
