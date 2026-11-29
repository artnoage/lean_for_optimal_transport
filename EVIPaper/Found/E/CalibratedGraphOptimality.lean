module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.NoUphillPlan
public import EVIPaper.Found.E.HopfLaxCone
public import EVIPaper.Found.E.WeakDuality
public import EVIPaper.Found.M.HomogeneousRestriction
import Mathlib.Tactic

/-! codex. Physical HK optimality and rigidity of a calibrated transport-growth graph
with a separated stationary reservoir. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone LogEntropyTransport MeasureTheory Set Filter
open scoped ENNReal NNReal

/-- The apex pair, a stationary reservoir ray, or the prescribed moving graph ray. -/
def CalibratedGraphPair {X : Type*} (o : X) (V K : Set X) (T : X → X) (w : X → ℝ≥0)
    (z : PhysicalCone X × PhysicalCone X) : Prop :=
  (radius z.1 = 0 ∧ radius z.2 = 0) ∨
  (0 < radius z.2 ∧ z.1 = z.2 ∧ baseWithDefault o z.2 ∈ V) ∨
  (0 < radius z.1 ∧ 0 < radius z.2 ∧ baseWithDefault o z.2 ∈ K ∧
    baseWithDefault o z.1 = T (baseWithDefault o z.2) ∧
    radius z.1 = (w (baseWithDefault o z.2) : ℝ) * radius z.2)

private noncomputable def physicalCos {X : Type*} [Dist X] (x y : X) : ℝ :=
  Real.cos (min (dist x y) Real.pi)

private theorem physicalCos_le_hopf {X : Type*} [PseudoMetricSpace X] (x y : X) :
    physicalCos x y ≤ hopfLaxCos (dist x y) :=
  (le_max_left _ 0).trans_eq (max_coneCos_zero_eq_hopfLaxCos dist_nonneg)

private theorem eq_of_physicalCos_one {X : Type*} [MetricSpace X] {x y : X}
    (h : physicalCos x y = 1) : x = y := by
  by_contra hn
  have ht := lt_min (dist_pos.mpr hn) Real.pi_pos
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by norm_num)
    (min_le_right (dist x y) Real.pi) ht
  simp [physicalCos, ← h] at hc

private theorem angular_root {d A B : ℝ} (hd : 0 ≤ d) (hA : 0 < A) (hB : 0 < B)
    (hl : hopfLaxCos d ^ 2 ≤ A * B) :
    Real.cos (min d Real.pi) ≤ Real.sqrt A * Real.sqrt B ∧
    (Real.cos (min d Real.pi) = Real.sqrt A * Real.sqrt B ↔ hopfLaxCos d ^ 2 = A * B) := by
  have hroot : hopfLaxCos d ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA.le]
    exact Real.le_sqrt_of_sq_le hl
  have hc : Real.cos (min d Real.pi) ≤ hopfLaxCos d :=
    (le_max_left _ 0).trans_eq (max_coneCos_zero_eq_hopfLaxCos hd)
  have hs : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  refine ⟨hc.trans hroot, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [le_antisymm hroot (h ▸ hc), hs]
  · have he : hopfLaxCos d = Real.sqrt A * Real.sqrt B := by
      nlinarith only [h, hs, hopfLaxCos_nonneg hd, mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)]
    have hp : 0 < hopfLaxCos d := he ▸ mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
    have ht : d < Real.pi / 2 := lt_of_not_ge fun hf ↦ hp.ne' (hopfLaxCos_of_far hf)
    simpa [hopfLaxCos, min_eq_left ht.le, min_eq_left (show d ≤ Real.pi by linarith [Real.pi_pos])] using he

private theorem padding_factors {X : Type*} [MeasurableSpace X] [MetricSpace X]
    {U K V : Set X} {T : X → X} {w : X → ℝ≥0} {a b : X → ℝ}
    (mV : MeasurableSet V) (ma : Measurable a) (mb : Measurable b)
    (pa : ∀ x ∈ U, 0 < a x) (pb : ∀ y ∈ K, 0 < b y) (hT : MapsTo T K U)
    (dU : ∀ x ∈ U, x ∉ V) (dK : ∀ y ∈ K, y ∉ V)
    (hU : ∀ x ∈ U, ∀ z ∈ V, Real.cos (min (dist x z) Real.pi) < Real.sqrt (a x))
    (hK : ∀ y ∈ K, ∀ z ∈ V, Real.cos (min (dist z y) Real.pi) < Real.sqrt (b y))
    (hle : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y)
    (heq : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 = a x * b y ↔ x = T y)
    (hw : ∀ y ∈ K, a (T y) * (w y : ℝ) ^ 2 = b y) :
    ∃ A B : X → ℝ, Measurable A ∧ Measurable B ∧
      (∀ x ∈ U ∪ V, 0 < A x) ∧ (∀ y ∈ K ∪ V, 0 < B y) ∧
      (∀ x ∈ U ∪ V, ∀ y ∈ K ∪ V, physicalCos x y ≤ A x * B y ∧
        (physicalCos x y = A x * B y →
          (x = y ∧ y ∈ V ∧ A x = B y) ∨ (y ∈ K ∧ x = T y ∧ B y = A x * w y))) ∧
      (∀ y ∈ V, physicalCos y y = A y * B y ∧ A y = B y) ∧
      (∀ y ∈ K, physicalCos (T y) y = A (T y) * B y ∧ B y = A (T y) * w y) := by
  classical
  let A := V.piecewise (fun _ : X ↦ (1 : ℝ)) (fun x ↦ Real.sqrt (a x))
  let B := V.piecewise (fun _ : X ↦ (1 : ℝ)) (fun y ↦ Real.sqrt (b y))
  have posA (x) (hx : x ∈ U ∪ V) : 0 < A x := by
    by_cases h : x ∈ V
    · simp [A, h]
    · simpa [A, h] using Real.sqrt_pos.mpr (pa x (hx.resolve_right h))
  have posB (y) (hy : y ∈ K ∪ V) : 0 < B y := by
    by_cases h : y ∈ V
    · simp [B, h]
    · simpa [B, h] using Real.sqrt_pos.mpr (pb y (hy.resolve_right h))
  have graph (y) (hy : y ∈ K) : physicalCos (T y) y = A (T y) * B y ∧ B y = A (T y) * w y := by
    have ht := hT hy
    have hf := (angular_root dist_nonneg (pa _ ht) (pb _ hy) (hle _ ht _ hy)).2.mpr
      ((heq _ ht _ hy).mpr rfl)
    have hg := congrArg Real.sqrt (hw y hy).symm
    rw [Real.sqrt_mul (pa _ ht).le, Real.sqrt_sq (w y).coe_nonneg] at hg
    simpa [A, B, dU _ ht, dK _ hy, physicalCos] using And.intro hf hg
  refine ⟨A, B, measurable_const.piecewise mV ma.sqrt, measurable_const.piecewise mV mb.sqrt,
    posA, posB, ?_, ?_, graph⟩
  · intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hc := angular_root dist_nonneg (pa x hx) (pb y hy) (hle x hx y hy)
      have hc' : physicalCos x y ≤ A x * B y ∧
          (physicalCos x y = A x * B y ↔ hopfLaxCos (dist x y) ^ 2 = a x * b y) := by
        simpa [physicalCos, A, B, dU x hx, dK y hy] using hc
      refine ⟨hc'.1, fun h ↦ Or.inr ?_⟩
      obtain rfl := (heq x hx y hy).mp (hc'.2.mp h)
      exact ⟨hy, rfl, (graph y hy).2⟩
    · have hs : physicalCos x y < A x * B y := by
        simpa only [physicalCos, A, B, piecewise_eq_of_notMem _ _ _ (dU x hx),
          piecewise_eq_of_mem _ _ _ hy, mul_one] using hU x hx y hy
      exact ⟨hs.le, fun h ↦ (hs.ne h).elim⟩
    · have hs : physicalCos x y < A x * B y := by
        simpa only [physicalCos, A, B, piecewise_eq_of_mem _ _ _ hx,
          piecewise_eq_of_notMem _ _ _ (dK y hy), one_mul] using hK y hy x hx
      exact ⟨hs.le, fun h ↦ (hs.ne h).elim⟩
    · have ht : A x * B y = 1 := by simp [A, B, hx, hy]
      refine ⟨(Real.cos_le_one _).trans_eq ht.symm, fun h ↦ Or.inl ?_⟩
      exact ⟨eq_of_physicalCos_one (h.trans ht), hy, by simp [A, B, hx, hy]⟩
  · intro y hy
    simp [A, B, hy, physicalCos, Real.pi_pos.le]

private theorem weighted_contact {r s A B c : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc : c ≤ A * B) :
    2 * r * s * c ≤ (r * A) ^ 2 + (s * B) ^ 2 ∧
    (2 * r * s * c = (r * A) ^ 2 + (s * B) ^ 2 → c = A * B ∧ r * A = s * B) := by
  have hgap : (r * A) ^ 2 + (s * B) ^ 2 - 2 * r * s * c =
      (r * A - s * B) ^ 2 + (2 * r * s) * (A * B - c) := by ring
  have hp : 0 < 2 * r * s := by positivity
  have h₁ := sq_nonneg (r * A - s * B)
  have h₂ := mul_nonneg hp.le (sub_nonneg.mpr hc)
  refine ⟨by linarith, fun he ↦ ?_⟩
  have hz : (r * A - s * B) ^ 2 + (2 * r * s) * (A * B - c) = 0 := by linarith only [hgap, he]
  obtain ⟨hz₁, hz₂⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hz
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hz₂).resolve_left hp.ne')).symm,
    sub_eq_zero.mp (sq_eq_zero_iff.mp hz₁)⟩

private noncomputable def radialSum {X : Type*} (z : PhysicalCone X × PhysicalCone X) : ℝ≥0∞ :=
  ENNReal.ofReal (radius z.1 ^ 2) + ENNReal.ofReal (radius z.2 ^ 2)

private noncomputable def factorCost {X : Type*} [Dist X] (A B : X → ℝ)
    (z : PhysicalCone X × PhysicalCone X) : ℝ≥0∞ :=
  liftTest (fun x ↦ ENNReal.ofReal (A x ^ 2)) z.1 +
    liftTest (fun y ↦ ENNReal.ofReal (B y ^ 2)) z.2 + PhysicalCone.cost z.1 z.2

private theorem lift_factor {X : Type*} (o : X) (f : X → ℝ) (p : PhysicalCone X) :
    liftTest (fun x ↦ ENNReal.ofReal (f x ^ 2)) p =
      ENNReal.ofReal ((radius p * f (baseWithDefault o p)) ^ 2) := by
  rcases p with ⟨u | q⟩
  · simp [radius, liftTest]
  · simp [radius, liftTest, baseWithDefault, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

private theorem factor_comparison {X : Type*} [MetricSpace X] (o : X) (A B : X → ℝ)
    (z : PhysicalCone X × PhysicalCone X) :
    let r := radius z.1
    let s := radius z.2
    let x := baseWithDefault o z.1
    let y := baseWithDefault o z.2
    (radialSum z ≤ factorCost A B z ↔
      2 * r * s * physicalCos x y ≤ (r * A x) ^ 2 + (s * B y) ^ 2) ∧
    (radialSum z = factorCost A B z ↔
      2 * r * s * physicalCos x y = (r * A x) ^ 2 + (s * B y) ^ 2) := by
  intro r s x y
  have hl : radialSum z = ENNReal.ofReal (r ^ 2 + s ^ 2) :=
    (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  have hn : 0 ≤ (r * A x) ^ 2 + (s * B y) ^ 2 + costSq z.1 z.2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (costSq_nonneg _ _)
  have hh : factorCost A B z = ENNReal.ofReal ((r * A x) ^ 2 + (s * B y) ^ 2 + costSq z.1 z.2) := by
    rw [factorCost, lift_factor o, lift_factor o, PhysicalCone.cost,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (costSq_nonneg _ _)]
  have hi : r ^ 2 + s ^ 2 - costSq z.1 z.2 = 2 * r * s * physicalCos x y :=
    physicalInteraction_eq_cos o z.1 z.2
  rw [hl, hh, ENNReal.ofReal_le_ofReal_iff hn]
  refine ⟨by constructor <;> intro h <;> linarith only [hi, h], ?_⟩
  constructor
  · intro h
    have e := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (sq_nonneg _)), ENNReal.toReal_ofReal hn] at e
    linarith only [e, hi]
  · intro h
    exact congrArg ENNReal.ofReal (by linarith only [h, hi])

private theorem eq_of_coordinates {X : Type*} (o : X) {p q : PhysicalCone X}
    (hb : baseWithDefault o p = baseWithDefault o q) (hr : radius p = radius q) : p = q := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · cases u; cases v; rfl
  · exact (q.2.2.ne hr).elim
  · exact (p.2.2.ne' hr).elim
  · exact congrArg positive (Prod.ext hb (Subtype.ext hr))

private theorem classify_pair {X : Type*} [MetricSpace X] (o : X) {U K V : Set X}
    {T : X → X} {w : X → ℝ≥0} {A B : X → ℝ}
    (pA : ∀ x ∈ U ∪ V, 0 < A x) (pB : ∀ y ∈ K ∪ V, 0 < B y)
    (hbase : ∀ x ∈ U ∪ V, ∀ y ∈ K ∪ V, physicalCos x y ≤ A x * B y ∧
      (physicalCos x y = A x * B y →
        (x = y ∧ y ∈ V ∧ A x = B y) ∨ (y ∈ K ∧ x = T y ∧ B y = A x * w y)))
    (z : PhysicalCone X × PhysicalCone X)
    (hz₀ : 0 < radius z.1 → baseWithDefault o z.1 ∈ U ∪ V)
    (hz₁ : 0 < radius z.2 → baseWithDefault o z.2 ∈ K ∪ V) :
    radialSum z ≤ factorCost A B z ∧
      (radialSum z = factorCost A B z → CalibratedGraphPair o V K T w z) := by
  let r := radius z.1
  let s := radius z.2
  let x := baseWithDefault o z.1
  let y := baseWithDefault o z.2
  have ⟨hl, he⟩ := factor_comparison o A B z
  change (_ ↔ 2 * r * s * physicalCos x y ≤ (r * A x) ^ 2 + (s * B y) ^ 2) at hl
  change (_ ↔ 2 * r * s * physicalCos x y = (r * A x) ^ 2 + (s * B y) ^ 2) at he
  rw [hl]
  rcases (radius_nonneg z.1).eq_or_lt with hr | hr
  · have hr' : r = 0 := hr.symm
    refine ⟨by simpa [hr'] using sq_nonneg (s * B y), fun h ↦ Or.inl ⟨hr', ?_⟩⟩
    by_contra hs
    have ps := lt_of_le_of_ne (radius_nonneg z.2) (Ne.symm hs)
    have hab := pB _ (hz₁ ps)
    have h' := he.mp h
    simp [hr'] at h'
    exact (sq_pos_of_pos (mul_pos ps hab)).ne h'
  rcases (radius_nonneg z.2).eq_or_lt with hs | hs
  · have hs' : s = 0 := hs.symm
    refine ⟨by simpa [hs'] using sq_nonneg (r * A x), fun h ↦ ?_⟩
    have hab := pA _ (hz₀ hr)
    have h' := he.mp h
    simp [hs'] at h'
    exact ((sq_pos_of_pos (mul_pos hr hab)).ne h').elim
  have hc := hbase x (hz₀ hr) y (hz₁ hs)
  have hw := weighted_contact (r := r) (s := s) hr hs hc.1
  refine ⟨hw.1, fun h ↦ ?_⟩
  obtain ⟨hc', hr'⟩ := hw.2 (he.mp h)
  rcases hc.2 hc' with ⟨hxy, hy, hab⟩ | ⟨hy, ht, hab⟩
  · have hrs : r = s :=
      mul_right_cancel₀ (pB y (hz₁ hs)).ne' (hab ▸ hr')
    exact Or.inr (Or.inl ⟨hs, eq_of_coordinates o hxy hrs, hy⟩)
  · have hrs : r = (w y : ℝ) * s := by
      apply mul_right_cancel₀ (pA x (hz₀ hr)).ne'
      rw [hr', hab]
      ring
    exact Or.inr (Or.inr ⟨hr, hs, hy, ht, hrs⟩)

open ConeCoordinates

variable {X : Type*} [MeasurableSpace X]

/-- The unit-radius reservoir diagonal and the reversed transport-growth graph. -/
noncomputable def calibratedGraphPlan (η μ : FiniteMeasure X) (ε : ℝ≥0) (T : X → X)
    (w : X → ℝ≥0) : FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  η.map (fun z ↦ (unitLift z, unitLift z)) +
    (ε • μ).map (fun y ↦ (project (T y, w y), unitLift y))

/-- The explicit calibrated candidate has exactly the prescribed homogeneous marginals. -/
theorem calibratedGraphPlan_admissible (η μ ν : FiniteMeasure X) (ε : ℝ≥0) {T : X → X}
    {w : X → ℝ≥0} (mT : Measurable T) (mw : Measurable w)
    (hpush : transportGrowthMeasure μ.toMeasure T w = ν.toMeasure) :
    AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ (calibratedGraphPlan η μ ε T w) := by
  have hs : transportGrowthMeasure (ε • μ).toMeasure T w = (ε • ν).toMeasure := by
    change (((ε : ℝ≥0∞) • μ.toMeasure).withDensity (fun y ↦ (w y : ℝ≥0∞) ^ 2)).map T = _
    rw [withDensity_smul_measure, Measure.map_smul _ mT.aemeasurable]
    exact congrArg ((ε : ℝ≥0∞) • ·) hpush
  have hgraph := (halfConeGraph_admissible (ε • μ) (ε • ν) mT mw hs).swap
  have mG : Measurable (fun x ↦ (unitLift x, project (T x, w x))) :=
    measurable_unitLift.prodMk (measurable_project.comp (mT.prodMk mw))
  rw [halfConeGraph, FiniteMeasureOps.map_map _ mG measurable_swap] at hgraph
  exact (diagonalPlan_admissible ⟨η⟩).add hgraph

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The physical (angle truncated at π) cost of the candidate, in extended nonnegative reals. -/
theorem calibratedGraphPlan_cost (η μ : FiniteMeasure X) (ε : ℝ≥0) {T : X → X}
    {w : X → ℝ≥0} (mT : Measurable T) (mw : Measurable w) :
    conePlanCost (calibratedGraphPlan η μ ε T w) =
      (ε : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ((w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) *
        Real.cos (min (dist (T y) y) Real.pi)) ∂μ.toMeasure := by
  let G (y : X) := (project (T y, w y), unitLift y)
  have mG : Measurable G := (measurable_project.comp (mT.prodMk mw)).prodMk measurable_unitLift
  have hcost (y : X) : costSq (G y).1 (G y).2 =
      (w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) * Real.cos (min (dist (T y) y) Real.pi) := by
    simpa [G, show project (y, (1 : ℝ≥0)) = unitLift y by simp [project]] using
      costSq_project_eq_cos_pi (T y) y (w y) 1
  rw [calibratedGraphPlan, conePlanCost_add, diagonalPlan_cost ⟨η⟩, zero_add,
    conePlanCost_map _ mG, FiniteMeasure.toMeasure_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul]
  exact congrArg ((ε : ℝ≥0∞) * ·) (lintegral_congr fun y ↦ congrArg ENNReal.ofReal (hcost y))

private theorem graph_cost_nonneg (r : ℝ≥0) (d : ℝ) :
    0 ≤ (r : ℝ) ^ 2 + 1 - 2 * (r : ℝ) * Real.cos (min d Real.pi) := by
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (min d Real.pi))
    (show 0 ≤ 2 * (r : ℝ) by positivity)
  nlinarith only [hc, sq_nonneg ((r : ℝ) - 1)]

/-- A finite weighted image gives an integrable physical graph cost. -/
theorem integrable_calibratedGraphCost (μ ν : FiniteMeasure X) {T : X → X} {w : X → ℝ≥0}
    (mT : Measurable T) (mw : Measurable w) (hpush : transportGrowthMeasure μ.toMeasure T w = ν.toMeasure) :
    Integrable (fun y ↦ (w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) *
      Real.cos (min (dist (T y) y) Real.pi)) μ.toMeasure := by
  let f (y : X) := (w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) * Real.cos (min (dist (T y) y) Real.pi)
  have mf : Measurable f := by unfold f; fun_prop
  have hcost := calibratedGraphPlan_cost (0 : FiniteMeasure X) μ 1 mT mw
  have hfin := (calibratedGraphPlan_admissible (0 : FiniteMeasure X) μ ν 1 mT mw hpush).cost_ne_top
  have hI : (∫⁻ y, ENNReal.ofReal (f y) ∂μ.toMeasure) ≠ ⊤ := by
    simpa only [ENNReal.coe_one, one_mul] using hcost.symm.trans_ne hfin
  exact ((integrable_toReal_iff mf.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)).mpr hI).congr
    (ae_of_all _ fun y ↦ ENNReal.toReal_ofReal (graph_cost_nonneg (w y) (dist (T y) y)))

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_radialSum : Measurable (radialSum (X := X)) :=
  ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal.add
    ((measurable_radius.comp measurable_snd).pow_const 2).ennreal_ofReal

private theorem measurable_factorCost {A B : X → ℝ} (mA : Measurable A) (mB : Measurable B) :
    Measurable (factorCost A B) :=
  (((measurable_liftTest (mA.pow_const 2).ennreal_ofReal).comp measurable_fst).add
    ((measurable_liftTest (mB.pow_const 2).ennreal_ofReal).comp measurable_snd)).add measurable_cost

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem integrate_factors {μ₀ μ₁ : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) {A B : X → ℝ} (mA : Measurable A) (mB : Measurable B) :
    (∫⁻ z, radialSum z ∂α.toMeasure) = μ₀.toFiniteMeasure.toMeasure univ + μ₁.toFiniteMeasure.toMeasure univ ∧
    (∫⁻ z, factorCost A B z ∂α.toMeasure) =
      ((∫⁻ x, ENNReal.ofReal (A x ^ 2) ∂μ₀.toFiniteMeasure.toMeasure) +
       (∫⁻ y, ENNReal.ofReal (B y ^ 2) ∂μ₁.toFiniteMeasure.toMeasure)) + conePlanCost α := by
  have mf : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
      liftTest (fun x ↦ ENNReal.ofReal (A x ^ 2)) z.1) :=
    (measurable_liftTest (mA.pow_const 2).ennreal_ofReal).comp measurable_fst
  have mg : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
      liftTest (fun y ↦ ENNReal.ofReal (B y ^ 2)) z.2) :=
    (measurable_liftTest (mB.pow_const 2).ennreal_ofReal).comp measurable_snd
  have mfg : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
      liftTest (fun x ↦ ENNReal.ofReal (A x ^ 2)) z.1 +
        liftTest (fun y ↦ ENNReal.ofReal (B y ^ 2)) z.2) := mf.add mg
  constructor
  · rw [← hα.first_radial_moment, ← hα.second_radial_moment]
    exact lintegral_add_left ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal _
  · rw [← hα.1, ← hα.2, lintegral_homogeneousMarginalAt 0 α (mA.pow_const 2).ennreal_ofReal,
      lintegral_homogeneousMarginalAt 1 α (mB.pow_const 2).ennreal_ofReal]
    unfold factorCost
    rw [lintegral_add_left mfg, lintegral_add_left mf]
    rfl

private theorem saturates_candidate (o : X) (η μ : FiniteMeasure X) (ε : ℝ≥0)
    {K V : Set X} {T : X → X} {w : X → ℝ≥0} {A B : X → ℝ}
    (mT : Measurable T) (mw : Measurable w) (mA : Measurable A) (mB : Measurable B)
    (hη : ∀ᵐ x ∂η.toMeasure, x ∈ V) (hμ : ∀ᵐ y ∂μ.toMeasure, y ∈ K)
    (pB : ∀ y ∈ K, 0 < B y)
    (hd : ∀ y ∈ V, physicalCos y y = A y * B y ∧ A y = B y)
    (hg : ∀ y ∈ K, physicalCos (T y) y = A (T y) * B y ∧ B y = A (T y) * w y) :
    radialSum =ᵐ[(calibratedGraphPlan η μ ε T w).toMeasure] factorCost A B := by
  have mE := measurableSet_eq_fun (measurable_radialSum (X := X)) (measurable_factorCost mA mB)
  change ∀ᵐ z ∂(calibratedGraphPlan η μ ε T w).toMeasure, radialSum z = factorCost A B z
  rw [calibratedGraphPlan, FiniteMeasure.toMeasure_add, ae_add_measure_iff]
  constructor
  · apply (ae_map_iff (measurable_unitLift.prodMk measurable_unitLift).aemeasurable mE).mpr
    filter_upwards [hη] with y hy
    apply (factor_comparison o A B (unitLift y, unitLift y)).2.mpr
    change 2 * 1 * 1 * physicalCos y y = (1 * A y) ^ 2 + (1 * B y) ^ 2
    rw [(hd y hy).1, (hd y hy).2]
    ring
  · have mG : Measurable (fun y ↦ (project (T y, w y), unitLift y)) :=
      (measurable_project.comp (mT.prodMk mw)).prodMk measurable_unitLift
    apply (ae_map_iff mG.aemeasurable mE).mpr
    apply Measure.ae_smul_measure (p := fun y ↦ radialSum (project (T y, w y), unitLift y) =
      factorCost A B (project (T y, w y), unitLift y))
    filter_upwards [hμ] with y hy
    obtain ⟨hc, hab⟩ := hg y hy
    have hp : 0 < (w y : ℝ) := by
      apply lt_of_le_of_ne (w y).coe_nonneg
      intro hz
      exact (pB y hy).ne' (by rw [hab, ← hz, mul_zero])
    have hb : baseWithDefault o (project (T y, w y)) = T y := by
      rw [project, unitLift, scale_positive hp]
      rfl
    apply (factor_comparison o A B (project (T y, w y), unitLift y)).2.mpr
    have hr : radius (project (T y, w y)) = w y := by simp [project, radius_scale (w y).coe_nonneg]
    change 2 * radius (project (T y, w y)) * 1 * physicalCos (baseWithDefault o _) y =
      (radius (project (T y, w y)) * A (baseWithDefault o _)) ^ 2 + (1 * B y) ^ 2
    rw [hb, hr, hc, hab]
    ring

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem ae_supported_base (o : X) {S : Set X} (mS : MeasurableSet S) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (h : homogeneousMarginalAt i α Sᶜ = 0) :
    ∀ᵐ z ∂α.toMeasure, 0 < radius (ConePair.coord i z) → baseWithDefault o (ConePair.coord i z) ∈ S := by
  filter_upwards [ae_positive_mem_of_homogeneousMarginalAt mS i α h] with z hz hr
  generalize he : ConePair.coord i z = p at hr ⊢
  rcases p with ⟨u | q⟩
  · exact ((lt_irrefl 0) hr).elim
  · exact hz q he

/-- codex. Strict inequality between the two blocks suffices for physical optimality. -/
theorem calibratedGraph_optimal_of_cross_slack (o : X) (η μ ν : FiniteMeasure X) (ε : ℝ≥0)
    {U K V : Set X} {T : X → X} {w : X → ℝ≥0} {a b : X → ℝ}
    (mU : MeasurableSet U) (mK : MeasurableSet K) (mV : MeasurableSet V)
    (mT : Measurable T) (mw : Measurable w) (ma : Measurable a) (mb : Measurable b)
    (hη : ∀ᵐ x ∂η.toMeasure, x ∈ V) (hμ : ∀ᵐ y ∂μ.toMeasure, y ∈ K)
    (hpush : transportGrowthMeasure μ.toMeasure T w = ν.toMeasure) (hT : MapsTo T K U)
    (pa : ∀ x ∈ U, 0 < a x) (pb : ∀ y ∈ K, 0 < b y)
    (dU : ∀ x ∈ U, x ∉ V) (dK : ∀ y ∈ K, y ∉ V)
    (hU : ∀ x ∈ U, ∀ z ∈ V, Real.cos (min (dist x z) Real.pi) < Real.sqrt (a x))
    (hK : ∀ y ∈ K, ∀ z ∈ V, Real.cos (min (dist z y) Real.pi) < Real.sqrt (b y))
    (hle : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y)
    (heq : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 = a x * b y ↔ x = T y)
    (hw : ∀ y ∈ K, a (T y) * (w y : ℝ) ^ 2 = b y) :
    conePlanCost (calibratedGraphPlan η μ ε T w) = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ∧
    hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ^ 2 =
      (ε : ℝ) * ∫ y, (w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) *
        Real.cos (min (dist (T y) y) Real.pi) ∂μ.toMeasure ∧
    ∀ α : FiniteMeasure (PhysicalCone X × PhysicalCone X),
      AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ α →
      conePlanCost α = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ →
      ∀ᵐ z ∂α.toMeasure, CalibratedGraphPair o V K T w z := by
  obtain ⟨A, B, mA, mB, pA, pB, hbase, hdiag, hgraph⟩ :=
    padding_factors mV ma mb pa pb hT dU dK hU hK hle heq hw
  let μ₀ : HKMeasure X := ⟨η + ε • ν⟩
  let μ₁ : HKMeasure X := ⟨η + ε • μ⟩
  let β := calibratedGraphPlan η μ ε T w
  have hβ : AdmissiblePlan μ₀ μ₁ β := calibratedGraphPlan_admissible η μ ν ε mT mw hpush
  have hν : ∀ᵐ x ∂ν.toMeasure, x ∈ U := by
    rw [← hpush, transportGrowthMeasure]
    apply (ae_map_iff (p := fun x ↦ x ∈ U) mT.aemeasurable mU).mpr
    exact (hμ.mono fun _ hy ↦ hT hy).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have h₀ : ∀ᵐ x ∂μ₀.toFiniteMeasure.toMeasure, x ∈ U ∪ V :=
    ae_add_measure_iff.mpr ⟨hη.mono fun _ hx ↦ Or.inr hx,
      Measure.ae_smul_measure (hν.mono fun _ hx ↦ Or.inl hx) ε⟩
  have h₁ : ∀ᵐ x ∂μ₁.toFiniteMeasure.toMeasure, x ∈ K ∪ V :=
    ae_add_measure_iff.mpr ⟨hη.mono fun _ hx ↦ Or.inr hx,
      Measure.ae_smul_measure (hμ.mono fun _ hx ↦ Or.inl hx) ε⟩
  have hc {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ₀ μ₁ α) :
      ∀ᵐ z ∂α.toMeasure, radialSum z ≤ factorCost A B z ∧
        (radialSum z = factorCost A B z → CalibratedGraphPair o V K T w z) := by
    filter_upwards [ae_supported_base o (mU.union mV) 0 α (hα.1 ▸ ae_iff.mp h₀),
      ae_supported_base o (mK.union mV) 1 α (hα.2 ▸ ae_iff.mp h₁)] with z hx hy
    exact classify_pair o pA pB hbase z hx hy
  let M := μ₀.toFiniteMeasure.toMeasure univ + μ₁.toFiniteMeasure.toMeasure univ
  let I := (∫⁻ x, ENNReal.ofReal (A x ^ 2) ∂μ₀.toFiniteMeasure.toMeasure) +
    ∫⁻ y, ENNReal.ofReal (B y ^ 2) ∂μ₁.toFiniteMeasure.toMeasure
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have sat := saturates_candidate o η μ ε mT mw mA mB hη hμ (fun y hy ↦ pB y (Or.inl hy))
    hdiag hgraph
  have hval : M = I + conePlanCost β := (integrate_factors hβ mA mB).1.symm.trans
    ((lintegral_congr_ae sat).trans (integrate_factors hβ mA mB).2)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top hM (le_self_add.trans_eq hval.symm)
  have ho : conePlanCost β = hkCostInf μ₀ μ₁ := by
    refine le_antisymm (le_iInf fun ⟨α, hα⟩ ↦ ?_) (hkCostInf_le_cost hβ)
    apply WithTop.le_of_add_le_add_left hI
    exact hval.symm.le.trans (((integrate_factors hα mA mB).1.symm.le.trans
      (lintegral_mono_ae ((hc hα).mono fun _ hz ↦ hz.1))).trans (integrate_factors hα mA mB).2.le)
  refine ⟨ho, ?_, ?_⟩
  · change hkDistance μ₀ μ₁ ^ 2 = _
    rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, ← ho,
      calibratedGraphPlan_cost η μ ε mT mw, ENNReal.toReal_mul, ENNReal.coe_toReal]
    congr 1
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ graph_cost_nonneg (w y) (dist (T y) y))
      (integrable_calibratedGraphCost μ ν mT mw hpush).1).symm
  · intro α hα hopt
    have hi := integrate_factors (μ₀ := μ₀) (μ₁ := μ₁) hα mA mB
    have he : (∫⁻ z, factorCost A B z ∂α.toMeasure) = ∫⁻ z, radialSum z ∂α.toMeasure :=
      hi.2.trans ((congrArg (I + ·) (hopt.trans ho.symm)).trans (hval.symm.trans hi.1.symm))
    have hae := ae_eq_of_ae_le_of_lintegral_le ((hc hα).mono fun _ h ↦ h.1)
      (hi.1.trans_ne hM) (measurable_factorCost mA mB).aemeasurable he.le
    filter_upwards [hc hα, hae] with z hz heqz
    exact hz.2 heqz

/-- A calibrated moving block and a stationary reservoir attain the physical HK infimum.
The squared distance is its graph integral, and every finite optimal physical plan is
concentrated on the apex, the reservoir diagonal and the prescribed radial graph. -/
theorem calibratedGraph_optimal (o : X) (η μ ν : FiniteMeasure X) (ε : ℝ≥0)
    {U K V : Set X} {T : X → X} {w : X → ℝ≥0} {a b : X → ℝ}
    (mU : MeasurableSet U) (mK : MeasurableSet K) (mV : MeasurableSet V)
    (mT : Measurable T) (mw : Measurable w) (ma : Measurable a) (mb : Measurable b)
    (hη : ∀ᵐ x ∂η.toMeasure, x ∈ V) (hμ : ∀ᵐ y ∂μ.toMeasure, y ∈ K)
    (hpush : transportGrowthMeasure μ.toMeasure T w = ν.toMeasure) (hT : MapsTo T K U)
    (pa : ∀ x ∈ U, 0 < a x) (pb : ∀ y ∈ K, 0 < b y)
    (hU : ∀ x ∈ U, ∀ z ∈ V, Real.pi / 2 ≤ dist x z)
    (hK : ∀ y ∈ K, ∀ z ∈ V, Real.pi / 2 ≤ dist y z)
    (hle : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 ≤ a x * b y)
    (heq : ∀ x ∈ U, ∀ y ∈ K, hopfLaxCos (dist x y) ^ 2 = a x * b y ↔ x = T y)
    (hw : ∀ y ∈ K, a (T y) * (w y : ℝ) ^ 2 = b y) :
    conePlanCost (calibratedGraphPlan η μ ε T w) = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ∧
    hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ^ 2 =
      (ε : ℝ) * ∫ y, (w y : ℝ) ^ 2 + 1 - 2 * (w y : ℝ) *
        Real.cos (min (dist (T y) y) Real.pi) ∂μ.toMeasure ∧
    ∀ α : FiniteMeasure (PhysicalCone X × PhysicalCone X),
      AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ α →
      conePlanCost α = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ →
      ∀ᵐ z ∂α.toMeasure, CalibratedGraphPair o V K T w z := by
  apply calibratedGraph_optimal_of_cross_slack o η μ ν ε mU mK mV mT mw ma mb hη hμ hpush hT pa pb
    (fun x hx hv ↦ Real.pi_div_two_pos.not_ge (by simpa using hU x hx x hv))
    (fun y hy hv ↦ Real.pi_div_two_pos.not_ge (by simpa using hK y hy y hv)) _ _ hle heq hw
  · intro x hx z hz
    have h := physicalCos_le_hopf x z
    rw [hopfLaxCos, min_eq_right (hU x hx z hz), Real.cos_pi_div_two] at h
    exact h.trans_lt (Real.sqrt_pos.mpr (pa x hx))
  · intro y hy z hz
    have h := physicalCos_le_hopf z y
    rw [hopfLaxCos, dist_comm z y, min_eq_right (hK y hy z hz), Real.cos_pi_div_two] at h
    exact h.trans_lt (Real.sqrt_pos.mpr (pb y hy))

end EVIPaper
