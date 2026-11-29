module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalMetric

/-! Author: codex. Topology of the concrete physical cone.
The positive-radius comparison follows antigravity's independently checked
paper blueprint (F1, 2026-11-18). All results below concern cone points. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Filter Topology MeasureTheory

variable {X : Type*}

theorem positive_injective : Function.Injective (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) := by
  intro p q h
  exact Sum.inr_injective (congrArg raw h)

theorem radius_eq_zero_iff (p : PhysicalCone X) : radius p = 0 ↔ p = apex := by
  rcases p with ⟨u | p⟩
  · cases u; simp [apex, radius]
  · simp [radius, apex, p.2.2.ne']

theorem range_positive : Set.range (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) =
    {p | 0 < radius p} := by
  ext p
  rcases p with ⟨u | p⟩
  · cases u; simp [positive, radius]
  · exact ⟨fun _ ↦ p.2.2, fun _ ↦ ⟨p, rfl⟩⟩

variable [MetricSpace X]

/-- The fixed positive radius controls angular separation, even across the cutoff. -/
theorem dist_positive_lower (p q : X × Set.Ioi (0 : ℝ)) :
    (q.2 : ℝ) * Real.sin (min (dist p.1 q.1) (Real.pi / 2)) ≤
      dist (positive p) (positive q) := by
  have hs := dist_sq (positive p) (positive q)
  change dist (positive p) (positive q) ^ 2 = (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 -
    2 * p.2 * q.2 * Real.cos (min (dist p.1 q.1) Real.pi) at hs
  by_cases hd : dist p.1 q.1 ≤ Real.pi / 2
  · have hdpi : dist p.1 q.1 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [min_eq_left hd]
    rw [min_eq_left hdpi] at hs
    have htrig := Real.sin_sq_add_cos_sq (dist p.1 q.1)
    have hsq : ((q.2 : ℝ) * Real.sin (dist p.1 q.1)) ^ 2 ≤
        dist (positive p) (positive q) ^ 2 := by
      nlinarith [sq_nonneg ((p.2 : ℝ) - q.2 * Real.cos (dist p.1 q.1)),
        congrArg (fun t : ℝ ↦ (q.2 : ℝ) ^ 2 * t) htrig]
    nlinarith [dist_nonneg (x := positive p) (y := positive q)]
  · have ht : Real.pi / 2 ≤ min (dist p.1 q.1) Real.pi :=
      le_min (le_of_not_ge hd) (by linarith [Real.pi_pos])
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le ht
      (show min (dist p.1 q.1) Real.pi ≤ Real.pi + Real.pi / 2 by
        linarith [min_le_right (dist p.1 q.1) Real.pi, Real.pi_pos])
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.2.2.le) q.2.2.le) hc
    rw [min_eq_right (le_of_not_ge hd), Real.sin_pi_div_two, mul_one]
    nlinarith [sq_nonneg (p.2 : ℝ), dist_nonneg (x := positive p) (y := positive q)]

/-- A global upper comparison, with the untruncated base distance. -/
theorem dist_positive_upper (p q : X × Set.Ioi (0 : ℝ)) :
    dist (positive p) (positive q) ≤
      Real.sqrt (((p.2 : ℝ) - q.2) ^ 2 + p.2 * q.2 * dist p.1 q.1 ^ 2) := by
  have ht0 : 0 ≤ min (dist p.1 q.1) Real.pi := le_min dist_nonneg Real.pi_pos.le
  have ht2 : min (dist p.1 q.1) Real.pi ^ 2 ≤ dist p.1 q.1 ^ 2 :=
    sq_le_sq₀ ht0 dist_nonneg |>.mpr (min_le_left _ _)
  have hc := Real.one_sub_sq_div_two_le_cos (x := min (dist p.1 q.1) Real.pi)
  have hpq : 0 ≤ (p.2 : ℝ) * q.2 := mul_nonneg p.2.2.le q.2.2.le
  have hcost : costSq (positive p) (positive q) ≤
      ((p.2 : ℝ) - q.2) ^ 2 + p.2 * q.2 * dist p.1 q.1 ^ 2 := by
    simp only [costSq, positive, Sum.elim_inr]
    nlinarith [mul_nonneg hpq (show 0 ≤ Real.cos (min (dist p.1 q.1) Real.pi) -
      (1 - min (dist p.1 q.1) Real.pi ^ 2 / 2) from sub_nonneg.mpr hc),
      mul_nonneg hpq (sub_nonneg.mpr ht2)]
  exact Real.sqrt_le_sqrt hcost

theorem base_dist_lt_of_dist_positive_lt (p q : X × Set.Ioi (0 : ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (h : dist (positive p) (positive q) <
      (q.2 : ℝ) * Real.sin (min ε (Real.pi / 2))) : dist p.1 q.1 < ε := by
  by_contra hn
  have hm : min ε (Real.pi / 2) ≤ min (dist p.1 q.1) (Real.pi / 2) :=
    min_le_min_right _ (le_of_not_gt hn)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ min ε (Real.pi / 2) by
      have := le_min hε.le (show 0 ≤ Real.pi / 2 by positivity)
      linarith [Real.pi_pos]) (min_le_right _ _) hm
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hs q.2.2.le).trans
    (dist_positive_lower p q))) h

theorem continuous_positive : Continuous (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) := by
  apply continuous_iff_continuous_dist.mpr
  change Continuous (fun p : (X × Set.Ioi (0 : ℝ)) × (X × Set.Ioi (0 : ℝ)) ↦
    Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 -
      2 * p.1.2 * p.2.2 * Real.cos (min (dist p.1.1 p.2.1) Real.pi)))
  fun_prop

/-- The positive-radius chart has the usual product topology and open image. -/
theorem isOpenEmbedding_positive :
    IsOpenEmbedding (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_positive positive_injective
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs q hq
  have hsin : 0 < Real.sin (min ε (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε (half_pos Real.pi_pos))
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  refine ⟨min (q.2 : ℝ) (min ε ((q.2 : ℝ) * Real.sin (min ε (Real.pi / 2)))),
    lt_min q.2.2 (lt_min hε (mul_pos q.2.2 hsin)), ?_⟩
  rintro ⟨u | p⟩ hp
  · cases u
    change dist apex (positive q) < _ at hp
    rw [dist_apex_left, radius_positive] at hp
    exact (not_lt_of_ge (min_le_left _ _) hp).elim
  · change dist (positive p) (positive q) < _ at hp
    have hsmall := hp.trans_le (min_le_right _ _)
    refine ⟨p, hball ?_, rfl⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨base_dist_lt_of_dist_positive_lt p q hε
      (hsmall.trans_le (min_le_right _ _)), ?_⟩
    have hr := abs_dist_sub_le (positive p) (positive q) apex
    simpa only [dist_apex_right, radius_positive, Subtype.dist_eq, Real.dist_eq] using
      hr.trans_lt (hsmall.trans_le (min_le_left _ _))

/-- A continuous surjection from the disjoint sum is enough for separability;
it is not asserted to identify the cone topology with the sum topology. -/
theorem continuous_sum_chart :
    Continuous (fun z : PUnit ⊕ (X × Set.Ioi (0 : ℝ)) ↦ (⟨z⟩ : PhysicalCone X)) := by
  convert (continuous_const : Continuous (fun _ : PUnit ↦ (apex : PhysicalCone X))).sumElim
    (continuous_positive (X := X)) using 1
  ext (u | p)
  · cases u; rfl
  · rfl

instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (PhysicalCone X) := by
  have hsurj : Function.Surjective
      (fun z : PUnit ⊕ (X × Set.Ioi (0 : ℝ)) ↦ (⟨z⟩ : PhysicalCone X)) :=
    fun p ↦ ⟨p.raw, rfl⟩
  let : TopologicalSpace.SeparableSpace (PhysicalCone X) :=
    hsurj.denseRange.separableSpace continuous_sum_chart
  infer_instance

/-- The measurable structure installed before the metric is exactly its Borel
structure. Only the positive-radius factor needs second-countability. -/
instance instBorelSpace [MeasurableSpace X] [BorelSpace X] : BorelSpace (PhysicalCone X) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hpos : MeasurableSet (positive ⁻¹' s) := hs.preimage measurable_positive
    let : MeasurableSpace (PhysicalCone X) := borel (PhysicalCone X)
    let : BorelSpace (PhysicalCone X) := ⟨rfl⟩
    have hapex : MeasurableEmbedding (fun _ : Unit ↦ (apex : PhysicalCone X)) := by
      refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, measurable_const, ?_⟩
      intro t _
      exact ((Set.to_countable t).image _).measurableSet
    apply MeasurableSet.of_union_range_cover hapex
      (isOpenEmbedding_positive (X := X)).measurableEmbedding ?_ (MeasurableSet.of_discrete) hpos
    rintro ⟨u | p⟩ _
    · cases u; exact Or.inl ⟨Unit.unit, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    apply (measurableEquiv.symm.measurableSet_preimage).mp
    apply measurableSet_sum_iff.mpr
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    exact (hs.preimage continuous_positive).measurableSet

end EVIPaper.PhysicalCone
