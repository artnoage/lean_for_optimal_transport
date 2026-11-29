module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalCone

/-! Author: codex. Algebraic and measurable facts for the concrete physical cone.
The cone metric axioms are a later obligation; `costSq` has its literal π-truncated meaning. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open MeasureTheory
open scoped ENNReal

variable {X : Type*}

@[simp] theorem radius_apex : radius (apex : PhysicalCone X) = 0 := rfl

@[simp] theorem radius_positive (p : X × Set.Ioi (0 : ℝ)) : radius (positive p) = p.2 := rfl

@[simp] theorem radius_unitLift (x : X) : radius (unitLift x) = 1 := rfl

theorem radius_nonneg (p : PhysicalCone X) : 0 ≤ radius p := by
  rcases p with ⟨u | p⟩
  · exact le_rfl
  · exact p.2.2.le

theorem measurable_positive [MeasurableSpace X] :
    Measurable (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) :=
  measurableEquiv.symm.measurable.comp measurable_inr

theorem embedding_positive [MeasurableSpace X] :
    MeasurableEmbedding (positive : X × Set.Ioi (0 : ℝ) → PhysicalCone X) := by
  exact measurableEquiv.symm.measurableEmbedding.comp
    ⟨Sum.inr_injective, measurable_inr, fun _ h ↦ h.inr_image⟩

theorem measurable_unitLift [MeasurableSpace X] :
    Measurable (unitLift : X → PhysicalCone X) :=
  measurable_positive.comp (measurable_id.prodMk measurable_const)

theorem measurable_radius [MeasurableSpace X] :
    Measurable (radius : PhysicalCone X → ℝ) :=
  (measurable_const.sumElim (measurable_subtype_coe.comp measurable_snd)).comp
    measurableEquiv.measurable

@[simp] theorem costSq_apex_left [Dist X] (p : PhysicalCone X) :
    costSq apex p = radius p ^ 2 := rfl

@[simp] theorem costSq_apex_right [Dist X] (p : PhysicalCone X) :
    costSq p apex = radius p ^ 2 := by
  rcases p with ⟨u | p⟩ <;> rfl

theorem costSq_nonneg [Dist X] (p q : PhysicalCone X) : 0 ≤ costSq p q := by
  rcases p with ⟨u | p⟩
  · exact sq_nonneg _
  rcases q with ⟨u | q⟩
  · exact sq_nonneg _
  change 0 ≤ (p.2.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 -
    2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi)
  have h := mul_nonneg (mul_nonneg p.2.2.le q.2.2.le)
    (sub_nonneg.mpr (Real.cos_le_one (min (dist p.1 q.1) Real.pi)))
  nlinarith [sq_nonneg (p.2.1 - q.2.1)]

theorem cost_ne_top [Dist X] (p q : PhysicalCone X) : cost p q ≠ ⊤ :=
  ENNReal.ofReal_ne_top

@[simp] theorem cost_toReal [Dist X] (p q : PhysicalCone X) :
    (cost p q).toReal = costSq p q := ENNReal.toReal_ofReal (costSq_nonneg p q)

theorem costSq_comm [PseudoMetricSpace X] (p q : PhysicalCone X) :
    costSq p q = costSq q p := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · rfl
  · rfl
  · rfl
  · simp only [costSq, Sum.elim_inr, dist_comm p.1 q.1]
    ring

/-- The physical cost is measurable on a Borel base with measurable distance. -/
theorem measurable_costSq [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ costSq p.1 p.2) := by
  apply (measurableEquiv.prodCongr measurableEquiv).symm.measurable_comp_iff.mp
  apply (MeasurableEquiv.sumProdSum PUnit (X × Set.Ioi (0 : ℝ))
    PUnit (X × Set.Ioi (0 : ℝ))).symm.measurable_comp_iff.mp
  apply measurable_fun_sum
  · apply measurable_fun_sum
    · change Measurable (fun _ : PUnit × PUnit ↦ (0 : ℝ) ^ 2)
      exact measurable_const
    · change Measurable (fun z : PUnit × (X × Set.Ioi (0 : ℝ)) ↦ (z.2.2.1 : ℝ) ^ 2)
      fun_prop
  · apply measurable_fun_sum
    · change Measurable (fun z : (X × Set.Ioi (0 : ℝ)) × PUnit ↦ (z.1.2.1 : ℝ) ^ 2)
      fun_prop
    · change Measurable (fun z : (X × Set.Ioi (0 : ℝ)) × (X × Set.Ioi (0 : ℝ)) ↦
        (z.1.2.1 : ℝ) ^ 2 + (z.2.2.1 : ℝ) ^ 2 -
          2 * z.1.2.1 * z.2.2.1 * Real.cos (min (dist z.1.1 z.2.1) Real.pi))
      fun_prop

theorem measurable_cost [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2) :=
  measurable_costSq.ennreal_ofReal

end EVIPaper.PhysicalCone
