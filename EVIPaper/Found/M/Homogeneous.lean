module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Transport
public import EVIPaper.Found.G.PhysicalCost

/-! Author: codex. Concrete homogeneous marginal identities, including zero and apex parts. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

@[simp] theorem homogeneousMarginal_zero :
    homogeneousMarginal (0 : Measure (PhysicalCone X)) = 0 := by
  simp [homogeneousMarginal]

theorem homogeneousMarginal_add (α β : Measure (PhysicalCone X)) :
    homogeneousMarginal (α + β) = homogeneousMarginal α + homogeneousMarginal β := by
  simp only [homogeneousMarginal, embedding_positive.comap_add, withDensity_add_measure,
    Measure.map_add _ _ measurable_fst]

/-- Sending any measure to the apex contributes no homogeneous marginal. -/
@[simp] theorem homogeneousMarginal_apex (μ : Measure X) :
    homogeneousMarginal (μ.map (fun _ ↦ (apex : PhysicalCone X))) = 0 := by
  have h : (μ.map (fun _ ↦ (apex : PhysicalCone X))).comap positive = 0 := by
    ext s hs
    rw [embedding_positive.comap_apply,
      Measure.map_apply measurable_const (embedding_positive.measurableSet_image' hs)]
    have hempty : (fun _ : X ↦ (apex : PhysicalCone X)) ⁻¹' (positive '' s) = ∅ := by
      ext x
      simp [positive, apex]
    simp [hempty]
  unfold homogeneousMarginal
  rw [h]
  simp

/-- Radius-one lifting preserves the original measure exactly. -/
@[simp] theorem homogeneousMarginal_unitLift (μ : Measure X) :
    homogeneousMarginal (μ.map unitLift) = μ := by
  let f : X → X × Set.Ioi (0 : ℝ) := fun x ↦ (x, ⟨1, zero_lt_one⟩)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have hmap : μ.map unitLift = (μ.map f).map positive :=
    (Measure.map_map measurable_positive hf).symm
  have hw : (fun p : X × Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (p.2.1 ^ 2)) =ᵐ[μ.map f] 1 := by
    apply (ae_map_iff hf.aemeasurable ?_).2
    · exact Filter.Eventually.of_forall (fun _ ↦ by norm_num [f])
    · exact measurableSet_eq_fun
        ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal measurable_const
  unfold homogeneousMarginal
  rw [hmap, embedding_positive.comap_map, withDensity_congr_ae hw, withDensity_one,
    Measure.map_map measurable_fst hf]
  exact Measure.map_id

end EVIPaper
