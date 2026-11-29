module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.UphillBands

/-! Author: codex. Source and target level-set cuts for the one-step HK density
bounds in Proposition 5.5. Only positive-radius pairs enter the no-uphill hypothesis. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MeasurableSpace X] {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- A cut on a positive-radius coordinate gives domination on its base band, and equality
when the cut contains precisely the pairs in that band on the weighted marginal. -/
theorem homogeneousMarginalAt_restrict_on_band (o : X) (i : Fin 2)
    {S : Set (PhysicalCone X × PhysicalCone X)} (hS : MeasurableSet S)
    {B : Set X} (hB : MeasurableSet B) :
    ((∀ᵐ p ∂P.toMeasure, 0 < radius (ConePair.coord i p) →
        p ∈ S → baseWithDefault o (ConePair.coord i p) ∈ B) →
      homogeneousMarginalAt i (P.restrict S) ≤ (homogeneousMarginalAt i P).restrict B) ∧
    ((∀ᵐ p ∂P.toMeasure, 0 < radius (ConePair.coord i p) →
        (p ∈ S ↔ baseWithDefault o (ConePair.coord i p) ∈ B)) →
      homogeneousMarginalAt i (P.restrict S) = (homogeneousMarginalAt i P).restrict B) := by
  let x := fun p : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o (ConePair.coord i p)
  let w := fun p : PhysicalCone X × PhysicalCone X ↦
    ENNReal.ofReal (radius (ConePair.coord i p) ^ 2)
  have hx : Measurable x := (LogEntropyTransport.measurable_baseWithDefault o).comp
    (ConePair.measurable_coord i)
  have hw : Measurable w :=
    ((measurable_radius.comp (ConePair.measurable_coord i)).pow_const 2).ennreal_ofReal
  have hmap (Q : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
      homogeneousMarginalAt i Q = (Q.toMeasure.withDensity w).map x :=
    (LogEntropyTransport.map_radial_weight_eq_homogeneous Q.toMeasure o
      (ConePair.measurable_coord i)).symm
  have weighted {q : PhysicalCone X × PhysicalCone X → Prop}
      (h : ∀ᵐ p ∂P.toMeasure, 0 < radius (ConePair.coord i p) → q p) :
      ∀ᵐ p ∂P.toMeasure.withDensity w, q p := by
    apply (ae_withDensity_iff hw).mpr
    filter_upwards [h] with p hp hpw
    apply hp
    exact lt_of_le_of_ne (radius_nonneg _) (fun he ↦ hpw (by simp [w, ← he]))
  simp only [hmap, Measure.restrict_map hx hB, FiniteMeasure.restrict_measure_eq,
    ← restrict_withDensity hS]
  constructor
  · intro h
    exact Measure.map_mono (Measure.restrict_mono_ae (weighted h)) hx
  · intro h
    exact congrArg (fun θ : Measure _ ↦ θ.map x)
      (Measure.restrict_congr_set ((weighted h).mono fun _ hp ↦ propext hp))

private theorem exists_density_cutoff (μ : FiniteMeasure X) (m : Measure X) [IsFiniteMeasure m]
    {B : Set X} {v k : ℝ} (hgap : v < k * μ.toMeasure.real B) :
    ∃ n : ℕ, v < k * μ.toMeasure.real (B ∩ {x | measureDensity ⟨μ⟩ m x ≤ (n : ℝ)}) := by
  let D (n : ℕ) := B ∩ {x | measureDensity ⟨μ⟩ m x ≤ (n : ℝ)}
  have hmono : Monotone D := by
    intro u v huv x hx
    exact ⟨hx.1, le_trans hx.2 (show (u : ℝ) ≤ v by exact_mod_cast huv)⟩
  have hsup : ⋃ n, D n = B := by
    apply Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (measureDensity ⟨μ⟩ m x)
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ.toMeasure) hmono
  rw [hsup] at hlim
  have hr : Tendsto (fun n ↦ μ.toMeasure.real (D n)) atTop (𝓝 (μ.toMeasure.real B)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
  exact ((hr.const_mul k).eventually_const_lt hgap).exists

private theorem real_le_of_measure_le {α β : Measure X} [IsFiniteMeasure β]
    (h : α ≤ β) (D : Set X) : α.real D ≤ β.real D :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h D)

variable {μ ν : FiniteMeasure X}

/-- A strict density deficit on a set of positive reference measure yields a source piece
with positive mass and bounded density. Its target mass is less than `k²` times its source mass. -/
theorem AdmissiblePlan.exists_lower_density_cut (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (m : Measure X) [IsFiniteMeasure m] (hμ : μ.toMeasure ≪ m) (hν : ν.toMeasure ≪ m)
    (o : X) (hdown : ∀ᵐ p ∂P.toMeasure, 0 < radius p.1 → 0 < radius p.2 →
      measureDensity ⟨ν⟩ m (baseWithDefault o p.2) ≤ measureDensity ⟨ν⟩ m (baseWithDefault o p.1))
    {k c ξ : ℝ≥0} (hμc : c • m ≤ μ.toMeasure) (hgap : ξ < k ^ 2 * c)
    (hpos : m {x | measureDensity ⟨ν⟩ m x ≤ (ξ : ℝ)} ≠ 0) :
    ∃ (M : ℝ≥0) (S : Set (PhysicalCone X × PhysicalCone X)), MeasurableSet S ∧
      0 < (homogeneousMarginalAt 0 (P.restrict S)).real univ ∧
      (homogeneousMarginalAt 1 (P.restrict S)).real univ <
        (k : ℝ) ^ 2 * (homogeneousMarginalAt 0 (P.restrict S)).real univ ∧
      homogeneousMarginalAt 0 (P.restrict S) ≤ M • m.restrict {x | measureDensity ⟨ν⟩ m x ≤ ξ} := by
  let B := {x | measureDensity ⟨ν⟩ m x ≤ (ξ : ℝ)}
  have hB : MeasurableSet B := measurableSet_le (measureDensity_measurable ⟨ν⟩ m) measurable_const
  have hνB : ν.toMeasure.real B ≤ (ξ : ℝ) * m.real B := by
    have h := restrict_le_smul_of_density_le m hν hB (Subset.rfl : B ⊆ B) ξ (fun _ hx ↦ hx)
    simpa only [measureReal_restrict_apply_univ, measureReal_nnreal_smul_apply] using
      real_le_of_measure_le h univ
  have hmB : 0 < m.real B := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hcB : (c : ℝ) * m.real B ≤ μ.toMeasure.real B := by
    simpa only [measureReal_nnreal_smul_apply] using real_le_of_measure_le hμc B
  have hmass : ν.toMeasure.real B < (k : ℝ) ^ 2 * μ.toMeasure.real B := by
    calc
      _ ≤ (ξ : ℝ) * m.real B := hνB
      _ < ((k : ℝ) ^ 2 * c) * m.real B := mul_lt_mul_of_pos_right (by exact_mod_cast hgap) hmB
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcB (sq_nonneg _)
  obtain ⟨n, hn⟩ := exists_density_cutoff μ m hmass
  let D := B ∩ {x | measureDensity ⟨μ⟩ m x ≤ (n : ℝ)}
  have hD : MeasurableSet D :=
    hB.inter (measurableSet_le (measureDensity_measurable ⟨μ⟩ m) measurable_const)
  let S := {p : PhysicalCone X × PhysicalCone X | 0 < radius p.1 ∧ baseWithDefault o p.1 ∈ D}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_radius.comp measurable_fst)).inter
      (((LogEntropyTransport.measurable_baseWithDefault o).comp measurable_fst) hD)
  have ha := (homogeneousMarginalAt_restrict_on_band (P := P) o 0 hS hD).2
    (ae_of_all _ fun _ hr ↦ ⟨fun hp ↦ hp.2, fun hp ↦ ⟨hr, hp⟩⟩)
  rw [hP.1] at ha
  have hb := (homogeneousMarginalAt_restrict_on_band (P := P) o 1 hS hB).1 (by
    filter_upwards [hdown] with p hp hr hs
    exact (hp hs.1 hr).trans hs.2.1)
  rw [hP.2] at hb
  have hlt : (homogeneousMarginalAt 1 (P.restrict S)).real univ <
      (k : ℝ) ^ 2 * (homogeneousMarginalAt 0 (P.restrict S)).real univ := by
    rw [ha, measureReal_restrict_apply_univ]
    exact (real_le_of_measure_le hb univ).trans_lt (by rwa [measureReal_restrict_apply_univ])
  refine ⟨n, S, hS, pos_of_mul_pos_right (measureReal_nonneg.trans_lt hlt) (sq_nonneg _), hlt, ?_⟩
  rw [ha]
  exact restrict_le_smul_of_density_le m hμ hD inter_subset_left n (fun _ hx ↦ hx.2)

/-- Above a level of positive reference measure, a strict density excess yields a nonzero
target piece whose mass exceeds `k²` times the selected source mass. -/
theorem AdmissiblePlan.exists_upper_density_cut (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (m : Measure X) [IsFiniteMeasure m] (hν : ν.toMeasure ≪ m)
    (o : X) (hdown : ∀ᵐ p ∂P.toMeasure, 0 < radius p.1 → 0 < radius p.2 →
      measureDensity ⟨ν⟩ m (baseWithDefault o p.2) ≤ measureDensity ⟨ν⟩ m (baseWithDefault o p.1))
    {k c ξ : ℝ≥0} (hμc : μ.toMeasure ≤ c • m) (hgap : k ^ 2 * c < ξ)
    (hpos : m {x | (ξ : ℝ) ≤ measureDensity ⟨ν⟩ m x} ≠ 0) :
    ∃ S : Set (PhysicalCone X × PhysicalCone X), MeasurableSet S ∧
      0 < (homogeneousMarginalAt 1 (P.restrict S)).real univ ∧
      (k : ℝ) ^ 2 * (homogeneousMarginalAt 0 (P.restrict S)).real univ <
        (homogeneousMarginalAt 1 (P.restrict S)).real univ ∧
      homogeneousMarginalAt 1 (P.restrict S) ≤
        ν.toMeasure.restrict {x | ξ ≤ measureDensity ⟨ν⟩ m x} := by
  let B := {x | (ξ : ℝ) ≤ measureDensity ⟨ν⟩ m x}
  have hB : MeasurableSet B := measurableSet_le measurable_const (measureDensity_measurable ⟨ν⟩ m)
  have hνB : (ξ : ℝ) * m.real B ≤ ν.toMeasure.real B := by
    calc
      _ = ∫ _ in B, (ξ : ℝ) ∂m := by simp [mul_comm]
      _ ≤ ∫ x in B, measureDensity ⟨ν⟩ m x ∂m := integral_mono_ae (integrable_const _)
        Measure.integrable_toReal_rnDeriv.integrableOn ((ae_restrict_mem hB).mono fun _ hx ↦ hx)
      _ = _ := Measure.setIntegral_toReal_rnDeriv hν B
  have hmB : 0 < m.real B := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hcB : μ.toMeasure.real B ≤ (c : ℝ) * m.real B := by
    simpa only [measureReal_nnreal_smul_apply] using real_le_of_measure_le hμc B
  let S := {p : PhysicalCone X × PhysicalCone X | 0 < radius p.2 ∧ baseWithDefault o p.2 ∈ B}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_radius.comp measurable_snd)).inter
      (((LogEntropyTransport.measurable_baseWithDefault o).comp measurable_snd) hB)
  have hb := (homogeneousMarginalAt_restrict_on_band (P := P) o 1 hS hB).2
    (ae_of_all _ fun _ hr ↦ ⟨fun hp ↦ hp.2, fun hp ↦ ⟨hr, hp⟩⟩)
  rw [hP.2] at hb
  have ha := (homogeneousMarginalAt_restrict_on_band (P := P) o 0 hS hB).1 (by
    filter_upwards [hdown] with p hp hr hs
    exact hs.2.trans (hp hr hs.1))
  rw [hP.1] at ha
  have hA : (homogeneousMarginalAt 0 (P.restrict S)).real univ ≤ μ.toMeasure.real B := by
    simpa only [measureReal_restrict_apply_univ] using real_le_of_measure_le ha univ
  have hlt : (k : ℝ) ^ 2 * (homogeneousMarginalAt 0 (P.restrict S)).real univ <
      (homogeneousMarginalAt 1 (P.restrict S)).real univ := by
    rw [hb, measureReal_restrict_apply_univ]
    calc
      _ ≤ (k : ℝ) ^ 2 * ((c : ℝ) * m.real B) :=
        mul_le_mul_of_nonneg_left (hA.trans hcB) (sq_nonneg _)
      _ < (ξ : ℝ) * m.real B := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hgap) hmB
      _ ≤ _ := hνB
  exact ⟨S, hS, (mul_nonneg (sq_nonneg _) measureReal_nonneg).trans_lt hlt, hlt, hb.le⟩

end EVIPaper
