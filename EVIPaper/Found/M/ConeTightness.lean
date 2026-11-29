module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalComplete
public import EVIPaper.Found.M.HomogeneousCalculus
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! codex. Uniform tightness for bounded-radius cone measures from their homogeneous marginals.
Near the apex all base directions fit in one small metric ball. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter Topology Metric PhysicalCone
open scoped ENNReal NNReal

namespace PhysicalCone

variable {X : Type*} [MetricSpace X]

/-- Cone points over a set with radii between zero and a specified upper bound. -/
noncomputable def truncatedOver (K : Set X) (R : ℝ) : Set (PhysicalCone X) :=
  (fun p : X × ℝ ↦ scale p.2 (unitLift p.1)) '' (K ×ˢ Icc 0 R)

theorem isCompact_truncatedOver {K : Set X} (hK : IsCompact K) (R : ℝ) :
    IsCompact (truncatedOver K R) := by
  have hu : Continuous (unitLift : X → PhysicalCone X) :=
    continuous_positive.comp (continuous_id.prodMk continuous_const)
  exact (hK.prod isCompact_Icc).image (continuous_scale.comp
    (continuous_snd.prodMk (hu.comp continuous_fst)))

omit [MetricSpace X] in
private theorem positive_mem_truncatedOver {K : Set X} {R : ℝ} (p : X × Ioi (0 : ℝ))
    (hx : p.1 ∈ K) (hr : (p.2 : ℝ) ≤ R) : positive p ∈ truncatedOver K R := by
  refine ⟨(p.1, p.2), ⟨hx, p.2.2.le, hr⟩, ?_⟩
  change scale (p.2 : ℝ) (positive (p.1, ⟨1, zero_lt_one⟩)) = positive p
  rw [scale_positive p.2.2]
  simp

/-- Imposing a compact base constraint outside each shrinking apex ball gives a compact
subset of the cone, even when the base has noncompact closed balls. -/
theorem isCompact_iInter_closedBall_union [CompleteSpace X] (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (K : ℕ → Set (PhysicalCone X)) (hK : ∀ n, IsCompact (K n)) :
    IsCompact (⋂ n, closedBall (apex : PhysicalCone X) (u n) ∪ K n) := by
  apply TotallyBounded.isCompact_of_isClosed
  · apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := (hu.eventually_lt_const hδ).exists
    obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded δ hδ
    refine ⟨insert apex t, ht.insert _, ?_⟩
    intro p hp
    rcases mem_iInter.mp hp n with h | h
    · exact mem_iUnion₂.mpr ⟨apex, mem_insert _ _, closedBall_subset_ball hn h⟩
    · obtain ⟨a, ha, hab⟩ := mem_iUnion₂.mp (hcov h)
      exact mem_iUnion₂.mpr ⟨a, mem_insert_of_mem _ ha, hab⟩
  · exact isClosed_iInter fun n ↦ isClosed_closedBall.union (hK n).isClosed

variable [MeasurableSpace X] [BorelSpace X]

/-- Away from the small apex ball, tail mass is controlled by the homogeneous marginal
outside the chosen compact base set. -/
theorem measure_compl_closedBall_union_truncatedOver (α : Measure (PhysicalCone X))
    {u R : ℝ} (hu : 0 < u) (hr : ∀ᵐ p ∂α, radius p ≤ R) {K : Set X} (hK : IsCompact K) :
    α (closedBall apex u ∪ truncatedOver K R)ᶜ ≤ homogeneousMarginal α Kᶜ / ENNReal.ofReal (u ^ 2) := by
  classical
  let f : X → ℝ≥0∞ := Kᶜ.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hK.measurableSet.compl
  let c := ENNReal.ofReal (u ^ 2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hu)).ne'
  have htail : α (closedBall apex u ∪ truncatedOver K R)ᶜ ≤ α {p | c ≤ liftTest f p} := by
    apply measure_mono_ae
    filter_upwards [hr] with p hp
    intro hout
    have hball : p ∉ closedBall apex u := fun h ↦ hout (Or.inl h)
    have hgt : u < radius p := by simpa [Metric.mem_closedBall, dist_apex_right] using hball
    rcases p with ⟨a | q⟩
    · exact ((not_lt_of_ge hu.le) (by simpa [radius] using hgt)).elim
    · have hx : q.1 ∉ K :=
        fun h ↦ hout (Or.inr (positive_mem_truncatedOver q h hp))
      change c ≤ liftTest f (positive q)
      simp only [liftTest_positive, f, indicator_of_mem (mem_compl hx), mul_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hu.le hgt.le 2)
  calc
    _ ≤ α {p | c ≤ liftTest f p} := htail
    _ ≤ (∫⁻ p, liftTest f p ∂α) / c :=
      meas_ge_le_lintegral_div (measurable_liftTest hf).aemeasurable hc ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← lintegral_homogeneousMarginal _ hf]
      simp [f, c, lintegral_indicator hK.measurableSet.compl]

end PhysicalCone

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The family of bounded-radius cone measures with homogeneous marginal in a tight
family is uniformly tight. Its members need no common bound on their total masses. -/
theorem isTightMeasureSet_of_homogeneousMarginal_of_radius_le
    {S : Set (Measure (PhysicalCone X))} (R : ℝ)
    (hr : ∀ α ∈ S, ∀ᵐ p ∂α, radius p ≤ R)
    (ht : IsTightMeasureSet (homogeneousMarginal '' S)) : IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨v, hv, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  obtain ⟨u, -, hu, hlim⟩ :
      ∃ u : ℕ → ℝ, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  let c (n : ℕ) := ENNReal.ofReal (u n ^ 2)
  have hc (n : ℕ) : 0 < c n := ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hu n))
  have cut (n : ℕ) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (v n * c n) (ENNReal.mul_pos (hv n).ne' (hc n).ne')
  choose K hK htail using cut
  let C (n : ℕ) := closedBall (apex : PhysicalCone X) (u n) ∪ truncatedOver (K n) R
  refine ⟨⋂ n, C n, isCompact_iInter_closedBall_union u hlim _ (fun n ↦
    isCompact_truncatedOver (hK n) R), ?_⟩
  intro α hα
  rw [compl_iInter]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n ↦ ?_).trans hsum.le)
  calc
    α (C n)ᶜ ≤ homogeneousMarginal α (K n)ᶜ / c n :=
      measure_compl_closedBall_union_truncatedOver α (hu n) (hr α hα) (hK n)
    _ ≤ (v n * c n) / c n := by gcongr; exact htail n _ ⟨α, hα, rfl⟩
    _ = v n := ENNReal.mul_div_cancel_right (hc n).ne' ENNReal.ofReal_ne_top

end EVIPaper
