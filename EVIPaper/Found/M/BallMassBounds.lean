module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Subdomain

/-! codex. Uniform lower bounds on the mass of open balls, including their behavior
under extension of a measure from a closed subset. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Metric

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The one-sided ball class on the specified set of centers. -/
structure BallMassBoundsOn (μ : Measure X) (S : Set X) (r c M : ℝ) : Prop where
  mass_le : μ.real univ ≤ M
  le_ball : ∀ x ∈ S, c ≤ μ.real (ball x r)

/-- The infimum of the masses of the open balls of a fixed radius. -/
noncomputable def ballMassInf (μ : Measure X) (r : ℝ) : ℝ := ⨅ x : X, μ.real (ball x r)

theorem ballMassInf_le (μ : Measure X) (x : X) (r : ℝ) :
    ballMassInf μ r ≤ μ.real (ball x r) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ ENNReal.toReal_nonneg⟩ x

/-- On a nonempty compact base a finite full-support reference measure has a
strictly positive ball-mass infimum at every positive radius. -/
theorem ballMassInf_pos [Nonempty X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r) : 0 < ballMassInf μ r := by
  obtain ⟨T, _, hfin, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (univ : Set X)) (half_pos hr)
  obtain ⟨a, ha⟩ := exists_lower_bound_image T (fun x ↦ μ.real (ball x (r / 2))) hfin
  have hpos : 0 < μ.real (ball a (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ a (half_pos hr)).ne' (measure_ne_top _ _)
  refine hpos.trans_le (le_ciInf fun x ↦ ?_)
  obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  apply (ha b hb).trans (measureReal_mono (ball_subset_ball' ?_))
  rw [dist_comm]
  linarith only [mem_ball.mp hx]

variable [BorelSpace X] {S : Set X}

/-- The ambient mass on a ball centered in the subdomain is the intrinsic ball mass. -/
theorem HKMeasure.extend_real_ball (μ : HKMeasure S) (x : S) (r : ℝ) :
    μ.extend.toFiniteMeasure.toMeasure.real (ball (x : X) r) =
      μ.toFiniteMeasure.toMeasure.real (ball x r) := by
  change ((μ.toFiniteMeasure.map Subtype.val).toMeasure (ball (x : X) r)).toReal = _
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe measurableSet_ball]
  rfl

/-- Extending by zero preserves the total mass and all lower bounds at centers in S. -/
theorem BallMassBoundsOn.extend {μ : HKMeasure S} {r c M : ℝ}
    (h : BallMassBoundsOn μ.toFiniteMeasure.toMeasure univ r c M) :
    BallMassBoundsOn μ.extend.toFiniteMeasure.toMeasure S r c M := by
  constructor
  · simpa [HKMeasure.extend, measureReal_def, FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using h.mass_le
  · intro x hx
    exact (h.le_ball ⟨x, hx⟩ trivial).trans_eq (μ.extend_real_ball ⟨x, hx⟩ r).symm

/-- The support of a measure extended from a closed subdomain stays inside it. -/
theorem HKMeasure.support_extend_subset (hS : IsClosed S) (μ : HKMeasure S) :
    μ.extend.toFiniteMeasure.toMeasure.support ⊆ S := by
  apply Measure.support_subset_of_isClosed hS
  change (μ.toFiniteMeasure.map Subtype.val).toMeasure Sᶜ = 0
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe hS.measurableSet.compl]
  simp

end EVIPaper
