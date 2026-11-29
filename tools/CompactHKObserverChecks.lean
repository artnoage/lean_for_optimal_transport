/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.CompactBallCover
import EVIPaper.Found.E.LETFarTarget
import EVIPaper.Found.E.LETRadial
import Mathlib.Tactic

/-! codex. Boundary regressions for the compact ball-floor and observer argument.
A nonzero atomic reference on a singleton exercises δ = 1. Exact right-angle
separation permits a zero optimizer but forbids the required positive ball floor. -/

namespace CompactHKObserverChecks

open MeasureTheory EVIPaper EVIPaper.Sec5 EVIPaper.LogEntropyTransport
  EVIPaper.FiniteMeasureOps Set Metric

abbrev Point := ({0} : Set ℝ)

def origin : Point := ⟨0, by simp⟩

noncomputable def reference : Measure Point := Measure.dirac origin

instance : CompactSpace Point := isCompact_iff_compactSpace.mp isCompact_singleton
instance : IsFiniteMeasure reference := by unfold reference; infer_instance
instance : reference.IsOpenPosMeasure := by
  constructor
  intro U _ hU
  obtain ⟨x, hx⟩ := hU
  have hx' : origin ∈ U := (Subsingleton.elim x origin) ▸ hx
  simp [reference, Measure.dirac_apply_of_mem hx']

/-- The singleton's nonzero reference lies on both edges of the density band at δ = 1. -/
theorem singleton_density_one :
    reference.real univ = 1 ∧
      (⟨pointMass origin⟩ : HKMeasure Point) ∈ symmetricDensityClass reference 1 := by
  refine ⟨by simp [reference, measureReal_def], Measure.AbsolutelyContinuous.rfl, ?_⟩
  change ∀ᵐ x ∂reference, (reference.rnDeriv reference x).toReal ∈ Icc (1 : ℝ) 1⁻¹
  filter_upwards [Measure.rnDeriv_self reference] with x hx
  simp [hx]

/-- This positive atomic datum also has a concrete, nonzero optimal ordinary plan. -/
theorem singleton_diagonal_optimizer :
    let μ := pointMass origin
    let η := μ.map (fun x ↦ (x, x))
    η.toMeasure univ = 1 ∧ ∀ π, objective μ μ η ≤ objective μ μ π := by
  intro μ η
  refine ⟨?_, ?_⟩
  · change ((Measure.dirac origin).map (fun x : Point ↦ (x, x))) univ = 1
    have hm : Measurable (fun x : Point ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  · intro π
    rw [objective_diagonal]
    exact bot_le

/-- The uniform cover theorem accepts a nonzero atomic reference and δ = 1. -/
theorem singleton_cover_one :
    ∃ r c M : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ 0 < c ∧ c ≤ M ∧
      ∀ w ∈ geodCover (symmetricDensityClass reference 1),
        BallMassBoundsOn w.toFiniteMeasure.toMeasure univ r c M :=
  exists_ballMassBoundsOn_geodCover_symmetricDensityClass reference zero_lt_one le_rfl

/-- Separation at equality π/2 has zero ordinary transport, not a positive RN density. -/
theorem right_angle_zero_optimizer :
    ∀ π, objective (pointMass (0 : ℝ)) (pointMass (Real.pi / 2)) 0 ≤
      objective (pointMass (0 : ℝ)) (pointMass (Real.pi / 2)) π := by
  apply (minimizes_iff_eq_zero_of_separated (S := {(0 : ℝ)})
    (F := {Real.pi / 2}) (measurableSet_singleton _) ?_
    (pointMass 0) (pointMass (Real.pi / 2)) (by simp [pointMass]) (by simp [pointMass]) 0).mpr rfl
  intro x hx y hy
  simp only [mem_singleton_iff] at hx hy
  subst x
  subst y
  simp [Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]

/-- The missing common ball floor is real: the other support point sees zero mass. -/
theorem right_angle_no_ball_floor {r c M : ℝ} (hr : r ≤ Real.pi / 2) (hc : 0 < c) :
    ¬ BallMassBoundsOn (Measure.dirac (0 : ℝ)) {0, Real.pi / 2} r c M := by
  intro h
  have hn : (0 : ℝ) ∉ ball (Real.pi / 2) r := by
    rw [mem_ball, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Real.pi_div_two_pos.le]
    exact not_lt.mpr hr
  have hb := h.le_ball (Real.pi / 2) (by simp)
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_ball, hn] at hb
  exact hc.not_ge hb

/-- Empty domains need no positive reference mass; their ball-floor assertion is vacuous. -/
theorem empty_cover_one :
    ∃ r c M : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ 0 < c ∧ c ≤ M ∧
      ∀ w ∈ geodCover (symmetricDensityClass (0 : Measure (∅ : Set ℝ)) 1),
        BallMassBoundsOn w.toFiniteMeasure.toMeasure univ r c M := by
  let : (0 : Measure (∅ : Set ℝ)).IsOpenPosMeasure :=
    ⟨fun _ _ ⟨x, _⟩ ↦ isEmptyElim x⟩
  exact exists_ballMassBoundsOn_geodCover_symmetricDensityClass
    (0 : Measure (∅ : Set ℝ)) zero_lt_one le_rfl

/-- The final C3 theorem accepts this atomic reference at the closed density boundary. -/
theorem singleton_observers_one :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ → HKMeasure Point, Sec2.IsGeodesic γ →
      γ 0 ∈ symmetricDensityClass reference 1 → γ 1 ∈ symmetricDensityClass reference 1 →
      ∀ w ∈ geodCover (symmetricDensityClass reference 1),
        ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
          K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) :=
  cp_semiconc_hk_observers reference zero_lt_one le_rfl

#print axioms singleton_density_one
#print axioms singleton_diagonal_optimizer
#print axioms singleton_cover_one
#print axioms right_angle_zero_optimizer
#print axioms right_angle_no_ball_floor
#print axioms empty_cover_one
#print axioms singleton_observers_one

end CompactHKObserverChecks
