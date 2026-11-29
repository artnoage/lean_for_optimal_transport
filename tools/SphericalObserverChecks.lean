/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.SphericalObserverTransfer
import EVIPaper.Sec5.SphericalDensityClass
import EVIPaper.Inst.Sec5.CompactBallCover
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-! codex. Boundary regressions for spherical observer semiconcavity. -/

namespace SphericalObserverChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MeasureTheory Real Set

/-- At the largest SHK diameter the endpoints have radius one and the midpoint
has radius exactly √2/2. -/
theorem right_angle_parameters :
    UnitChord.parameter (π / 2) 0 = 0 ∧ UnitChord.radius (π / 2) 0 = 1 ∧
    UnitChord.parameter (π / 2) 1 = 1 ∧ UnitChord.radius (π / 2) 1 = 1 ∧
    UnitChord.parameter (π / 2) (1 / 2) = 1 / 2 ∧
    UnitChord.radius (π / 2) (1 / 2) = √2 / 2 := by
  have h₀ : UnitChord.angle (π / 2) 0 = -(π / 4) := by unfold UnitChord.angle; ring
  have h₁ : UnitChord.angle (π / 2) 1 = π / 4 := by unfold UnitChord.angle; ring
  have hhalf : UnitChord.angle (π / 2) (1 / 2) = 0 := by simp [UnitChord.angle]
  have hπ : π / 2 / 2 = π / 4 := by ring
  norm_num [UnitChord.parameter, UnitChord.radius, h₀, h₁, hhalf, hπ, tan_pi_div_four,
    cos_pi_div_four]

/-- A unit-speed real geodesic reaches its observer at time 1/2. -/
theorem crossing_geodesic : IsGeodesic (fun t : ℝ ↦ t) ∧
    dist (0 : ℝ) 1 = 1 ∧ dist ((1 : ℝ) / 2) (1 / 2) = 0 := by
  refine ⟨⟨fun s _ t _ ↦ ?_⟩, by norm_num [Real.dist_eq], dist_self _⟩
  simpa [Real.dist_eq] using (abs_sub_comm s t)

/-- The distance itself fails to be differentiable at the meeting time. -/
theorem crossing_distance_nondifferentiable :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1 / 2|) (1 / 2) := by
  intro h
  have ht : DifferentiableAt ℝ (fun t : ℝ ↦ |t - 1 / 2|) (0 + 1 / 2) := by
    simpa using h
  have hcomp := ht.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2 : ℝ))
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using hcomp)

private theorem crossing_cosine_concavity :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 - cos |t - 1 / 2| - 1 / 2 * t ^ 2) := by
  simp only [cos_abs]
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun t ↦ sin (t - 1 / 2) - t) (f'' := fun t ↦ cos (t - 1 / 2) - 1)
    (convex_Icc _ _) (by fun_prop)
  · intro t _
    have hv := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    convert (((hv.cos.const_sub 1).sub
      (((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ))).hasDerivWithinAt) using 1
    · funext x
      dsimp
    · dsimp
      ring
  · intro t _
    have hv := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    convert (hv.sin.sub (hasDerivAt_id t)).hasDerivWithinAt using 1
    · rfl
    · simp
  · intro t _
    exact sub_nonpos.mpr (cos_le_one _)

/-- Apply the cosine-to-square transfer to the actual observer distance |t−1/2|.
The cosine profile is smooth through the crossing and its angle has a corner. -/
theorem crossing_observer_semiconcavity :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * |t - 1 / 2| ^ 2 -
      (π / 2 + 1) / 2 * t ^ 2) := by
  have hD : 0 < π / 2 := by linarith only [pi_pos]
  have hπ : π / 2 < π := by linarith only [pi_pos]
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |t - 1 / 2| ∈ Icc 0 (π / 2) := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [ht.1, ht.2, pi_gt_three]
  have hLip (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      |(1 - cos |a - 1 / 2|) - (1 - cos |b - 1 / 2|)| ≤ 1 * |a - b| := by
    simpa [Real.dist_eq] using UnitChord.abs_sub_observer_cosine_le crossing_geodesic.1
      (1 / 2 : ℝ) ha hb
  have hc := concaveOn_half_sq_of_one_sub_cos (v := fun t : ℝ ↦ |t - 1 / 2|) hD hπ
    (M := 1) (L := 1) zero_le_one zero_le_one hv hLip (by simpa using crossing_cosine_concavity)
  simpa using hc

/-- When the endpoints have distance zero, the abstract transfer accepts every
observer within the cutoff without requiring any cone curvature estimate. -/
theorem zero_length_cone_transfer {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]
    (K : MetricCone P C) {σ : ℝ → P} (hσ : IsGeodesic σ) (w : P) {D k : ℝ}
    (hD : 0 < D) (hπ : D < π) (hk : 0 ≤ k) (hzero : dist (σ 0) (σ 1) = 0)
    (hw : dist (σ 0) w ≤ D) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (σ t) w ^ 2) := by
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (σ t) w ≤ D := by
    have h := dist_triangle (σ t) (σ 0) w
    rw [dist_comm (σ t) (σ 0), hσ.dist_zero_left ht, hzero, mul_zero, zero_add] at h
    exact h.trans hw
  have h := UnitChord.concaveOn_half_sq_of_cone K hσ w hD hπ hk (hzero.trans_le hD.le) hv
    (fun hpos ↦ (hpos.ne' hzero).elim)
  simpa [hzero] using h

abbrev Point := ({0} : Set ℝ)

def origin : Point := ⟨0, by simp⟩

noncomputable def reference : Measure Point := Measure.dirac origin

instance : CompactSpace Point := isCompact_iff_compactSpace.mp isCompact_singleton
instance : IsProbabilityMeasure reference := by unfold reference; infer_instance
instance : reference.IsOpenPosMeasure := by
  constructor
  intro U _ hU
  obtain ⟨x, hx⟩ := hU
  have h₀ : origin ∈ U := (Subsingleton.elim x origin) ▸ hx
  simp [reference, Measure.dirac_apply_of_mem h₀]

noncomputable def atom : SHKMeasure Point := ⟨⟨reference, inferInstance⟩⟩

/-- The probability atom belongs to the band and to its geodesic cover at δ = 1. -/
theorem atom_in_closed_band : atom ∈ sphericalDensityClass reference 1 ∧
    atom ∈ geodCover (sphericalDensityClass reference 1) := by
  have h : atom ∈ sphericalDensityClass reference 1 := by
    refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
    change ∀ᵐ x ∂reference, (reference.rnDeriv reference x).toReal ∈ Icc (1 : ℝ) 1⁻¹
    filter_upwards [Measure.rnDeriv_self reference] with x hx
    simp [hx]
  exact ⟨h, subset_geodCover _ h⟩

/-- Scaling the probability atom by the maximal allowed radius √2 attains the
upper density 2 in the enlarged HK cover used at δ = 1. -/
theorem scaled_atom_reaches_two :
    let μ := atom.toHKMeasure.scaleRadius (√2).toNNReal
    μ ∈ geodCover (symmetricDensityClass reference (1 / 2)) ∧
      ∀ᵐ x ∂reference, measureDensity μ reference x = 2 := by
  intro μ
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₁ : 1 ≤ √(2 : ℝ) := by nlinarith only [sqrt_nonneg 2, h₂]
  refine ⟨subset_geodCover _ (scaleRadius_mem_half_symmetricDensityClass reference
    zero_lt_one atom_in_closed_band.1 h₁ h₂.le), ?_⟩
  filter_upwards [measureDensity_scaleRadius reference atom.toHKMeasure (√2).toNNReal,
    Measure.rnDeriv_self reference] with x hs hx
  change measureDensity (atom.toHKMeasure.scaleRadius _) reference x = 2
  rw [hs, Real.coe_toNNReal _ (sqrt_nonneg _), h₂]
  change 2 * (reference.rnDeriv reference x).toReal = 2
  simp [hx]

def HasObserverBound {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ → X, IsGeodesic γ → γ 0 ∈ A → γ 1 ∈ A →
    ∀ w ∈ geodCover A, ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) w ^ 2 -
      K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2)

/-- The concrete observer theorem covers the empty base. No probability observer
exists on that base. -/
theorem empty_probability_cover :
    let A := sphericalDensityClass (0 : Measure (∅ : Set ℝ)) 1
    geodCover A = ∅ ∧ HasObserverBound A := by
  let : (0 : Measure (∅ : Set ℝ)).IsOpenPosMeasure := ⟨fun _ _ ⟨x, _⟩ ↦ isEmptyElim x⟩
  refine ⟨?_, cp_semiconc_shk_observers (0 : Measure (∅ : Set ℝ)) zero_lt_one le_rfl⟩
  ext w
  obtain ⟨x⟩ := SHKMeasure.nonempty_iff.mp ⟨w⟩
  exact x.2.elim

/-- The full observer theorem applies at the closed endpoint δ = 1 for the
nonzero singleton reference. Its set of observers contains the given atom. -/
theorem singleton_observer_cover_one :
    atom ∈ geodCover (sphericalDensityClass reference 1) ∧
    atom.toHKMeasure ∈ geodCover (symmetricDensityClass reference (1 / 2)) ∧
    HasObserverBound (sphericalDensityClass reference 1) :=
  ⟨atom_in_closed_band.2, toHK_mem_geodCover_half_sphericalDensityClass reference
    zero_lt_one atom_in_closed_band.2, cp_semiconc_shk_observers reference zero_lt_one le_rfl⟩

/-- At recovery index zero the atom is an admissible observer for every
geodesic whose endpoints belong to that recovery class. -/
theorem atom_observer_at_index_zero :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ → SHKMeasure Point, IsGeodesic γ →
      recoveryDensityClass reference 0 (γ 0).toHKMeasure →
      recoveryDensityClass reference 0 (γ 1).toHKMeasure →
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (γ t) atom ^ 2 -
        K / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  have hν : recoveryDensityClass reference 0 atom.toHKMeasure := by
    apply (mem_symmetricDensityClass_iff_recovery reference 0 atom.toHKMeasure).mp
    simpa using symmetricDensityClass_subset_half reference zero_lt_one atom_in_closed_band.1
  obtain ⟨K, hK, h⟩ := cp_semiconc_shk_recovery_observers reference 0
  exact ⟨K, hK, fun γ hγ h₀ h₁ ↦ h γ hγ h₀ h₁ atom (subset_geodCover _ hν)⟩

#print axioms right_angle_parameters
#print axioms crossing_geodesic
#print axioms crossing_distance_nondifferentiable
#print axioms crossing_observer_semiconcavity
#print axioms zero_length_cone_transfer
#print axioms atom_in_closed_band
#print axioms scaled_atom_reaches_two
#print axioms empty_probability_cover
#print axioms singleton_observer_cover_one
#print axioms atom_observer_at_index_zero

end SphericalObserverChecks
