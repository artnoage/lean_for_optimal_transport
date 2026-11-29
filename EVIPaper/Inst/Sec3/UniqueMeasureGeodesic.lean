module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.PositiveSphericalGeodesics

/-!
# Unique HK and SHK geodesics in the affine parametrisation of Lemma 3.4

The positive-radius correspondence is expressed in angular time. Its strictly increasing
time change identifies the polar angle at affine time and gives the normalised measure
and mass there, including at the two endpoints.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec3

open EVIPaper.Sec2 Set

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- Every nonzero HK endpoint has the positive-radius representation used in the chord formulas. -/
private theorem reconstruct_endpoint [Nonempty X] (μ : HKMeasure X) (hm : μ.toFiniteMeasure ≠ 0) :
    let m := (μ.toFiniteMeasure.mass : ℝ)
    let p : SHKMeasure X := ⟨μ.toFiniteMeasure.normalize⟩
    0 < Real.sqrt m ∧ HKMeasure.hkSpace.scale (Real.sqrt m) p.toHKMeasure = μ := by
  have h : 0 < (μ.toFiniteMeasure.mass : ℝ) := by
    exact_mod_cast pos_iff_ne_zero.mpr (μ.toFiniteMeasure.mass_nonzero_iff.mpr hm)
  refine ⟨Real.sqrt_pos.mpr h, HKMeasure.equiv.injective ?_⟩
  change ((Real.sqrt (μ.toFiniteMeasure.mass : ℝ)) ^ 2).toNNReal •
    μ.toFiniteMeasure.normalize.toFiniteMeasure = μ.toFiniteMeasure
  rw [Real.sq_sqrt h.le, Real.toNNReal_coe]
  exact μ.toFiniteMeasure.self_eq_mass_smul_normalize.symm

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem distinct_directions [Nonempty X] (μ ν : HKMeasure X) (hm : μ.toFiniteMeasure ≠ 0)
    (h : ¬ ∃ c : NNReal, ν.toFiniteMeasure = c • μ.toFiniteMeasure) :
    μ.toFiniteMeasure.normalize ≠ ν.toFiniteMeasure.normalize := by
  intro he
  apply h
  refine ⟨ν.toFiniteMeasure.mass * μ.toFiniteMeasure.mass⁻¹, ?_⟩
  calc ν.toFiniteMeasure = ν.toFiniteMeasure.mass • ν.toFiniteMeasure.normalize.toFiniteMeasure :=
        ν.toFiniteMeasure.self_eq_mass_smul_normalize
    _ = ν.toFiniteMeasure.mass • (μ.toFiniteMeasure.mass⁻¹ • μ.toFiniteMeasure) := by
        rw [← he, μ.toFiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero hm]
    _ = _ := (mul_smul _ _ _).symm

private noncomputable def chordTime {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hπ : L < Real.pi) : unitInterval ≃o unitInterval :=
  let f (u : unitInterval) : unitInterval :=
    ⟨PositiveChord.parameter a b L u, (PositiveChord.coordinates ha hb hL hπ u.2).1⟩
  StrictMono.orderIsoOfSurjective f
    (fun u v huv ↦ PositiveChord.parameter_strictMonoOn ha hb hL hπ u.2 v.2 huv)
    (fun u ↦ by
      obtain ⟨t, ht, he⟩ := (PositiveChord.parameter_bijOn ha hb hL hπ).surjOn u.2
      exact ⟨⟨t, ht⟩, Subtype.ext he⟩)

private theorem chordAngle {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hπ : L < Real.pi) (u : unitInterval) :
    (seg (polar 0 a) (polar L b) (u : ℝ)).arg / L =
      ((chordTime ha hb hL hπ).symm u : ℝ) := by
  let e := chordTime ha hb hL hπ
  obtain ⟨t, rfl⟩ := e.surjective u
  change _ = (e.symm (e t) : ℝ)
  rw [e.symm_apply_apply]
  exact PositiveChord.inverse_parameter ha hb hL hπ t.2

/-- The polar angle of the positive-radius chord is continuous, strictly increasing,
and has endpoint values zero and the base angle. -/
theorem tr_lift_chord_angle {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hπ : L < Real.pi) :
    let z := seg (polar 0 a) (polar L b)
    Continuous (fun t : unitInterval ↦ (z t).arg) ∧ StrictMono (fun t : unitInterval ↦ (z t).arg) ∧
    (z 0).arg = 0 ∧ (z 1).arg = L := by
  let e := chordTime ha hb hL hπ
  have hf : (fun u : unitInterval ↦ (seg (polar 0 a) (polar L b) (u : ℝ)).arg) =
      fun u : unitInterval ↦ (e.symm u : ℝ) * L := by
    funext u
    exact (div_eq_iff hL.ne').mp (chordAngle ha hb hL hπ u)
  dsimp only
  rw [hf]
  refine ⟨(continuous_subtype_val.comp e.symm.continuous).mul continuous_const,
    fun _ _ h ↦ mul_lt_mul_of_pos_right (e.symm.strictMono h) hL, ?_, ?_⟩
  · rw [seg_zero]
    exact arg_polar ha le_rfl Real.pi_pos.le
  · rw [seg_one]
    exact arg_polar hb hL.le hπ.le

variable {p q : SHKMeasure X} {a b : ℝ}

/-- Both identities in the paper's affine-time parametrization, endpoints included. -/
private theorem mass_and_normalize_at_affine_time [Nonempty X] (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b)
    (γ : GeodesicTrace (HKMeasure.hkSpace.scale a p.toHKMeasure)
      (HKMeasure.hkSpace.scale b q.toHKMeasure)) (u : unitInterval) :
    let z := seg (polar 0 a) (polar (dist p q) b) (u : ℝ)
    ∃ t : unitInterval, (t : ℝ) = z.arg / dist p q ∧
      (γ.val u).toFiniteMeasure.mass = (‖z‖ ^ 2).toNNReal ∧
      (γ.val u).toFiniteMeasure.normalize =
        (((shkPositiveGeodesicEquiv hpq ha hb).symm γ).val t).toProbabilityMeasure := by
  let e := chordTime ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q)
  obtain ⟨t, rfl⟩ := e.surjective u
  obtain ⟨_, hr, hz⟩ :=
    PositiveChord.coordinates ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q) t.2
  have hm := shkPositiveGeodesicEquiv_normalize hpq ha hb γ t
  have htime := PositiveChord.inverse_parameter ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q) t.2
  refine ⟨t, htime.symm, ?_, hm.2⟩
  change _ =
    (‖seg (polar 0 a) (polar (dist p q) b) (PositiveChord.parameter a b (dist p q) t)‖ ^ 2).toNNReal
  rw [hz, norm_polar _ hr.le]
  exact hm.1

/-- A unique HK geodesic supplies a unique SHK geodesic with both printed affine-time identities. -/
private theorem unique_trace_with_formula [Nonempty X] (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (γ : GeodesicTrace (HKMeasure.hkSpace.scale a p.toHKMeasure)
      (HKMeasure.hkSpace.scale b q.toHKMeasure)) (hγ : ∀ γ', γ' = γ) :
    ∃ σ : GeodesicTrace p q, (∀ τ, τ = σ) ∧ ∀ u : unitInterval,
      let z := seg (polar 0 a) (polar (dist p q) b) (u : ℝ)
      ∃ t : unitInterval, (t : ℝ) = z.arg / dist p q ∧
        (γ.val u).toFiniteMeasure.mass = (‖z‖ ^ 2).toNNReal ∧
        (γ.val u).toFiniteMeasure.normalize = (σ.val t).toProbabilityMeasure := by
  let e := shkPositiveGeodesicEquiv hpq ha hb
  exact ⟨e.symm γ, fun τ ↦ e.injective ((hγ (e τ)).trans (e.apply_symm_apply γ).symm),
    mass_and_normalize_at_affine_time hpq ha hb γ⟩

/-- Lemma 3.4 for nonzero, nonproportional finite measures. The angular parameter is
the argument of the planar chord divided by its total angle. At each affine time the
point of the unique spherical geodesic is the ordinary normalisation of the HK point. -/
theorem tr_lift_measures [Nonempty X] (μ ν : HKMeasure X)
    (hμ : μ.toFiniteMeasure ≠ 0) (hν : ν.toFiniteMeasure ≠ 0)
    (hn : ¬ ∃ c : NNReal, ν.toFiniteMeasure = c • μ.toFiniteMeasure) :
    let p : SHKMeasure X := ⟨μ.toFiniteMeasure.normalize⟩
    let q : SHKMeasure X := ⟨ν.toFiniteMeasure.normalize⟩
    let L := dist p q
    let a := Real.sqrt (μ.toFiniteMeasure.mass : ℝ)
    let b := Real.sqrt (ν.toFiniteMeasure.mass : ℝ)
    let z := seg (polar 0 a) (polar L b)
    0 < L ∧ L ≤ Real.pi / 2 ∧
      Continuous (fun u : unitInterval ↦ (z u).arg) ∧
      StrictMono (fun u : unitInterval ↦ (z u).arg) ∧
      (z 0).arg = 0 ∧ (z 1).arg = L ∧ dist (z 0) (z 1) = dist μ ν ∧
      ∀ γ : GeodesicTrace μ ν, (∀ η, η = γ) →
        ∃ σ : GeodesicTrace p q, (∀ τ, τ = σ) ∧ ∀ u : unitInterval,
          ∃ t : unitInterval, (t : ℝ) = (z u).arg / L ∧
            (γ.val u).toFiniteMeasure.mass = (‖z u‖ ^ 2).toNNReal ∧
            (γ.val u).toFiniteMeasure.normalize = (σ.val t).toProbabilityMeasure := by
  let p : SHKMeasure X := ⟨μ.toFiniteMeasure.normalize⟩
  let q : SHKMeasure X := ⟨ν.toFiniteMeasure.normalize⟩
  let a := Real.sqrt (μ.toFiniteMeasure.mass : ℝ)
  let b := Real.sqrt (ν.toFiniteMeasure.mass : ℝ)
  have hpq : p ≠ q := fun he ↦
    distinct_directions μ ν hμ hn (congrArg SHKMeasure.toProbabilityMeasure he)
  have hL := dist_pos.mpr hpq
  obtain ⟨ha, hμeq⟩ := reconstruct_endpoint μ hμ
  obtain ⟨hb, hνeq⟩ := reconstruct_endpoint ν hν
  obtain ⟨hc, hinc, h0, h1⟩ := tr_lift_chord_angle ha hb hL (shk_angle_lt_pi p q)
  have hd := dist_scale_eq_dist_polar SHKMeasure.metricCone p q ha.le hb.le
  change dist (HKMeasure.hkSpace.scale a p.toHKMeasure) (HKMeasure.hkSpace.scale b q.toHKMeasure) =
    dist (polar 0 a) (polar (dist p q) b) at hd
  have htrace := unique_trace_with_formula hpq ha hb
  change HKMeasure.hkSpace.scale a p.toHKMeasure = μ at hμeq
  change HKMeasure.hkSpace.scale b q.toHKMeasure = ν at hνeq
  rw [hμeq, hνeq] at hd htrace
  exact ⟨hL, SHKMeasure.sphere.dist_le_pi_div_two p q, hc, hinc, h0, h1,
    by simpa only [seg_zero, seg_one] using hd.symm, htrace⟩

end EVIPaper.Sec3
