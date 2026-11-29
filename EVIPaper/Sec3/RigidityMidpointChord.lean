module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.PositiveSphericalGeodesics
public import EVIPaper.Sec2.MS.Apriori
import Mathlib.Tactic

/-! codex. The chord inequality at the forced HK midpoint for arbitrary weakly convex
real-valued spherical energies, with the explicit angular parameter used in Appendix D. -/

@[expose] public section

namespace EVIPaper.Sec3.RigidityDilution
open EVIPaper.Sec2 MeasureTheory Set Metric Real
open scoped Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

private noncomputable abbrev dir (μ : FiniteMeasure X) : SHKMeasure X := ⟨μ.normalize⟩

private theorem scaled_dir (μ : FiniteMeasure X) :
    SHKMeasure.metricCone.scale (√(μ.mass : ℝ)) (dir μ) = (⟨μ⟩ : HKMeasure X) := by
  rw [SHKMeasure.metricCone_scale]
  apply HKMeasure.equiv.injective
  change ((√(μ.mass : ℝ)) ^ 2).toNNReal • μ.normalize.toFiniteMeasure = μ
  rw [Real.sq_sqrt μ.mass.coe_nonneg, Real.toNNReal_coe]
  exact μ.self_eq_mass_smul_normalize.symm

private theorem dir_of_scaled (u : SHKMeasure X) {r : ℝ} (hr : 0 < r) :
    dir (SHKMeasure.metricCone.scale r u).toFiniteMeasure = u := by
  apply SHKMeasure.equiv.injective
  let c := (r ^ 2).toNNReal
  have hc : c ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have hm : (c • u.toProbabilityMeasure.toFiniteMeasure).mass = c := by
    rw [FiniteMeasure.mass, FiniteMeasure.smul_apply, ProbabilityMeasure.toFiniteMeasure_apply,
      ProbabilityMeasure.coeFn_univ, smul_eq_mul, mul_one]
  have hn : c • u.toProbabilityMeasure.toFiniteMeasure ≠ 0 :=
    (FiniteMeasure.mass_nonzero_iff _).mp (by rwa [hm])
  change (c • u.toProbabilityMeasure.toFiniteMeasure).normalize = u.toProbabilityMeasure
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s _
  rw [FiniteMeasure.normalize_eq_of_nonzero _ hn, hm, FiniteMeasure.smul_apply]
  simp [smul_eq_mul, hc]

/-- The cone distance in terms of the masses and the angle of the ordinary normalisations. -/
theorem normalized_cone_distance (μ ν : FiniteMeasure X) :
    (μ.mass : ℝ) + ν.mass - 2 * √(μ.mass : ℝ) * √(ν.mass : ℝ) * cos (dist (⟨μ.normalize⟩ : SHKMeasure X) ⟨ν.normalize⟩) =
      hkDistance (⟨μ⟩ : HKMeasure X) ⟨ν⟩ ^ 2 := by
  have h := SHKMeasure.metricCone.dist_sq (√(μ.mass : ℝ)) (√(ν.mass : ℝ)) (dir μ) (dir ν)
    (sqrt_nonneg _) (sqrt_nonneg _)
  rw [scaled_dir, scaled_dir, sq_sqrt μ.mass.coe_nonneg, sq_sqrt ν.mass.coe_nonneg] at h
  exact h.symm

/-- Angular time of the affine midpoint of a positive-radius chord of angle at most π/2. -/
noncomputable def midpointTime (a b δ : ℝ) : ℝ :=
  arctan (b * sin δ / (a + b * cos δ)) / δ

private theorem midpoint_coordinates {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hmax : δ ≤ π / 2) :
    let z := seg (polar 0 a) (polar δ b) (1 / 2)
    0 < ‖z‖ ∧ z.arg / δ = midpointTime a b δ ∧ midpointTime a b δ ∈ Icc 0 1 := by
  let z := seg (polar 0 a) (polar δ b) (1 / 2)
  have hc := cos_nonneg_of_mem_Icc (x := δ) ⟨by linarith [pi_pos], hmax⟩
  have hre : z.re = (a + b * cos δ) / 2 := by
    simp only [z, seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re, cos_zero, mul_one]
    ring
  have him : z.im = b * sin δ / 2 := by
    simp only [z, seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im, sin_zero]
    ring
  have hpos : 0 < z.re := hre ▸ half_pos (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hc))
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun he ↦ (ne_of_gt hpos) (by simp [he]))
  have hang : z.arg = arctan (z.im / z.re) := by
    rw [← Complex.tan_arg]
    exact (arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hpos))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl hpos))).symm
  have htime : z.arg / δ = midpointTime a b δ := by
    rw [hang, him, hre, midpointTime]
    congr 2
    field_simp [(add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hc)).ne']
  have hπ : δ ≤ π := by linarith [pi_pos]
  have hsector : z ∈ closedSector δ := by
    apply convex_closedSector δ
    · exact polar_mem_closedSector hπ ha.le ⟨le_rfl, hδ.le⟩
    · exact polar_mem_closedSector hπ hb.le ⟨hδ.le, le_rfl⟩
    all_goals norm_num
  have ht := arg_mem_of_mem_closedSector hδ hsector
  exact ⟨hn, htime, htime ▸ ⟨div_nonneg ht.1 hδ.le, (div_le_one hδ).mpr ht.2⟩⟩

/-- Weak spherical convexity tested at the normalisation of an HK midpoint shared by
every HK geodesic. No uniqueness of the spherical or the entire HK geodesic is required. -/
theorem weak_chord_at_common_midpoint (F : SHKMeasure X → ℝ) (lam : ℝ)
    (hw : WeaklyGeodesicallyConvex (fun p ↦ (F p : EReal)) lam)
    {μ₀ μ₁ μm : FiniteMeasure X} (h₀ : μ₀ ≠ 0) (h₁ : μ₁ ≠ 0)
    (hd : μ₀.normalize ≠ μ₁.normalize)
    (hmid : ∀ γ : ℝ → HKMeasure X, IsGeodesicBetween γ ⟨μ₀⟩ ⟨μ₁⟩ → γ (1/2) = ⟨μm⟩) :
    let p : SHKMeasure X := ⟨μ₀.normalize⟩
    let q : SHKMeasure X := ⟨μ₁.normalize⟩
    let δ := dist p q
    let t := midpointTime (√(μ₀.mass : ℝ)) (√(μ₁.mass : ℝ)) δ
    F ⟨μm.normalize⟩ ≤ (1 - t) * F p + t * F q - lam / 2 * t * (1 - t) * δ ^ 2 := by
  let p := dir μ₀
  let q := dir μ₁
  let δ := dist p q
  let a := √(μ₀.mass : ℝ)
  let b := √(μ₁.mass : ℝ)
  let t := midpointTime a b δ
  have ha : 0 < a := sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr (μ₀.mass_nonzero_iff.mpr h₀))
  have hb : 0 < b := sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr (μ₁.mass_nonzero_iff.mpr h₁))
  have hpq : p ≠ q := fun he ↦ hd (congrArg SHKMeasure.toProbabilityMeasure he)
  have hδ : 0 < δ := dist_pos.mpr hpq
  have hmax : δ ≤ π / 2 := SHKMeasure.sphere.dist_le_pi_div_two p q
  obtain ⟨σ, hσ, hF⟩ := hw p (EReal.coe_lt_top _) q (EReal.coe_lt_top _)
  let z := seg (polar 0 a) (polar δ b) (1/2)
  obtain ⟨hz, hθ, ht⟩ := midpoint_coordinates ha hb hδ hmax
  have hγ := isGeodesicBetween_lift SHKMeasure.metricCone hσ hδ (shk_angle_lt_pi p q) ha hb
  rw [show SHKMeasure.metricCone.scale a p = (⟨μ₀⟩ : HKMeasure X) from scaled_dir μ₀,
    show SHKMeasure.metricCone.scale b q = (⟨μ₁⟩ : HKMeasure X) from scaled_dir μ₁] at hγ
  have hpoint := hmid _ hγ
  change SHKMeasure.metricCone.scale ‖z‖ (σ (z.arg / dist (σ 0) (σ 1))) = ⟨μm⟩ at hpoint
  rw [hσ.dist_endpoints, show z.arg / dist p q = t from hθ] at hpoint
  have hn := dir_of_scaled (σ t) hz
  rw [hpoint] at hn
  have hbot : NeverBot (fun p ↦ (F p : EReal)) := fun _ ↦ EReal.coe_ne_bot _
  have he := hF.toReal_le hbot (EReal.coe_lt_top _) (EReal.coe_lt_top _) ht
  change F (dir μm) ≤ (1 - t) * F p + t * F q - lam / 2 * t * (1 - t) * δ ^ 2
  rw [show dir μm = σ t from hn]
  simpa only [EReal.toReal_coe, hσ.2.1, hσ.2.2] using he

end EVIPaper.Sec3.RigidityDilution
