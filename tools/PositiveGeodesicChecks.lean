/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec2.PositiveSphericalGeodesics
import EVIPaper.Inst.Sec3.ReactionGeodesic

/-! Unequal endpoint masses at the maximal SHK angle. Author: codex. -/

namespace PositiveGeodesicChecks

open EVIPaper Sec2 Set Real
open scoped NNReal

/-- For endpoint radii 2 and 1, the angular midpoint is at affine time 2/3. -/
theorem unequal_midpoint :
    PositiveChord.parameter 2 1 (π / 2) (1 / 2) = 2 / 3 ∧
    PositiveChord.radius 2 1 (π / 2) (1 / 2) ^ 2 = 8 / 9 := by
  have hθ : (1 / 2 : ℝ) * (π / 2) = π / 4 := by ring
  have hη : π / 2 - π / 4 = π / 4 := by ring
  simp only [PositiveChord.parameter, PositiveChord.radius, PositiveChord.denominator,
    hθ, hη, sin_pi_div_four, sin_pi_div_two, mul_one, one_mul]
  have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  have hp : 0 < 2 * (√2 / 2) + √2 / 2 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- An actual HK geodesic from 4δ₀ to δπ has mass 8/9 at affine time 2/3.
Normalizing there gives the midpoint of the spherical reaction geodesic. -/
theorem unequal_dirac_masses :
    let p := SHKMeasure.dirac (0 : ℝ)
    let q := SHKMeasure.dirac π
    ∃ γ : GeodesicTrace (HKMeasure.hkSpace.scale 2 p.toHKMeasure) (HKMeasure.hkSpace.scale 1 q.toHKMeasure),
      let u : Icc (0 : ℝ) 1 := ⟨2/3, by constructor <;> norm_num⟩
      (γ.val u).toFiniteMeasure.mass = (8 / 9 : ℝ).toNNReal ∧
        (γ.val u).toFiniteMeasure.normalize = (SHKMeasure.reactionCurve p q (1/2)).toProbabilityMeasure := by
  dsimp only
  let p := SHKMeasure.dirac (0 : ℝ)
  let q := SHKMeasure.dirac π
  have hd : dist p q = π / 2 := by
    apply SHKMeasure.dist_dirac_eq_pi_div_two
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos pi_pos]
    linarith [pi_pos]
  have hpos : 0 < dist p q := hd ▸ half_pos pi_pos
  have ha : (0 : ℝ) < 2 := by norm_num
  let e := shkPositiveGeodesicEquiv (dist_pos.mp hpos) ha zero_lt_one
  let σ : GeodesicTrace p q := ⟨fun t ↦ SHKMeasure.reactionCurve p q t, _,
    SHKMeasure.isGeodesicBetween_reactionCurve_of_dist p q hd, fun _ ↦ rfl⟩
  refine ⟨e σ, ?_⟩
  let t : Icc (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  have h := shkPositiveGeodesicEquiv_normalize (dist_pos.mp hpos) ha zero_lt_one (e σ) t
  dsimp only at h
  have ht : PositiveChord.parameter 2 1 (dist p q) t = 2/3 := hd ▸ unequal_midpoint.1
  have hr : PositiveChord.radius 2 1 (dist p q) t ^ 2 = 8/9 := hd ▸ unequal_midpoint.2
  have hu : (⟨_, (PositiveChord.coordinates ha zero_lt_one hpos (shk_angle_lt_pi p q) t.2).1⟩ :
      Icc (0 : ℝ) 1) = ⟨2/3, by constructor <;> norm_num⟩ := Subtype.ext ht
  change _ ∧ _ = ((e.symm (e σ)).val t).toProbabilityMeasure at h
  rw [hu, hr, Equiv.symm_apply_apply] at h
  exact h

#print axioms unequal_midpoint
#print axioms unequal_dirac_masses

end PositiveGeodesicChecks
