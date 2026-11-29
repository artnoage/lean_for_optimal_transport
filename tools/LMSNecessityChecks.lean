/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec4.LMSNecessity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! codex. Theorem 2.11 at the sharp mass threshold on a singleton and on the unbounded line. -/

open EVIPaper EVIPaper.Sec2 MeasureTheory Set

namespace LMSNecessityChecks

private theorem massDensity : IsEnergyDensity (fun c : ℝ ↦ c) :=
  ⟨convexOn_id (convex_Ici 0), rfl, continuous_id.continuousWithinAt⟩

private theorem massSlope : slopeZero (fun c : ℝ ↦ c) ≠ ⊥ := by
  apply ne_bot_of_gt
  exact lt_of_lt_of_le (EReal.bot_lt_coe 1)
    (coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp))

private theorem mass_lms_two (d : ℕ) : LMSCondition d 2 (fun c : ℝ ↦ c) := by
  apply (prelim_normalisation d 2 (fun c : ℝ ↦ c)).mpr
  have hz : LMSCondition d 0 (fun _ : ℝ ↦ 0) := by
    refine ⟨(convexOn_const (c := (0 : ℝ)) convex_positiveQuadrant).congr ?_, ?_⟩
    · intro z _
      simp [Nfun]
    · intro g _ r _ s _ _
      simp [Nfun]
  convert hz using 1
  norm_num

private theorem mass_lms_upper_bound (d : ℕ) {k : ℝ}
    (h : LMSCondition d k (fun c : ℝ ↦ c)) : k ≤ 2 := by
  have hdiag (r : ℝ) (hr : 0 < r) :
      Nfun d k (fun c : ℝ ↦ c) (r, r) = r ^ 2 - k / 2 * r ^ 2 := by
    simp [Nfun, div_self hr.ne', pow_add, pow_ne_zero d hr.ne']
  have hpos (r : ℝ) (hr : 0 < r) : (r, r) ∈ positiveQuadrant := ⟨hr, hr⟩
  have hmid := h.1.2 (hpos 1 (by norm_num)) (hpos 3 (by norm_num))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • ((1, 1) : ℝ × ℝ) + (1 / 2 : ℝ) • ((3, 3) : ℝ × ℝ) = (2, 2) := by
    ext <;> norm_num
  rw [heq, hdiag _ (by norm_num), hdiag _ (by norm_num), hdiag _ (by norm_num)] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- The concrete singleton reaches λ = 2 for the mass and excludes all larger λ. -/
theorem singleton_mass_threshold (k : ℝ) (hk : 2 < k) :
    let φ := fun μ : HKMeasure (EuclideanSpace ℝ (Fin 0)) ↦ relaxedEnergy _ massDensity volume μ
      (energyNegative_ne_top_of_finite_reference massDensity volume μ)
    StronglyGeodesicallyConvex φ 2 ∧ ¬ WeaklyGeodesicallyConvex φ k :=
  ⟨stronglyGeodesicallyConvex_hk_of_subsingleton volume (NeZero.ne _) massDensity (mass_lms_two 0),
   fun hw ↦ hk.not_ge (mass_lms_upper_bound 0 (prelim_lms_necessity_zeroDim volume
     (NeZero.ne _) massDensity hw))⟩

/-- On the whole line, with infinite reference mass, the same threshold holds. -/
theorem line_mass_threshold (k : ℝ) (hk : 2 < k) :
    let Ω : Set ℝ := univ
    let ref := (volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)
    letI := (isClosed_univ : IsClosed (univ : Set ℝ)).completeSpace_coe
    letI := sigmaFinite_subdomainReference MeasurableSet.univ (volume : Measure ℝ)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy _ massDensity ref μ
      (rayEnergy_negative_ne_top _ massDensity (.inr massSlope) μ)
    ref univ = ⊤ ∧ StronglyGeodesicallyConvex φ 2 ∧ ¬ WeaklyGeodesicallyConvex φ k := by
  have hi : (interior (univ : Set ℝ)).Nonempty := by simp
  have crit := prelim_LMS_relaxedEnergy_subdomain volume isClosed_univ hi massDensity (.inr massSlope)
  refine ⟨?_, (crit 2).1 (mass_lms_two _), fun hw ↦
    hk.not_ge (mass_lms_upper_bound _ ((crit k).2 contDiffOn_id hw))⟩
  rw [comap_subtype_coe_apply MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact Real.volume_univ

#print axioms singleton_mass_threshold
#print axioms line_mass_threshold

end LMSNecessityChecks
