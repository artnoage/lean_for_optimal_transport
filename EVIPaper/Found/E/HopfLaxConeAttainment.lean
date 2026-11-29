module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxRadialContact
public import EVIPaper.Found.G.HopfLaxBounds
import Mathlib.Tactic

/-! Existence of a minimizing point for the lifted Hopf–Lax problem on the physical
cone, including the apex and the saturated base value. Author: codex. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- The interior forward value equals the cap exactly when every open-ball source
value is infinite. This characterization uses neither compactness nor semicontinuity. -/
theorem forwardHopfLax_eq_cap_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    forwardHopfLax t u x = ((1 / (2 * t) : ℝ) : EReal) ↔
      ∀ y ∈ Metric.ball x (Real.pi / 2), u y = ⊤ := by
  constructor
  · intro hcap y hy
    by_contra htop
    have hnear : dist x y < Real.pi / 2 := by
      simpa only [Metric.mem_ball, dist_comm y x] using hy
    have hk := hopfLaxCos_pos dist_nonneg hnear
    obtain ⟨hb, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
    let a := (u y).toReal
    have ha : u y = (a : EReal) := (EReal.coe_toReal htop hb).symm
    have h := forwardHopfLax_le_kernel ht u x y
    rw [hcap, ha, hopfLaxKernel_regular hd, EReal.coe_le_coe_iff] at h
    have hpos := mul_pos (by positivity : 0 < 1 / (2 * t))
      (div_pos (sq_pos_of_pos hk) hd)
    nlinarith only [h, hpos]
  · intro htop
    apply le_antisymm (forwardHopfLax_le_cap ht u x)
    rw [forwardHopfLax_of_pos ht]
    refine le_iInf fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball x (Real.pi / 2)
    · rw [htop y hy, hopfLaxKernel_top]
    · obtain ⟨hb, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
      rw [hopfLaxKernel_of_far _ hb hd.le]
      simpa only [Metric.mem_ball, not_lt, dist_comm y x] using hy

private theorem coneHopfLaxCandidate_apex_apex (t : ℝ) (u : X → EReal) :
    coneHopfLaxCandidate t u apex apex = 0 := by simp [coneHopfLaxCandidate]

private theorem coneHopfLaxCandidate_apex_positive {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (p : X × Set.Ioi (0 : ℝ)) :
    0 < coneHopfLaxCandidate t u apex (positive p) := by
  let s : ℝ := p.2
  have hs : 0 < s := p.2.2
  have hc : 0 < (-1 / 2 : ℝ) + 1 / (2 * t) := by
    have h : (1 / 2 : ℝ) < 1 / (2 * t) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith only [ht'])
    linarith only [h]
  have hreal : 0 < (-1 / 2 : ℝ) * s ^ 2 + s ^ 2 / (2 * t) := by
    calc
      0 < ((-1 / 2 : ℝ) + 1 / (2 * t)) * s ^ 2 := mul_pos hc (sq_pos_of_pos hs)
      _ = _ := by ring
  have hpos : (0 : EReal) < ((-1 / 2 : ℝ) : EReal) * ((s ^ 2 : ℝ) : EReal) +
      ((s ^ 2 / (2 * t) : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_pos]
    exact hreal
  exact hpos.trans_le (add_le_add_left (mul_le_mul_of_nonneg_right (hu p.1)
    (EReal.coe_nonneg.mpr (sq_nonneg s))) _)

/-- The quadratic action at the target apex is zero, including on the cone over an
empty base. Every positive-radius source has strictly positive cost. -/
theorem quadraticActionInf_conePotentialLift_apex {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    quadraticActionInf (conePotentialLift u) (costSq apex) t = 0 := by
  apply le_antisymm
  · exact (iInf_le _ (apex : PhysicalCone X)).trans_eq (coneHopfLaxCandidate_apex_apex t u)
  · apply le_iInf
    rintro ⟨a | p⟩
    · cases a
      exact (coneHopfLaxCandidate_apex_apex t u).ge
    · exact (coneHopfLaxCandidate_apex_positive ht ht' hu p).le

/-- At an interior time the unique minimizing point for a target at the apex is the
source apex. -/
theorem coneHopfLaxCandidate_target_apex_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (q : PhysicalCone X) :
    coneHopfLaxCandidate t u apex q = quadraticActionInf (conePotentialLift u) (costSq apex) t ↔
      q = apex := by
  rw [quadraticActionInf_conePotentialLift_apex ht ht' hu]
  rcases q with ⟨a | p⟩
  · cases a
    exact ⟨fun _ ↦ rfl, fun _ ↦ coneHopfLaxCandidate_apex_apex t u⟩
  · exact iff_of_false (coneHopfLaxCandidate_apex_positive ht ht' hu p).ne' (by
      intro h
      cases h)

omit [PseudoMetricSpace X] in
private theorem coneHopfLax_admissible_at_time {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (y : X) :
    ((-1 / (2 * t) : ℝ) : EReal) < u y := by
  apply lt_of_lt_of_le _ (hu y)
  apply EReal.coe_lt_coe_iff.mpr
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [ht']

/-- At a saturated base value the source apex attains the physical-cone infimum for
every target radius. -/
theorem coneHopfLaxCandidate_source_apex_of_cap {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) (r : ℝ≥0)
    (hcap : forwardHopfLax t u x = ((1 / (2 * t) : ℝ) : EReal)) :
    coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) apex =
      quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t := by
  rw [← forwardHopfLax_mul_sq_eq_coneAction ht u (fun y ↦ (coneHopfLax_admissible_at_time ht ht' hu y).le),
    hcap, coneHopfLaxCandidate, conePotentialLift_apex, costSq_apex_right, zero_add,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  simp only [ConeCoordinates.project, radius_scale r.coe_nonneg, radius_unitLift, mul_one]
  ring

/-- For every target coordinate the full angular physical-cone action has an actual
minimizer, both below the cap and at the cap. -/
theorem exists_coneHopfLax_minimizer_project [ProperSpace X] {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hls : LowerSemicontinuous u) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (x : X) (r : ℝ≥0) :
    ∃ q : PhysicalCone X, coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) q =
      quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t := by
  obtain rfl | hr := eq_zero_or_pos r
  · refine ⟨apex, ?_⟩
    simpa only [ConeCoordinates.project, NNReal.coe_zero, scale_zero] using
      (coneHopfLaxCandidate_target_apex_iff ht ht' hu apex).mpr rfl
  by_cases hcap : forwardHopfLax t u x = ((1 / (2 * t) : ℝ) : EReal)
  · exact ⟨apex, coneHopfLaxCandidate_source_apex_of_cap ht ht' hu x r hcap⟩
  have hgap := (forwardHopfLax_le_cap ht u x).lt_of_ne hcap
  obtain ⟨y, hy⟩ := (forwardHopfLaxArgmin_nonempty_isCompact_subset_ball ht ht' hls hu x hgap).1
  rw [mem_forwardHopfLaxArgmin_of_pos ht] at hy
  have hfinite : u y ≠ ⊤ := by
    intro htop
    rw [htop, hopfLaxKernel_top] at hy
    exact hcap hy.symm
  obtain ⟨hb, hd⟩ := hopfLaxKernel_posDenom_of_subcritical ht ht' (hu y)
  let a := (u y).toReal
  have ha : u y = (a : EReal) := (EReal.coe_toReal hfinite hb).symm
  let c := Real.cos (min (dist x y) Real.pi)
  let s := hopfLaxRayMinimizer (c := c) r.coe_nonneg hd
  refine ⟨ConeCoordinates.project (y, s), (coneHopfLaxCandidate_eq_action_iff_base_and_ray ht u
    (fun z ↦ (coneHopfLax_admissible_at_time ht ht' hu z).le) x y hr s).mpr ⟨hy, ?_⟩⟩
  rw [ha]
  exact (hopfLaxRay_eq_iInf_iff ht r.coe_nonneg hd s).mpr rfl

/-- Every target in the physical cone has a minimizer at an interior time. -/
theorem exists_coneHopfLax_minimizer [ProperSpace X] {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hls : LowerSemicontinuous u) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (p : PhysicalCone X) :
    ∃ q : PhysicalCone X, coneHopfLaxCandidate t u p q =
      quadraticActionInf (conePotentialLift u) (costSq p) t := by
  rcases p with ⟨a | w⟩
  · cases a
    exact ⟨apex, (coneHopfLaxCandidate_target_apex_iff ht ht' hu apex).mpr rfl⟩
  · obtain ⟨⟨x, r⟩, hx⟩ := coneCoordinates_project_surjective w.1 (positive w)
    change ∃ q, coneHopfLaxCandidate t u (positive w) q =
      quadraticActionInf (conePotentialLift u) (costSq (positive w)) t
    rw [← hx]
    exact exists_coneHopfLax_minimizer_project ht ht' hls hu x r

end EVIPaper
