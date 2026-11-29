module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ForwardHopfLax
public import EVIPaper.Found.G.HopfLaxBounds
public import EVIPaper.Found.G.HopfLaxDynamic
public import EVIPaper.Found.G.PhysicalConeInterpolation
import Mathlib.Tactic

/-!
# The forward Hopf–Lax semigroup

codex. The two-homogeneous lift intertwines the generalized evolution on the base with the
ordinary metric evolution on the physical cone. Weighted segments in this cone give (4.18).
-/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- At unit radius the base evolution is the ordinary metric Hopf–Lax operator on the cone. -/
theorem forwardHopfLax_eq_metricHopfLax {t : ℝ} (ht : 0 < t) (u : X → EReal) (x : X) :
    forwardHopfLax t u x = metricHopfLax t (conePotentialLift u) (ConeCoordinates.project (x, 1)) := by
  rw [forwardHopfLax_eq_quadraticActionInf ht]
  unfold metricHopfLax quadraticActionInf
  exact iInf_congr fun q ↦ by simp only [PhysicalCone.dist_sq]

/-- The lift of the evolved potential agrees at every cone point, including its apex. -/
theorem conePotentialLift_forwardHopfLax {t : ℝ} (ht : 0 < t) (u : X → EReal)
    (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y) (o : X) :
    conePotentialLift (forwardHopfLax t u) = metricHopfLax t (conePotentialLift u) := by
  funext p
  obtain ⟨⟨x, r⟩, rfl⟩ := coneCoordinates_project_surjective o p
  rw [conePotentialLift_project, forwardHopfLax_mul_sq_eq_coneAction ht u hu]
  unfold metricHopfLax quadraticActionInf
  exact iInf_congr fun q ↦ by simp only [PhysicalCone.dist_sq]

/-- The lower bound at a starting time also holds at time zero. -/
theorem forwardHopfLax_floor_le {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    ((-1 / (2 * (1 - s)) : ℝ) : EReal) ≤ forwardHopfLax s u x := by
  obtain rfl | hpos := hs.eq_or_lt
  · simpa only [sub_zero, mul_one, forwardHopfLax_zero] using hu x
  · exact (forwardHopfLax_real_bounds hpos hs' hu x).1

/-- At an interior destination time the denominator is strictly positive for every finite
source value, even when the starting time is zero. -/
theorem forwardHopfLax_between_posDenom {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1)
    {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    forwardHopfLax s u x ≠ ⊥ ∧ 0 < 1 + 2 * (t-s) * (forwardHopfLax s u x).toReal := by
  have hlo := forwardHopfLax_floor_le hs (hst.trans ht) hu x
  generalize forwardHopfLax s u x = a at *
  induction a using EReal.rec with
  | bot => simp at hlo
  | top => simp
  | coe v =>
    have h := (div_le_iff₀ (by linarith : 0 < 2 * (1 - s))).mp (EReal.coe_le_coe_iff.mp hlo)
    refine ⟨EReal.coe_ne_bot _, ?_⟩
    rw [EReal.toReal_coe]
    have hprod := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hst.le)
    apply (pos_of_mul_pos_left _ (by linarith : 0 ≤ 1 - s) : 0 < 1 + 2 * (t-s) * v)
    nlinarith only [hprod, ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The generalized semigroup on a real normed base. The second time step may end at the
critical time. No regularity or attainment hypothesis on the initial potential is needed. -/
theorem forwardHopfLax_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u : E → EReal)
    (hu : ∀ y, ((-1 / (2 * s) : ℝ) : EReal) ≤ u y) :
    forwardHopfLax (s+t) u = forwardHopfLax t (forwardHopfLax s u) := by
  funext x
  rw [forwardHopfLax_eq_metricHopfLax (add_pos hs ht), forwardHopfLax_eq_metricHopfLax ht,
    conePotentialLift_forwardHopfLax hs u hu x]
  exact metricHopfLax_semigroup (fun p q θ h ↦ PhysicalCone.exists_dist_split (θ := θ) p q h)
    hs ht (conePotentialLift u) _

/-- Equation (4.18) on the full time range, with the original potential at time zero. -/
theorem forwardHopfLax_between {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (u : E → EReal) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    forwardHopfLax t u = forwardHopfLax (t-s) (forwardHopfLax s u) := by
  obtain rfl | hpos := hs.eq_or_lt
  · rw [sub_zero, show forwardHopfLax 0 u = u from funext (forwardHopfLax_zero u)]
  have hc : -1 / (2*s) ≤ (-1/2 : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 2*s)]
    linarith
  have h := forwardHopfLax_semigroup hpos (sub_pos.mpr hst) u
    (fun y ↦ (EReal.coe_le_coe_iff.mpr hc).trans (hu y))
  rwa [add_sub_cancel] at h

end EVIPaper
