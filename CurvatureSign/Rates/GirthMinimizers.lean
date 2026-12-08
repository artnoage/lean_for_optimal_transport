module

public import CurvatureSign.Rates.GirthSpeed
public import CurvatureSign.GraphCones.ArclengthSplit

/-!
# Attainment at every mesh allowed by the graph-cone first-order theorem

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

/-- On a proper metric space the positive quadratic coefficient of the
proximal objective bounds the minimizing region around each finite-slope
predecessor. Lower semicontinuity then gives a minimizer. -/
theorem exists_step_of_finite_slope {X : Type*} [MetricSpace X] [ProperSpace X] {φ : X → EReal} {ell h : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ (-ell))
    (hell : 0 ≤ ell) (hh : 0 < h) (hsmall : ell*h < 1)
    {a : X} (ha : a ∈ dom φ) (hfin : metricSlope φ a < ⊤) : ∃ z, IsMMStep φ h a z := by
  let c := 1/(2*h)-ell/2
  have hc : 0 < c := by
    dsimp [c]; apply sub_pos.mpr
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hsmall]
  let R := slopeR φ a/c
  have hR : 0 ≤ R := div_nonneg (slopeR_nonneg _ _) hc.le
  let K := Metric.closedBall a R
  have haK : a ∈ K := Metric.mem_closedBall_self hR
  have hK : IsCompact K := isCompact_closedBall a R
  obtain ⟨z,_,hz⟩ := ((lowerSemicontinuous_mmFunctional hlsc h a).lowerSemicontinuousOn K).exists_isMinOn
    ⟨a,haK⟩ hK
  refine ⟨z, fun y ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hz hyK
  apply (hz haK).trans
  rw [mmFunctional_self]
  by_cases hy : y ∈ dom φ
  · obtain ⟨γ,hγ,hadm⟩ := hφ a ha y hy
    have H := ms_slope_inequality_endpoint hbot (neg_nonpos.mpr hell) ha hfin hy hγ hadm
    have hdist : R < dist a y := by simpa only [K, Metric.mem_closedBall, dist_comm y a, not_le] using hyK
    have hL : slopeR φ a ≤ dist a y*c := (div_lt_iff₀ hc).mp hdist |>.le
    rw [mmFunctional, ← coe_toReal_of_mem_dom hbot ha, ← coe_toReal_of_mem_dom hbot hy,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hquad := mul_le_mul_of_nonneg_right hL (dist_nonneg (x := a) (y := y))
    calc
      _ ≤ (φ y).toReal + ((metricSlope φ a).toReal * dist a y + ell/2*dist a y^2) := by
        linarith only [H]
      _ ≤ (φ y).toReal + (dist a y*c*dist a y + ell/2*dist a y^2) :=
        add_le_add le_rfl (add_le_add hquad le_rfl)
      _ = _ := by dsimp [c]; ring
  · have htop : φ y = ⊤ := top_le_iff.mp (le_of_not_gt hy)
    rw [mmFunctional, htop, EReal.top_add_coe]
    exact le_top

/-- Entire exact schemes exist from finite initial slope at every mesh
with ell h < 1. This includes all positive meshes when ell = 0. -/
theorem GraphCone.ArclengthGraph.exists_scheme_of_finite_slope {Γ : Type*} [MetricSpace Γ]
    (G : GraphCone.ArclengthGraph Γ) {φ : PhysicalCone Γ → EReal} {lam ell h : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hell : 0 ≤ ell) (hmod : -ell ≤ lam) (hh : 0 < h) (hsmall : ell*h < 1)
    {a : PhysicalCone Γ} (ha : a ∈ dom φ) (hfin : metricSlope φ a < ⊤) :
    ∃ U : ℕ → PhysicalCone Γ, U 0 = a ∧ IsMMScheme φ h U := by
  classical
  obtain ⟨F,_,_⟩ := G.exists_short_presentation pi_pos
  let : ProperSpace (PhysicalCone Γ) := F.cone_proper
  let S := {x : PhysicalCone Γ | x ∈ dom φ ∧ metricSlope φ x < ⊤}
  have next (x : S) : ∃ y : S, IsMMStep φ h x y := by
    obtain ⟨y,hy⟩ := exists_step_of_finite_slope hbot hlsc (msConvex_mono hφ hmod) hell hh
      hsmall x.property.1 x.property.2
    have hf := (cp_euler_slope_step hbot hh hy x.property.1).trans_lt (EReal.coe_lt_top _)
    exact ⟨⟨y, hy.mem_dom hh x.property.1, hf⟩, hy⟩
  choose J hJ using next
  let U (n : ℕ) := (J^[n]) (⟨a,ha,hfin⟩ : S)
  refine ⟨fun n ↦ (U n : PhysicalCone Γ), rfl, ha, fun n ↦ ?_⟩
  simpa only [U, Function.iterate_succ_apply'] using hJ (U n)

end CurvatureSign
