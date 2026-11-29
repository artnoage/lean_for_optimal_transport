/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxSemigroup
import EVIPaper.Found.E.HopfLaxGeodesic
import Mathlib.Tactic

/-! codex. Exact values, two time steps and zero-radius branches of the forward operator. -/

namespace EVIPaper.HopfLaxChecks

open Filter
open scoped NNReal Topology

private noncomputable def oneWell (x : ℝ) : EReal := if x = 0 then 0 else ⊤

private theorem oneWell_lower (x : ℝ) : ((-1 / 2 : ℝ) : EReal) ≤ oneWell x := by
  by_cases hx : x = 0
  · norm_num [oneWell, hx]
  · simp [oneWell, hx]

private theorem angle : hopfLaxCos (dist (Real.pi / 4) (0 : ℝ)) ^ 2 = 1 / 2 := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 4), hopfLaxCos,
    min_eq_left (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2), Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- A single finite initial point produces a nonconstant positive-time profile. -/
theorem oneWell_quarter_angle {t : ℝ} (ht : 0 < t) :
    forwardHopfLax t oneWell (Real.pi / 4) = ((1 / (4*t) : ℝ) : EReal) := by
  have h₀ : hopfLaxKernel t (hopfLaxCos (dist (Real.pi / 4) (0 : ℝ))) (oneWell 0) =
      ((1 / (4*t) : ℝ) : EReal) := by
    have hv : oneWell 0 = ((0 : ℝ) : EReal) := by simp [oneWell]
    rw [hv, hopfLaxKernel_regular (by simp : 0 < 1 + 2 * t * 0), angle]
    congr 1
    ring
  refine le_antisymm ((forwardHopfLax_le_kernel ht oneWell _ 0).trans_eq h₀) ?_
  rw [forwardHopfLax_of_pos ht]
  apply le_iInf
  intro y
  by_cases hy : y = 0
  · subst y
    exact h₀.ge
  · rw [oneWell, ite_eq_right hy, hopfLaxKernel_top, EReal.coe_le_coe_iff]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- At a quarter-turn, evolving the same profile in two half steps gives the exact
critical-time value. Away from zero the initial potential is infinite. -/
theorem oneWell_two_steps :
    forwardHopfLax 0 oneWell (Real.pi / 4) = ⊤ ∧
    forwardHopfLax (1/2) oneWell (Real.pi / 4) = ((1/2 : ℝ) : EReal) ∧
    forwardHopfLax (1/2) (forwardHopfLax (1/2) oneWell) (Real.pi / 4) = ((1/4 : ℝ) : EReal) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [oneWell, show (Real.pi / 4 : ℝ) ≠ 0 by positivity]
  · rw [oneWell_quarter_angle (by norm_num : (0 : ℝ) < 1/2)]
    norm_num
  · have hs := congrFun (forwardHopfLax_between (s := 1/2) (t := 1) (by norm_num)
      (by norm_num) le_rfl oneWell oneWell_lower) (Real.pi / 4)
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at hs
    rw [← hs, oneWell_quarter_angle zero_lt_one]
    norm_num

/-- At the lower constant pole, the critical-time value is genuinely minus infinity. -/
example : forwardHopfLax 1 (fun _ : ℝ ↦ ((-1/2 : ℝ) : EReal)) 0 = ⊥ := by
  rw [forwardHopfLax_const zero_lt_one, hopfLaxKernel_critical_pos (by norm_num) zero_lt_one]

/-- At zero angular cosine and critical denominator the radial action is flat. -/
example (s : ℝ≥0) : hopfLaxRay 1 0 ((-1/2 : ℝ) : EReal) 1 s = ((1/2 : ℝ) : EReal) := by
  rw [hopfLaxRay, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

/-- A regular negative full-angle cosine has its unique optimal radius at the apex. -/
example (s : ℝ≥0) :
    (hopfLaxRay 1 (-1) ((0 : ℝ) : EReal) 2 s = ⨅ w : ℝ≥0, hopfLaxRay 1 (-1) (0 : EReal) 2 w)
      ↔ s = 0 := by
  simpa using (hopfLaxRay_eq_iInf_iff (t := 1) (c := -1) (v := 0) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) s)

/-- The initial potential is finite at the origin, and is infinite at every other point. -/
private theorem oneWell_lsc : LowerSemicontinuous oneWell := by
  intro x b hb
  by_cases hx : x = 0
  · subst x
    have hh : b < (0 : EReal) := by simpa [oneWell] using hb
    exact Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : y = 0
      · simpa [oneWell, hy] using hh
      · simpa [oneWell, hy] using hh.trans (EReal.coe_lt_top 0)
  · have hne : ∀ᶠ y in nhds x, y ≠ 0 := IsOpen.mem_nhds isOpen_ne hx
    filter_upwards [hne] with y hy
    simpa [oneWell, hx, hy] using hb

private theorem oneWell_far (t : ℝ) (ht : 0 < t) :
    forwardHopfLax t oneWell Real.pi = ((1 / (2 * t) : ℝ) : EReal) := by
  refine le_antisymm (forwardHopfLax_le_cap ht _ _) ?_
  rw [forwardHopfLax_of_pos ht]
  apply le_iInf
  intro y
  by_cases hy : y = 0
  · subst y
    have hd : Real.pi / 2 ≤ dist Real.pi (0 : ℝ) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos Real.pi_pos]
      linarith [Real.pi_pos]
    rw [hopfLaxKernel_of_far hd (by simp [oneWell]) (by simp [oneWell])]
  · simp [oneWell, hy]

/-- The unguarded product in (4.12) fails even for proper lower semicontinuous data. -/
theorem product_at_saturated_target :
    LowerSemicontinuous oneWell ∧ oneWell 0 = 0 ∧
    ((1 : EReal) - forwardHopfLax (1/2) oneWell Real.pi) * (1 + oneWell Real.pi) <
      ((hopfLaxCos (dist Real.pi Real.pi) ^ 2 : ℝ) : EReal) := by
  refine ⟨oneWell_lsc, by simp [oneWell], ?_⟩
  rw [oneWell_far _ (by norm_num)]
  norm_num [oneWell, Real.pi_pos.ne']
  have he : (1 : EReal) - 1 = 0 := by
    calc
      (1 : EReal) - 1 = (((1 : ℝ) - 1 : ℝ) : EReal) := rfl
      _ = 0 := by norm_num
  rw [he, zero_mul]
  exact zero_lt_one

/-- A cone minimizer at the double apex imposes no condition on a chosen base coordinate
in (4.10). The angular boundary point here is outside the base argmin. -/
theorem double_apex_base_coordinate :
    coneHopfLaxCandidate (1/2) (fun _ : ℝ ↦ 0)
      (ConeCoordinates.project (Real.pi/2, 0)) (ConeCoordinates.project ((0 : ℝ), 0)) = 0 ∧
      (0 : ℝ) ∉ forwardHopfLaxArgmin (1/2) (fun _ : ℝ ↦ 0) (Real.pi/2) := by
  constructor
  · simp [coneHopfLaxCandidate, ConeCoordinates.project]
  · rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change ¬hopfLaxKernel (1/2) (hopfLaxCos (dist (Real.pi/2) (0 : ℝ))) (0 : EReal) =
      forwardHopfLax (1/2) (fun _ : ℝ ↦ 0) (Real.pi/2)
    have hd : dist (Real.pi/2) (0 : ℝ) = Real.pi/2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos Real.pi_div_two_pos]
    have h0 : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
    rw [hd, hopfLaxCos_of_far le_rfl, forwardHopfLax_const (by norm_num : (0 : ℝ) < 1/2),
      h0, hopfLaxKernel_regular (by norm_num : 0 < 1 + 2 * (1/2 : ℝ) * 0),
      hopfLaxKernel_one_regular (by norm_num) (by norm_num)]
    norm_num

private noncomputable def topData (_ : ℝ) : EReal := ⊤

example (x : ℝ) : forwardHopfLaxArgmin 0 topData x = {x} := forwardHopfLaxArgmin_zero _ _

private theorem topData_quarter : forwardHopfLax (1 / 4) topData = fun _ ↦ ((2 : ℝ) : EReal) := by
  funext x
  change forwardHopfLax (1 / 4) (fun _ : ℝ ↦ ⊤) x = ((2 : ℝ) : EReal)
  rw [forwardHopfLax_const (by norm_num), hopfLaxKernel_top]
  norm_num

/-- At the apex the first base point may be chosen at any distance from the following two. -/
example (y : ℝ) :
    y ∈ forwardHopfLaxArgmin (1 / 2) topData 0 ∧
    hopfLaxRadialRatio (1 / 2) (topData y) (forwardHopfLax (1 / 2) topData 0).toReal = 0 := by
  have hzero : forwardHopfLax 0 topData = topData := funext (forwardHopfLax_zero topData)
  have hfirst : y ∈ forwardHopfLaxArgmin (1 / 4 - 0) (forwardHopfLax 0 topData) 0 := by
    rw [hzero, sub_zero]
    rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num : (0:ℝ) < 1/4)]
    change hopfLaxKernel _ _ ⊤ = forwardHopfLax (1 / 4) topData 0
    rw [topData_quarter, hopfLaxKernel_top]
    norm_num
  have hlast : (0 : ℝ) ∈ forwardHopfLaxArgmin (1 / 2 - 1 / 4) (forwardHopfLax (1 / 4) topData) 0 := by
    rw [topData_quarter]
    rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num : (0:ℝ) < 1/2 - 1/4)]
    rw [dist_self, hopfLaxCos_zero, forwardHopfLax_const (by norm_num)]
  have h := forwardHopfLaxArgmin_concat (t₀ := 0) (t₁ := 1 / 4) (t₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (u := topData) (fun _ ↦ le_top) hfirst hlast
  exact ⟨by simpa only [sub_zero, hzero] using h.1, hopfLaxRadialRatio_top _ _⟩

/-- For the constant initial value one the two ratios multiply to a quarter. -/
example :
    hopfLaxRadialRatio (1 / 4) ((1 : ℝ) : EReal) (2 / 3) = 4 / 9 ∧
    hopfLaxRadialRatio (1 / 4) ((2 / 3 : ℝ) : EReal) (1 / 2) = 9 / 16 ∧
    hopfLaxRadialRatio (1 / 2) ((1 : ℝ) : EReal) (1 / 2) = (4 / 9) * (9 / 16) := by
  norm_num [hopfLaxRadialRatio]
  exact EReal.coe_ne_top 1

open EVIPaper.PhysicalCone

private noncomputable def zeroInput (_ : ℝ) : EReal := 0

private theorem zero_evolution {t : ℝ} (ht : 0 ≤ t) : forwardHopfLax t zeroInput = zeroInput := by
  obtain rfl | hpos := ht.eq_or_lt
  · exact funext (forwardHopfLax_zero zeroInput)
  · funext x
    change forwardHopfLax t (fun _ : ℝ ↦ (0 : EReal)) x = 0
    have h := hopfLaxKernel_one_regular (v := 0) hpos (by simp)
    simpa using (forwardHopfLax_const hpos (0 : EReal) x).trans h

/-- With times 0, 1/4, 1/2 and zero input, the initial and final points are both
the apex. An apex midpoint can then be represented over π/2, outside the last-step
argmin, even though the long value is strictly below its cap. -/
theorem zero_target_apex_example :
    (∀ y, ((-1 / 2 : ℝ) : EReal) ≤ zeroInput y) ∧
    (0 : ℝ) ∈ forwardHopfLaxArgmin (1 / 2) (forwardHopfLax 0 zeroInput) 0 ∧
    forwardHopfLax (1 / 2) zeroInput 0 < ((1 / (2 * (1 / 2)) : ℝ) : EReal) ∧
    (0 : ℝ) ^ 2 = hopfLaxRadialRatio (1 / 2) (forwardHopfLax 0 zeroInput 0)
      (forwardHopfLax (1 / 2) zeroInput 0).toReal * (0 : ℝ) ^ 2 ∧
    Sec2.IsGeodesicBetween (fun _ : ℝ ↦ (apex : PhysicalCone ℝ))
      (ConeCoordinates.project (0, 0)) (ConeCoordinates.project (0, 0)) ∧
    (fun _ : ℝ ↦ (apex : PhysicalCone ℝ)) ((1 / 4) / (1 / 2)) =
      ConeCoordinates.project (Real.pi / 2, 0) ∧
    Real.pi / 2 ∉ forwardHopfLaxArgmin ((1 / 2) - (1 / 4)) (forwardHopfLax (1 / 4) zeroInput) 0 := by
  have hhalf := zero_evolution (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hquarter := zero_evolution (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hquarter' := zero_evolution (show (0 : ℝ) ≤ 1 / 2 - 1 / 4 by norm_num)
  rw [zero_evolution le_rfl, hhalf, hquarter]
  refine ⟨fun y ↦ EReal.coe_le_coe_iff.mpr (by norm_num), ?_, ?_, by simp, ?_, ?_, ?_⟩
  · rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change hopfLaxKernel (1 / 2) (hopfLaxCos (dist (0 : ℝ) 0)) (0 : EReal) = _
    rw [hhalf, dist_self, hopfLaxCos_zero]
    simpa [zeroInput] using hopfLaxKernel_one_regular (t := 1 / 2) (v := 0) (by norm_num) (by norm_num)
  · norm_num [zeroInput]
  · simpa [ConeCoordinates.project] using
      (show Sec2.IsGeodesicBetween (fun _ : ℝ ↦ apex) (apex : PhysicalCone ℝ) apex from
        ⟨Sec2.isGeodesic_const _, rfl, rfl⟩)
  · simp [ConeCoordinates.project]
  · intro h
    rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num : (0:ℝ) < 1/2 - 1/4)] at h
    change hopfLaxKernel _ (hopfLaxCos (dist (0 : ℝ) (Real.pi / 2))) (0 : EReal) =
      forwardHopfLax _ zeroInput 0 at h
    rw [hquarter', hopfLaxCos_of_far (by simp [Real.dist_eq, abs_of_pos Real.pi_div_two_pos])] at h
    have hreg := hopfLaxKernel_regular (t := 1 / 2 - 1 / 4) (k := 0) (v := 0) (by norm_num)
    have he := hreg.symm.trans h
    norm_num [zeroInput] at he

end EVIPaper.HopfLaxChecks

#print axioms EVIPaper.HopfLaxChecks.oneWell_two_steps

#print axioms EVIPaper.HopfLaxChecks.product_at_saturated_target
#print axioms EVIPaper.HopfLaxChecks.double_apex_base_coordinate
#print axioms EVIPaper.HopfLaxChecks.zero_target_apex_example
