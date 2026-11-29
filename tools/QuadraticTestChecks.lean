/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.QuadraticCenterTest
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! codex. Concrete full-plane tests for Appendix B, Proposition B.5. The zero matrix
with exponential factor two yields a positive-cost pure reaction on a disk. -/

open EVIPaper EVIPaper.QuadraticTest EVIPaper.CalibratedGraph MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace QuadraticTestChecks

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev FullPlane := (univ : Set Plane)

local instance : CompleteSpace FullPlane := isClosed_univ.completeSpace_coe

noncomputable def reactionParameter : ℝ := -Real.log 2 / 2

theorem reaction_scale (v : Plane) :
    scale 0 reactionParameter v = 2 := by
  have h : -2 * (-Real.log 2 / 2) = Real.log 2 := by ring
  simp [scale, reactionParameter, h, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem reaction_transport (s : ℝ) (x : Plane) :
    transport 0 reactionParameter s x = id := by
  funext y
  simp [transport]

theorem reaction_jacobian (s : ℝ) (x y : Plane) :
    jacobian 0 reactionParameter s x y = 1 := by
  simp [jacobian, reaction_transport]
  exact LinearMap.det_id

theorem reaction_growth (s : ℝ) (v : Plane) :
    growthSq 0 reactionParameter s v = (2 - s) ^ 2 := by
  simp only [growthSq, horizontal, reaction_scale, zero_apply, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  ring

/-- At all times the inverse-image density is the constant squared growth on the disk and zero
on its complement, including the correct boundary value on the closed disk. -/
theorem reaction_density (s r : ℝ) :
    imageDensity (closedBall (0 : Plane) r) (transport 0 reactionParameter s 0)
      (fun y ↦ growthSq 0 reactionParameter s (y - 0) / jacobian 0 reactionParameter s 0 y) =
      (closedBall 0 r).indicator (fun _ : Plane ↦ (2 - s) ^ 2) := by
  classical
  rw [reaction_transport]
  funext y
  by_cases hy : y ∈ closedBall (0 : Plane) r
  · have h := imageDensity_apply (T := id) (g := fun v : Plane ↦
        growthSq 0 reactionParameter s (v-0) / jacobian 0 reactionParameter s 0 v)
      (injOn_id (s := closedBall (0 : Plane) r)) hy
    simpa [hy, reaction_growth, reaction_jacobian] using h
  · rw [imageDensity_of_notMem (by simpa using hy), indicator_of_notMem hy]

theorem reaction_ambient_measure (s r : ℝ) :
    weightedImage volume (closedBall (0 : Plane) r) (transport 0 reactionParameter s 0)
      (fun y ↦ growthSq 0 reactionParameter s (y - 0)) =
      ENNReal.ofReal ((2 - s) ^ 2) • (volume.restrict (closedBall 0 r)) := by
  simp [weightedImage, reaction_transport, reaction_growth, withDensity_const]

theorem reaction_center_band {s : ℝ} (hs : s ∈ Icc 0 1) :
    growthSq (0 : Plane →L[ℝ] Plane) reactionParameter s 0 / jacobian 0 reactionParameter s (0 : Plane) 0 ∈
      Ioo (1 / 2 : ℝ) 5 := by
  rw [reaction_growth, reaction_jacobian, div_one]
  have h₁ : 1 ≤ 2 - s := by linarith [hs.2]
  have h₂ : 2 - s ≤ 2 := by linarith [hs.1]
  constructor
  · linarith [pow_le_pow_left₀ zero_le_one h₁ 2]
  · linarith [pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ 2]

noncomputable def diskArea (r : ℝ) : ℝ := (volume (closedBall (0 : Plane) r)).toReal

theorem diskArea_pos {r : ℝ} (hr : 0 < r) : 0 < diskArea r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Plane) hr).ne' measure_closedBall_lt_top.ne

theorem diskArea_eq {r : ℝ} (hr : 0 ≤ r) : diskArea r = r ^ 2 * Real.pi := by
  rw [diskArea, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

noncomputable def diskMeasure (r : ℝ) : Measure FullPlane :=
  (volume.restrict (closedBall (0 : Plane) r)).comap (Subtype.val : FullPlane → Plane)

noncomputable def reactionMeasure (r s : ℝ) : HKMeasure FullPlane :=
  graphMeasure volume univ 0 reactionParameter 1 s (0 : Plane) r

theorem reactionMeasure_eq (r s : ℝ) : (reactionMeasure r s).toFiniteMeasure.toMeasure =
    ENNReal.ofReal ((2 - s) ^ 2) • diskMeasure r := by
  change (weightedImage volume (closedBall (0 : Plane) r) (transport 0 reactionParameter s 0)
    (fun y ↦ 1 * growthSq 0 reactionParameter s (y - 0))).comap Subtype.val = _
  simp only [one_mul, reaction_ambient_measure, Measure.comap_smul]
  rfl

/-- The three actual finite measures on the original full-plane subtype have squared radial
weights four, nine quarters, and one. -/
theorem reaction_three_measures (r : ℝ) :
    (reactionMeasure r 0).toFiniteMeasure.toMeasure = (4 : ℝ≥0∞) • diskMeasure r ∧
    (reactionMeasure r (1 / 2)).toFiniteMeasure.toMeasure = (9 / 4 : ℝ≥0∞) • diskMeasure r ∧
    (reactionMeasure r 1).toFiniteMeasure.toMeasure = diskMeasure r := by
  rw [reactionMeasure_eq, reactionMeasure_eq, reactionMeasure_eq]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- A negative scalar matrix expands at the initial time as stated in the proposition. -/
theorem expanding_center_derivative :
    let I := ContinuousLinearMap.id ℝ Plane
    let M := (-(1 / 4 : ℝ)) • I
    ‖M‖ ≤ 1 / 4 ∧
      fderiv ℝ (transport M 0 0 0) 0 = (5 / 4 : ℝ) • I := by
  intro I M
  constructor
  · simp [M, I, norm_smul]
  · rw [(hasFDerivAt_transport_center M 0 (by simp : (0 : ℝ) ∈ Icc 0 1) 0).fderiv,
      fraction_start, one_smul]
    change I - (-(1 / 4 : ℝ)) • I = (5 / 4 : ℝ) • I
    calc
      _ = ((1 : ℝ) - -(1 / 4)) • I := by
        simpa only [one_smul] using (sub_smul (1 : ℝ) (-(1 / 4 : ℝ)) I).symm
      _ = _ := by norm_num

noncomputable def massEnergy (z : HKMeasure FullPlane) : EReal :=
  ((z.toFiniteMeasure.toMeasure univ).toReal : EReal)

private theorem mass_density_continuous :
    ContinuousOn (fun u : ℝ ↦ (u : EReal).toReal) (Ioo (1 / 2) 5) := by
  simp only [EReal.toReal_coe]
  exact continuous_id.continuousOn

private theorem massEnergy_agrees :
    AgreesOnInteriorDensities volume (univ : Set Plane) (Ioo (1 / 2) 5)
      (fun u ↦ (u : EReal)) massEnergy := by
  intro z ρ _ _ mρ hρ _ _ _ _ _ _ hz
  rw [massEnergy, hz, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [EReal.toReal_coe]
  exact congrArg ((↑) : ℝ → EReal)
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ) mρ.aestronglyMeasurable).symm

private theorem graphWithReservoir_zero_one (r s : ℝ) :
    graphWithReservoir volume FullPlane 0 reactionParameter 1 0 r 0 1 s = reactionMeasure r s := by
  simp [graphWithReservoir, reactionMeasure]

/-- Every positive optimal ray in this test stays at its terminal base and starts at twice
its terminal radius. The zero reservoir permits only this possibility and the double apex. -/
def reactionPair (r : ℝ) (z : PhysicalCone FullPlane × PhysicalCone FullPlane) : Prop :=
  let o : FullPlane := ⟨0, mem_univ _⟩
  (PhysicalCone.radius z.1 = 0 ∧ PhysicalCone.radius z.2 = 0) ∨
    (0 < PhysicalCone.radius z.2 ∧
      (PhysicalCone.baseWithDefault o z.2).val ∈ closedBall 0 r ∧
      PhysicalCone.baseWithDefault o z.1 = PhysicalCone.baseWithDefault o z.2 ∧
      PhysicalCone.radius z.1 = 2 * PhysicalCone.radius z.2)

private theorem abs_graph_pair (r : ℝ) (z : PhysicalCone FullPlane × PhysicalCone FullPlane)
    (h : CalibratedGraphPair (⟨0, mem_univ _⟩ : FullPlane) ∅
      (Subtype.val ⁻¹' closedBall (0 : Plane) r) (graphEndpointMap FullPlane 0 reactionParameter 0 r)
      (fun y : FullPlane ↦ (√(growthSq 0 reactionParameter 0 ((y : Plane) - 0))).toNNReal) z) :
    reactionPair r z := by
  have ht (y : FullPlane) : graphEndpointMap FullPlane 0 reactionParameter 0 r y = y := by
    apply Subtype.ext
    simp [graphEndpointMap, subtypeMap, reaction_transport]
  rcases h with h | ⟨_, _, hempty⟩ | ⟨_, hs, hk, ht', hr⟩
  · exact Or.inl h
  · exact hempty.elim
  · exact Or.inr ⟨hs, hk, ht'.trans (ht _), by norm_num [reaction_scale] at hr; exact hr⟩

private theorem reaction_center_det (s : ℝ) (hs : s ∈ sampleTimes) :
    (ContinuousLinearMap.id ℝ Plane - fraction (0 : Plane →L[ℝ] Plane) reactionParameter s 0 •
      (0 : Plane →L[ℝ] Plane)).det = 1 :=
  (jacobian_center 0 reactionParameter (sampleTimes_mem_unit hs) (0 : Plane)).symm.trans
    (reaction_jacobian s 0 0)

private theorem reaction_exp : Real.exp (-2 * reactionParameter) = 2 := by
  simpa only [scale_center] using reaction_scale (0 : Plane)

private theorem reaction_test_band (s : ℝ) (hs : s ∈ sampleTimes) :
    (1 : ℝ) * ((1 - s) * Real.exp (-2 * reactionParameter) + s) ^ 2 /
    (ContinuousLinearMap.id ℝ Plane - fraction (0 : Plane →L[ℝ] Plane) reactionParameter s 0 •
      (0 : Plane →L[ℝ] Plane)).det ∈
    Ioo (1 / 2) 5 := by
  rw [reaction_center_det s hs, reaction_exp, div_one, one_mul, show (1 - s) * 2 + s = 2 - s by ring]
  simpa only [reaction_growth, reaction_jacobian, div_one] using reaction_center_band (sampleTimes_mem_unit hs)

/-- The master proposition specializes to a positive exact squared distance on an arbitrarily
small disk, the affine radial midpoint mass, and the full endpoint and energy classification. -/
theorem fullPlane_nc_engine :
    ∃ r₀, 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀,
      (∀ s ∈ sampleTimes, massEnergy (reactionMeasure r s) = (((2 - s) ^ 2 * diskArea r : ℝ) : EReal)) ∧
      hkDistance (reactionMeasure r 0) (reactionMeasure r 1) ^ 2 = r ^ 2 * Real.pi ∧
      0 < hkDistance (reactionMeasure r 0) (reactionMeasure r 1) ∧
      (∀ q, AdmissiblePlan (reactionMeasure r 0) (reactionMeasure r 1) q →
        conePlanCost q = hkCostInf (reactionMeasure r 0) (reactionMeasure r 1) →
        ∀ᵐ z ∂q.toMeasure, reactionPair r z) ∧
      (∀ γ : ℝ → HKMeasure FullPlane, Sec2.IsGeodesicBetween γ (reactionMeasure r 0)
        (reactionMeasure r 1) → (γ (1 / 2)).toFiniteMeasure.toMeasure = (9 / 4 : ℝ≥0∞) • diskMeasure r) := by
  have hsym : (0 : Plane →L[ℝ] Plane).toLinearMap.IsSymmetric := by
    intro x y
    simp
  obtain ⟨r₀, _, h₀, _, _, _, hall⟩ := nc_engine volume (Ω := FullPlane) isClosed_univ
    (0 : Plane) (1 / 4) (by norm_num) (by linarith [Real.pi_gt_three]) (by simp)
    0 hsym (by norm_num) reactionParameter 1 (1 / 2) 5 (by norm_num) (by norm_num)
    (fun s hs ↦ (reaction_center_det s hs).symm ▸ zero_lt_one) reaction_test_band
  refine ⟨r₀, h₀, fun r hr ↦ ?_⟩
  obtain ⟨_, hslice, hgraph⟩ := hall r hr
  let o : FullPlane := ⟨0, mem_univ _⟩
  obtain ⟨_, _, hc, hpair, _, hmid⟩ := hgraph o 0 1 ∅ MeasurableSet.empty (by simp) (by simp)
  simp only [graphWithReservoir_zero_one] at hc hpair hmid
  have harea : hkDistance (reactionMeasure r 0) (reactionMeasure r 1) ^ 2 = diskArea r := by
    simpa [reaction_scale, diskArea, measureReal_def, show (2 : ℝ) - 1 = 1 by norm_num] using hc
  refine ⟨?_, harea.trans (diskArea_eq hr.1.le), ?_, ?_, ?_⟩
  · intro s hs
    have hh := (hslice s hs).energy (fun u ↦ (u : EReal)) massEnergy (by simp)
      (by simp) mass_density_continuous.domRestrict.measurable
      (locallyBoundedOn_of_continuousOn mass_density_continuous) massEnergy_agrees
    have he := hh.2.2.2.2
    simp only [EReal.toReal_coe, densityRatio, reaction_growth, reaction_jacobian, div_one,
      one_mul, mul_one, setIntegral_const, smul_eq_mul] at he
    exact he.trans (congrArg ((↑) : ℝ → EReal) (mul_comm (diskArea r) _))
  · exact (hkDistance_nonneg _ _).lt_of_ne' fun h ↦
      (diskArea_pos hr.1).ne' (by rw [← harea, h]; norm_num)
  · intro q hq hopt
    exact (hpair q hq hopt).mono fun z hz ↦ abs_graph_pair r z hz
  · intro γ hγ
    rw [hmid γ hγ]
    exact (reaction_three_measures r).2.1

/-- codex. For a pure reaction with endpoint densities four and one, the midpoint
density is 9/4. The center excess for the mass energy is (2 − λ)/8. -/
theorem mass_energy_not_weakly_above_two {lam : ℝ} (hlam : 2 < lam) :
    ¬ Sec2.WeaklyGeodesicallyConvex massEnergy lam := by
  apply nc_center_contradiction volume (Ω := FullPlane) isClosed_univ (0 : Plane)
    (rStar := 1 / 4) (by norm_num) (by linarith [Real.pi_gt_three]) (by simp)
    0 (by intro x y; simp) (by norm_num) reactionParameter 1 lam zero_lt_one
    (Ioo (1 / 2) 5) isOpen_Ioo (fun _ hu ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hu.1.le)
    (fun s hs ↦ (reaction_center_det s hs).symm ▸ zero_lt_one) reaction_test_band
    (fun u ↦ (u : EReal)) massEnergy (by simp) (by simp) mass_density_continuous massEnergy_agrees
  dsimp only
  simp only [centerEnergyTerm, EReal.toReal_coe, reaction_exp,
    reaction_center_det 0 (by simp [sampleTimes]),
    reaction_center_det (1 / 2) (by simp [sampleTimes])]
  linarith

#print axioms QuadraticTestChecks.fullPlane_nc_engine
#print axioms QuadraticTestChecks.reaction_three_measures
#print axioms QuadraticTestChecks.expanding_center_derivative
#print axioms QuadraticTestChecks.mass_energy_not_weakly_above_two

end QuadraticTestChecks
