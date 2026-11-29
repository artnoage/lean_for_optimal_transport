module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticTestMeasures
public import EVIPaper.Found.G.Convexity
import Mathlib.Tactic

/-! codex. The local integral test shared by Appendices C and D, and the
weak HK midpoint contradiction of Lemma C.2 (antigravity §146.5). -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- Strict negativity at the center persists after integration on all sufficiently small
closed balls. Integrability is required only on the ball being tested. -/
theorem exists_small_closedBall_integral_neg {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    [m.IsOpenPosMeasure] {x : X} {f : X → ℝ} {r₀ : ℝ}
    (hf : ContinuousAt f x) (hneg : f x < 0) (hr₀ : 0 < r₀) :
    ∃ r₁ ∈ Ioc 0 r₀, ∀ r ∈ Ioc 0 r₁, IntegrableOn f (closedBall x r) m →
      (∫ y in closedBall x r, f y ∂m) < 0 := by
  have hnear : ∀ᶠ y in 𝓝 x, f y < f x / 2 :=
    hf.eventually_lt continuousAt_const (by linarith)
  obtain ⟨R, hR, hbound⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min r₀ (R / 2), ⟨lt_min hr₀ (by linarith), min_le_left _ _⟩, ?_⟩
  intro r hr hint
  have hrR : r < R := lt_of_le_of_lt (hr.2.trans (min_le_right ..)) (by linarith)
  have hfin := (isCompact_closedBall x r).measure_lt_top (μ := m)
  have hle := setIntegral_mono_on hint (g := fun _ ↦ f x / 2)
    (integrableOn_const hfin.ne) measurableSet_closedBall
    (fun y hy ↦ (hbound (closedBall_subset_ball hrR hy)).le)
  rw [setIntegral_const, smul_eq_mul] at hle
  exact hle.trans_lt (mul_neg_of_pos_of_neg
    (ENNReal.toReal_pos (measure_closedBall_pos m x hr.1).ne' hfin.ne) (by linarith))

/-- A nonempty interior contains a ball small enough for the calibrated tests. -/
theorem exists_center_test_ball {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hi : (interior Ω).Nonempty) :
    ∃ x : X, ∃ r : ℝ, 0 < r ∧ 9 * r < 2 * Real.pi ∧ ball x (2 * r) ⊆ interior Ω := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨R, hR, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  refine ⟨x, min (R / 2) (Real.pi / 9), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · linarith [min_le_right (R / 2) (Real.pi / 9), Real.pi_pos]
  · exact (ball_subset_ball (by linarith [min_le_left (R / 2) (Real.pi / 9)])).trans hB

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The density energy multiplied by the Jacobian at the center of a test ball. -/
noncomputable def centerEnergyTerm (e : ℝ → ℝ) (M : V →L[ℝ] V) (α c s : ℝ) : ℝ :=
  let J := (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det
  e (c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 / J) * J

@[simp] theorem centerEnergyTerm_one (e : ℝ → ℝ) (M : V →L[ℝ] V) (α c : ℝ) :
    centerEnergyTerm e M α c 1 = e c := by
  have hid : (ContinuousLinearMap.id ℝ V).det = 1 := LinearMap.det_id
  simp [centerEnergyTerm, fraction, hid]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Lemma C.2. A strictly negative center excess contradicts weak geodesic
`λ`-convexity on actual finite HK measures. The density need only be finite and
continuous on the open band. The proof takes zero reservoir and unit amplitude. -/
theorem nc_center_contradiction (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (x : V) {rStar : ℝ} (hrStar : 0 < rStar)
    (hrπ : 9 * rStar < 2 * Real.pi) (hinside : ball x (2 * rStar) ⊆ interior Ω)
    (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c lam : ℝ) (hc : 0 < c) (band : Set ℝ) (hopen : IsOpen band) (hpos : band ⊆ Ici 0)
    (hdet : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hband : ∀ s ∈ sampleTimes, c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ band)
    (E : ℝ → EReal) (Φ : HKMeasure Ω → EReal) (hzero : E 0 = 0)
    (hfinite : ∀ u ∈ band, ((E u).toReal : EReal) = E u)
    (hcont : ContinuousOn (fun u ↦ (E u).toReal) band)
    (hagrees : CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ)
    (hneg : let e := fun u ↦ (E u).toReal
      (1 / 2 : ℝ) * centerEnergyTerm e M α c 0 + (1 / 2 : ℝ) * e c -
        centerEnergyTerm e M α c (1 / 2) - lam / 8 * c * (Real.exp (-2 * α) - 1) ^ 2 < 0) :
    letI := hΩ.completeSpace_coe
    ¬ Sec2.WeaklyGeodesicallyConvex Φ lam := by
  classical
  let _ := hΩ.completeSpace_coe
  obtain ⟨r₀, R, hr₀, h₀R, _, chart, engine⟩ :=
    nc_engine_openBand m hΩ x rStar hrStar hrπ hinside M hsymm hM α c hc band hopen hpos
      hdet hband
  let e (u : ℝ) := (E u).toReal
  let f (s : ℝ) (y : V) := e (densityRatio M α c s x y) * jacobian M α s x y
  let cost (y : V) := (scale M α (y - x) - 1) ^ 2 +
    scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2
  let F (y : V) := (1 / 2 : ℝ) * f 0 y + (1 / 2 : ℝ) * f 1 y -
    f (1 / 2) y - (lam / 8 * c) * cost y
  have hs₀ : (0 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hs₁ : (1 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hsₘ : (1 / 2 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hcost : Continuous cost := by
    have hscale := (contDiff_scale M α).continuous.comp (continuous_id.sub (continuous_const (y := x)))
    exact ((hscale.sub continuous_const).pow 2).add ((hscale.pow 2).mul
      ((M.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2))
  have hf (s : ℝ) (hs : s ∈ sampleTimes) : ContinuousAt (f s) x := by
    obtain ⟨hJ, hu⟩ := chart.positive_band s hs x (mem_ball_self (hr₀.trans h₀R))
    have hJcont := (continuous_jacobian M α (sampleTimes_mem_unit hs) x).continuousAt (x := x)
    have hucont : ContinuousAt (densityRatio M α c s x) x :=
      (continuousAt_const.mul ((continuous_growthSq M α s).comp
        (continuous_id.sub continuous_const)).continuousAt).div hJcont hJ.ne'
    exact ((hcont.continuousAt (hopen.mem_nhds hu)).comp hucont).mul hJcont
  have hfcenter (s : ℝ) (hs : s ∈ sampleTimes) : f s x = centerEnergyTerm e M α c s := by
    simp only [f, densityRatio, sub_self, growthSq_center,
      jacobian_center M α (sampleTimes_mem_unit hs) x, centerEnergyTerm]
  have hF : ContinuousAt F x :=
    (((continuousAt_const.mul (hf 0 hs₀)).add (continuousAt_const.mul (hf 1 hs₁))).sub
      (hf (1 / 2) hsₘ)).sub (continuousAt_const.mul hcost.continuousAt)
  have hFx : F x < 0 := by
    dsimp only [F]
    rw [hfcenter 0 hs₀, hfcenter 1 hs₁, hfcenter (1 / 2) hsₘ, centerEnergyTerm_one]
    simpa [cost, e] using hneg
  obtain ⟨r, hr, hsmall⟩ := exists_small_closedBall_integral_neg m hF hFx hr₀
  obtain ⟨_, slices, graphs⟩ := engine r hr
  let o : Ω := ⟨x, interior_subset (hinside (mem_ball_self (by linarith)))⟩
  have hg := (graphs o 0 1 ∅ MeasurableSet.empty (by simp) (by simp)).1
  let Γ (s : ℝ) := graphMeasure m Ω M α c s x r
  have hΓ (s : ℝ) : graphWithReservoir m Ω M α c x r 0 1 s = Γ s := by
    simp [graphWithReservoir, Γ]
  have hdist : dist (Γ 0) (Γ 1) ^ 2 = c * ∫ y in closedBall x r, cost y ∂m := by
    rw [HKMeasure.dist_eq_hkDistance]
    simpa only [hΓ, NNReal.coe_one, one_mul, cost] using hg.2.2.1
  have hmid : ∀ γ : ℝ → HKMeasure Ω, Sec2.IsGeodesicBetween γ (Γ 0) (Γ 1) →
      γ (1 / 2) = Γ (1 / 2) := by
    simpa only [hΓ] using hg.2.2.2.2.2
  have henergy (s : ℝ) (hs : s ∈ sampleTimes) :
      IntegrableOn (f s) (closedBall x r) m ∧
        Φ (Γ s) = ((∫ y in closedBall x r, f s y ∂m : ℝ) : EReal) := by
    have he := (slices s hs).energy E Φ hzero hfinite hcont.domRestrict.measurable
      (CalibratedGraph.locallyBoundedOn_of_continuousOn hcont) hagrees
    exact ⟨he.2.2.1, he.2.2.2.2⟩
  obtain ⟨hi₀, he₀⟩ := henergy 0 hs₀
  obtain ⟨hi₁, he₁⟩ := henergy 1 hs₁
  obtain ⟨hiₘ, heₘ⟩ := henergy (1 / 2) hsₘ
  have hiCost := hcost.continuousOn.integrableOn_compact (μ := m) (isCompact_closedBall x r)
  have hi := (hi₀.const_mul (1 / 2 : ℝ)).add (hi₁.const_mul (1 / 2 : ℝ))
  have hI := hsmall r ⟨hr.1, le_rfl⟩ (((hi.sub hiₘ).sub (hiCost.const_mul (lam / 8 * c))) :
    IntegrableOn F (closedBall x r) m)
  dsimp only [F] at hI
  rw [integral_sub (f := fun y ↦ 1 / 2 * f 0 y + 1 / 2 * f 1 y - f (1 / 2) y)
      (g := fun y ↦ lam / 8 * c * cost y) (hi.sub hiₘ) (hiCost.const_mul _),
    integral_sub (f := fun y ↦ 1 / 2 * f 0 y + 1 / 2 * f 1 y) (g := f (1 / 2)) hi hiₘ,
    integral_add (f := fun y ↦ 1 / 2 * f 0 y) (g := fun y ↦ 1 / 2 * f 1 y)
      (hi₀.const_mul _) (hi₁.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hI
  intro hw
  have h₀ : Γ 0 ∈ Sec2.dom Φ := Sec2.mem_dom.mpr (he₀ ▸ EReal.coe_lt_top _)
  have h₁ : Γ 1 ∈ Sec2.dom Φ := Sec2.mem_dom.mpr (he₁ ▸ EReal.coe_lt_top _)
  obtain ⟨γ, hγ, hconv⟩ := hw (Γ 0) h₀ (Γ 1) h₁
  have hchord := hconv.endpointInequality (hγ.2.1 ▸ h₀) (hγ.2.2 ▸ h₁) (1 / 2)
    (by constructor <;> norm_num)
  rw [hmid γ hγ, hγ.2.1, hγ.2.2, he₀, he₁, heₘ, EReal.toReal_coe, EReal.toReal_coe,
    EReal.coe_le_coe_iff, hdist] at hchord
  linarith

end EVIPaper.QuadraticTest
