module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticTestMeasures
import Mathlib.Tactic

/-! codex. The short-separation extension of Appendix B, using antigravity’s strict factor estimate. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Set Filter Metric Real Topology
open scoped ENNReal NNReal

theorem cross_block_strict_calibration {L0 α : ℝ}
    (hL0_pos : 0 < L0) (hL0_le : L0 ≤ Real.pi / 2)
    (hα : Real.cos L0 < Real.exp (-|α|)) :
    ∃ r0 > 0, ∀ r q m : ℝ, 0 ≤ r → r ≤ r0 → |q| ≤ (1 / 4 : ℝ) * r ^ 2 →
      0 ≤ m → m ≤ (1 / 4 : ℝ) * r →
      Real.cos L0 < √(Real.exp (2 * α + q) / (1 + m ^ 2)) ∧
      Real.cos L0 < √(Real.exp (-2 * α - q)) := by
  have hcos_nn : 0 ≤ Real.cos L0 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hL0_le⟩
  have hcont : ContinuousAt (fun r : ℝ =>
      Real.exp (-|α| - r ^ 2 / 8) / √(1 + r ^ 2 / 16)) 0 := by
    have hden : √(1 + (0 : ℝ) ^ 2 / 16) ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have hval0 : Real.exp (-|α| - (0 : ℝ) ^ 2 / 8) / √(1 + (0 : ℝ) ^ 2 / 16) = Real.exp (-|α|) := by
    norm_num
  have hlt0 : Real.cos L0 < Real.exp (-|α| - (0 : ℝ) ^ 2 / 8) / √(1 + (0 : ℝ) ^ 2 / 16) := by
    rwa [hval0]
  have hnhds := (hcont.tendsto.eventually (Ioi_mem_nhds hlt0))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  intro r q m hr0 hrr0 hq hm0 hm
  have hr_ball : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]; linarith
  have hlow : Real.cos L0 < Real.exp (-|α| - r ^ 2 / 8) / √(1 + r ^ 2 / 16) := hδ hr_ball
  have hq_bounds := abs_le.mp hq
  have hα_bounds := abs_le.mp (le_refl |α|)
  have hm_sq : m ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  have h1m_pos : 0 < 1 + m ^ 2 := by positivity
  have h1r_pos : 0 < 1 + r ^ 2 / 16 := by positivity
  have h1 : Real.exp (-|α| - r ^ 2 / 8) / √(1 + r ^ 2 / 16) ≤
      √(Real.exp (2 * α + q) / (1 + m ^ 2)) := by
    rw [Real.sqrt_div (Real.exp_pos _).le]
    have hnum_eq : √(Real.exp (2 * α + q)) = Real.exp ((2 * α + q) / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      congr 1; ring
    rw [hnum_eq]
    have hnum_le : Real.exp (-|α| - r ^ 2 / 8) ≤ Real.exp ((2 * α + q) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hα_bounds.1, hq_bounds.1])
    have hden_le : √(1 + m ^ 2) ≤ √(1 + r ^ 2 / 16) := Real.sqrt_le_sqrt (by linarith)
    exact div_le_div₀ (Real.exp_pos _).le hnum_le (Real.sqrt_pos.mpr h1m_pos) hden_le
  have h2 : Real.exp (-|α| - r ^ 2 / 8) / √(1 + r ^ 2 / 16) ≤ √(Real.exp (-2 * α - q)) := by
    have hnum_eq : √(Real.exp (-2 * α - q)) = Real.exp ((-2 * α - q) / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
      congr 1; ring
    rw [hnum_eq]
    have hden_ge1 : 1 ≤ √(1 + r ^ 2 / 16) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
    have hdiv_le : Real.exp (-|α| - r ^ 2 / 8) / √(1 + r ^ 2 / 16) ≤ Real.exp (-|α| - r ^ 2 / 8) :=
      div_le_self (Real.exp_pos _).le hden_ge1
    have hexp_le : Real.exp (-|α| - r ^ 2 / 8) ≤ Real.exp ((-2 * α - q) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hα_bounds.2, hq_bounds.2])
    exact hdiv_le.trans hexp_le
  exact ⟨lt_of_lt_of_le hlow h1, lt_of_lt_of_le hlow h2⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem uniform_actual_factors {L₀ α : ℝ} (h₀ : 0 < L₀) (hπ : L₀ ≤ π/2)
    (hα : cos L₀ < exp (-|α|)) (x : V) :
    ∃ R > 0, ∀ (M : V →L[ℝ] V), ‖M‖ ≤ 1/4 → ∀ y ∈ closedBall x R,
      cos L₀ < √(cos (dist (transport M α 0 x y) y) ^ 2 / scale M α (y-x)) ∧
      cos L₀ < √(scale M α (y-x)) := by
  obtain ⟨R, hR, h⟩ := cross_block_strict_calibration h₀ hπ hα
  refine ⟨R, hR, fun M hM y hy ↦ ?_⟩
  let v := y-x
  have hn : ‖M v‖ ≤ 1/4 * ‖v‖ := (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hq : |inner ℝ (M v) v| ≤ 1/4 * ‖v‖ ^ 2 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (by ring))
  have hs := h ‖v‖ (inner ℝ (M v) v) ‖M v‖ (norm_nonneg _)
    (by simpa only [mem_closedBall, dist_eq_norm] using hy) hq (norm_nonneg _) hn
  have hc : cos (dist (transport M α 0 x y) y) ^ 2 = 1/(1+‖M v‖^2) := by
    rw [transport_start_distance, cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have he : scale M α (y-x) = exp (-2*α-inner ℝ (M v) v) := by
    unfold QuadraticTest.scale
    congr 1
    dsimp [v]
    ring
  rw [hc, he]
  refine ⟨?_, hs.2⟩
  convert hs.1 using 2
  rw [show -2 * α - inner ℝ (M v) v = -(2 * α + inner ℝ (M v) v) by ring, exp_neg]
  field_simp

/-- codex. A1 Proposition 2.2 for any open positive density band. The fixed radius
works for every finite reservoir carried in the second ball, and the explicit
quadratic midpoint realizes both half-distances on the closed subdomain. -/
theorem nc_engine_short_separation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsClosed Ω) (x y : E) (rStar : ℝ) (hrStar : 0 < rStar)
    (hrπ : 9 * rStar < 2 * π) (hinside : ball x (2*rStar) ⊆ interior Ω)
    (hsep : 4 * rStar ≤ dist x y)
    (M : E →L[ℝ] E) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1/4)
    (α c : ℝ) (hc : 0 < c) (band : Set ℝ) (hopen : IsOpen band) (hpos : band ⊆ Ici 0)
    (hα : cos (min (dist x y - 3*rStar) (π/2)) < exp (-|α|))
    (hdet : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ E - fraction M α s 0 • M).det)
    (hband : ∀ s ∈ sampleTimes, c * ((1-s)*exp (-2*α)+s)^2 /
      (ContinuousLinearMap.id ℝ E - fraction M α s 0 • M).det ∈ band) :
    letI := hΩ.completeSpace_coe
    ∃ r₀ R : ℝ, 0 < r₀ ∧ r₀ < R ∧ R ≤ rStar ∧ ChartPropertiesOn M α c band x R rStar ∧
      ∀ r ∈ Ioc 0 r₀, closedBall x (3/2*r) ⊆ ball x (2*rStar) ∧
        (∀ s ∈ sampleTimes, SlicePropertiesOn m Ω M α c s x r band (graphMeasure m Ω M α c s x r)) ∧
        ∀ (o : Ω) (η : FiniteMeasure Ω) (ε : ℝ≥0) (U : Set Ω), MeasurableSet U →
          (∀ᵐ p ∂η.toMeasure, p ∈ U) → (∀ z ∈ U, (z : E) ∈ ball y rStar) →
          GraphConclusions m Ω M α c x r η ε U o ∧
          let Γ := graphWithReservoir m Ω M α c x r η ε
          ∀ z, (hkDistance (Γ 0) z = hkDistance (Γ 0) (Γ 1) / 2 ∧
            hkDistance z (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2) ↔ z = Γ (1/2) := by
  let _ := hΩ.completeSpace_coe
  let L := min (dist x y - 3*rStar) (π/2)
  have hp : 0 < L := lt_min (by linarith) pi_div_two_pos
  have hπ : L ≤ π/2 := min_le_right _ _
  obtain ⟨δ, hδ, cal⟩ := uniform_actual_factors hp hπ hα x
  obtain ⟨rB, R, hB, hBR, hR, charts, hall⟩ :=
    nc_engine_openBand m hΩ x rStar hrStar hrπ hinside M hsymm hM α c hc band hopen hpos hdet hband
  refine ⟨min rB δ, R, lt_min hB hδ, (min_le_left _ _).trans_lt hBR, hR, charts, ?_⟩
  intro r hr
  have hrB := hr.2.trans (min_le_left rB δ)
  obtain ⟨hout, slices, _⟩ := hall r ⟨hr.1, hrB⟩
  refine ⟨hout, slices, ?_⟩
  intro o η ε U mU hη hU
  have hK : closedBall x r ⊆ ball x R := closedBall_subset_ball (hrB.trans_lt hBR)
  have hKbig : closedBall x r ⊆ ball x (2*rStar) := hK.trans (ball_subset_ball (by linarith))
  have him (s : ℝ) (hs : s ∈ sampleTimes) : transport M α s x '' closedBall x r ⊆ ball x (2*rStar) :=
    (slices s hs).image_subset.trans hout
  have hmap (s : ℝ) (hs : s ∈ sampleTimes) : MapsTo (transport M α s x) (closedBall x r) Ω :=
    fun p h ↦ interior_subset (hinside (him s hs (mem_image_of_mem _ h)))
  have h₀ : (0 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hₘ : (1/2 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  obtain ⟨e, he, hs, _, _⟩ := charts.diffeomorph 0 h₀
  have inj : InjOn (transport M α 0 x) (closedBall x r) := he ▸ e.injOn.mono (hs.symm ▸ hK)
  have buffer (p : E) (hp : p ∈ ball x (2*rStar)) (z : Ω) (hz : z ∈ U) : L ≤ dist p (z : E) := by
    have hxy : dist x y ≤ dist x p + dist p (z : E) + dist (z : E) y :=
      (dist_triangle x z y).trans (add_le_add_left (dist_triangle x p z) _)
    have hpx := mem_ball.mp hp
    have hzy := mem_ball.mp (hU z hz)
    rw [dist_comm x p] at hxy
    exact (min_le_left _ _).trans (by linarith)
  have hrπ' : 9 * r < 2 * π := by linarith
  have hKΩ := hKbig.trans (hinside.trans interior_subset)
  have hG := graph_conclusions_of_short_separation m hΩ o M hsymm hM α c hc.le x r hrπ'
    hKΩ inj (hmap 0 h₀) (hmap (1/2) hₘ)
    η ε U mU hη hp hπ (fun p hp z hz ↦ buffer p (him _ h₀ hp) z hz)
    (fun p hp z hz ↦ buffer p (hKbig hp) z hz) (fun u hu ↦
      cal M hM u (closedBall_subset_closedBall (hr.2.trans (min_le_right rB δ)) hu))

  have hmid := GraphConclusions.midpoint_realized m hΩ o M hsymm hM α c hc.le x r hrπ' hKΩ
    inj (hmap 0 h₀) (hmap (1/2) hₘ) η ε U hG
  exact ⟨hG, fun z ↦ ⟨fun hz ↦ hG.2.2.2.2.1 z hz.1 hz.2, fun he ↦ he ▸ hmid⟩⟩

end EVIPaper.QuadraticTest
