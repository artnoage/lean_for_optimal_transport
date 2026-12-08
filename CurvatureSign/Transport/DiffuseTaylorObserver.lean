module

public import CurvatureSign.Transport.DiffuseTaylorCoordinates

/-!
# Planar-rectangle observer on the second cycle wedge

Uniformly distributing mass over `[ρ, (1 + η) ρ] × [η ρ, 2 η ρ]` in terminal
coordinates on wedge 2 gives a nonatomic Wasserstein law with constant positive
density on an isometrically embedded planar rectangle inside the terminal linear
region of the tetrahedral potential.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec3
open EVIPaper.PhysicalCone GraphCone GraphCone.TetrahedralCycle
open scoped NNReal unitInterval

variable (E : TaylorPotential)

/-- Small rectangle aspect parameter placing `[ρ, (1 + η) ρ] × [η ρ, 2 η ρ]`
strictly inside the terminal linear region of wedge 2. -/
noncomputable def diffuseEta : ℝ := min (1 / 4) (1 / (4 * E.book.C * sin E.book.β))

theorem diffuseEta_bounds :
    0 < diffuseEta E ∧ diffuseEta E ≤ 1 / 4 ∧
    2 * diffuseEta E * E.book.C * sin E.book.β ≤ 1 / 2 := by
  have hC : 0 < E.book.C := by linarith only [E.book.two_le_C]
  have hs : 0 < sin E.book.β := E.book.sin_pos
  have hden : 0 < 4 * E.book.C * sin E.book.β := by positivity
  refine ⟨lt_min (by norm_num) (div_pos one_pos hden), min_le_left _ _, ?_⟩
  have hm : diffuseEta E ≤ 1 / (4 * E.book.C * sin E.book.β) := min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_right hm hden.le
  rw [one_div_mul_cancel hden.ne'] at hmul
  linarith only [hmul]

/-- Tangential coordinate on `[ρ, (1 + η) ρ]`. -/
noncomputable def observerU (ρ : ℝ) (p : I × I) : ℝ := ρ * (1 + diffuseEta E * p.1)

/-- Inward normal coordinate on `[η ρ, 2 η ρ]`. -/
noncomputable def observerV (ρ : ℝ) (p : I × I) : ℝ := ρ * diffuseEta E * (1 + p.2)

/-- Particle position of the planar-rectangle observer in wedge 2. -/
noncomputable def observerPoint (ρ : ℝ) (p : I × I) : E.Cone :=
  terminalChart E false (observerU E ρ p, observerV E ρ p)

theorem observerUV_bounds {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    ρ ≤ observerU E ρ p ∧ observerU E ρ p ≤ (1 + diffuseEta E) * ρ ∧
    diffuseEta E * ρ ≤ observerV E ρ p ∧ observerV E ρ p ≤ 2 * diffuseEta E * ρ ∧
    observerV E ρ p < observerU E ρ p := by
  have hη := diffuseEta_bounds E
  have hu1 : ρ ≤ observerU E ρ p := by
    unfold observerU
    nlinarith only [mul_nonneg hη.1.le p.1.2.1, hρ]
  have hu2 : observerU E ρ p ≤ (1 + diffuseEta E) * ρ := by
    unfold observerU
    nlinarith only [mul_le_mul_of_nonneg_left p.1.2.2 hη.1.le, hρ]
  have hv1 : diffuseEta E * ρ ≤ observerV E ρ p := by
    unfold observerV
    nlinarith only [p.2.2.1, mul_pos hρ hη.1]
  have hv2 : observerV E ρ p ≤ 2 * diffuseEta E * ρ := by
    unfold observerV
    nlinarith only [p.2.2.2, mul_pos hρ hη.1]
  have hlt : observerV E ρ p < observerU E ρ p := by
    nlinarith only [hu1, hv2, hη.2.1, hρ]
  exact ⟨hu1, hu2, hv1, hv2, hlt⟩

theorem observerPoint_eq {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    observerPoint E ρ p = E.cycleChart false (E.book.terminalVector (observerU E ρ p) (observerV E ρ p)) := by
  have hb := observerUV_bounds E hρ p
  have hη := (diffuseEta_bounds E).1
  exact terminalChart_eq E false (hρ.le.trans hb.1) ((mul_pos hη hρ).le.trans hb.2.2.1)

theorem observerPoint_energy {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    E.energy (observerPoint E ρ p) = -observerU E ρ p := by
  have hb := observerUV_bounds E hρ p
  have hη := diffuseEta_bounds E
  let u := observerU E ρ p
  let v := observerV E ρ p
  have hu : 0 ≤ u := hρ.le.trans hb.1
  have hv : 0 ≤ v := (mul_pos hη.1 hρ).le.trans hb.2.2.1
  have hz : E.book.terminalVector u v ∈ closedSector E.book.β := E.book.terminal_mem hu hv
  have reduce : E.energy (observerPoint E ρ p) = E.book.energy (E.intoTheta (observerPoint E ρ p)) := by
    rw [observerPoint_eq E hρ p]
    exact E.energy_of_onCycle (E.cycleChart_mem _ _)
  rw [reduce, observerPoint_eq E hρ p, E.intoTheta_chart false hz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [E.book.energy_chart E.book.observerPage hz,
    ThetaBook.planarEnergy, ite_eq_left (by change (1 : ℕ) < 2; decide),
    (E.book.terminal_components u v).1]
  apply max_eq_right
  change E.book.C * (cos E.book.β * u + sin E.book.β * v) ≤ -u
  have hC : 0 ≤ E.book.C := by linarith only [E.book.two_le_C]
  have hsin : 0 ≤ sin E.book.β := E.book.sin_pos.le
  have hv_le : v ≤ 2 * diffuseEta E * u :=
    hb.2.2.2.1.trans (mul_le_mul_of_nonneg_left hb.1 (by linarith only [hη.1]))
  have hterm : E.book.C * sin E.book.β * v ≤ u / 2 := by
    calc E.book.C * sin E.book.β * v
        ≤ E.book.C * sin E.book.β * (2 * diffuseEta E * u) :=
          mul_le_mul_of_nonneg_left hv_le (mul_nonneg hC hsin)
      _ = (2 * diffuseEta E * E.book.C * sin E.book.β) * u := by ring
      _ ≤ (1 / 2) * u := mul_le_mul_of_nonneg_right hη.2.2 hu
      _ = u / 2 := by ring
  nlinarith only [E.book.C_cos, hterm, hu]

theorem observerPoint_measurable (ρ : ℝ) : Measurable (observerPoint E ρ) := by
  have hu : Continuous (observerU E ρ) := by unfold observerU; fun_prop
  have hv : Continuous (observerV E ρ) := by unfold observerV; fun_prop
  exact ((continuous_terminalChart E false).comp (hu.prodMk hv)).measurable

/-- The rectangle chart `(u, v) ↦ E.cycleChart false (terminalVector u v)` is an
exact Euclidean isometry on `[ρ, (1 + η) ρ] × [η ρ, 2 η ρ]`. -/
theorem observerPoint_dist_sq {ρ : ℝ} (hρ : 0 < ρ) (p q : I × I) :
    dist (observerPoint E ρ p) (observerPoint E ρ q) ^ 2 =
      (observerU E ρ p - observerU E ρ q) ^ 2 + (observerV E ρ p - observerV E ρ q) ^ 2 := by
  have hp := observerUV_bounds E hρ p
  have hq := observerUV_bounds E hρ q
  have hη := (diffuseEta_bounds E).1
  rw [observerPoint_eq E hρ p, observerPoint_eq E hρ q,
    dist_terminal_same E false (hρ.le.trans hp.1) ((mul_pos hη hρ).le.trans hp.2.2.1)
      (hρ.le.trans hq.1) ((mul_pos hη hρ).le.trans hq.2.2.1)]

theorem observerPoint_injective {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (observerPoint E ρ) := by
  intro p q eq
  have hd := observerPoint_dist_sq E hρ p q
  rw [eq, dist_self, zero_pow (by decide : 2 ≠ 0)] at hd
  have hη := (diffuseEta_bounds E).1
  have hu : observerU E ρ p = observerU E ρ q := by nlinarith only [hd, sq_nonneg (observerV E ρ p - observerV E ρ q)]
  have hv : observerV E ρ p = observerV E ρ q := by nlinarith only [hd, sq_nonneg (observerU E ρ p - observerU E ρ q)]
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := by
    unfold observerU at hu
    have h' : diffuseEta E * (p.1 : ℝ) = diffuseEta E * (q.1 : ℝ) := by
      have := mul_left_cancel₀ hρ.ne' hu
      linarith only [this]
    exact mul_left_cancel₀ hη.ne' h'
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := by
    unfold observerV at hv
    have := mul_left_cancel₀ (mul_pos hρ hη).ne' hv
    linarith only [this]
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem observerPoint_bound {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    dist (observerPoint E ρ p) apex ≤ 2 * ρ := by
  have hb := observerUV_bounds E hρ p
  have hη := diffuseEta_bounds E
  have hu : 0 ≤ observerU E ρ p := hρ.le.trans hb.1
  have hv : 0 ≤ observerV E ρ p := (mul_pos hη.1 hρ).le.trans hb.2.2.1
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  have hapex : E.cycleChart false (E.book.terminalVector 0 0) = apex := by
    rw [cycleChart_terminal_zero E false le_rfl]
    exact dist_eq_zero.mp (by rw [dist_apex_right, TaylorPotential.foot]; simp [rayPoint])
  rw [observerPoint_eq E hρ p, ← hapex,
    dist_terminal_same E false hu hv le_rfl le_rfl]
  have hu2 : observerU E ρ p ≤ 5 / 4 * ρ := by nlinarith only [hb.2.1, hη.2.1, hρ]
  have hv2 : observerV E ρ p ≤ ρ / 2 := by nlinarith only [hb.2.2.2.1, hη.2.1, hρ]
  nlinarith only [pow_le_pow_left₀ hu hu2 2, pow_le_pow_left₀ hv hv2 2, sq_nonneg ρ]

/-- The uniform planar-rectangle observer in wedge 2, at scale `ρ > 0`. -/
noncomputable def diffuseObserver {ρ : ℝ} (hρ : 0 < ρ) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw (observerPoint_measurable E ρ) apex (observerPoint_bound E hρ)

theorem diffuseObserver_dist_dirac {ρ : ℝ} (hρ : 0 < ρ) :
    dist (diffuseObserver E hρ) (Wasserstein.dirac 2 apex) ≤ 2 * ρ :=
  boundedParticleLaw_dist_dirac _ _ _ (observerPoint_bound E hρ)

theorem diffuseObserver_null_singletons {ρ : ℝ} (hρ : 0 < ρ) :
    NullSingletonClass (diffuseObserver E hρ).toProbabilityMeasure.toMeasure := by
  constructor
  intro y
  change (diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) {y} = 0
  rw [Measure.map_apply (observerPoint_measurable E ρ) (measurableSet_singleton y)]
  have hsub : (observerPoint E ρ ⁻¹' {y}).Subsingleton :=
    fun _ hx _ hy ↦ observerPoint_injective E hρ (hx.trans hy.symm)
  rcases hsub.eq_empty_or_singleton with h | ⟨q, hq⟩
  · simp [h]
  · rw [hq]
    have hprod : ({q} : Set (I × I)) = {q.1} ×ˢ {q.2} := by
      ext p; simp [Prod.ext_iff]
    change ((volume : Measure I).prod volume) {q} = 0
    rw [hprod, Measure.prod_prod, measure_singleton, zero_mul]

theorem diffuseObserver_mean {ρ : ℝ} (hρ : 0 < ρ) :
    meanPotential E.energy (diffuseObserver E hρ) =
      -∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure := by
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨_, H⟩ := mapped_meanPotential hK diffuseSquareLaw (observerPoint_measurable E ρ)
    (μ := diffuseObserver E hρ) rfl
  rw [← H, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun p ↦ observerPoint_energy E hρ p)

theorem diffuseObserver_mean_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    -((1 + diffuseEta E) * ρ) ≤ meanPotential E.energy (diffuseObserver E hρ) ∧
    meanPotential E.energy (diffuseObserver E hρ) ≤ -ρ := by
  rw [diffuseObserver_mean E hρ]
  have hint : Integrable (observerU E ρ) diffuseSquareLaw.toMeasure :=
    (show Continuous (observerU E ρ) by unfold observerU; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : ρ ≤ ∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure := by
    have := integral_mono (integrable_const ρ) hint (fun p ↦ (observerUV_bounds E hρ p).1)
    simpa only [integral_const, probReal_univ, one_smul] using this
  have hhi : ∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure ≤ (1 + diffuseEta E) * ρ := by
    have := integral_mono hint (integrable_const ((1 + diffuseEta E) * ρ))
      (fun p ↦ (observerUV_bounds E hρ p).2.1)
    simpa only [integral_const, probReal_univ, one_smul] using this
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

end CurvatureSign.Transport
