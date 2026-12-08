module

public import CurvatureSign.Transport.DiffuseTaylorArrival

/-!
# Pure departure obstruction and common-observer failure for the diffuse Taylor energy

Along the terminal ray, pushing the planar-rectangle observer's tangential coordinate
gives a nonatomic triple `(A₀, X₀, B₀)` with exact incoming step `A₀ → X₀`, equal mean
energy `m(X₀) = m(ν)`, straight midpoint geometry, and an exact lower bound on
`F_ν(B₀) - F_ν(X₀)` via barycenter cancellation. Combined with `DiffuseTaylorArrival`,
a single nonatomic observer in every ball around `δ_apex` defeats both pure arrival and
pure departure tests for all small physical step sizes `τ`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec3
open EVIPaper.PhysicalCone GraphCone GraphCone.TetrahedralCycle MetricFlows
open scoped NNReal unitInterval

variable (E : TaylorPotential)

/-- High-sector particle interpolating from the terminal ray (`c = 0`) to the
departure anchor (`c = 1`). -/
noncomputable def diffuseDepartureHighParticle (ρ s c : ℝ) (p : I × I) : E.Cone :=
  E.highPoint (⟨max 0 (observerU E ρ p - c * s), max 0 (c * s * E.n)⟩ : ℂ)

/-- Foot particle on the terminal ray driven by the observer's tangential coordinate. -/
noncomputable def diffuseDepartureFootParticle (ρ : ℝ) (p : I × I) : E.Cone :=
  E.foot (observerU E ρ p)

/-- Forward particle interpolating in wedge 1 from the foot (`c = 0`) to the
departure forward point (`c = 1`). -/
noncomputable def diffuseDepartureForwardParticle (ρ s c : ℝ) (p : I × I) : E.Cone :=
  terminalChart E true (observerU E ρ p + c * s, c * s * E.n)

private theorem highPoint_real_eq_foot {u : ℝ} (hu : 0 ≤ u) :
    E.highPoint (⟨u, 0⟩ : ℂ) = E.foot u := by
  have hz : (⟨u, 0⟩ : ℂ) = polar 0 u := by
    apply Complex.ext <;> simp [polar]
  rw [hz, TaylorPotential.highPoint,
    (E.G.linkEdge TaylorPotential.e23).chart_polar hu ⟨le_rfl, pi_pos.le⟩]
  let e : E.G.Edge := TaylorPotential.e23
  change rayPoint (E.G.site e 0) u = rayPoint E.pole u
  rw [E.G.site_zero e]
  rfl

private theorem departureHigh_mem {ρ s c : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hc : c ∈ Icc (0 : ℝ) 1) (hsmall : s * (1 + E.n) < ρ) (p : I × I) :
    let z : ℂ := ⟨observerU E ρ p - c * s, c * s * E.n⟩
    z.arg ∈ Icc 0 (π / 4) ∧ z ∈ closedSector E.l ∧
    diffuseDepartureHighParticle E ρ s c p = E.highPoint z := by
  have hb := observerUV_bounds E hρ p
  have hn : 0 < E.n := E.slope_pos 2
  have him : 0 ≤ c * s * E.n := mul_nonneg (mul_nonneg hc.1 hs) hn.le
  have hlt : c * s * E.n < observerU E ρ p - c * s := by
    have h1 : c * (s * (1 + E.n)) ≤ s * (1 + E.n) :=
      mul_le_of_le_one_left (mul_nonneg hs (by linarith only [hn])) hc.2
    linarith only [h1, hsmall, hb.1]
  have hre : 0 ≤ observerU E ρ p - c * s := him.trans hlt.le
  have harg : (⟨observerU E ρ p - c * s, c * s * E.n⟩ : ℂ).arg ∈ Icc 0 (π / 4) :=
    TaylorPotential.quarter_arg him hlt
  refine ⟨harg, E.quarter_mem harg, ?_⟩
  simp only [diffuseDepartureHighParticle, max_eq_right hre, max_eq_right him]

theorem diffuseDepartureHighParticle_dist {ρ s c₁ c₂ : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hc₁ : c₁ ∈ Icc (0 : ℝ) 1) (hc₂ : c₂ ∈ Icc (0 : ℝ) 1)
    (hsmall : s * (1 + E.n) < ρ) (p q : I × I) :
    dist (diffuseDepartureHighParticle E ρ s c₁ p) (diffuseDepartureHighParticle E ρ s c₂ q) ^ 2 =
      ((observerU E ρ p - observerU E ρ q) - (c₁ - c₂) * s) ^ 2 +
      ((c₁ - c₂) * s * E.n) ^ 2 := by
  have hp := departureHigh_mem E hρ hs hc₁ hsmall p
  have hq := departureHigh_mem E hρ hs hc₂ hsmall q
  rw [hp.2.2, hq.2.2, E.high_sq hp.2.1 hq.2.1]
  simp only
  ring

theorem diffuseDepartureHighParticle_continuous {ρ s c : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hc : c ∈ Icc (0 : ℝ) 1) (hsmall : s * (1 + E.n) < ρ) :
    Continuous (diffuseDepartureHighParticle E ρ s c) := by
  have hu : Continuous (observerU E ρ) := by unfold observerU; fun_prop
  rw [Metric.continuous_iff] at hu ⊢
  intro p ε hε
  obtain ⟨δ, hδ, H⟩ := hu p ε hε
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hd : dist (diffuseDepartureHighParticle E ρ s c q) (diffuseDepartureHighParticle E ρ s c p) =
      dist (observerU E ρ q) (observerU E ρ p) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [diffuseDepartureHighParticle_dist E hρ hs hc hc hsmall q p, Real.dist_eq, sq_abs]
    ring
  rw [hd]
  exact H q hq

theorem diffuseDepartureHighParticle_bound {ρ s c : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hc : c ∈ Icc (0 : ℝ) 1) (hsmall : s * (1 + E.n) < ρ) (p : I × I) :
    dist (diffuseDepartureHighParticle E ρ s c p) apex ≤ (1 + diffuseEta E) * ρ + c * s * E.speed := by
  have hp := departureHigh_mem E hρ hs hc hsmall p
  have hb := observerUV_bounds E hρ p
  have hfoot : diffuseDepartureHighParticle E ρ s 0 p = E.foot (observerU E ρ p) := by
    have h0 := departureHigh_mem E hρ hs ⟨le_rfl, zero_le_one⟩ hsmall p
    rw [h0.2.2]
    simpa only [zero_mul, sub_zero] using highPoint_real_eq_foot E (hρ.le.trans hb.1)
  have hd : dist (diffuseDepartureHighParticle E ρ s c p) (E.foot (observerU E ρ p)) = c * s * E.speed := by
    rw [← hfoot]
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_nonneg hc.1 hs) E.speed_pos.le)).mp
    rw [diffuseDepartureHighParticle_dist E hρ hs hc ⟨le_rfl, zero_le_one⟩ hsmall p p,
      mul_pow (c * s) E.speed, E.speed_sq]
    ring
  have hfr : dist (E.foot (observerU E ρ p)) apex = observerU E ρ p := by
    rw [dist_apex_right, TaylorPotential.foot, rayPoint, radius_scale (hρ.le.trans hb.1),
      radius_unitLift, mul_one]
  linarith only [dist_triangle (diffuseDepartureHighParticle E ρ s c p) (E.foot (observerU E ρ p)) apex,
    hd, hfr, hb.2.1]

theorem diffuseDepartureForwardParticle_eq {ρ s c : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (p : I × I) :
    diffuseDepartureForwardParticle E ρ s c p =
      E.cycleChart true (E.book.terminalVector (observerU E ρ p + c * s) (c * s * E.n)) := by
  have hb := observerUV_bounds E hρ p
  have hn : 0 ≤ E.n := (E.slope_pos 2).le
  exact terminalChart_eq E true (by linarith only [hb.1, hρ, mul_nonneg hc hs])
    (mul_nonneg (mul_nonneg hc hs) hn)

theorem diffuseDepartureForwardParticle_continuous (ρ s c : ℝ) :
    Continuous (diffuseDepartureForwardParticle E ρ s c) := by
  have hu : Continuous (fun p : I × I ↦ observerU E ρ p + c * s) := by unfold observerU; fun_prop
  exact (continuous_terminalChart E true).comp (hu.prodMk continuous_const)

theorem diffuseDepartureForwardParticle_dist {ρ s c₁ c₂ : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (p q : I × I) :
    dist (diffuseDepartureForwardParticle E ρ s c₁ p)
      (diffuseDepartureForwardParticle E ρ s c₂ q) ^ 2 =
      ((observerU E ρ p - observerU E ρ q) + (c₁ - c₂) * s) ^ 2 +
      ((c₁ - c₂) * s * E.n) ^ 2 := by
  have hp := observerUV_bounds E hρ p
  have hq := observerUV_bounds E hρ q
  have hn : 0 ≤ E.n := (E.slope_pos 2).le
  rw [diffuseDepartureForwardParticle_eq E hρ hs hc₁ p,
    diffuseDepartureForwardParticle_eq E hρ hs hc₂ q,
    dist_terminal_same E true (by linarith only [hp.1, hρ, mul_nonneg hc₁ hs])
      (mul_nonneg (mul_nonneg hc₁ hs) hn)
      (by linarith only [hq.1, hρ, mul_nonneg hc₂ hs])
      (mul_nonneg (mul_nonneg hc₂ hs) hn)]
  ring

theorem diffuseDepartureForwardParticle_bound {ρ s c : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (p : I × I) :
    dist (diffuseDepartureForwardParticle E ρ s c p) apex ≤ (1 + diffuseEta E) * ρ + c * s * E.speed := by
  have hb := observerUV_bounds E hρ p
  have h0 : diffuseDepartureForwardParticle E ρ s 0 p = E.foot (observerU E ρ p) := by
    rw [diffuseDepartureForwardParticle_eq E hρ hs le_rfl p, zero_mul, add_zero, zero_mul]
    exact cycleChart_terminal_zero E true (hρ.le.trans hb.1)
  have hd : dist (diffuseDepartureForwardParticle E ρ s c p) (E.foot (observerU E ρ p)) = c * s * E.speed := by
    rw [← h0]
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_nonneg hc hs) E.speed_pos.le)).mp
    rw [diffuseDepartureForwardParticle_dist E hρ hs hc le_rfl p p, mul_pow (c * s) E.speed, E.speed_sq]
    ring
  have hfr : dist (E.foot (observerU E ρ p)) apex = observerU E ρ p := by
    rw [dist_apex_right, TaylorPotential.foot, rayPoint, radius_scale (hρ.le.trans hb.1),
      radius_unitLift, mul_one]
  linarith only [dist_triangle (diffuseDepartureForwardParticle E ρ s c p) (E.foot (observerU E ρ p)) apex,
    hd, hfr, hb.2.1]

theorem diffuseDepartureFootParticle_eq {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    diffuseDepartureFootParticle E ρ p = diffuseDepartureForwardParticle E ρ 0 0 p := by
  have hb := observerUV_bounds E hρ p
  rw [diffuseDepartureForwardParticle_eq E hρ le_rfl le_rfl p, zero_mul, add_zero, zero_mul,
    cycleChart_terminal_zero E true (hρ.le.trans hb.1)]
  rfl

theorem diffuseDepartureFootParticle_bound {ρ : ℝ} (hρ : 0 < ρ) (p : I × I) :
    dist (diffuseDepartureFootParticle E ρ p) apex ≤ (1 + diffuseEta E) * ρ := by
  have hb := observerUV_bounds E hρ p
  rw [diffuseDepartureFootParticle, dist_apex_right, TaylorPotential.foot, rayPoint,
    radius_scale (hρ.le.trans hb.1), radius_unitLift, mul_one]
  exact hb.2.1

theorem diffuseDepartureFootParticle_measurable {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable (diffuseDepartureFootParticle E ρ) := by
  have heq : diffuseDepartureFootParticle E ρ = diffuseDepartureForwardParticle E ρ 0 0 :=
    funext fun p ↦ diffuseDepartureFootParticle_eq E hρ p
  rw [heq]
  exact (diffuseDepartureForwardParticle_continuous E ρ 0 0).measurable

/-- Departure anchor law `A₀` in the added sector. -/
noncomputable def diffuseDepartureAnchorLaw {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw
    (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
    apex (diffuseDepartureHighParticle_bound E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall)

/-- Departure foot law `X₀` on the terminal ray. -/
noncomputable def diffuseDepartureFootLaw {ρ : ℝ} (hρ : 0 < ρ) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw (diffuseDepartureFootParticle_measurable E hρ)
    apex (diffuseDepartureFootParticle_bound E hρ)

/-- Departure forward law `B₀` in wedge 1. -/
noncomputable def diffuseDepartureForwardLaw {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw
    (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable
    apex (diffuseDepartureForwardParticle_bound E hρ hs.le zero_le_one)

private theorem null_singletons_of_u_dist {ρ : ℝ} (hρ : 0 < ρ) {f : I × I → E.Cone}
    (hf : Measurable f)
    (hdist : ∀ p q, dist (f p) (f q) ^ 2 = (observerU E ρ p - observerU E ρ q) ^ 2) :
    NullSingletonClass (diffuseSquareLaw.map f).toMeasure := by
  constructor
  intro y
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf (measurableSet_singleton y)]
  let g (u : I) : E.Cone := f (u, 0)
  have hfg (p : I × I) : f p = g p.1 := by
    apply dist_eq_zero.mp
    have hd := hdist p (p.1, 0)
    have hu : observerU E ρ p = observerU E ρ (p.1, 0) := rfl
    rw [hu, sub_self, zero_pow (by decide : 2 ≠ 0)] at hd
    exact sq_eq_zero_iff.mp hd
  have hinj : Function.Injective g := by
    intro u v eq
    have hd := hdist (u, 0) (v, 0)
    change dist (g u) (g v) ^ 2 = _ at hd
    rw [eq, dist_self, zero_pow (by decide : 2 ≠ 0)] at hd
    have hu : observerU E ρ (u, 0) = observerU E ρ (v, 0) := sub_eq_zero.mp (sq_eq_zero_iff.mp hd.symm)
    unfold observerU at hu
    have h1 : diffuseEta E * (u : ℝ) = diffuseEta E * (v : ℝ) := by
      have := mul_left_cancel₀ hρ.ne' hu
      linarith only [this]
    exact Subtype.ext (mul_left_cancel₀ (diffuseEta_bounds E).1.ne' h1)
  have hsub : (g ⁻¹' {y}).Subsingleton := fun _ hx _ hy ↦ hinj (hx.trans hy.symm)
  have hpre : f ⁻¹' {y} = (g ⁻¹' {y}) ×ˢ univ := by
    ext p
    simp [hfg p]
  change ((volume : Measure I).prod volume) _ = 0
  rw [hpre, Measure.prod_prod, hsub.measure_zero, zero_mul]

theorem diffuseDeparture_null_singletons {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) :
    NullSingletonClass (diffuseDepartureAnchorLaw E hρ hs hsmall).toProbabilityMeasure.toMeasure ∧
    NullSingletonClass (diffuseDepartureFootLaw E hρ).toProbabilityMeasure.toMeasure ∧
    NullSingletonClass (diffuseDepartureForwardLaw E hρ hs).toProbabilityMeasure.toMeasure := by
  refine ⟨?_, ?_, ?_⟩
  · apply null_singletons_of_u_dist E hρ
      (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
    intro p q
    rw [diffuseDepartureHighParticle_dist E hρ hs.le ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hsmall p q]
    ring
  · apply null_singletons_of_u_dist E hρ (diffuseDepartureFootParticle_measurable E hρ)
    intro p q
    rw [diffuseDepartureFootParticle_eq E hρ p, diffuseDepartureFootParticle_eq E hρ q,
      diffuseDepartureForwardParticle_dist E hρ le_rfl le_rfl le_rfl p q]
    ring
  · apply null_singletons_of_u_dist E hρ (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable
    intro p q
    rw [diffuseDepartureForwardParticle_dist E hρ hs.le zero_le_one zero_le_one p q]
    ring

theorem diffuseDeparture_dist_dirac {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) :
    dist (diffuseDepartureAnchorLaw E hρ hs hsmall) (Wasserstein.dirac 2 apex) ≤
      (1 + diffuseEta E) * ρ + s * E.speed ∧
    dist (diffuseDepartureFootLaw E hρ) (Wasserstein.dirac 2 apex) ≤ (1 + diffuseEta E) * ρ ∧
    dist (diffuseDepartureForwardLaw E hρ hs) (Wasserstein.dirac 2 apex) ≤
      (1 + diffuseEta E) * ρ + s * E.speed := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [diffuseDepartureAnchorLaw]
    simpa only [one_mul] using boundedParticleLaw_dist_dirac diffuseSquareLaw
      (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
      apex (diffuseDepartureHighParticle_bound E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall)
  · exact boundedParticleLaw_dist_dirac diffuseSquareLaw (diffuseDepartureFootParticle_measurable E hρ)
      apex (diffuseDepartureFootParticle_bound E hρ)
  · dsimp only [diffuseDepartureForwardLaw]
    simpa only [one_mul] using boundedParticleLaw_dist_dirac diffuseSquareLaw
      (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable
      apex (diffuseDepartureForwardParticle_bound E hρ hs.le zero_le_one)

/-- Equal mean potential (hence equal nonlinear energy) between `X₀` and `ν`. -/
theorem diffuseDepartureFoot_mean_eq {ρ : ℝ} (hρ : 0 < ρ) :
    meanPotential E.energy (diffuseDepartureFootLaw E hρ) =
      meanPotential E.energy (diffuseObserver E hρ) := by
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨_, H⟩ := mapped_meanPotential hK diffuseSquareLaw
    (diffuseDepartureFootParticle_measurable E hρ) (μ := diffuseDepartureFootLaw E hρ) rfl
  rw [← H, diffuseObserver_mean E hρ, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun p ↦
    E.foot_energy (hρ.le.trans (observerUV_bounds E hρ p).1))

theorem diffuseDeparture_exact {ρ s L : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) (hL : 0 ≤ L)
    (hlip : ∀ p q, |E.energy p - E.energy q| ≤ L * dist p q)
    (hlocal : 2 * (s * E.speed) + 2 * s * L < ρ) :
    IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal))
      (s / potentialRate (meanPotential E.energy (diffuseObserver E hρ)))
      (diffuseDepartureAnchorLaw E hρ hs hsmall) (diffuseDepartureFootLaw E hρ) := by
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  have hsteps (p : I × I) :
      IsMMStep (fun y ↦ (E.energy y : EReal)) s
        (diffuseDepartureHighParticle E ρ s 1 p) (diffuseDepartureFootParticle E ρ p) := by
    have hp := departureHigh_mem E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall p
    have hb := observerUV_bounds E hρ p
    rw [hp.2.2, diffuseDepartureFootParticle]
    simpa only [one_mul, TaylorPotential.departureAnchor] using
      E.departure_exact_at hs (hsmall.trans_le hb.1) hL hlip (hlocal.trans_le hb.1)
  obtain ⟨plan, carried⟩ := mapped_exact_particle_plan hK.continuous diffuseSquareLaw
    (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
    (diffuseDepartureFootParticle_measurable E hρ) (ae_of_all _ hsteps)
  have hstep := (diffuseTaylorEnergy_step E
    (A := diffuseDepartureAnchorLaw E hρ hs hsmall) (X := diffuseDepartureFootLaw E hρ)
    hs plan carried).2
  rwa [diffuseDepartureFoot_mean_eq E hρ] at hstep

/-- Exact straight-midpoint distances for the diffuse departure triple `(A₀, X₀, B₀)`. -/
theorem diffuseDeparture_lengths {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) :
    dist (diffuseDepartureFootLaw E hρ) (diffuseDepartureAnchorLaw E hρ hs hsmall) = s * E.speed ∧
    dist (diffuseDepartureFootLaw E hρ) (diffuseDepartureForwardLaw E hρ hs) = s * E.speed ∧
    dist (diffuseDepartureAnchorLaw E hρ hs hsmall) (diffuseDepartureForwardLaw E hρ hs) =
      2 * (s * E.speed) := by
  let A₀ := diffuseDepartureAnchorLaw E hρ hs hsmall
  let X₀ := diffuseDepartureFootLaw E hρ
  let B₀ := diffuseDepartureForwardLaw E hρ hs
  have hsk : 0 ≤ s * E.speed := mul_nonneg hs.le E.speed_pos.le
  have hXA : dist X₀ A₀ ≤ s * E.speed := by
    apply (sq_le_sq₀ dist_nonneg hsk).mp
    have h := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseDepartureFootParticle_measurable E hρ)
      (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
      (μ := X₀) (ν := A₀) rfl rfl
    refine h.trans_eq ?_
    have hpt (p : I × I) :
        dist (diffuseDepartureFootParticle E ρ p) (diffuseDepartureHighParticle E ρ s 1 p) ^ 2 =
          (s * E.speed) ^ 2 := by
      have h0 : diffuseDepartureHighParticle E ρ s 0 p = diffuseDepartureFootParticle E ρ p := by
        have hm := departureHigh_mem E hρ hs.le ⟨le_rfl, zero_le_one⟩ hsmall p
        rw [hm.2.2, diffuseDepartureFootParticle]
        simpa only [zero_mul, sub_zero] using highPoint_real_eq_foot E (hρ.le.trans (observerUV_bounds E hρ p).1)
      rw [← h0, diffuseDepartureHighParticle_dist E hρ hs.le ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hsmall p p,
        mul_pow s E.speed, E.speed_sq]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  have hXB : dist X₀ B₀ ≤ s * E.speed := by
    apply (sq_le_sq₀ dist_nonneg hsk).mp
    have h := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseDepartureFootParticle_measurable E hρ)
      (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable
      (μ := X₀) (ν := B₀) rfl rfl
    refine h.trans_eq ?_
    have hpt (p : I × I) :
        dist (diffuseDepartureFootParticle E ρ p) (diffuseDepartureForwardParticle E ρ s 1 p) ^ 2 =
          (s * E.speed) ^ 2 := by
      have h0 : diffuseDepartureForwardParticle E ρ s 0 p = diffuseDepartureFootParticle E ρ p := by
        rw [diffuseDepartureForwardParticle_eq E hρ hs.le le_rfl p, zero_mul, add_zero, zero_mul]
        exact cycleChart_terminal_zero E true (hρ.le.trans (observerUV_bounds E hρ p).1)
      rw [← h0, diffuseDepartureForwardParticle_dist E hρ hs.le le_rfl zero_le_one p p,
        mul_pow s E.speed, E.speed_sq]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  have hAB : 2 * (s * E.speed) ≤ dist A₀ B₀ := by
    apply (sq_le_sq₀ (by linarith only [hsk]) dist_nonneg).mp
    have radon := (inferInstance : Fact (RadonSpace E.Cone)).out
    obtain ⟨plan, opt⟩ := exists_mem_optimalPlans radon radon
      (continuous_distPowCost (X := E.Cone) 2).lowerSemicontinuous
      A₀.toProbabilityMeasure B₀.toProbabilityMeasure
    rw [← (optimal_iff_coupling_cost_eq opt.1).mp opt]
    have margA : plan.map Prod.fst = A₀.toProbabilityMeasure := Subtype.ext opt.1.1
    have margB : plan.map Prod.snd = B₀.toProbabilityMeasure := Subtype.ext opt.1.2
    obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
    obtain ⟨IA, eA⟩ := mapped_meanPotential hK plan measurable_fst margA
    obtain ⟨IB, eB⟩ := mapped_meanPotential (termU_lipschitz E) plan measurable_snd margB
    have hCost := integrable_mapped_distance plan measurable_fst measurable_snd
      (margA.symm ▸ A₀.hasFiniteMoment) (margB.symm ▸ B₀.hasFiniteMoment)
    -- Support concentration on compact images of A₀ and B₀
    let S_A : Set E.Cone := range (diffuseDepartureHighParticle E ρ s 1)
    let S_B : Set E.Cone := range (diffuseDepartureForwardParticle E ρ s 1)
    have hSA_meas : MeasurableSet S_A :=
      (isCompact_range (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall)).isClosed.measurableSet
    have hSB_meas : MeasurableSet S_B :=
      (isCompact_range (diffuseDepartureForwardParticle_continuous E ρ s 1)).isClosed.measurableSet
    have aeA : ∀ᵐ q ∂plan.toMeasure, q.1 ∈ S_A := by
      have hm : plan.toMeasure.fst S_Aᶜ = 0 := by
        rw [opt.1.1]
        change (diffuseSquareLaw.toMeasure.map (diffuseDepartureHighParticle E ρ s 1)) S_Aᶜ = 0
        rw [Measure.map_apply (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
          hSA_meas.compl]
        have hemp : diffuseDepartureHighParticle E ρ s 1 ⁻¹' S_Aᶜ = ∅ := by
          ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
        rw [hemp, measure_empty]
      rw [Measure.fst, Measure.map_apply measurable_fst hSA_meas.compl] at hm
      exact measure_mono_null (fun _ hp ↦ hp) hm
    have aeB : ∀ᵐ q ∂plan.toMeasure, q.2 ∈ S_B := by
      have hm : plan.toMeasure.snd S_Bᶜ = 0 := by
        rw [opt.1.2]
        change (diffuseSquareLaw.toMeasure.map (diffuseDepartureForwardParticle E ρ s 1)) S_Bᶜ = 0
        rw [Measure.map_apply (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable hSB_meas.compl]
        have hemp : diffuseDepartureForwardParticle E ρ s 1 ⁻¹' S_Bᶜ = ∅ := by
          ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
        rw [hemp, measure_empty]
      rw [Measure.snd, Measure.map_apply measurable_snd hSB_meas.compl] at hm
      exact measure_mono_null (fun _ hp ↦ hp) hm
    -- Express u₁ = s * speed² - E.energy q.1 and u₂ = termU E q.2 - s
    let g (q : E.Cone × E.Cone) : ℝ :=
      -4 * s * ((s * E.speed ^ 2 - E.energy q.1) - (termU E q.2 - s)) + (2 * (s * E.speed)) ^ 2
    have hmono : g ≤ᵐ[plan.toMeasure] (fun q ↦ dist q.1 q.2 ^ 2) := by
      filter_upwards [aeA, aeB] with q hqA hqB
      rcases hqA with ⟨p₁, hp₁⟩
      rcases hqB with ⟨p₂, hp₂⟩
      have hm1 := departureHigh_mem E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall p₁
      have hb1 := observerUV_bounds E hρ p₁
      have hb2 := observerUV_bounds E hρ p₂
      have hn : 0 ≤ E.n := (E.slope_pos 2).le
      have hu2_pos : 0 ≤ observerU E ρ p₂ + s := by linarith only [hb2.1, hρ, hs]
      have hv2_pos : 0 ≤ s * E.n := mul_nonneg hs.le hn
      have hfor : s * E.n < observerU E ρ p₂ + s := by linarith only [hsmall, hb2.1, hs]
      have hq1 : q.1 = E.highPoint (⟨observerU E ρ p₁ - s, s * E.n⟩ : ℂ) := by
        rw [← hp₁, hm1.2.2]; simp only [one_mul]
      have hq2 : q.2 = E.cycleChart true (E.book.terminalVector (observerU E ρ p₂ + s) (s * E.n)) := by
        rw [← hp₂, diffuseDepartureForwardParticle_eq E hρ hs.le zero_le_one p₂]; simp only [one_mul]
      have harg1 : (⟨observerU E ρ p₁ - s, s * E.n⟩ : ℂ).arg ∈ Icc 0 (π / 4) := by
        simpa only [one_mul] using hm1.1
      have hsec1 : (⟨observerU E ρ p₁ - s, s * E.n⟩ : ℂ) ∈ closedSector E.l := E.quarter_mem harg1
      have hsec2 : E.book.terminalVector (observerU E ρ p₂ + s) (s * E.n) ∈ closedSector E.book.β :=
        E.book.terminal_mem hu2_pos hv2_pos
      have hd : dist q.1 q.2 ^ 2 =
          ((observerU E ρ p₁ - s) - (observerU E ρ p₂ + s)) ^ 2 + (s * E.n + s * E.n) ^ 2 := by
        rw [hq1, hq2, E.high_forward_sq harg1 hsec2 (E.book.terminal_half hv2_pos hfor).le,
          (E.book.terminal_components _ _).1, (E.book.terminal_components _ _).2]
      have he1 : E.energy q.1 = -(observerU E ρ p₁ - s) + E.n * (s * E.n) := by
        rw [hq1, E.high_energy hsec1]
      have hu2_eq : termU E q.2 = observerU E ρ p₂ + s := by
        rw [hq2]
        exact (termUV_terminal E true hu2_pos hv2_pos).1
      dsimp only [g]
      rw [hd, he1, hu2_eq, mul_pow, mul_pow, E.speed_sq]
      nlinarith only [sq_nonneg (observerU E ρ p₁ - observerU E ρ p₂)]
    have hg_int : Integrable g plan.toMeasure := by
      have h1 : Integrable (fun q : E.Cone × E.Cone ↦ s * E.speed ^ 2 - E.energy q.1) plan.toMeasure :=
        (integrable_const _).sub IA
      have h2 : Integrable (fun q : E.Cone × E.Cone ↦ termU E q.2 - s) plan.toMeasure :=
        IB.sub (integrable_const _)
      exact ((h1.sub h2).const_mul (-4 * s)).add (integrable_const _)
    have hint_g : ∫ q, g q ∂plan.toMeasure = (2 * (s * E.speed)) ^ 2 := by
      -- Compute meanPotential E.energy A₀ and meanPotential (termU E) B₀
      obtain ⟨_, eA0⟩ := mapped_meanPotential hK diffuseSquareLaw
        (diffuseDepartureHighParticle_continuous E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall).measurable
        (μ := A₀) rfl
      obtain ⟨_, eB0⟩ := mapped_meanPotential (termU_lipschitz E) diffuseSquareLaw
        (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable
        (μ := B₀) rfl
      have hA_val : meanPotential E.energy A₀ =
          s * E.speed ^ 2 - ∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure := by
        rw [← eA0]
        have hu_int : Integrable (observerU E ρ) diffuseSquareLaw.toMeasure :=
          (show Continuous (observerU E ρ) by unfold observerU; fun_prop).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt (p : I × I) : E.energy (diffuseDepartureHighParticle E ρ s 1 p) =
            s * E.speed ^ 2 - observerU E ρ p := by
          have hm := departureHigh_mem E hρ hs.le ⟨zero_le_one, le_rfl⟩ hsmall p
          rw [hm.2.2, E.high_energy hm.2.1, E.speed_sq]
          simp only [one_mul]; ring
        simp_rw [hpt]
        rw [integral_sub (integrable_const _) hu_int, integral_const, probReal_univ, one_smul]
      have hB_val : meanPotential (termU E) B₀ =
          (∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure) + s := by
        rw [← eB0]
        have hu_int : Integrable (observerU E ρ) diffuseSquareLaw.toMeasure :=
          (show Continuous (observerU E ρ) by unfold observerU; fun_prop).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt (p : I × I) : termU E (diffuseDepartureForwardParticle E ρ s 1 p) =
            observerU E ρ p + s := by
          have hb := observerUV_bounds E hρ p
          rw [diffuseDepartureForwardParticle_eq E hρ hs.le zero_le_one p, one_mul,
            (termUV_terminal E true (by linarith only [hb.1, hρ, hs]) (mul_nonneg hs.le (E.slope_pos 2).le)).1]
        simp_rw [hpt]
        rw [integral_add hu_int (integrable_const _), integral_const, probReal_univ, one_smul]
      have h1 : Integrable (fun q : E.Cone × E.Cone ↦ s * E.speed ^ 2 - E.energy q.1) plan.toMeasure :=
        (integrable_const _).sub IA
      have h2 : Integrable (fun q : E.Cone × E.Cone ↦ termU E q.2 - s) plan.toMeasure :=
        IB.sub (integrable_const _)
      have h12 : Integrable (fun q : E.Cone × E.Cone ↦
          -4 * s * ((s * E.speed ^ 2 - E.energy q.1) - (termU E q.2 - s))) plan.toMeasure :=
        (h1.sub h2).const_mul _
      dsimp only [g]
      rw [integral_add h12 (integrable_const _), integral_const_mul,
        integral_sub h1 h2, integral_sub (integrable_const _) IA, integral_sub IB (integrable_const _),
        eA, eB, hA_val, hB_val, integral_const, integral_const, integral_const,
        probReal_univ, one_smul, one_smul, one_smul]
      ring
    have hI := integral_mono_ae hg_int hCost hmono
    rwa [hint_g] at hI
  have htri := dist_triangle A₀ X₀ B₀
  rw [dist_comm A₀ X₀] at htri
  exact ⟨by linarith only [hXA, hXB, hAB, htri],
    by linarith only [hXA, hXB, hAB, htri],
    by linarith only [hXA, hXB, hAB, htri]⟩

/-- Explicit Wasserstein geodesics from `X₀` to `A₀`, `B₀`, and `ν`. -/
theorem diffuseDeparture_geodesics {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) :
    (∃ ξ, IsGeodesicBetween ξ (diffuseDepartureFootLaw E hρ) (diffuseDepartureAnchorLaw E hρ hs hsmall)) ∧
    (∃ ζ, IsGeodesicBetween ζ (diffuseDepartureFootLaw E hρ) (diffuseDepartureForwardLaw E hρ hs)) ∧
    (∃ η, IsGeodesicBetween η (diffuseDepartureFootLaw E hρ) (diffuseObserver E hρ)) := by
  obtain ⟨hXA, hXB, _⟩ := diffuseDeparture_lengths E hρ hs hsmall
  have hsk : 0 ≤ s * E.speed := mul_nonneg hs.le E.speed_pos.le
  refine ⟨?_, ?_, ?_⟩
  · let cl (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
    have hcl (t : ℝ) : cl t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
    let γ (t : ℝ) : Wasserstein E.Cone 2 :=
      boundedParticleLaw diffuseSquareLaw
        (diffuseDepartureHighParticle_continuous E hρ hs.le (hcl t) hsmall).measurable
        apex (diffuseDepartureHighParticle_bound E hρ hs.le (hcl t) hsmall)
    have h0 : γ 0 = diffuseDepartureFootLaw E hρ := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseDepartureHighParticle E ρ s (cl 0)) =
        diffuseSquareLaw.toMeasure.map (diffuseDepartureFootParticle E ρ)
      have hc0 : cl 0 = 0 := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
      rw [hc0]
      apply Measure.map_congr (ae_of_all _ fun p ↦ ?_)
      have hm := departureHigh_mem E hρ hs.le ⟨le_rfl, zero_le_one⟩ hsmall p
      rw [hm.2.2, diffuseDepartureFootParticle]
      simpa only [zero_mul, sub_zero] using highPoint_real_eq_foot E (hρ.le.trans (observerUV_bounds E hρ p).1)
    have h1 : γ 1 = diffuseDepartureAnchorLaw E hρ hs hsmall := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseDepartureHighParticle E ρ s (cl 1)) =
        diffuseSquareLaw.toMeasure.map (diffuseDepartureHighParticle E ρ s 1)
      have hc1 : cl 1 = 1 := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
      rw [hc1]
    refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
    intro t₁ ht₁ t₂ ht₂
    rw [h0, h1, hXA]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hsk)).mp
    have hbound := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseDepartureHighParticle_continuous E hρ hs.le (hcl t₁) hsmall).measurable
      (diffuseDepartureHighParticle_continuous E hρ hs.le (hcl t₂) hsmall).measurable
      (μ := γ t₁) (ν := γ t₂) rfl rfl
    refine hbound.trans_eq ?_
    have hc1 : cl t₁ = t₁ := congrArg Subtype.val (projIcc_of_mem zero_le_one ht₁)
    have hc2 : cl t₂ = t₂ := congrArg Subtype.val (projIcc_of_mem zero_le_one ht₂)
    have hpt (p : I × I) :
        dist (diffuseDepartureHighParticle E ρ s (cl t₁) p)
          (diffuseDepartureHighParticle E ρ s (cl t₂) p) ^ 2 = (|t₂ - t₁| * (s * E.speed)) ^ 2 := by
      rw [diffuseDepartureHighParticle_dist E hρ hs.le (hcl t₁) (hcl t₂) hsmall p p,
        hc1, hc2, mul_pow |t₂ - t₁| (s * E.speed), mul_pow s E.speed, sq_abs, E.speed_sq]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  · let cl (t : ℝ) : ℝ := max 0 t
    let γ (t : ℝ) : Wasserstein E.Cone 2 :=
      boundedParticleLaw diffuseSquareLaw
        (diffuseDepartureForwardParticle_continuous E ρ s (cl t)).measurable
        apex (diffuseDepartureForwardParticle_bound E hρ hs.le (le_max_left 0 t))
    have h0 : γ 0 = diffuseDepartureFootLaw E hρ := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseDepartureForwardParticle E ρ s (max 0 0)) =
        diffuseSquareLaw.toMeasure.map (diffuseDepartureFootParticle E ρ)
      rw [max_self]
      apply Measure.map_congr (ae_of_all _ fun p ↦ ?_)
      rw [diffuseDepartureForwardParticle_eq E hρ hs.le le_rfl p, zero_mul, add_zero, zero_mul]
      exact cycleChart_terminal_zero E true (hρ.le.trans (observerUV_bounds E hρ p).1)
    have h1 : γ 1 = diffuseDepartureForwardLaw E hρ hs := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseDepartureForwardParticle E ρ s (max 0 1)) =
        diffuseSquareLaw.toMeasure.map (diffuseDepartureForwardParticle E ρ s 1)
      rw [max_eq_right zero_le_one]
    refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
    intro t₁ ht₁ t₂ ht₂
    rw [h0, h1, hXB]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hsk)).mp
    have hbound := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseDepartureForwardParticle_continuous E ρ s (cl t₁)).measurable
      (diffuseDepartureForwardParticle_continuous E ρ s (cl t₂)).measurable
      (μ := γ t₁) (ν := γ t₂) rfl rfl
    refine hbound.trans_eq ?_
    have hc1 : cl t₁ = t₁ := max_eq_right ht₁.1
    have hc2 : cl t₂ = t₂ := max_eq_right ht₂.1
    have hpt (p : I × I) :
        dist (diffuseDepartureForwardParticle E ρ s (cl t₁) p)
          (diffuseDepartureForwardParticle E ρ s (cl t₂) p) ^ 2 = (|t₂ - t₁| * (s * E.speed)) ^ 2 := by
      rw [diffuseDepartureForwardParticle_dist E hρ hs.le (le_max_left 0 t₁) (le_max_left 0 t₂) p p,
        max_eq_right ht₁.1, max_eq_right ht₂.1, mul_pow |t₂ - t₁| (s * E.speed), mul_pow s E.speed, sq_abs, E.speed_sq]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  · apply exists_wasserstein_geodesic_of_chord (measurable_unfoldedChord E)
    intro plan opt
    let S₁ : Set E.Cone := range (diffuseDepartureFootParticle E ρ)
    let S₂ : Set E.Cone := range (observerPoint E ρ)
    have hS₁_meas : MeasurableSet S₁ := by
      have hcont : Continuous (diffuseDepartureFootParticle E ρ) := by
        have heq : diffuseDepartureFootParticle E ρ = diffuseDepartureForwardParticle E ρ 0 0 :=
          funext fun p ↦ diffuseDepartureFootParticle_eq E hρ p
        rw [heq]; exact diffuseDepartureForwardParticle_continuous E ρ 0 0
      exact (isCompact_range hcont).isClosed.measurableSet
    have hS₂_meas : MeasurableSet S₂ := by
      have hcont : Continuous (observerPoint E ρ) := by
        have hu : Continuous (observerU E ρ) := by unfold observerU; fun_prop
        have hv : Continuous (observerV E ρ) := by unfold observerV; fun_prop
        exact (continuous_terminalChart E false).comp (hu.prodMk hv)
      exact (isCompact_range hcont).isClosed.measurableSet
    have ae1 : ∀ᵐ p ∂plan.toMeasure, p.1 ∈ S₁ := by
      have hm : plan.toMeasure.fst S₁ᶜ = 0 := by
        rw [opt.1.1]
        change (diffuseSquareLaw.toMeasure.map (diffuseDepartureFootParticle E ρ)) S₁ᶜ = 0
        rw [Measure.map_apply (diffuseDepartureFootParticle_measurable E hρ) hS₁_meas.compl]
        have hemp : diffuseDepartureFootParticle E ρ ⁻¹' S₁ᶜ = ∅ := by
          ext q; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨q, rfl⟩
        rw [hemp, measure_empty]
      rw [Measure.fst, Measure.map_apply measurable_fst hS₁_meas.compl] at hm
      exact measure_mono_null (fun _ hp ↦ hp) hm
    have ae2 : ∀ᵐ p ∂plan.toMeasure, p.2 ∈ S₂ := by
      have hm : plan.toMeasure.snd S₂ᶜ = 0 := by
        rw [opt.1.2]
        change (diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) S₂ᶜ = 0
        rw [Measure.map_apply (observerPoint_measurable E ρ) hS₂_meas.compl]
        have hemp : observerPoint E ρ ⁻¹' S₂ᶜ = ∅ := by
          ext q; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨q, rfl⟩
        rw [hemp, measure_empty]
      rw [Measure.snd, Measure.map_apply measurable_snd hS₂_meas.compl] at hm
      exact measure_mono_null (fun _ hp ↦ hp) hm
    filter_upwards [ae1, ae2] with p hp1 hp2
    rcases hp1 with ⟨q₁, hq₁⟩
    rcases hp2 with ⟨q₂, hq₂⟩
    have hb1 := observerUV_bounds E hρ q₁
    have hb2 := observerUV_bounds E hρ q₂
    have hu1 : 0 < observerU E ρ q₁ := hρ.trans_le hb1.1
    have hv2 : 0 ≤ observerV E ρ q₂ := (mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb2.2.2.1
    have hp1' : p.1 = E.cycleChart true (E.book.terminalVector (observerU E ρ q₁) 0) := by
      rw [← hq₁, diffuseDepartureFootParticle, cycleChart_terminal_zero E true hu1.le]
    have hp2' : p.2 = E.cycleChart false (E.book.terminalVector (observerU E ρ q₂) (observerV E ρ q₂)) := by
      rw [← hq₂, observerPoint_eq E hρ q₂]
    have hgeo := unfoldedChord_isGeodesic E le_rfl hu1 hv2 hb2.2.2.2.2
    rw [← hp1', ← hp2'] at hgeo
    exact hgeo

/-- Exact `F_ν(X₀)` bound and exact barycenter lower bound on `F_ν(B₀) - F_ν(X₀)`. -/
theorem diffuseDeparture_increment_bounds {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hsmall : s * (1 + E.n) < ρ) :
    Fsq (diffuseObserver E hρ) (diffuseDepartureFootLaw E hρ) ≤ 2 * (diffuseEta E * ρ) ^ 2 ∧
    s * E.n * (diffuseEta E * ρ) + s ^ 2 * (1 + E.n ^ 2) / 2 ≤
      observedIncrement (diffuseDepartureFootLaw E hρ) (diffuseDepartureForwardLaw E hρ hs)
        (diffuseObserver E hρ) := by
  let X₀ := diffuseDepartureFootLaw E hρ
  let B₀ := diffuseDepartureForwardLaw E hρ hs
  let ν := diffuseObserver E hρ
  have hv_cont : Continuous (observerV E ρ) := by unfold observerV; fun_prop
  have hv_int : Integrable (observerV E ρ) diffuseSquareLaw.toMeasure :=
    hv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv2_int : Integrable (fun p : I × I ↦ observerV E ρ p ^ 2) diffuseSquareLaw.toMeasure :=
    (hv_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hXν_le : dist X₀ ν ^ 2 ≤ ∫ p : I × I, observerV E ρ p ^ 2 ∂diffuseSquareLaw.toMeasure := by
    have h := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseDepartureFootParticle_measurable E hρ) (observerPoint_measurable E ρ)
      (μ := X₀) (ν := ν) rfl rfl
    refine h.trans_eq ?_
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hb := observerUV_bounds E hρ p
    have hu : 0 ≤ observerU E ρ p := hρ.le.trans hb.1
    have hv : 0 ≤ observerV E ρ p := (mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb.2.2.1
    rw [diffuseDepartureFootParticle, ← cycleChart_terminal_zero E false hu,
      observerPoint_eq E hρ p, dist_terminal_same E false hu le_rfl hu hv]
    ring
  have hF_le : Fsq ν X₀ ≤ 2 * (diffuseEta E * ρ) ^ 2 := by
    unfold Fsq
    have hpt (p : I × I) : observerV E ρ p ^ 2 ≤ (2 * (diffuseEta E * ρ)) ^ 2 := by
      have hb := observerUV_bounds E hρ p
      have hv0 : 0 ≤ observerV E ρ p := (mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb.2.2.1
      exact pow_le_pow_left₀ hv0 (by linarith only [hb.2.2.2.1]) 2
    have hint_le : ∫ p : I × I, observerV E ρ p ^ 2 ∂diffuseSquareLaw.toMeasure ≤
        (2 * (diffuseEta E * ρ)) ^ 2 := by
      have h := integral_mono hv2_int (integrable_const _) hpt
      simpa only [integral_const, probReal_univ, one_smul] using h
    linarith only [hXν_le, hint_le]
  refine ⟨hF_le, ?_⟩
  -- Lower bound dist B₀ ν ^ 2 via optimal plan
  have radon := (inferInstance : Fact (RadonSpace E.Cone)).out
  obtain ⟨plan, opt⟩ := exists_mem_optimalPlans radon radon
    (continuous_distPowCost (X := E.Cone) 2).lowerSemicontinuous
    B₀.toProbabilityMeasure ν.toProbabilityMeasure
  have margB : plan.map Prod.fst = B₀.toProbabilityMeasure := Subtype.ext opt.1.1
  have margW : plan.map Prod.snd = ν.toProbabilityMeasure := Subtype.ext opt.1.2
  obtain ⟨IB, eB⟩ := mapped_meanPotential (termU_lipschitz E) plan measurable_fst margB
  obtain ⟨IW, eW⟩ := mapped_meanPotential (termU_lipschitz E) plan measurable_snd margW
  obtain ⟨IV, eV⟩ := mapped_meanPotential (termV_lipschitz E) plan measurable_snd margW
  have hCost := integrable_mapped_distance plan measurable_fst measurable_snd
    (margB.symm ▸ B₀.hasFiniteMoment) (margW.symm ▸ ν.hasFiniteMoment)
  -- Integrability of (termV E q.2)^2 via ν's finite second moment
  have hV2_int : Integrable (fun q : E.Cone × E.Cone ↦ termV E q.2 ^ 2) plan.toMeasure := by
    have hrad := integrable_mapped_radius plan measurable_snd (margW.symm ▸ ν.hasFiniteMoment) apex
    have h0 : termV E apex = 0 := by
      have h := (termUV_foot E le_rfl).2
      have hf0 : E.foot 0 = apex :=
        dist_eq_zero.mp (by rw [dist_apex_right, TaylorPotential.foot]; simp [rayPoint])
      rwa [hf0] at h
    apply hrad.mono'
      ((((termV_lipschitz E).continuous.measurable.comp measurable_snd).pow_const (2 : ℕ)).aestronglyMeasurable)
    filter_upwards with q
    have hlip := (termV_lipschitz E).dist_le_mul q.2 apex
    rw [NNReal.coe_one, one_mul, h0, Real.dist_eq, sub_zero] at hlip
    rw [Real.norm_eq_abs, abs_sq]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rwa [sq_abs] at hsq
  -- Support concentration
  let S_B : Set E.Cone := range (diffuseDepartureForwardParticle E ρ s 1)
  let S_W : Set E.Cone := range (observerPoint E ρ)
  have hSB_meas : MeasurableSet S_B :=
    (isCompact_range (diffuseDepartureForwardParticle_continuous E ρ s 1)).isClosed.measurableSet
  have hSW_meas : MeasurableSet S_W := by
    have hcont : Continuous (observerPoint E ρ) := by
      have hu : Continuous (observerU E ρ) := by unfold observerU; fun_prop
      have hv : Continuous (observerV E ρ) := by unfold observerV; fun_prop
      exact (continuous_terminalChart E false).comp (hu.prodMk hv)
    exact (isCompact_range hcont).isClosed.measurableSet
  have aeB : ∀ᵐ q ∂plan.toMeasure, q.1 ∈ S_B := by
    have hm : plan.toMeasure.fst S_Bᶜ = 0 := by
      rw [opt.1.1]
      change (diffuseSquareLaw.toMeasure.map (diffuseDepartureForwardParticle E ρ s 1)) S_Bᶜ = 0
      rw [Measure.map_apply (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable hSB_meas.compl]
      have hemp : diffuseDepartureForwardParticle E ρ s 1 ⁻¹' S_Bᶜ = ∅ := by
        ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
      rw [hemp, measure_empty]
    rw [Measure.fst, Measure.map_apply measurable_fst hSB_meas.compl] at hm
    exact measure_mono_null (fun _ hp ↦ hp) hm
  have aeW : ∀ᵐ q ∂plan.toMeasure, q.2 ∈ S_W := by
    have hm : plan.toMeasure.snd S_Wᶜ = 0 := by
      rw [opt.1.2]
      change (diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) S_Wᶜ = 0
      rw [Measure.map_apply (observerPoint_measurable E ρ) hSW_meas.compl]
      have hemp : observerPoint E ρ ⁻¹' S_Wᶜ = ∅ := by
        ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
      rw [hemp, measure_empty]
    rw [Measure.snd, Measure.map_apply measurable_snd hSW_meas.compl] at hm
    exact measure_mono_null (fun _ hp ↦ hp) hm
  let g (q : E.Cone × E.Cone) : ℝ :=
    2 * s * ((termU E q.1 - s) - termU E q.2) +
      (s ^ 2 * (1 + E.n ^ 2) + (2 * s * E.n) * termV E q.2 + termV E q.2 ^ 2)
  have hmono : g ≤ᵐ[plan.toMeasure] (fun q ↦ dist q.1 q.2 ^ 2) := by
    filter_upwards [aeB, aeW] with q hqB hqW
    rcases hqB with ⟨p₁, hp₁⟩
    rcases hqW with ⟨p₂, hp₂⟩
    have hb1 := observerUV_bounds E hρ p₁
    have hb2 := observerUV_bounds E hρ p₂
    have hn : 0 ≤ E.n := (E.slope_pos 2).le
    have hu1_pos : 0 ≤ observerU E ρ p₁ + s := by linarith only [hb1.1, hρ, hs]
    have hv1_pos : 0 ≤ s * E.n := mul_nonneg hs.le hn
    have hlt1 : s * E.n < observerU E ρ p₁ + s := by linarith only [hsmall, hb1.1, hs]
    have hu2_pos : 0 ≤ observerU E ρ p₂ := hρ.le.trans hb2.1
    have hv2_pos : 0 ≤ observerV E ρ p₂ := (mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb2.2.2.1
    have hq1 : q.1 = E.cycleChart true (E.book.terminalVector (observerU E ρ p₁ + s) (s * E.n)) := by
      rw [← hp₁, diffuseDepartureForwardParticle_eq E hρ hs.le zero_le_one p₁]; simp only [one_mul]
    have hq2 : q.2 = E.cycleChart false (E.book.terminalVector (observerU E ρ p₂) (observerV E ρ p₂)) := by
      rw [← hp₂, observerPoint_eq E hρ p₂]
    have hd : dist q.1 q.2 ^ 2 =
        ((observerU E ρ p₁ + s) - observerU E ρ p₂) ^ 2 + (s * E.n + observerV E ρ p₂) ^ 2 := by
      rw [hq1, hq2]
      exact dist_terminal_across E hv1_pos hlt1 hv2_pos hb2.2.2.2.2
    have htu1 : termU E q.1 = observerU E ρ p₁ + s := by
      rw [hq1]; exact (termUV_terminal E true hu1_pos hv1_pos).1
    have htu2 : termU E q.2 = observerU E ρ p₂ := by
      rw [hq2]; exact (termUV_terminal E false hu2_pos hv2_pos).1
    have htv2 : termV E q.2 = observerV E ρ p₂ := by
      rw [hq2]; exact (termUV_terminal E false hu2_pos hv2_pos).2
    dsimp only [g]
    rw [hd, htu1, htu2, htv2]
    nlinarith only [sq_nonneg (observerU E ρ p₁ - observerU E ρ p₂)]
  have hg_int : Integrable g plan.toMeasure := by
    have h1 : Integrable (fun q : E.Cone × E.Cone ↦ 2 * s * ((termU E q.1 - s) - termU E q.2)) plan.toMeasure :=
      ((IB.sub (integrable_const _)).sub IW).const_mul _
    have h2 : Integrable (fun q : E.Cone × E.Cone ↦
        s ^ 2 * (1 + E.n ^ 2) + (2 * s * E.n) * termV E q.2 + termV E q.2 ^ 2) plan.toMeasure :=
      ((integrable_const _).add (IV.const_mul _)).add hV2_int
    exact h1.add h2
  -- Evaluate the integrals over B₀ and ν
  have hu_int : Integrable (observerU E ρ) diffuseSquareLaw.toMeasure :=
    (show Continuous (observerU E ρ) by unfold observerU; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB_u : meanPotential (termU E) B₀ =
      (∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure) + s := by
    obtain ⟨_, eB0⟩ := mapped_meanPotential (termU_lipschitz E) diffuseSquareLaw
      (diffuseDepartureForwardParticle_continuous E ρ s 1).measurable (μ := B₀) rfl
    rw [← eB0]
    have hpt (p : I × I) : termU E (diffuseDepartureForwardParticle E ρ s 1 p) = observerU E ρ p + s := by
      have hb := observerUV_bounds E hρ p
      rw [diffuseDepartureForwardParticle_eq E hρ hs.le zero_le_one p, one_mul,
        (termUV_terminal E true (by linarith only [hb.1, hρ, hs]) (mul_nonneg hs.le (E.slope_pos 2).le)).1]
    simp_rw [hpt]
    rw [integral_add hu_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hW_u : meanPotential (termU E) ν = ∫ p : I × I, observerU E ρ p ∂diffuseSquareLaw.toMeasure := by
    obtain ⟨_, eW0⟩ := mapped_meanPotential (termU_lipschitz E) diffuseSquareLaw
      (observerPoint_measurable E ρ) (μ := ν) rfl
    rw [← eW0]
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hb := observerUV_bounds E hρ p
    rw [observerPoint_eq E hρ p]
    exact (termUV_terminal E false (hρ.le.trans hb.1)
      ((mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb.2.2.1)).1
  have hW_v : meanPotential (termV E) ν = ∫ p : I × I, observerV E ρ p ∂diffuseSquareLaw.toMeasure := by
    obtain ⟨_, eV0⟩ := mapped_meanPotential (termV_lipschitz E) diffuseSquareLaw
      (observerPoint_measurable E ρ) (μ := ν) rfl
    rw [← eV0]
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hb := observerUV_bounds E hρ p
    rw [observerPoint_eq E hρ p]
    exact (termUV_terminal E false (hρ.le.trans hb.1)
      ((mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb.2.2.1)).2
  have hW_v2 : ∫ q, termV E q.2 ^ 2 ∂plan.toMeasure =
      ∫ p : I × I, observerV E ρ p ^ 2 ∂diffuseSquareLaw.toMeasure := by
    have hm_v2 : Measurable (fun y : E.Cone ↦ termV E y ^ 2) :=
      (termV_lipschitz E).continuous.measurable.pow_const (2 : ℕ)
    have h1 : ∫ q, termV E q.2 ^ 2 ∂plan.toMeasure =
        ∫ y, termV E y ^ 2 ∂(plan.map Prod.snd).toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map measurable_snd.aemeasurable hm_v2.aestronglyMeasurable]
    rw [h1, margW]
    change ∫ y, termV E y ^ 2 ∂(diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) = _
    rw [integral_map (observerPoint_measurable E ρ).aemeasurable hm_v2.aestronglyMeasurable]
    apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hb := observerUV_bounds E hρ p
    rw [observerPoint_eq E hρ p,
      (termUV_terminal E false (hρ.le.trans hb.1)
        ((mul_pos (diffuseEta_bounds E).1 hρ).le.trans hb.2.2.1)).2]
  have hI := integral_mono_ae hg_int hCost hmono
  rw [(optimal_iff_coupling_cost_eq opt.1).mp opt] at hI
  have hint1 : Integrable (fun q : E.Cone × E.Cone ↦ 2 * s * ((termU E q.1 - s) - termU E q.2)) plan.toMeasure :=
    ((IB.sub (integrable_const _)).sub IW).const_mul _
  have hint2a : Integrable (fun q : E.Cone × E.Cone ↦ s ^ 2 * (1 + E.n ^ 2) + (2 * s * E.n) * termV E q.2) plan.toMeasure :=
    (integrable_const _).add (IV.const_mul _)
  have hint2 : Integrable (fun q : E.Cone × E.Cone ↦
      s ^ 2 * (1 + E.n ^ 2) + (2 * s * E.n) * termV E q.2 + termV E q.2 ^ 2) plan.toMeasure :=
    hint2a.add hV2_int
  have hIBs : Integrable (fun q : E.Cone × E.Cone ↦ termU E q.1 - s) plan.toMeasure :=
    IB.sub (integrable_const _)
  have hint_g : ∫ q, g q ∂plan.toMeasure =
      s ^ 2 * (1 + E.n ^ 2) + 2 * s * E.n * (∫ p : I × I, observerV E ρ p ∂diffuseSquareLaw.toMeasure) +
        ∫ p : I × I, observerV E ρ p ^ 2 ∂diffuseSquareLaw.toMeasure := by
    dsimp only [g]
    rw [integral_add hint1 hint2, integral_add hint2a hV2_int,
      integral_add (integrable_const _) (IV.const_mul _),
      integral_const (s ^ 2 * (1 + E.n ^ 2)),
      integral_const_mul (2 * s), integral_const_mul (2 * s * E.n),
      integral_sub hIBs IW, integral_sub IB (integrable_const _),
      eB, eW, eV, hB_u, hW_u, hW_v, hW_v2, integral_const,
      probReal_univ, one_smul, one_smul]
    ring
  rw [hint_g] at hI
  have hv_mean_ge : diffuseEta E * ρ ≤ ∫ p : I × I, observerV E ρ p ∂diffuseSquareLaw.toMeasure := by
    have h := integral_mono (integrable_const _) hv_int (fun p ↦ (observerUV_bounds E hρ p).2.2.1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hsn : 0 ≤ 2 * s * E.n := mul_nonneg (by linarith only [hs]) (E.slope_pos 2).le
  unfold observedIncrement Fsq
  nlinarith only [hI, hXν_le, mul_le_mul_of_nonneg_left hv_mean_ge hsn]

theorem diffuseDeparture_failure_at_scale {R lam ρ : ℝ} (hρ : 0 < ρ) (hR : 3 * ρ < R)
    (hsmall : 4 * max 0 (-lam) * diffuseEta E * ρ < E.n / 2) (C : ℝ) :
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      ∃ A X B : Wasserstein E.Cone 2,
        NullSingletonClass A.toProbabilityMeasure.toMeasure ∧
        NullSingletonClass X.toProbabilityMeasure.toMeasure ∧
        NullSingletonClass B.toProbabilityMeasure.toMeasure ∧
        PureTestFailure (fun μ ↦ (diffuseTaylorEnergy E μ : EReal))
          (Metric.ball (Wasserstein.dirac 2 apex) R) observedIncrement lam τ C
          A X B (diffuseObserver E hρ) := by
  let ell := max 0 (-lam)
  let ν := diffuseObserver E hρ
  let r₀ := potentialRate (meanPotential E.energy ν)
  have hr₀_b := potentialRate_bounds (meanPotential E.energy ν)
  have hr₀ : 0 < r₀ := by linarith only [hr₀_b.1]
  obtain ⟨L, hL, hLip⟩ := E.energy_lipschitz
  have hn : 0 < E.n := E.slope_pos 2
  have hk : 0 < E.speed := E.speed_pos
  have hη : 0 < diffuseEta E := (diffuseEta_bounds E).1
  have hD : 0 < 1 + E.n + 2 * E.speed + 2 * L + 2 * |C| * E.speed ^ 2 := by
    have hC0 : 0 ≤ 2 * |C| * E.speed ^ 2 := by positivity
    linarith only [hn, hk, hL, hC0]
  let m := min ρ ((E.n / 2) * diffuseEta E * ρ)
  have hm : 0 < m := lt_min hρ (mul_pos (mul_pos (half_pos hn) hη) hρ)
  let τ₀ := m / ((3 / 2) * (1 + E.n + 2 * E.speed + 2 * L + 2 * |C| * E.speed ^ 2))
  have hτ₀ : 0 < τ₀ := div_pos hm (by positivity)
  refine ⟨τ₀, hτ₀, fun τ hτ hlt ↦ ?_⟩
  let s := τ * r₀
  have hs : 0 < s := mul_pos hτ hr₀
  have hs_ub : s < (3 / 2) * τ := by
    dsimp only [s]; nlinarith only [hr₀_b.2, hτ]
  have hτ_le_2s : τ < 2 * s := by
    dsimp only [s]; nlinarith only [hr₀_b.1, hτ]
  have hsD : (1 + E.n + 2 * E.speed + 2 * L + 2 * |C| * E.speed ^ 2) * s < m := by
    have h1 : (3 / 2) * (1 + E.n + 2 * E.speed + 2 * L + 2 * |C| * E.speed ^ 2) * τ < m := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt
    nlinarith only [h1, hs_ub, hD]
  have hC0 : 0 ≤ 2 * |C| * E.speed ^ 2 := by positivity
  have hgeo : s * (1 + E.n) < ρ := by
    have h1 : (1 + E.n) * s < m := by nlinarith only [hsD, hs, hk, hL, hC0]
    linarith only [h1.trans_le (min_le_left _ _)]
  have hlocal : 2 * (s * E.speed) + 2 * s * L < ρ := by
    have h1 : (2 * E.speed + 2 * L) * s < m := by nlinarith only [hsD, hs, hn, hC0]
    linarith only [h1.trans_le (min_le_left _ _)]
  have hshift : s * E.speed < ρ := by linarith only [hlocal, mul_nonneg hs.le hL, mul_pos hs hk]
  have hquad : (2 * |C| * E.speed ^ 2) * s < (E.n / 2) * diffuseEta E * ρ := by
    have h1 : (2 * |C| * E.speed ^ 2) * s < m := by nlinarith only [hsD, hs, hn, hk, hL]
    exact h1.trans_le (min_le_right _ _)
  let A₀ := diffuseDepartureAnchorLaw E hρ hs hgeo
  let X₀ := diffuseDepartureFootLaw E hρ
  let B₀ := diffuseDepartureForwardLaw E hρ hs
  obtain ⟨nA, nX, nB⟩ := diffuseDeparture_null_singletons E hρ hs hgeo
  refine ⟨A₀, X₀, B₀, nA, nX, nB, ?_⟩
  obtain ⟨⟨ξ, hξ⟩, ⟨ζ, hζ⟩, ⟨η, hη_geo⟩⟩ := diffuseDeparture_geodesics E hρ hs hgeo
  obtain ⟨hXA, hXB, hAB⟩ := diffuseDeparture_lengths E hρ hs hgeo
  have hstep : IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A₀ X₀ := by
    have h := diffuseDeparture_exact E hρ hs hgeo hL hLip hlocal
    have hτ_eq : s / potentialRate (meanPotential E.energy (diffuseObserver E hρ)) = τ :=
      mul_div_cancel_right₀ τ hr₀.ne'
    rwa [hτ_eq] at h
  have hball : A₀ ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      X₀ ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      B₀ ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      ν ∈ Metric.ball (Wasserstein.dirac 2 apex) R := by
    obtain ⟨dA, dX, dB⟩ := diffuseDeparture_dist_dirac E hρ hs hgeo
    have dν := diffuseObserver_dist_dirac E hρ
    have hη_le : diffuseEta E ≤ 1 / 4 := (diffuseEta_bounds E).2.1
    dsimp only [A₀, X₀, B₀, ν]
    simp only [Metric.mem_ball]
    exact ⟨by nlinarith only [dA, hshift, hη_le, hρ, hR],
      by nlinarith only [dX, hη_le, hρ, hR],
      by nlinarith only [dB, hshift, hη_le, hρ, hR],
      by linarith only [dν, hρ, hR]⟩
  apply PureTestFailure.of_midpoint_with_geodesics hξ hζ hη_geo hτ hball hstep
    (hXA.trans hXB.symm) (by rw [hAB, hXA, hXB]; ring)
  rw [departure_increment, hXA, hXB]
  have heq_energy : diffuseTaylorEnergy E ν = diffuseTaylorEnergy E X₀ := by
    unfold diffuseTaylorEnergy
    rw [diffuseDepartureFoot_mean_eq E hρ]
  obtain ⟨hF_le, hobs_ge⟩ := diffuseDeparture_increment_bounds E hρ hs hgeo
  have hweak : τ * (ell * Fsq ν X₀) < s * ((E.n / 2) * diffuseEta E * ρ) := by
    have hell : 0 ≤ ell := le_max_left 0 (-lam)
    have hF0 : 0 ≤ Fsq ν X₀ := by unfold Fsq; positivity
    have h1 : τ * (ell * Fsq ν X₀) ≤ (2 * s) * (ell * (2 * (diffuseEta E * ρ) ^ 2)) :=
      mul_le_mul hτ_le_2s.le (mul_le_mul_of_nonneg_left hF_le hell) (mul_nonneg hell hF0) (by linarith only [hs])
    have h2 : 4 * ell * diffuseEta E * ρ < E.n / 2 := hsmall
    nlinarith only [h1, mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 (mul_pos hη hρ)) hs]
  have hC_lt : C * ((s * E.speed) ^ 2 + (s * E.speed) ^ 2) < s * ((E.n / 2) * diffuseEta E * ρ) := by
    have h1 : (2 * C * E.speed ^ 2) * s ≤ (2 * |C| * E.speed ^ 2) * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) (sq_nonneg _)) hs.le
    nlinarith only [mul_lt_mul_of_pos_left (h1.trans_lt hquad) hs]
  have hsq_nonneg : 0 ≤ s ^ 2 * (1 + E.n ^ 2) / 2 := by positivity
  rw [heq_energy, sub_self, zero_add]
  dsimp only [ell, observedIncrement] at hweak hobs_ge ⊢
  dsimp only [X₀, B₀, ν] at hweak hobs_ge ⊢
  linarith only [hweak, hC_lt, hobs_ge, hsq_nonneg]

/-- In every ball around `δ_apex` and for every weaker modulus `lam`, one fixed
nonatomic planar-rectangle observer `ν` defeats both pure arrival and pure departure
tests (with nonatomic endpoints and zero turn) for every quadratic allowance `C` and
all sufficiently small physical step sizes `τ`. -/
theorem diffuseTaylor_common_observer_failures {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ ν : Wasserstein E.Cone 2,
      ν ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      NullSingletonClass ν.toProbabilityMeasure.toMeasure ∧
      ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
        (∃ A₁ X₁ B₁ : Wasserstein E.Cone 2,
          NullSingletonClass A₁.toProbabilityMeasure.toMeasure ∧
          NullSingletonClass X₁.toProbabilityMeasure.toMeasure ∧
          NullSingletonClass B₁.toProbabilityMeasure.toMeasure ∧
          PureTestFailure (fun μ ↦ (diffuseTaylorEnergy E μ : EReal))
            (Metric.ball (Wasserstein.dirac 2 apex) R) (fun _ _ _ ↦ 0) lam τ C
            A₁ X₁ B₁ ν) ∧
        (∃ A₀ X₀ B₀ : Wasserstein E.Cone 2,
          NullSingletonClass A₀.toProbabilityMeasure.toMeasure ∧
          NullSingletonClass X₀.toProbabilityMeasure.toMeasure ∧
          NullSingletonClass B₀.toProbabilityMeasure.toMeasure ∧
          PureTestFailure (fun μ ↦ (diffuseTaylorEnergy E μ : EReal))
            (Metric.ball (Wasserstein.dirac 2 apex) R) observedIncrement lam τ C
            A₀ X₀ B₀ ν) := by
  let ell := max 0 (-lam)
  have hell : 0 ≤ ell := le_max_left 0 (-lam)
  have hη : 0 < diffuseEta E := (diffuseEta_bounds E).1
  have hG : 0 < (1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β :=
    mul_pos (mul_pos (mul_pos (by norm_num) E.book.epsilon_spec.1) hη) E.book.sin_pos
  have hn : 0 < E.n / 2 := half_pos (E.slope_pos 2)
  let ρ := min (R / 4) (min (((1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β) / (2 * (8 + 16 * ell)))
    ((E.n / 2) / (2 * (1 + 4 * ell * diffuseEta E))))
  have hρ : 0 < ρ :=
    lt_min (by positivity) (lt_min (div_pos hG (by linarith only [hell]))
      (div_pos hn (by nlinarith only [hell, hη])))
  have h3ρ : 3 * ρ < R := by
    have h1 : ρ ≤ R / 4 := min_le_left _ _
    linarith only [h1, hR]
  have harr_small : (8 + 16 * ell) * ρ < (1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β := by
    have h1 : ρ ≤ ((1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β) / (2 * (8 + 16 * ell)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < 2 * (8 + 16 * ell) := by linarith only [hell]
    have h2 : (2 * (8 + 16 * ell)) * ρ ≤ (1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β := by
      rwa [le_div_iff₀ hpos, mul_comm] at h1
    nlinarith only [h2, hG]
  have hdep_small : 4 * ell * diffuseEta E * ρ < E.n / 2 := by
    have h1 : ρ ≤ (E.n / 2) / (2 * (1 + 4 * ell * diffuseEta E)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 * (1 + 4 * ell * diffuseEta E) := by nlinarith only [hell, hη]
    have h2 : (2 * (1 + 4 * ell * diffuseEta E)) * ρ ≤ E.n / 2 := by
      rwa [le_div_iff₀ hpos, mul_comm] at h1
    nlinarith only [h2, hn, hρ]
  refine ⟨diffuseObserver E hρ, ?_, diffuseObserver_null_singletons E hρ, fun C ↦ ?_⟩
  · rw [Metric.mem_ball]
    linarith only [diffuseObserver_dist_dirac E hρ, h3ρ, hρ]
  · obtain ⟨τa, hτa, hA⟩ := diffuseArrival_failure_at_scale E hρ h3ρ harr_small C
    obtain ⟨τd, hτd, hD⟩ := diffuseDeparture_failure_at_scale E hρ h3ρ hdep_small C
    exact ⟨min τa τd, lt_min hτa hτd, fun τ hτ hlt ↦
      ⟨hA τ hτ (lt_of_lt_of_le hlt (min_le_left _ _)),
       hD τ hτ (lt_of_lt_of_le hlt (min_le_right _ _))⟩⟩

end CurvatureSign.Transport
