module

public import CurvatureSign.Transport.DiffuseTaylorObserver
public import CurvatureSign.GraphCones.TaylorArrivalTest

/-!
# Pure arrival obstruction for the diffuse Taylor energy

Along the radial segment of anchors in the incoming ray, all mass moves into wedge 1
at the exact physical step `τ`, with straight continuation to twice the displacement.
Against the planar-rectangle observer in wedge 2, gluing an optimal coupling of
`(X₁, ν)` with the straight arrival plan produces a linear-in-`s * ρ` excess that
defeats every pure arrival credit for all small physical step sizes `τ`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec3
open EVIPaper.PhysicalCone GraphCone GraphCone.TetrahedralCycle MetricFlows
open scoped NNReal unitInterval

theorem PureTestFailure.of_midpoint_with_geodesics {X : Type*} [MetricSpace X]
    {φ : X → ℝ} {K : Set X} {S : X → X → X → ℝ} {lam τ C : ℝ} {a x b w : X}
    {ξ ζ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) (hη : IsGeodesicBetween η x w)
    (hτ : 0 < τ) (hK : a ∈ K ∧ x ∈ K ∧ b ∈ K ∧ w ∈ K)
    (hstep : IsMMStep (fun y ↦ (φ y : EReal)) τ a x)
    (hbal : dist x a = dist x b) (hstraight : dist a b = dist x a + dist x b)
    (hgap : τ * (φ w - φ x + max 0 (-lam) * Fsq w x) + C * (dist x a ^ 2 + dist x b ^ 2) <
      assignedIncrement S a x b w) :
    PureTestFailure (fun y ↦ (φ y : EReal)) K S lam τ C a x b w := by
  refine ⟨hK, hstep, ⟨ξ, ζ, η, hξ, hζ, hη⟩, ?_⟩
  intro α β η' hα hβ I hI B hB L
  apply not_staticTestAt_of_cap_lt (fun _ ↦ EReal.coe_ne_bot _) hτ hI
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) hstep _ hB
  simpa only [zero_turn_at_midpoint hα hβ hbal hstraight, sqrt_zero, zero_add, dist_comm a x,
    EReal.toReal_coe] using! hgap

/-- Second-order Taylor upper bound for `potentialTransform`, using `f'' ≤ 1/2`. -/
theorem potentialTransform_taylor_upper (x y : ℝ) :
    potentialTransform y - potentialTransform x ≤
      potentialRate x * (y - x) + (1 / 4) * (y - x) ^ 2 := by
  have hrate_deriv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ potentialRate u - (1 / 2) * u) (deriv potentialRate t - 1 / 2) t := by
    have h1 : HasDerivAt potentialRate (deriv potentialRate t) t := by
      rw [(hasDerivAt_potentialRate t).deriv]
      exact hasDerivAt_potentialRate t
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (1 / 2 : ℝ)
    exact h1.sub h2
  have hrate_anti : Antitone (fun t : ℝ ↦ potentialRate t - (1 / 2) * t) := by
    apply antitone_of_deriv_nonpos (fun t ↦ (hrate_deriv t).differentiableAt)
    intro t
    rw [(hrate_deriv t).deriv]
    linarith only [(potentialRate_deriv_bounds t).2]
  let g (t : ℝ) : ℝ :=
    potentialTransform t - potentialTransform x - potentialRate x * (t - x) - (1 / 4) * (t - x) ^ 2
  have hg_deriv (t : ℝ) : HasDerivAt g (potentialRate t - potentialRate x - (1 / 2) * (t - x)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ potentialTransform u - potentialTransform x) (potentialRate t) t :=
      (hasDerivAt_potentialTransform t).sub_const (potentialTransform x)
    have h2 : HasDerivAt (fun u : ℝ ↦ potentialRate x * (u - x)) (potentialRate x) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const x).const_mul (potentialRate x)
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℝ) * (u - x) ^ 2) ((1 / 2) * (t - x)) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ (u - x) ^ 2) (2 * (t - x)) t := by
        convert ((hasDerivAt_id' t).sub_const x).pow 2 using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      convert hp.const_mul (1 / 4 : ℝ) using 1
      ring
    exact (h1.sub h2).sub h3
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
  have hg0 : g x = 0 := by simp [g]
  suffices h : g y ≤ 0 by
    dsimp only [g] at h
    linarith only [h]
  rcases le_total x y with hxy | hyx
  · have hanti : AntitoneOn g (Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x) hg_cont.continuousOn
      · exact fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        have htx : x < t := by simpa only [interior_Ici, mem_Ioi] using ht
        have hle := hrate_anti htx.le
        dsimp only at hle
        linarith only [hle]
    exact (hanti le_rfl hxy hxy).trans_eq hg0
  · have hmono : MonotoneOn g (Iic x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic x) hg_cont.continuousOn
      · exact fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        have htx : t < x := by simpa only [interior_Iic, mem_Iio] using ht
        have hle := hrate_anti htx.le
        dsimp only at hle
        linarith only [hle]
    exact (hmono hyx le_rfl hyx).trans_eq hg0

variable (E : TaylorPotential)

theorem vector_eq_terminalVector (a b : ℝ) :
    E.book.vector a b = E.book.terminalVector (a * cos E.book.β + b) (a * sin E.book.β) := by
  apply Complex.ext <;> simp only [ThetaBook.vector, ThetaBook.terminalVector]
  · linear_combination -a * sin_sq_add_cos_sq E.book.β
  · ring

theorem cycleChart_vector_zero (side : Bool) {r : ℝ} (hr : 0 ≤ r) :
    E.cycleChart side (E.book.vector r 0) = rayPoint (midpoint E.pos) r := by
  apply dist_eq_zero.mp
  have hon : E.onCycle (rayPoint (midpoint E.pos) r) :=
    E.ray_onCycle ⟨_, (triangle_coordinates E.pos).1⟩ hr
  rw [E.dist_onCycle (E.cycleChart_mem _ _) hon,
    E.intoTheta_chart side (E.book.vector_mem hr le_rfl)]
  have h1 : E.intoTheta (rayPoint (midpoint E.pos) r) = E.book.anchor r := by
    unfold TaylorPotential.intoTheta
    rw [coneLift_ray _ _ hr, coneLift_ray _ _ hr,
      ← (triangle_coordinates E.pos).1, phase_embedding, E.book.lowEmbedding_initial]
    rfl
  rw [h1]
  have h2 : (E.book.edge (if side then E.book.firstPage else E.book.observerPage)).chart
      (E.book.vector r 0) = E.book.anchor r :=
    E.book.chartPoint_anchor (if side then E.book.firstPage else E.book.observerPage) hr
  rw [h2, dist_self]

/-- Forward particle along the straight arrival path in wedge 1 at displacement `2 s`. -/
noncomputable def diffuseArrivalForwardParticle (s : ℝ) (p : I × I) : E.Cone :=
  E.cycleChart true (E.book.vector (s * diffuseParameter E p.1) (2 * s))

/-- Linear interpolation along the wedge-1 arrival ray at factor `c ≥ 0`. -/
noncomputable def diffuseArrivalRayParticle (s c : ℝ) (p : I × I) : E.Cone :=
  E.cycleChart true (E.book.vector (s * diffuseParameter E p.1) (c * s))

theorem diffuseArrivalRayParticle_dist {s c₁ c₂ : ℝ} (hs : 0 ≤ s) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (p q : I × I) :
    dist (diffuseArrivalRayParticle E s c₁ p) (diffuseArrivalRayParticle E s c₂ q) ^ 2 =
      (s * diffuseParameter E p.1 - s * diffuseParameter E q.1) ^ 2 +
      2 * (s * diffuseParameter E p.1 - s * diffuseParameter E q.1) * ((c₁ - c₂) * s) * cos E.book.β +
      ((c₁ - c₂) * s) ^ 2 := by
  have hp : 0 ≤ s * diffuseParameter E p.1 := mul_nonneg hs (diffuseParameter_bounds E p.1).1.le
  have hq : 0 ≤ s * diffuseParameter E q.1 := mul_nonneg hs (diffuseParameter_bounds E q.1).1.le
  rw [diffuseArrivalRayParticle, diffuseArrivalRayParticle,
    E.dist_onCycle (E.cycleChart_mem _ _) (E.cycleChart_mem _ _),
    E.intoTheta_chart true (E.book.vector_mem hp (mul_nonneg hc₁ hs)),
    E.intoTheta_chart true (E.book.vector_mem hq (mul_nonneg hc₂ hs))]
  simp only [↓reduceIte]
  rw [(E.book.edge E.book.firstPage).dist_chart E.book.short.le
    (E.book.vector_mem hp (mul_nonneg hc₁ hs))
    (E.book.vector_mem hq (mul_nonneg hc₂ hs)),
    dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, ThetaBook.vector]
  linear_combination ((c₁ - c₂) * s) ^ 2 * sin_sq_add_cos_sq E.book.β

theorem diffuseArrivalRayParticle_measurable {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Measurable (diffuseArrivalRayParticle E s c) := by
  have hcont : Continuous (diffuseArrivalRayParticle E s c) := by
    have hparam : Continuous (fun p : I × I ↦ s * diffuseParameter E p.1) := by
      unfold diffuseParameter; fun_prop
    rw [Metric.continuous_iff] at hparam ⊢
    intro p ε hε
    obtain ⟨δ, hδ, H⟩ := hparam p ε hε
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    have hd : dist (diffuseArrivalRayParticle E s c q) (diffuseArrivalRayParticle E s c p) =
        dist (s * diffuseParameter E q.1) (s * diffuseParameter E p.1) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [diffuseArrivalRayParticle_dist E hs hc hc q p, Real.dist_eq, sq_abs]
      ring
    rw [hd]
    exact H q hq
  exact hcont.measurable

theorem diffuseArrivalRayParticle_bound {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (p : I × I) :
    dist (diffuseArrivalRayParticle E s c p) apex ≤ (1 / 2 + c) * s := by
  have hp : 0 ≤ s * diffuseParameter E p.1 := mul_nonneg hs (diffuseParameter_bounds E p.1).1.le
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have hmem := E.book.vector_mem hp hcs
  rw [diffuseArrivalRayParticle, dist_apex_right, ← E.intoTheta_radius,
    E.intoTheta_chart true hmem]
  simp only [↓reduceIte]
  rw [E.book.radius_chart]
  have hnorm : ‖E.book.vector (s * diffuseParameter E p.1) (c * s)‖ ≤
      s * diffuseParameter E p.1 + c * s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ThetaBook.vector]
    have hcos : cos E.book.β ≤ 1 := cos_le_one _
    have hprod : 0 ≤ 2 * (s * diffuseParameter E p.1) * (c * s) := by positivity
    have hsq : (s * diffuseParameter E p.1 + c * s * cos E.book.β) *
          (s * diffuseParameter E p.1 + c * s * cos E.book.β) +
        (c * s * sin E.book.β) * (c * s * sin E.book.β) =
        (s * diffuseParameter E p.1) ^ 2 +
          2 * (s * diffuseParameter E p.1) * (c * s) * cos E.book.β + (c * s) ^ 2 := by
      linear_combination (c * s) ^ 2 * sin_sq_add_cos_sq E.book.β
    rw [hsq]
    nlinarith only [mul_le_mul_of_nonneg_left hcos hprod]
  have hparam := (diffuseParameter_bounds E p.1).2.1
  nlinarith only [hnorm, mul_le_mul_of_nonneg_left hparam hs]

/-- Forward arrival law at displacement `2 s` in wedge 1. -/
noncomputable def diffuseArrivalForwardLaw {s : ℝ} (hs : 0 < s) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw (diffuseArrivalRayParticle_measurable E hs.le (by norm_num : (0 : ℝ) ≤ 2))
    apex (diffuseArrivalRayParticle_bound E hs.le (by norm_num : (0 : ℝ) ≤ 2))

theorem diffuseArrivalForwardLaw_dist_dirac {s : ℝ} (hs : 0 < s) :
    dist (diffuseArrivalForwardLaw E hs) (Wasserstein.dirac 2 apex) ≤ 5 * s / 2 := by
  have h := boundedParticleLaw_dist_dirac diffuseSquareLaw
    (diffuseArrivalRayParticle_measurable E hs.le (by norm_num : (0 : ℝ) ≤ 2))
    apex (diffuseArrivalRayParticle_bound E hs.le (by norm_num : (0 : ℝ) ≤ 2))
  simpa only [diffuseArrivalForwardLaw, show (1 / 2 + 2 : ℝ) * s = 5 * s / 2 by ring] using h

theorem diffuseArrivalForwardLaw_null_singletons {s : ℝ} (hs : 0 < s) :
    NullSingletonClass (diffuseArrivalForwardLaw E hs).toProbabilityMeasure.toMeasure := by
  constructor
  intro y
  change (diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s 2)) {y} = 0
  rw [Measure.map_apply (diffuseArrivalRayParticle_measurable E hs.le (by norm_num))
    (measurableSet_singleton y)]
  let f (u : I) : E.Cone := E.cycleChart true (E.book.vector (s * diffuseParameter E u) (2 * s))
  have hinj : Function.Injective f := by
    intro u v eq
    have hd := diffuseArrivalRayParticle_dist E hs.le (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 2) (u, 0) (v, 0)
    change dist (f u) (f v) ^ 2 = _ at hd
    rw [eq, dist_self, zero_pow (by decide : 2 ≠ 0)] at hd
    have hdiff : s * diffuseParameter E u = s * diffuseParameter E v := by
      nlinarith only [hd]
    exact diffuseParameter_injective E (mul_left_cancel₀ hs.ne' hdiff)
  have hsub : (f ⁻¹' {y}).Subsingleton := fun _ hx _ hy ↦ hinj (hx.trans hy.symm)
  have hpre : diffuseArrivalRayParticle E s 2 ⁻¹' {y} = (f ⁻¹' {y}) ×ˢ univ := by
    ext p; simp [diffuseArrivalRayParticle, f]
  change ((volume : Measure I).prod volume) _ = 0
  rw [hpre, Measure.prod_prod, hsub.measure_zero, zero_mul]

private theorem selected_one_eq (s : ℝ) (p : I × I) :
    diffuseSelectedParticle E s 1 p = diffuseArrivalRayParticle E s 1 p := by
  have hle : p.2 ≤ 1 := p.2.2.2
  simp only [diffuseSelectedParticle, hle, ↓reduceIte, diffuseParticlePoint,
    diffuseArrivalRayParticle, one_mul]

private theorem source_eq_ray_zero {s : ℝ} (hs : 0 ≤ s) (p : I × I) :
    diffuseSourceParticle E s p = diffuseArrivalRayParticle E s 0 p := by
  simp only [diffuseSourceParticle, diffuseParticleAnchor, diffuseArrivalRayParticle, zero_mul]
  exact (cycleChart_vector_zero E true (mul_nonneg hs (diffuseParameter_bounds E p.1).1.le)).symm

/-- Exact straight-midpoint distances for the diffuse arrival triple `(A, X₁, B₁)`. -/
theorem diffuseArrival_lengths {s : ℝ} (hs : 0 < s) :
    dist (diffuseSplitLaw E hs 1) (diffuseInitialLaw E hs) = s ∧
    dist (diffuseSplitLaw E hs 1) (diffuseArrivalForwardLaw E hs) = s ∧
    dist (diffuseInitialLaw E hs) (diffuseArrivalForwardLaw E hs) = 2 * s := by
  have hXA : dist (diffuseSplitLaw E hs 1) (diffuseInitialLaw E hs) ≤ s := by
    apply (sq_le_sq₀ dist_nonneg hs.le).mp
    have h := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseSelectedParticle_measurable E hs 1) (diffuseSourceParticle_measurable E hs)
      (μ := diffuseSplitLaw E hs 1) (ν := diffuseInitialLaw E hs) rfl rfl
    refine h.trans_eq ?_
    have hpt (p : I × I) : dist (diffuseSelectedParticle E s 1 p) (diffuseSourceParticle E s p) ^ 2 = s ^ 2 := by
      rw [selected_one_eq E s p, source_eq_ray_zero E hs.le p,
        diffuseArrivalRayParticle_dist E hs.le zero_le_one le_rfl p p]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  have hXB : dist (diffuseSplitLaw E hs 1) (diffuseArrivalForwardLaw E hs) ≤ s := by
    apply (sq_le_sq₀ dist_nonneg hs.le).mp
    have h := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseSelectedParticle_measurable E hs 1)
      (diffuseArrivalRayParticle_measurable E hs.le (by norm_num : (0 : ℝ) ≤ 2))
      (μ := diffuseSplitLaw E hs 1) (ν := diffuseArrivalForwardLaw E hs) rfl rfl
    refine h.trans_eq ?_
    have hpt (p : I × I) :
        dist (diffuseSelectedParticle E s 1 p) (diffuseArrivalRayParticle E s 2 p) ^ 2 = s ^ 2 := by
      rw [selected_one_eq E s p,
        diffuseArrivalRayParticle_dist E hs.le zero_le_one (by norm_num : (0 : ℝ) ≤ 2) p p]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  have hAB : 2 * s ≤ dist (diffuseInitialLaw E hs) (diffuseArrivalForwardLaw E hs) := by
    have hlip := meanPotential_lipschitz (termU_lipschitz E)
    have hdiff := hlip.dist_le_mul (diffuseArrivalForwardLaw E hs) (diffuseInitialLaw E hs)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at hdiff
    obtain ⟨IA, hA⟩ := mapped_meanPotential (termU_lipschitz E) diffuseSquareLaw
      (diffuseSourceParticle_measurable E hs) (μ := diffuseInitialLaw E hs) rfl
    obtain ⟨IB, hB⟩ := mapped_meanPotential (termU_lipschitz E) diffuseSquareLaw
      (diffuseArrivalRayParticle_measurable E hs.le (by norm_num : (0 : ℝ) ≤ 2))
      (μ := diffuseArrivalForwardLaw E hs) rfl
    have hmean : meanPotential (termU E) (diffuseArrivalForwardLaw E hs) -
        meanPotential (termU E) (diffuseInitialLaw E hs) = 2 * s := by
      rw [← hB, ← hA, ← integral_sub IB IA]
      have hpt (p : I × I) :
          termU E (diffuseArrivalRayParticle E s 2 p) - termU E (diffuseSourceParticle E s p) = 2 * s := by
        rw [source_eq_ray_zero E hs.le p, diffuseArrivalRayParticle, diffuseArrivalRayParticle,
          (termUV_vector E true (mul_nonneg hs.le (diffuseParameter_bounds E p.1).1.le) (by positivity)).1,
          (termUV_vector E true (mul_nonneg hs.le (diffuseParameter_bounds E p.1).1.le) (by positivity)).1]
        ring
      simp only [hpt, integral_const, probReal_univ, one_smul]
    rw [hmean, abs_of_pos (by linarith only [hs])] at hdiff
    exact hdiff
  have htri := dist_triangle (diffuseInitialLaw E hs) (diffuseSplitLaw E hs 1) (diffuseArrivalForwardLaw E hs)
  rw [dist_comm (diffuseInitialLaw E hs) (diffuseSplitLaw E hs 1)] at htri
  exact ⟨by linarith only [hXA, hXB, hAB, htri],
    by linarith only [hXA, hXB, hAB, htri],
    by linarith only [hXA, hXB, hAB, htri]⟩

private theorem sin_sub_cos_lt_two (θ : ℝ) : sin θ - cos θ < 2 := by
  have h : (sin θ - cos θ) ^ 2 ≤ 2 := by
    nlinarith only [sin_sq_add_cos_sq θ, sq_nonneg (sin θ + cos θ)]
  nlinarith only [h, sq_nonneg (sin θ - cos θ - 2)]

/-- Explicit Wasserstein geodesics from `X₁` to `A`, `B₁`, and `ν`. -/
theorem diffuseArrival_geodesics {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    (∃ ξ, IsGeodesicBetween ξ (diffuseSplitLaw E hs 1) (diffuseInitialLaw E hs)) ∧
    (∃ ζ, IsGeodesicBetween ζ (diffuseSplitLaw E hs 1) (diffuseArrivalForwardLaw E hs)) ∧
    (∃ η, IsGeodesicBetween η (diffuseSplitLaw E hs 1) (diffuseObserver E hρ)) := by
  obtain ⟨hXA, hXB, _⟩ := diffuseArrival_lengths E hs
  refine ⟨?_, ?_, ?_⟩
  · let γ (t : ℝ) : Wasserstein E.Cone 2 :=
      boundedParticleLaw diffuseSquareLaw
        (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 - t)))
        apex (diffuseArrivalRayParticle_bound E hs.le (le_max_left 0 (1 - t)))
    have h0 : γ 0 = diffuseSplitLaw E hs 1 := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s (max 0 (1 - 0))) =
        diffuseSquareLaw.toMeasure.map (diffuseSelectedParticle E s 1)
      have h1 : max (0 : ℝ) (1 - 0) = 1 := by norm_num
      rw [h1]
      exact Measure.map_congr (ae_of_all _ fun p ↦ (selected_one_eq E s p).symm)
    have h1 : γ 1 = diffuseInitialLaw E hs := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s (max 0 (1 - 1))) =
        diffuseSquareLaw.toMeasure.map (diffuseSourceParticle E s)
      have h0' : max (0 : ℝ) (1 - 1) = 0 := by norm_num
      rw [h0']
      exact Measure.map_congr (ae_of_all _ fun p ↦ (source_eq_ray_zero E hs.le p).symm)
    refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
    intro t₁ ht₁ t₂ ht₂
    rw [h0, h1, hXA]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hs.le)).mp
    have hbound := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 - t₁)))
      (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 - t₂)))
      (μ := γ t₁) (ν := γ t₂) rfl rfl
    refine hbound.trans_eq ?_
    have hc1 : max (0 : ℝ) (1 - t₁) = 1 - t₁ := max_eq_right (by linarith only [ht₁.2])
    have hc2 : max (0 : ℝ) (1 - t₂) = 1 - t₂ := max_eq_right (by linarith only [ht₂.2])
    have hpt (p : I × I) :
        dist (diffuseArrivalRayParticle E s (max 0 (1 - t₁)) p)
          (diffuseArrivalRayParticle E s (max 0 (1 - t₂)) p) ^ 2 = (|t₂ - t₁| * s) ^ 2 := by
      rw [diffuseArrivalRayParticle_dist E hs.le (le_max_left 0 _) (le_max_left 0 _) p p,
        hc1, hc2, mul_pow |t₂ - t₁| s, sq_abs]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  · let γ (t : ℝ) : Wasserstein E.Cone 2 :=
      boundedParticleLaw diffuseSquareLaw
        (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 + t)))
        apex (diffuseArrivalRayParticle_bound E hs.le (le_max_left 0 (1 + t)))
    have h0 : γ 0 = diffuseSplitLaw E hs 1 := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s (max 0 (1 + 0))) =
        diffuseSquareLaw.toMeasure.map (diffuseSelectedParticle E s 1)
      have h1 : max (0 : ℝ) (1 + 0) = 1 := by norm_num
      rw [h1]
      exact Measure.map_congr (ae_of_all _ fun p ↦ (selected_one_eq E s p).symm)
    have h1 : γ 1 = diffuseArrivalForwardLaw E hs := by
      apply Wasserstein.ext'
      apply Subtype.ext
      change diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s (max 0 (1 + 1))) =
        diffuseSquareLaw.toMeasure.map (diffuseArrivalRayParticle E s 2)
      have h2 : max (0 : ℝ) (1 + 1) = 2 := by norm_num
      rw [h2]
    refine ⟨γ, IsGeodesic.of_dist_le ?_, h0, h1⟩
    intro t₁ ht₁ t₂ ht₂
    rw [h0, h1, hXB]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hs.le)).mp
    have hbound := wasserstein_sq_le_particle_cost diffuseSquareLaw
      (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 + t₁)))
      (diffuseArrivalRayParticle_measurable E hs.le (le_max_left 0 (1 + t₂)))
      (μ := γ t₁) (ν := γ t₂) rfl rfl
    refine hbound.trans_eq ?_
    have hc1 : max (0 : ℝ) (1 + t₁) = 1 + t₁ := max_eq_right (by linarith only [ht₁.1])
    have hc2 : max (0 : ℝ) (1 + t₂) = 1 + t₂ := max_eq_right (by linarith only [ht₂.1])
    have hpt (p : I × I) :
        dist (diffuseArrivalRayParticle E s (max 0 (1 + t₁)) p)
          (diffuseArrivalRayParticle E s (max 0 (1 + t₂)) p) ^ 2 = (|t₂ - t₁| * s) ^ 2 := by
      rw [diffuseArrivalRayParticle_dist E hs.le (le_max_left 0 _) (le_max_left 0 _) p p,
        hc1, hc2, mul_pow |t₂ - t₁| s, sq_abs]
      ring
    simp only [hpt, integral_const, probReal_univ, one_smul]
  · apply exists_wasserstein_geodesic_of_chord (measurable_unfoldedChord E)
    intro plan opt
    let S₁ : Set E.Cone := range (diffuseArrivalRayParticle E s 1)
    let S₂ : Set E.Cone := range (observerPoint E ρ)
    have hS₁_meas : MeasurableSet S₁ := by
      have hcont : Continuous (diffuseArrivalRayParticle E s 1) := by
        have hparam : Continuous (fun p : I × I ↦ s * diffuseParameter E p.1) := by
          unfold diffuseParameter; fun_prop
        rw [Metric.continuous_iff] at hparam ⊢
        intro p ε hε
        obtain ⟨δ, hδ, H⟩ := hparam p ε hε
        refine ⟨δ, hδ, fun q hq ↦ ?_⟩
        have hd : dist (diffuseArrivalRayParticle E s 1 q) (diffuseArrivalRayParticle E s 1 p) =
            dist (s * diffuseParameter E q.1) (s * diffuseParameter E p.1) := by
          apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
          rw [diffuseArrivalRayParticle_dist E hs.le zero_le_one zero_le_one q p, Real.dist_eq, sq_abs]
          ring
        rw [hd]
        exact H q hq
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
        change (diffuseSquareLaw.toMeasure.map (diffuseSelectedParticle E s 1)) S₁ᶜ = 0
        rw [Measure.map_apply (diffuseSelectedParticle_measurable E hs 1) hS₁_meas.compl]
        have hemp : diffuseSelectedParticle E s 1 ⁻¹' S₁ᶜ = ∅ := by
          ext q
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
          exact ⟨q, (selected_one_eq E s q).symm⟩
        rw [hemp, measure_empty]
      rw [Measure.fst, Measure.map_apply measurable_fst hS₁_meas.compl] at hm
      exact measure_mono_null (fun p hp ↦ hp) hm
    have ae2 : ∀ᵐ p ∂plan.toMeasure, p.2 ∈ S₂ := by
      have hm : plan.toMeasure.snd S₂ᶜ = 0 := by
        rw [opt.1.2]
        change (diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) S₂ᶜ = 0
        rw [Measure.map_apply (observerPoint_measurable E ρ) hS₂_meas.compl]
        have hemp : observerPoint E ρ ⁻¹' S₂ᶜ = ∅ := by
          ext q
          simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
          exact ⟨q, rfl⟩
        rw [hemp, measure_empty]
      rw [Measure.snd, Measure.map_apply measurable_snd hS₂_meas.compl] at hm
      exact measure_mono_null (fun p hp ↦ hp) hm
    filter_upwards [ae1, ae2] with p hp1 hp2
    rcases hp1 with ⟨q₁, hq₁⟩
    rcases hp2 with ⟨q₂, hq₂⟩
    have hp_b := diffuseParameter_bounds E q₁.1
    have hq_b := observerUV_bounds E hρ q₂
    have hv₁ : 0 ≤ s * diffuseParameter E q₁.1 * sin E.book.β :=
      mul_nonneg (mul_nonneg hs.le hp_b.1.le) E.book.sin_pos.le
    have hu₁ : s * diffuseParameter E q₁.1 * sin E.book.β <
        s * diffuseParameter E q₁.1 * cos E.book.β + s := by
      have hdiff : sin E.book.β - cos E.book.β < 2 := sin_sub_cos_lt_two E.book.β
      have hpos_sc : 0 < sin E.book.β - cos E.book.β := by linarith only [E.book.sin_pos, E.book.cos_neg]
      have h1 : diffuseParameter E q₁.1 * (sin E.book.β - cos E.book.β) < 1 := by
        calc diffuseParameter E q₁.1 * (sin E.book.β - cos E.book.β)
            ≤ (1 / 2) * (sin E.book.β - cos E.book.β) :=
              mul_le_mul_of_nonneg_right hp_b.2.1 hpos_sc.le
          _ < (1 / 2) * 2 := by linarith only [hdiff]
          _ = 1 := by norm_num
      nlinarith only [mul_lt_mul_of_pos_left h1 hs]
    have hv₂ : 0 ≤ observerV E ρ q₂ := (mul_pos (diffuseEta_bounds E).1 hρ).le.trans hq_b.2.2.1
    have hp1' : p.1 = E.cycleChart true
        (E.book.terminalVector (s * diffuseParameter E q₁.1 * cos E.book.β + s)
          (s * diffuseParameter E q₁.1 * sin E.book.β)) := by
      rw [← hq₁, diffuseArrivalRayParticle, one_mul,
        vector_eq_terminalVector E (s * diffuseParameter E q₁.1) s]
    have hp2' : p.2 = E.cycleChart false
        (E.book.terminalVector (observerU E ρ q₂) (observerV E ρ q₂)) := by
      rw [← hq₂, observerPoint_eq E hρ q₂]
    have hgeo := unfoldedChord_isGeodesic E hv₁ hu₁ hv₂ hq_b.2.2.2.2
    rw [← hp1', ← hp2'] at hgeo
    exact hgeo

/-- Exact pointwise arrival distance-squared increment against the wedge-2 observer. -/
theorem diffuseArrival_pointwise {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (u : I) (q : I × I) :
    1 / 2 * (dist (diffuseParticlePoint E true s u) (observerPoint E ρ q) ^ 2 -
      dist (diffuseParticleAnchor E s u) (observerPoint E ρ q) ^ 2) =
    s * (E.energy (observerPoint E ρ q) - E.energy (diffuseParticlePoint E true s u)) -
      s ^ 2 / 2 + 2 * s * diffuseParameter E u * observerV E ρ q * sin E.book.β := by
  have hp_b := diffuseParameter_bounds E u
  have hq_b := observerUV_bounds E hρ q
  have hη := (diffuseEta_bounds E).1
  let u₁ := s * diffuseParameter E u * cos E.book.β + s
  let v₁ := s * diffuseParameter E u * sin E.book.β
  let u₂ := observerU E ρ q
  let v₂ := observerV E ρ q
  have hv₁ : 0 ≤ v₁ := mul_nonneg (mul_nonneg hs.le hp_b.1.le) E.book.sin_pos.le
  have hu₁ : v₁ < u₁ := by
    have hdiff : sin E.book.β - cos E.book.β < 2 := sin_sub_cos_lt_two E.book.β
    have hpos_sc : 0 < sin E.book.β - cos E.book.β := by linarith only [E.book.sin_pos, E.book.cos_neg]
    have h1 : diffuseParameter E u * (sin E.book.β - cos E.book.β) < 1 := by
      calc diffuseParameter E u * (sin E.book.β - cos E.book.β)
          ≤ (1 / 2) * (sin E.book.β - cos E.book.β) := mul_le_mul_of_nonneg_right hp_b.2.1 hpos_sc.le
        _ < (1 / 2) * 2 := by linarith only [hdiff]
        _ = 1 := by norm_num
    dsimp only [u₁, v₁]
    nlinarith only [mul_lt_mul_of_pos_left h1 hs]
  have hv₂ : 0 ≤ v₂ := (mul_pos hη hρ).le.trans hq_b.2.2.1
  have hu₂ : 0 ≤ u₂ := hρ.le.trans hq_b.1
  have hdx : dist (diffuseParticlePoint E true s u) (observerPoint E ρ q) ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ + v₂) ^ 2 := by
    rw [diffuseParticlePoint, vector_eq_terminalVector E (s * diffuseParameter E u) s,
      observerPoint_eq E hρ q]
    exact dist_terminal_across E hv₁ hu₁ hv₂ hq_b.2.2.2.2
  have hda : dist (diffuseParticleAnchor E s u) (observerPoint E ρ q) ^ 2 =
      (u₁ - s - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
    have ha_eq : diffuseParticleAnchor E s u = E.cycleChart false (E.book.vector (s * diffuseParameter E u) 0) :=
      (cycleChart_vector_zero E false (mul_nonneg hs.le hp_b.1.le)).symm
    have hmem_a : E.book.vector (s * diffuseParameter E u) 0 ∈ closedSector E.book.β :=
      E.book.vector_mem (mul_nonneg hs.le hp_b.1.le) le_rfl
    have hmem_w : E.book.terminalVector u₂ v₂ ∈ closedSector E.book.β := E.book.terminal_mem hu₂ hv₂
    rw [ha_eq, observerPoint_eq E hρ q, E.dist_onCycle (E.cycleChart_mem _ _) (E.cycleChart_mem _ _),
      E.intoTheta_chart false hmem_a, E.intoTheta_chart false hmem_w]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(E.book.edge E.book.observerPage).dist_chart E.book.short.le hmem_a hmem_w,
      vector_eq_terminalVector E (s * diffuseParameter E u) 0,
      dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ThetaBook.terminalVector, add_zero]
    dsimp only [u₁, v₁]
    linear_combination ((s * diffuseParameter E u * cos E.book.β - u₂) ^ 2 + (v₁ - v₂) ^ 2) *
      sin_sq_add_cos_sq E.book.β
  rw [hdx, hda, observerPoint_energy E hρ q, diffuseParticle_energy E true hs u]
  dsimp only [diffuseParticleCoefficient, u₁, v₁, u₂, v₂]
  ring

/-- Glued lower bound on `observedIncrement A X₁ ν = Fsq ν X₁ - Fsq ν A`. -/
theorem diffuseArrival_observedIncrement_ge {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    s * (meanPotential E.energy (diffuseObserver E hρ) -
      meanPotential E.energy (diffuseSplitLaw E hs 1)) - s ^ 2 / 2 +
      s * E.book.epsilon * diffuseEta E * ρ * sin E.book.β ≤
      observedIncrement (diffuseInitialLaw E hs) (diffuseSplitLaw E hs 1) (diffuseObserver E hρ) := by
  let A := diffuseInitialLaw E hs
  let X₁ := diffuseSplitLaw E hs 1
  let ν := diffuseObserver E hρ
  have radon := (inferInstance : Fact (RadonSpace E.Cone)).out
  obtain ⟨β, opt⟩ := exists_mem_optimalPlans radon radon
    (continuous_distPowCost (X := E.Cone) 2).lowerSemicontinuous
    X₁.toProbabilityMeasure ν.toProbabilityMeasure
  let pairFn (p : I × I) : E.Cone × E.Cone := (diffuseSelectedParticle E s 1 p, diffuseSourceParticle E s p)
  have hpair_meas : Measurable pairFn :=
    (diffuseSelectedParticle_measurable E hs 1).prodMk (diffuseSourceParticle_measurable E hs)
  let plan0 : ProbabilityMeasure (E.Cone × E.Cone) := diffuseSquareLaw.map pairFn
  have hπ1 : plan0.toMeasure.fst = X₁.toProbabilityMeasure.toMeasure := by
    change (diffuseSquareLaw.toMeasure.map pairFn).map Prod.fst =
      diffuseSquareLaw.toMeasure.map (diffuseSelectedParticle E s 1)
    rw [Measure.map_map measurable_fst hpair_meas]; rfl
  have hπ2 : plan0.toMeasure.snd = A.toProbabilityMeasure.toMeasure := by
    change (diffuseSquareLaw.toMeasure.map pairFn).map Prod.snd =
      diffuseSquareLaw.toMeasure.map (diffuseSourceParticle E s)
    rw [Measure.map_map measurable_snd hpair_meas]; rfl
  obtain ⟨m, hm⟩ := exists_commonSourceGluing_of_tight plan0 β (hπ1.trans opt.1.1.symm)
    (by rw [opt.1.2]; exact radon.isTight _)
  let fx : E.Cone × E.Cone × E.Cone → E.Cone := Prod.fst
  let fa : E.Cone × E.Cone × E.Cone → E.Cone := fun q ↦ q.2.1
  let fw : E.Cone × E.Cone × E.Cone → E.Cone := fun q ↦ q.2.2
  have hfx : Measurable fx := measurable_fst
  have hfa : Measurable fa := measurable_fst.comp measurable_snd
  have hfw : Measurable fw := measurable_snd.comp measurable_snd
  have hL : (m.map fun q ↦ (fx q, fa q)) = plan0 := Subtype.ext hm.1
  have hR : (m.map fun q ↦ (fx q, fw q)) = β := Subtype.ext hm.2
  have margX : m.map fx = X₁.toProbabilityMeasure := by
    apply Subtype.ext
    have H := hπ1
    rw [← hL, ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hfx hfa] at H
    exact H
  have margA : m.map fa = A.toProbabilityMeasure := by
    apply Subtype.ext
    have H := hπ2
    rw [← hL, ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hfx hfa] at H
    exact H
  have margW : m.map fw = ν.toProbabilityMeasure := by
    apply Subtype.ext
    have H := opt.1.2
    rw [← hR, ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hfx hfw] at H
    exact H
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨IX, ex⟩ := mapped_meanPotential hK m hfx margX
  obtain ⟨IW, ew⟩ := mapped_meanPotential hK m hfw margW
  have C_xw := integrable_mapped_distance m hfx hfw (margX.symm ▸ X₁.hasFiniteMoment) (margW.symm ▸ ν.hasFiniteMoment)
  have C_aw := integrable_mapped_distance m hfa hfw (margA.symm ▸ A.hasFiniteMoment) (margW.symm ▸ ν.hasFiniteMoment)
  have hXν : dist X₁ ν ^ 2 = ∫ q, dist (fx q) (fw q) ^ 2 ∂m.toMeasure := by
    rw [← (optimal_iff_coupling_cost_eq opt.1).mp opt, ← hR, ProbabilityMeasure.toMeasure_map,
      integral_map (hfx.prodMk hfw).aemeasurable
        (show AEStronglyMeasurable (fun p : E.Cone × E.Cone ↦ dist p.1 p.2 ^ 2) _ from
          (by fun_prop : Measurable _).aestronglyMeasurable)]
  have hAν : dist A ν ^ 2 ≤ ∫ q, dist (fa q) (fw q) ^ 2 ∂m.toMeasure :=
    wasserstein_sq_le_particle_cost m hfa hfw margA margW
  have hobs : ∫ q, (1 / 2 * (dist (fx q) (fw q) ^ 2 - dist (fa q) (fw q) ^ 2)) ∂m.toMeasure ≤
      observedIncrement A X₁ ν := by
    rw [integral_const_mul, integral_sub C_xw C_aw, ← hXν]
    unfold observedIncrement Fsq
    linarith only [hAν]
  -- Support concentration of m on range(pairFn) and range(observerPoint E ρ)
  let S_pair : Set (E.Cone × E.Cone) := range pairFn
  let S_obs : Set E.Cone := range (observerPoint E ρ)
  have hpair_cont : Continuous pairFn := by
    have h1 : Continuous (diffuseSelectedParticle E s 1) := by
      have hparam : Continuous (fun p : I × I ↦ s * diffuseParameter E p.1) := by
        unfold diffuseParameter; fun_prop
      rw [Metric.continuous_iff] at hparam ⊢
      intro p ε hε
      obtain ⟨δ, hδ, H⟩ := hparam p ε hε
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩
      have hd : dist (diffuseSelectedParticle E s 1 q) (diffuseSelectedParticle E s 1 p) =
          dist (s * diffuseParameter E q.1) (s * diffuseParameter E p.1) := by
        apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
        rw [selected_one_eq E s q, selected_one_eq E s p,
          diffuseArrivalRayParticle_dist E hs.le zero_le_one zero_le_one q p, Real.dist_eq, sq_abs]
        ring
      rw [hd]; exact H q hq
    have h2 : Continuous (diffuseSourceParticle E s) := by
      have hparam : Continuous (fun p : I × I ↦ s * diffuseParameter E p.1) := by
        unfold diffuseParameter; fun_prop
      rw [Metric.continuous_iff] at hparam ⊢
      intro p ε hε
      obtain ⟨δ, hδ, H⟩ := hparam p ε hε
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩
      have hd : dist (diffuseSourceParticle E s q) (diffuseSourceParticle E s p) =
          dist (s * diffuseParameter E q.1) (s * diffuseParameter E p.1) := by
        apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
        rw [source_eq_ray_zero E hs.le q, source_eq_ray_zero E hs.le p,
          diffuseArrivalRayParticle_dist E hs.le le_rfl le_rfl q p, Real.dist_eq, sq_abs]
        ring
      rw [hd]; exact H q hq
    exact h1.prodMk h2
  have hobs_cont : Continuous (observerPoint E ρ) := by
    have hu : Continuous (observerU E ρ) := by unfold observerU; fun_prop
    have hv : Continuous (observerV E ρ) := by unfold observerV; fun_prop
    exact (continuous_terminalChart E false).comp (hu.prodMk hv)
  have hSpair_meas : MeasurableSet S_pair := (isCompact_range hpair_cont).isClosed.measurableSet
  have hSobs_meas : MeasurableSet S_obs := (isCompact_range hobs_cont).isClosed.measurableSet
  have ae_pair : ∀ᵐ q ∂m.toMeasure, (fx q, fa q) ∈ S_pair := by
    have hm' : (m.toMeasure.map (fun q ↦ (fx q, fa q))) S_pairᶜ = 0 := by
      change (m.map fun q ↦ (fx q, fa q)).toMeasure S_pairᶜ = 0
      rw [hL]
      change (diffuseSquareLaw.toMeasure.map pairFn) S_pairᶜ = 0
      rw [Measure.map_apply hpair_meas hSpair_meas.compl]
      have hemp : pairFn ⁻¹' S_pairᶜ = ∅ := by
        ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
      rw [hemp, measure_empty]
    rw [Measure.map_apply (hfx.prodMk hfa) hSpair_meas.compl] at hm'
    exact measure_mono_null (fun _ hp ↦ hp) hm'
  have ae_obs : ∀ᵐ q ∂m.toMeasure, fw q ∈ S_obs := by
    have hm' : (m.toMeasure.map fw) S_obsᶜ = 0 := by
      change (m.map fw).toMeasure S_obsᶜ = 0
      rw [margW]
      change (diffuseSquareLaw.toMeasure.map (observerPoint E ρ)) S_obsᶜ = 0
      rw [Measure.map_apply (observerPoint_measurable E ρ) hSobs_meas.compl]
      have hemp : observerPoint E ρ ⁻¹' S_obsᶜ = ∅ := by
        ext p; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]; exact ⟨p, rfl⟩
      rw [hemp, measure_empty]
    rw [Measure.map_apply hfw hSobs_meas.compl] at hm'
    exact measure_mono_null (fun _ hp ↦ hp) hm'
  let c₀ := -s ^ 2 / 2 + s * E.book.epsilon * diffuseEta E * ρ * sin E.book.β
  have hmono : (fun q ↦ s * (E.energy (fw q) - E.energy (fx q)) + c₀) ≤ᵐ[m.toMeasure]
      (fun q ↦ 1 / 2 * (dist (fx q) (fw q) ^ 2 - dist (fa q) (fw q) ^ 2)) := by
    filter_upwards [ae_pair, ae_obs] with q hp ho
    rcases hp with ⟨p₁, hp₁⟩
    rcases ho with ⟨p₂, hp₂⟩
    have hfx_eq : fx q = diffuseParticlePoint E true s p₁.1 := by
      have h := congrArg Prod.fst hp₁
      have hle : p₁.2 ≤ 1 := p₁.2.2.2
      dsimp only [pairFn, diffuseSelectedParticle] at h
      simpa only [hle, ↓reduceIte] using h.symm
    have hfa_eq : fa q = diffuseParticleAnchor E s p₁.1 := (congrArg Prod.snd hp₁).symm
    have hfw_eq : fw q = observerPoint E ρ p₂ := hp₂.symm
    rw [hfx_eq, hfa_eq, hfw_eq, diffuseArrival_pointwise E hs hρ p₁.1 p₂]
    have hε_lo : E.book.epsilon / 2 ≤ diffuseParameter E p₁.1 := by
      unfold diffuseParameter
      nlinarith only [p₁.1.2.1, E.book.epsilon_spec.1]
    have hv_lo : diffuseEta E * ρ ≤ observerV E ρ p₂ := (observerUV_bounds E hρ p₂).2.2.1
    have hprod : (E.book.epsilon / 2) * (diffuseEta E * ρ) ≤ diffuseParameter E p₁.1 * observerV E ρ p₂ :=
      mul_le_mul hε_lo hv_lo (mul_pos (diffuseEta_bounds E).1 hρ).le (diffuseParameter_bounds E p₁.1).1.le
    have hfac : 0 ≤ 2 * s * sin E.book.β := mul_nonneg (by linarith only [hs]) E.book.sin_pos.le
    dsimp only [c₀]
    nlinarith only [mul_le_mul_of_nonneg_left hprod hfac]
  have hint1 : Integrable (fun q ↦ s * (E.energy (fw q) - E.energy (fx q))) m.toMeasure :=
    (IW.sub IX).const_mul s
  have hint_lhs : Integrable (fun q ↦ s * (E.energy (fw q) - E.energy (fx q)) + c₀) m.toMeasure :=
    hint1.add (integrable_const c₀)
  have hint_rhs : Integrable (fun q ↦ 1 / 2 * (dist (fx q) (fw q) ^ 2 - dist (fa q) (fw q) ^ 2)) m.toMeasure :=
    (C_xw.sub C_aw).const_mul (1 / 2)
  have hI := (integral_mono_ae hint_lhs hint_rhs hmono).trans hobs
  rw [integral_add hint1 (integrable_const c₀), integral_const_mul,
    integral_sub IW IX, ew, ex, integral_const, probReal_univ, one_smul] at hI
  dsimp only [c₀] at hI
  linarith only [hI]

theorem diffuseArrival_failure_at_scale {R lam ρ : ℝ} (hρ : 0 < ρ) (hR : 3 * ρ < R)
    (hsmall : (8 + 16 * max 0 (-lam)) * ρ <
      (1 / 2) * E.book.epsilon * diffuseEta E * sin E.book.β) (C : ℝ) :
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      ∃ A X B : Wasserstein E.Cone 2,
        NullSingletonClass A.toProbabilityMeasure.toMeasure ∧
        NullSingletonClass X.toProbabilityMeasure.toMeasure ∧
        NullSingletonClass B.toProbabilityMeasure.toMeasure ∧
        PureTestFailure (fun μ ↦ (diffuseTaylorEnergy E μ : EReal))
          (Metric.ball (Wasserstein.dirac 2 apex) R) (fun _ _ _ ↦ 0) lam τ C
          A X B (diffuseObserver E hρ) := by
  let ell := max 0 (-lam)
  let G := E.book.epsilon * diffuseEta E * sin E.book.β
  have hG : 0 < G := mul_pos (mul_pos E.book.epsilon_spec.1 (diffuseEta_bounds E).1) E.book.sin_pos
  have hD : 0 < 1 / 2 + 2 * |C| := by linarith only [abs_nonneg C]
  let τ₀ := min (2 * ρ / 3) ((G * ρ / 2) / ((3 / 2) * (1 / 2 + 2 * |C|)))
  have hτ₀ : 0 < τ₀ := lt_min (by positivity) (div_pos (half_pos (mul_pos hG hρ)) (by positivity))
  refine ⟨τ₀, hτ₀, fun τ hτ hlt ↦ ?_⟩
  obtain ⟨s, hsI, hτ_eq⟩ := exists_potential_step_time hτ (diffuseMeanCoefficient E)
  have hs : 0 < s := lt_trans (half_pos hτ) hsI.1
  have hs_le_ρ : s < ρ := by
    have h1 : τ < 2 * ρ / 3 := lt_of_lt_of_le hlt (min_le_left _ _)
    linarith only [hsI.2, h1]
  let A := diffuseInitialLaw E hs
  let X := diffuseSplitLaw E hs 1
  let B := diffuseArrivalForwardLaw E hs
  let ν := diffuseObserver E hρ
  refine ⟨A, X, B, (diffuseLaws_null_singletons E hs 1).1, (diffuseLaws_null_singletons E hs 1).2,
    diffuseArrivalForwardLaw_null_singletons E hs, ?_⟩
  obtain ⟨⟨ξ, hξ⟩, ⟨ζ, hζ⟩, ⟨η, hη⟩⟩ := diffuseArrival_geodesics E hs hρ
  obtain ⟨hXA, hXB, hAB⟩ := diffuseArrival_lengths E hs
  have hstep : IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A X :=
    hτ_eq.symm ▸ diffuseSplitLaw_exact E hs 1
  have hball : A ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      X ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      B ∈ Metric.ball (Wasserstein.dirac 2 apex) R ∧
      ν ∈ Metric.ball (Wasserstein.dirac 2 apex) R := by
    have hAX := diffuseLaws_dist_dirac E hs 1
    have hB := diffuseArrivalForwardLaw_dist_dirac E hs
    have hν := diffuseObserver_dist_dirac E hρ
    dsimp only [A, X, B, ν]
    simp only [Metric.mem_ball]
    exact ⟨by linarith only [hAX.1, hs_le_ρ, hρ, hR],
      by linarith only [hAX.2, hs_le_ρ, hρ, hR],
      by linarith only [hB, hs_le_ρ, hρ, hR],
      by linarith only [hν, hρ, hR]⟩
  apply PureTestFailure.of_midpoint_with_geodesics hξ hζ hη hτ hball hstep
    (hXA.trans hXB.symm) (by rw [hAB, hXA, hXB]; ring)
  -- Verify strict gap inequality
  rw [arrival_increment, hXA, hXB]
  let mX := meanPotential E.energy X
  let mν := meanPotential E.energy ν
  have hmX_eq : mX = s * diffuseMeanCoefficient E := diffuseSplitLaw_mean E hs 1
  have hrate_pos : 0 < potentialRate mX := by linarith only [(potentialRate_bounds mX).1]
  have hs_eq : τ * potentialRate mX = s := by
    rw [hmX_eq, hτ_eq, div_mul_cancel₀ _ (by rw [← hmX_eq]; exact hrate_pos.ne')]
  have hτ_le_2s : τ < 2 * s := by linarith only [hsI.1]
  have htaylor : τ * (diffuseTaylorEnergy E ν - diffuseTaylorEnergy E X) ≤
      s * (mν - mX) + (s / 2) * (mν - mX) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (potentialTransform_taylor_upper mX mν) hτ.le
    change τ * (diffuseTaylorEnergy E ν - diffuseTaylorEnergy E X) ≤ _ at h1
    have h2 : τ * (potentialRate mX * (mν - mX) + (1 / 4) * (mν - mX) ^ 2) =
        s * (mν - mX) + (τ / 4) * (mν - mX) ^ 2 := by
      linear_combination (mν - mX) * hs_eq
    nlinarith only [h1, h2, hτ_le_2s, sq_nonneg (mν - mX)]
  -- Bound |mν - mX| ≤ 4 ρ
  have hmν_b := diffuseObserver_mean_bounds E hρ
  have hη_le : diffuseEta E ≤ 1 / 4 := (diffuseEta_bounds E).2.1
  have hmν_abs : |mν| ≤ 2 * ρ := abs_le.mpr ⟨by nlinarith only [hmν_b.1, hη_le, hρ], by linarith only [hmν_b.2, hρ]⟩
  have hcoeff_abs : |diffuseMeanCoefficient E| ≤ 2 := by
    unfold diffuseMeanCoefficient
    have hint : Integrable (fun p : I × I ↦ diffuseParticleCoefficient E p.1) diffuseSquareLaw.toMeasure :=
      (show Continuous (fun p : I × I ↦ diffuseParticleCoefficient E p.1) by
        unfold diffuseParticleCoefficient diffuseParameter; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt (p : I × I) : |diffuseParticleCoefficient E p.1| ≤ 2 := by
      unfold diffuseParticleCoefficient
      have hb := diffuseParameter_bounds E p.1
      have hcos : |cos E.book.β| ≤ 1 := abs_cos_le_one _
      have h1 : |diffuseParameter E p.1 * cos E.book.β| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hb.1]
        nlinarith only [hb.2.1, hcos, abs_nonneg (cos E.book.β)]
      rw [abs_neg]
      have hadd := abs_add_le (1 : ℝ) (diffuseParameter E p.1 * cos E.book.β)
      rw [abs_one] at hadd
      linarith only [hadd, h1]
    calc |∫ p : I × I, diffuseParticleCoefficient E p.1 ∂diffuseSquareLaw.toMeasure|
        ≤ ∫ p : I × I, |diffuseParticleCoefficient E p.1| ∂diffuseSquareLaw.toMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : I × I, (2 : ℝ) ∂diffuseSquareLaw.toMeasure :=
          integral_mono hint.abs (integrable_const 2) hpt
      _ = 2 := by simp only [integral_const, probReal_univ, one_smul]
  have hmX_abs : |mX| ≤ 2 * s := by
    rw [hmX_eq, abs_mul, abs_of_pos hs]
    nlinarith only [hcoeff_abs, hs]
  have hmdiff_sq : (mν - mX) ^ 2 ≤ 16 * ρ ^ 2 := by
    have h1 : |mν - mX| ≤ 4 * ρ := by
      calc |mν - mX| ≤ |mν| + |mX| := abs_sub mν mX
        _ ≤ 2 * ρ + 2 * s := add_le_add hmν_abs hmX_abs
        _ ≤ 4 * ρ := by linarith only [hs_le_ρ]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith only [h2]
  have hFsq : Fsq ν X ≤ 8 * ρ ^ 2 := by
    unfold Fsq
    have htri := dist_triangle ν (Wasserstein.dirac 2 apex) X
    rw [dist_comm (Wasserstein.dirac 2 apex) X] at htri
    have hνd : dist ν (Wasserstein.dirac 2 apex) ≤ 2 * ρ := diffuseObserver_dist_dirac E hρ
    have hXd : dist X (Wasserstein.dirac 2 apex) ≤ 3 * s / 2 := (diffuseLaws_dist_dirac E hs 1).2
    have hd : dist ν X ≤ 4 * ρ := by linarith only [htri, hνd, hXd, hs_le_ρ, hρ]
    have hsq := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_comm X ν]
    linarith only [hsq]
  have hquad_ρ : (s / 2) * (mν - mX) ^ 2 + τ * (ell * Fsq ν X) < s * (G * ρ / 2) := by
    have h1 : (s / 2) * (mν - mX) ^ 2 ≤ 8 * s * ρ ^ 2 := by nlinarith only [hmdiff_sq, hs]
    have h2 : τ * (ell * Fsq ν X) ≤ 16 * ell * s * ρ ^ 2 := by
      have hell : 0 ≤ ell := le_max_left 0 (-lam)
      have hF0 : 0 ≤ Fsq ν X := by unfold Fsq; positivity
      have h3 : τ * (ell * Fsq ν X) ≤ (2 * s) * (ell * (8 * ρ ^ 2)) :=
        mul_le_mul hτ_le_2s.le (mul_le_mul_of_nonneg_left hFsq hell) (mul_nonneg hell hF0) (by linarith only [hs])
      linarith only [h3]
    have h3 : (8 + 16 * ell) * ρ < G / 2 := by dsimp only [ell, G]; linarith only [hsmall]
    nlinarith only [h1, h2, mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 hρ) hs]
  have hquad_s : (1 / 2 + 2 * C) * s ^ 2 < s * (G * ρ / 2) := by
    have h1 : τ < (G * ρ / 2) / ((3 / 2) * (1 / 2 + 2 * |C|)) :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have h2 : (1 / 2 + 2 * |C|) * s < G * ρ / 2 := by
      have h3 : (3 / 2) * (1 / 2 + 2 * |C|) * τ < G * ρ / 2 := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at h1
      nlinarith only [h3, hsI.2, hD]
    have h4 : (1 / 2 + 2 * C) * s ≤ (1 / 2 + 2 * |C|) * s :=
      mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) hs.le
    nlinarith only [mul_lt_mul_of_pos_left (h4.trans_lt h2) hs]
  have hobs : s * (mν - mX) - s ^ 2 / 2 + s * G * ρ ≤ Fsq ν X - Fsq ν A := by
    have h := diffuseArrival_observedIncrement_ge E hs hρ
    dsimp only [observedIncrement] at h
    dsimp only [G, mX, mν, A, X, ν]
    linarith only [h]
  dsimp only [ell] at hquad_ρ ⊢
  linarith only [htaylor, hquad_ρ, hquad_s, hobs]

end CurvatureSign.Transport
