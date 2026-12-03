module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). -/

public import GradientFlows.Ch7.Wasserstein
public import GradientFlows.Ch6.LineTransport
public import EVIPaper.Found.G.Geodesic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# AGS §7.2: interpolation and constant-speed geodesics in `P_p(X)`

Formalisation of Section 7.2 (pp. 158–160, equations `(7.2.1)`–`(7.2.8)`):

* `AGS-7.2.0` (`(7.2.1)`–`(7.2.5)`): displacement interpolation maps `interpMap`, `interpPlanLeft`,
  `interpPlanRight`, `interpMeasure`, `interpWasserstein`, and their `N`-marginal versions
  `interpCoord`, `interpCoordPair`, `interpMeasureN`, `interpPlanN`.
* `AGS-7.2.1` (Lemma 7.2.1, `(7.2.6)`): for a constant-speed geodesic `c` in `P_p(X)` (`X` a
  separable Hilbert space, `p > 1`) and `t ∈ (0, 1)`, `Γ_o(c t, c 1)` and `Γ_o(c 0, c t)` are
  singletons induced by Borel transport maps from `c t`, and their composition `μ ∈ Γ_o(c 0, c 1)`
  satisfies `(7.2.6)`.
* `AGS-7.2.2` (Theorem 7.2.2, `(7.2.7)`): `t ↦ interpWasserstein γ t` is a constant-speed geodesic
  whenever `γ ∈ Γ_o(μ₀, μ₁)` (making `Wasserstein X p` a `GeodesicSpace` for `1 ≤ p` on any
  separable Radon normed space); conversely, for `1 < p` and separable Hilbert `X`, every
  constant-speed geodesic has this representation.
* `AGS-7.2.3` (`(7.2.8)`): on `X = ℝ` (`1 < p`), the quantile functions along every Wasserstein
  geodesic interpolate linearly: `quantile (interpMeasure γ t) = (1 - t) * quantile μ₁ + t * quantile μ₂`
  Lebesgue-a.e. on `(0, 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### §7.2.0: Interpolating maps, measures, and plans (`(7.2.1)`–`(7.2.5)`) -/

section InterpDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Linear interpolation map `π_t^{1→2}(x₁, x₂) = (1 − t) x₁ + t x₂` (AGS `(7.2.2)`). -/
def interpMap (t : ℝ) (p : X × X) : X := (1 - t) • p.1 + t • p.2

/-- Left interpolating pair map `π_t^{1, 1→2}(x₁, x₂) = (x₁, (1 − t) x₁ + t x₂)` (AGS `(7.2.6)`). -/
def interpPlanLeft (t : ℝ) (p : X × X) : X × X := (p.1, interpMap t p)

/-- Right interpolating pair map `π_t^{1→2, 2}(x₁, x₂) = ((1 − t) x₁ + t x₂, x₂)` (AGS `(7.2.6)`). -/
def interpPlanRight (t : ℝ) (p : X × X) : X × X := (interpMap t p, p.2)

/-- `N`-marginal interpolating map `π_t^{i→j}(x) = (1 − t) x_i + t x_j` (AGS `(7.2.2)`). -/
def interpCoord {N : ℕ} (i j : Fin N) (t : ℝ) (x : Fin N → X) : X :=
  (1 - t) • x i + t • x j

/-- `N`-marginal interpolating pair map `π_t^{i→j, k}(x) = ((1 − t) x_i + t x_j, x_k)`
(AGS `(7.2.3)`). -/
def interpCoordPair {N : ℕ} (i j k : Fin N) (t : ℝ) (x : Fin N → X) : X × X :=
  (interpCoord i j t x, x k)

theorem continuous_interpMap (t : ℝ) : Continuous (interpMap (X := X) t) :=
  (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)

theorem continuous_interpPlanLeft (t : ℝ) : Continuous (interpPlanLeft (X := X) t) :=
  continuous_fst.prodMk (continuous_interpMap t)

theorem continuous_interpPlanRight (t : ℝ) : Continuous (interpPlanRight (X := X) t) :=
  (continuous_interpMap t).prodMk continuous_snd

theorem continuous_interpCoord {N : ℕ} (i j : Fin N) (t : ℝ) :
    Continuous (interpCoord (X := X) i j t) :=
  (continuous_const.smul (continuous_apply i)).add (continuous_const.smul (continuous_apply j))

theorem continuous_interpCoordPair {N : ℕ} (i j k : Fin N) (t : ℝ) :
    Continuous (interpCoordPair (X := X) i j k t) :=
  (continuous_interpCoord i j t).prodMk (continuous_apply k)

@[simp]
theorem interpMap_zero (p : X × X) : interpMap 0 p = p.1 := by
  simp [interpMap]

@[simp]
theorem interpMap_one (p : X × X) : interpMap 1 p = p.2 := by
  simp [interpMap]

theorem interpMap_sub_interpMap (s t : ℝ) (p : X × X) :
    interpMap t p - interpMap s p = (t - s) • (p.2 - p.1) := by
  simp only [interpMap, sub_smul, one_smul, smul_sub]
  abel

theorem interpMap_comp_interpPlanLeft (s t : ℝ) (p : X × X) :
    interpMap s (interpPlanLeft t p) = interpMap (s * t) p := by
  simp only [interpMap, interpPlanLeft, smul_add, smul_sub, smul_smul, sub_smul, one_smul]
  abel

theorem interpMap_comp_interpPlanRight (s t : ℝ) (p : X × X) :
    interpMap s (interpPlanRight t p) = interpMap (t + s * (1 - t)) p := by
  simp only [interpMap, interpPlanRight, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 1 <;> congr 1 <;> ring

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_interpMap [SeparableSpace X] (t : ℝ) : Measurable (interpMap (X := X) t) :=
  (continuous_interpMap t).measurable

theorem measurable_interpPlanLeft [SeparableSpace X] (t : ℝ) :
    Measurable (interpPlanLeft (X := X) t) :=
  (continuous_interpPlanLeft t).measurable

theorem measurable_interpPlanRight [SeparableSpace X] (t : ℝ) :
    Measurable (interpPlanRight (X := X) t) :=
  (continuous_interpPlanRight t).measurable

/-- Displacement interpolation measure `μ_t^{1→2} = (π_t^{1→2})_# γ` (AGS `(7.2.4)`). -/
noncomputable def interpMeasure (γ : ProbabilityMeasure (X × X)) (t : ℝ) :
    ProbabilityMeasure X :=
  γ.map (interpMap t)

/-- `N`-marginal displacement interpolation measure `μ_t^{i→j} = (π_t^{i→j})_# μ` (AGS `(7.2.4)`). -/
noncomputable def interpMeasureN {N : ℕ} (μ : ProbabilityMeasure (Fin N → X))
    (i j : Fin N) (t : ℝ) : ProbabilityMeasure X :=
  μ.map (interpCoord i j t)

/-- `N`-marginal displacement interpolation plan `μ_t^{i→j, k} = (π_t^{i→j, k})_# μ`
(AGS `(7.2.5)`). -/
noncomputable def interpPlanN {N : ℕ} (μ : ProbabilityMeasure (Fin N → X))
    (i j k : Fin N) (t : ℝ) : ProbabilityMeasure (X × X) :=
  μ.map (interpCoordPair i j k t)

omit [BorelSpace X] in
theorem interpMeasure_zero {μ ν : ProbabilityMeasure X} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) : interpMeasure γ 0 = μ := by
  apply Subtype.ext
  change ((γ : Measure (X × X)).map (interpMap 0)) = (μ : Measure X)
  have h0 : interpMap (X := X) 0 = Prod.fst := funext interpMap_zero
  rw [h0]
  exact hγ.1

omit [BorelSpace X] in
theorem interpMeasure_one {μ ν : ProbabilityMeasure X} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) : interpMeasure γ 1 = ν := by
  apply Subtype.ext
  change ((γ : Measure (X × X)).map (interpMap 1)) = (ν : Measure X)
  have h1 : interpMap (X := X) 1 = Prod.snd := funext interpMap_one
  rw [h1]
  exact hγ.2

/-- Displacement interpolation preserves finite `p`-moments (`1 ≤ p`, for every `t : ℝ`). -/
theorem hasFiniteMoment_interpMeasure [SeparableSpace X] {p : ℝ} (hp : 1 ≤ p)
    {μ ν : ProbabilityMeasure X} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν)
    (hμ : HasFiniteMoment p (μ : Measure X)) (hν : HasFiniteMoment p (ν : Measure X)) (t : ℝ) :
    HasFiniteMoment p (interpMeasure γ t : Measure X) := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨0, ?_⟩
  simp only [ofReal_dist_rpow hp0]
  change ∫⁻ x, edist x 0 ^ p ∂((γ : Measure (X × X)).map (interpMap t)) < ⊤
  have hfn : Measurable (fun x : X ↦ edist x 0 ^ p) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  rw [lintegral_map hfn (measurable_interpMap t)]
  set c₁ : ℝ≥0∞ := ENNReal.ofReal |1 - t| ^ p
  set c₂ : ℝ≥0∞ := ENNReal.ofReal |t| ^ p
  have hle : ∫⁻ q, edist (interpMap t q) 0 ^ p ∂(γ : Measure (X × X)) ≤
      ∫⁻ q, 2 ^ (p - 1) * (c₁ * edist q.1 0 ^ p + c₂ * edist q.2 0 ^ p)
        ∂(γ : Measure (X × X)) := by
    refine lintegral_mono fun q ↦ ?_
    have htri : edist (interpMap t q) 0 ≤
        ENNReal.ofReal |1 - t| * edist q.1 0 + ENNReal.ofReal |t| * edist q.2 0 := by
      simp only [interpMap, edist_zero_right]
      refine (enorm_add_le _ _).trans ?_
      rw [enorm_smul, enorm_smul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine (ENNReal.rpow_le_rpow htri hp0).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  refine lt_of_le_of_lt hle ?_
  have hf1' : Measurable (fun q : X × X ↦ edist q.1 0 ^ p) := hfn.comp measurable_fst
  have hf2' : Measurable (fun q : X × X ↦ edist q.2 0 ^ p) := hfn.comp measurable_snd
  have hf1 : Measurable (fun q : X × X ↦ c₁ * edist q.1 0 ^ p) := measurable_const.mul hf1'
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
    lintegral_add_left hf1, lintegral_const_mul _ hf1', lintegral_const_mul _ hf2']
  have hm1 : ∫⁻ q, edist q.1 0 ^ p ∂(γ : Measure (X × X)) =
      ∫⁻ x, edist x 0 ^ p ∂(μ : Measure X) := by
    rw [← hγ.1, Measure.fst, lintegral_map hfn measurable_fst]
  have hm2 : ∫⁻ q, edist q.2 0 ^ p ∂(γ : Measure (X × X)) =
      ∫⁻ y, edist y 0 ^ p ∂(ν : Measure X) := by
    rw [← hγ.2, Measure.snd, lintegral_map hfn measurable_snd]
  rw [hm1, hm2]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
          (lintegral_edist_rpow_lt_top hp hμ 0),
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
          (lintegral_edist_rpow_lt_top hp hν 0)⟩)

/-- Displacement interpolation lifted to `Wasserstein X p`. -/
noncomputable def interpWasserstein [SeparableSpace X] {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Wasserstein X p} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) (t : ℝ) :
    Wasserstein X p :=
  ⟨interpMeasure γ t, hasFiniteMoment_interpMeasure hp hγ μ.hasFiniteMoment ν.hasFiniteMoment t⟩

end InterpDefs

/-! ### §7.2.2 (forward direction): Optimal plans induce constant-speed geodesics -/

section ForwardGeodesic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **(7.2.7)**: `W_p(μ_s, μ_t) ≤ |t − s| · (planCost (distPowCost p) γ)^{1/p}` for any plan `γ`. -/
theorem wasserstein_interpMeasure_le {p : ℝ} (hp : 0 < p)
    (γ : ProbabilityMeasure (X × X)) (s t : ℝ) :
    wasserstein p (interpMeasure γ s) (interpMeasure γ t) ≤
      ENNReal.ofReal |t - s| * planCost (distPowCost p) γ ^ (1 / p) := by
  have hs := measurable_interpMap (X := X) s
  have ht := measurable_interpMap (X := X) t
  have hπ : γ.map (fun q ↦ (interpMap s q, interpMap t q)) ∈
      transportPlans (interpMeasure γ s) (interpMeasure γ t) :=
    ⟨Measure.fst_map_prodMk hs ht, Measure.snd_map_prodMk hs ht⟩
  refine (wasserstein_le_planCost hp hπ).trans_eq ?_
  rw [planCost, ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_distPowCost p) (hs.prodMk ht)]
  have heq : (fun q : X × X ↦ distPowCost p (interpMap s q, interpMap t q)) =
      fun q ↦ ENNReal.ofReal |t - s| ^ p * distPowCost p q := by
    funext q
    simp only [distPowCost]
    rw [edist_comm, edist_eq_enorm_sub, interpMap_sub_interpMap, enorm_smul,
      Real.enorm_eq_ofReal_abs, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      edist_comm q.1 q.2, edist_eq_enorm_sub]
  change (∫⁻ q, distPowCost p (interpMap s q, interpMap t q) ∂(γ : Measure (X × X))) ^ (1 / p) = _
  rw [heq, lintegral_const_mul _ (measurable_distPowCost p),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rfl

/-- **AGS Theorem 7.2.2 (forward direction)**: if `γ ∈ Γ_o(μ, ν)`, then
`t ↦ interpWasserstein γ t` is a constant-speed geodesic in `Wasserstein X p`. -/
theorem isGeodesicBetween_interpWasserstein {p : ℝ} [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]
    {μ ν : Wasserstein X p} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ optimalPlans (distPowCost p) μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    EVIPaper.Sec2.IsGeodesicBetween (interpWasserstein hp.out hγ.1) μ ν := by
  have hp0 : 0 < p := by linarith [hp.out]
  set c := interpWasserstein hp.out hγ.1
  have hc0 : c 0 = μ := Wasserstein.ext' (interpMeasure_zero hγ.1)
  have hc1 : c 1 = ν := Wasserstein.ext' (interpMeasure_one hγ.1)
  have hle : ∀ s t : ℝ, dist (c s) (c t) ≤ |t - s| * dist μ ν := by
    intro s t
    rw [Wasserstein.dist_eq, Wasserstein.dist_eq]
    have hw := wasserstein_interpMeasure_le hp0 γ s t
    have hcost : planCost (distPowCost p) γ ^ (1 / p) =
        wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure := by
      rw [hγ.2]; rfl
    rw [hcost] at hw
    have hfin : wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure ≠ ⊤ :=
      wasserstein_ne_top hp.out μ.hasFiniteMoment ν.hasFiniteMoment
    have hne : ENNReal.ofReal |t - s| *
        wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    calc (wasserstein p (interpMeasure γ s) (interpMeasure γ t)).toReal
        ≤ (ENNReal.ofReal |t - s| *
            wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure).toReal :=
          ENNReal.toReal_mono hne hw
      _ = |t - s| * (wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, hc0, hc1⟩
  rw [hc0, hc1]
  suffices hord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      dist (c a) (c b) = (b - a) * dist μ ν by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]; exact hord s hs t ht hst
    · rw [dist_comm, abs_of_nonpos (sub_nonpos.2 hts), neg_sub]; exact hord t ht s hs hts
  intro a ha b hb hab
  have h1 := hle 0 a
  have h2 := hle a b
  have h3 := hle b 1
  rw [hc0, sub_zero, abs_of_nonneg ha.1] at h1
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h2
  rw [hc1, abs_of_nonneg (sub_nonneg.2 hb.2)] at h3
  linarith [dist_triangle μ (c a) (c b), dist_triangle μ (c b) ν]

/-- **`P_p(X)` is a geodesic space** for `1 ≤ p` on any separable Radon normed space `X`. -/
instance {p : ℝ} [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)] :
    EVIPaper.Sec2.GeodesicSpace (Wasserstein X p) :=
  ⟨fun μ ν ↦ by
    obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX.out hX.out
      (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p).lowerSemicontinuous
      μ.toProbabilityMeasure ν.toProbabilityMeasure
    exact ⟨interpWasserstein hp.out hγ.1, isGeodesicBetween_interpWasserstein hγ⟩⟩

end ForwardGeodesic

/-! ### §7.2.1: Lemma 7.2.1 (interior plans along a geodesic in a Hilbert space) -/

section Lemma721

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Elementary equality case of Minkowski's inequality in `L^p(λ; X)` for `1 < p` and an inner
product space `X`: if `‖u‖_{L^p} = t W`, `‖v‖_{L^p} = (1 − t) W`, and `W ≤ ‖u + v‖_{L^p}` with
`0 < t < 1`, then `u = t • (u + v)` `λ`-a.e. -/
private theorem ae_eq_smul_add_of_lp_eq {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {p : ℝ} (hp : 1 < p) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u v : Ω → X} (hu : Measurable fun ω ↦ ‖u ω‖ₑ) (hv : Measurable fun ω ↦ ‖v ω‖ₑ)
    (huv : Measurable fun ω ↦ ‖u ω + v ω‖ₑ)
    {W : ℝ≥0∞} (hW_top : W ≠ ⊤)
    (hA : (∫⁻ ω, ‖u ω‖ₑ ^ p ∂m) ^ (1 / p) = ENNReal.ofReal t * W)
    (hB : (∫⁻ ω, ‖v ω‖ₑ ^ p ∂m) ^ (1 / p) = ENNReal.ofReal (1 - t) * W)
    (hC : W ≤ (∫⁻ ω, ‖u ω + v ω‖ₑ ^ p ∂m) ^ (1 / p)) :
    ∀ᵐ ω ∂m, u ω = t • (u ω + v ω) := by
  have hp0 : 0 < p := by linarith
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  rcases eq_or_ne W 0 with rfl | hW0
  · simp only [mul_zero] at hA hB
    have hu0 : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂m = 0 := by
      have := congrArg (· ^ p) hA
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hp0] at this
      exact this
    have hv0 : ∫⁻ ω, ‖v ω‖ₑ ^ p ∂m = 0 := by
      have := congrArg (· ^ p) hB
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hp0] at this
      exact this
    rw [lintegral_eq_zero_iff (hu.pow_const p)] at hu0
    rw [lintegral_eq_zero_iff (hv.pow_const p)] at hv0
    filter_upwards [hu0, hv0] with ω hωu hωv
    have hu' : u ω = 0 := by
      have hωu' : ‖u ω‖ₑ ^ p = 0 := hωu
      rw [ENNReal.rpow_eq_zero_iff] at hωu'
      rcases hωu' with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact enorm_eq_zero.1 h1
      · exact absurd h2 (not_lt.2 hp0.le)
    have hv' : v ω = 0 := by
      have hωv' : ‖v ω‖ₑ ^ p = 0 := hωv
      rw [ENNReal.rpow_eq_zero_iff] at hωv'
      rcases hωv' with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact enorm_eq_zero.1 h1
      · exact absurd h2 (not_lt.2 hp0.le)
    simp [hu', hv']
  · have hWpos : 0 < W.toReal := ENNReal.toReal_pos hW0 hW_top
    set W_r : ℝ := W.toReal
    have hW_coe : ENNReal.ofReal W_r = W := ENNReal.ofReal_toReal hW_top
    set a : ℝ := t * W_r
    set b : ℝ := (1 - t) * W_r
    have ha : 0 < a := mul_pos ht0 hWpos
    have hb : 0 < b := mul_pos h1t hWpos
    let u' : Ω → X := fun ω ↦ a⁻¹ • u ω
    let v' : Ω → X := fun ω ↦ b⁻¹ • v ω
    have hconv_eq : ∀ ω, t • u' ω + (1 - t) • v' ω = W_r⁻¹ • (u ω + v ω) := fun ω ↦ by
      simp only [u', v', smul_smul, smul_add]
      have h1 : t * a⁻¹ = W_r⁻¹ := by
        dsimp only [a]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      have h2 : (1 - t) * b⁻¹ = W_r⁻¹ := by
        dsimp only [b]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h1t.ne', one_mul]
      rw [h1, h2]
    have hIu' : ∫⁻ ω, ‖u' ω‖ₑ ^ p ∂m = 1 := by
      have hAp : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂m = ENNReal.ofReal a ^ p := by
        have := congrArg (· ^ p) hA
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
        rwa [← hW_coe, ← ENNReal.ofReal_mul ht0.le] at this
      have heq : (fun ω ↦ ‖u' ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal a⁻¹ ^ p * ‖u ω‖ₑ ^ p := by
        funext ω
        rw [enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ha.le),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [heq, lintegral_const_mul _ (hu.pow_const p), hAp,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne',
        ENNReal.ofReal_one, ENNReal.one_rpow]
    have hIv' : ∫⁻ ω, ‖v' ω‖ₑ ^ p ∂m = 1 := by
      have hBp : ∫⁻ ω, ‖v ω‖ₑ ^ p ∂m = ENNReal.ofReal b ^ p := by
        have := congrArg (· ^ p) hB
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at this
        rwa [← hW_coe, ← ENNReal.ofReal_mul h1t.le] at this
      have heq : (fun ω ↦ ‖v' ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal b⁻¹ ^ p * ‖v ω‖ₑ ^ p := by
        funext ω
        rw [enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hb.le),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [heq, lintegral_const_mul _ (hv.pow_const p), hBp,
        ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hb.le), inv_mul_cancel₀ hb.ne',
        ENNReal.ofReal_one, ENNReal.one_rpow]
    have hIuv' : 1 ≤ ∫⁻ ω, ‖t • u' ω + (1 - t) • v' ω‖ₑ ^ p ∂m := by
      have hCp : ENNReal.ofReal W_r ^ p ≤ ∫⁻ ω, ‖u ω + v ω‖ₑ ^ p ∂m := by
        have := ENNReal.rpow_le_rpow hC hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← hW_coe] at this
        exact this
      have heq : (fun ω ↦ ‖t • u' ω + (1 - t) • v' ω‖ₑ ^ p) =
          fun ω ↦ ENNReal.ofReal W_r⁻¹ ^ p * ‖u ω + v ω‖ₑ ^ p := by
        funext ω
        rw [hconv_eq, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hWpos.le),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [heq, lintegral_const_mul _ (huv.pow_const p)]
      calc (1 : ℝ≥0∞)
          = ENNReal.ofReal W_r⁻¹ ^ p * ENNReal.ofReal W_r ^ p := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ← ENNReal.ofReal_mul (inv_nonneg.2 hWpos.le), inv_mul_cancel₀ hWpos.ne',
              ENNReal.ofReal_one, ENNReal.one_rpow]
        _ ≤ ENNReal.ofReal W_r⁻¹ ^ p * ∫⁻ ω, ‖u ω + v ω‖ₑ ^ p ∂m :=
            mul_le_mul_right hCp _
    -- Pointwise chain: `f₁ ω ≤ f₂ ω ≤ f₃ ω` with `∫ f₃ = 1 ≤ ∫ f₁`.
    have hof : ∀ z : X, ‖z‖ₑ ^ p = ENNReal.ofReal (‖z‖ ^ p) := fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    let f₁ : Ω → ℝ≥0∞ := fun ω ↦ ‖t • u' ω + (1 - t) • v' ω‖ₑ ^ p
    let f₂ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((t * ‖u' ω‖ + (1 - t) * ‖v' ω‖) ^ p)
    let f₃ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal t * ‖u' ω‖ₑ ^ p + ENNReal.ofReal (1 - t) * ‖v' ω‖ₑ ^ p
    have hf₁_meas : Measurable f₁ := by
      have : f₁ = fun ω ↦ ENNReal.ofReal W_r⁻¹ ^ p * ‖u ω + v ω‖ₑ ^ p := by
        funext ω; simp only [f₁, hconv_eq, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hWpos.le),
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [this]; exact measurable_const.mul (huv.pow_const p)
    have hu'_meas : Measurable fun ω ↦ ‖u' ω‖ₑ := by
      have : (fun ω ↦ ‖u' ω‖ₑ) = fun ω ↦ ENNReal.ofReal a⁻¹ * ‖u ω‖ₑ := by
        funext ω; simp [u', enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 ha.le)]
      rw [this]; exact measurable_const.mul hu
    have hv'_meas : Measurable fun ω ↦ ‖v' ω‖ₑ := by
      have : (fun ω ↦ ‖v' ω‖ₑ) = fun ω ↦ ENNReal.ofReal b⁻¹ * ‖v ω‖ₑ := by
        funext ω; simp [v', enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hb.le)]
      rw [this]; exact measurable_const.mul hv
    have hf₂_meas : Measurable f₂ := by
      have : f₂ = fun ω ↦ (ENNReal.ofReal t * ‖u' ω‖ₑ + ENNReal.ofReal (1 - t) * ‖v' ω‖ₑ) ^ p := by
        funext ω
        dsimp only [f₂]
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ENNReal.ofReal_add (mul_nonneg ht0.le (norm_nonneg _))
            (mul_nonneg h1t.le (norm_nonneg _)),
          ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_mul h1t.le, ofReal_norm, ofReal_norm]
      rw [this]
      exact ((measurable_const.mul hu'_meas).add (measurable_const.mul hv'_meas)).pow_const p
    have hf₃_eq : ∀ ω, f₃ ω = ENNReal.ofReal (t * ‖u' ω‖ ^ p + (1 - t) * ‖v' ω‖ ^ p) := fun ω ↦ by
      dsimp only [f₃]
      rw [hof (u' ω), hof (v' ω), ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul h1t.le,
        ← ENNReal.ofReal_add (mul_nonneg ht0.le (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_nonneg h1t.le (Real.rpow_nonneg (norm_nonneg _) _))]
    have h12 : ∀ ω, f₁ ω ≤ f₂ ω := fun ω ↦ by
      dsimp only [f₁, f₂]
      rw [hof]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
      calc ‖t • u' ω + (1 - t) • v' ω‖
          ≤ ‖t • u' ω‖ + ‖(1 - t) • v' ω‖ := norm_add_le _ _
        _ = t * ‖u' ω‖ + (1 - t) * ‖v' ω‖ := by
            have h1 : ‖t • u' ω‖ = t * ‖u' ω‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
            have h2 : ‖(1 - t) • v' ω‖ = (1 - t) * ‖v' ω‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t]
            rw [h1, h2]
    have h23 : ∀ ω, f₂ ω ≤ f₃ ω := fun ω ↦ by
      rw [hf₃_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc := (strictConvexOn_rpow hp).convexOn.2 (norm_nonneg (u' ω)) (norm_nonneg (v' ω))
        ht0.le h1t.le (by ring)
      simpa only [smul_eq_mul] using hc
    have hIf₃ : ∫⁻ ω, f₃ ω ∂m = 1 := by
      have ht_m : Measurable (fun ω ↦ ENNReal.ofReal t * ‖u' ω‖ₑ ^ p) :=
        measurable_const.mul (hu'_meas.pow_const p)
      have hu'_p : Measurable (fun ω ↦ ‖u' ω‖ₑ ^ p) := hu'_meas.pow_const p
      have hv'_p : Measurable (fun ω ↦ ‖v' ω‖ₑ ^ p) := hv'_meas.pow_const p
      dsimp only [f₃]
      rw [lintegral_add_left ht_m, lintegral_const_mul _ hu'_p, lintegral_const_mul _ hv'_p,
        hIu', hIv', mul_one, mul_one, ← ENNReal.ofReal_add ht0.le h1t.le,
        add_sub_cancel, ENNReal.ofReal_one]
    have hIf₁_eq : ∫⁻ ω, f₁ ω ∂m = ∫⁻ ω, f₃ ω ∂m :=
      le_antisymm (lintegral_mono fun ω ↦ (h12 ω).trans (h23 ω)) (hIf₃.symm ▸ hIuv')
    have hIf₂_eq : ∫⁻ ω, f₂ ω ∂m = ∫⁻ ω, f₃ ω ∂m :=
      le_antisymm (lintegral_mono h23) (hIf₁_eq ▸ lintegral_mono h12)
    have hIf₁₂_eq : ∫⁻ ω, f₁ ω ∂m = ∫⁻ ω, f₂ ω ∂m := hIf₁_eq.trans hIf₂_eq.symm
    have hIf₁_ne : ∫⁻ ω, f₁ ω ∂m ≠ ⊤ := by rw [hIf₁_eq, hIf₃]; exact ENNReal.one_ne_top
    have hIf₂_ne : ∫⁻ ω, f₂ ω ∂m ≠ ⊤ := by rw [hIf₂_eq, hIf₃]; exact ENNReal.one_ne_top
    have hf₃_meas : Measurable f₃ :=
      (measurable_const.mul (hu'_meas.pow_const p)).add
        (measurable_const.mul (hv'_meas.pow_const p))
    have hae12 : f₁ =ᵐ[m] f₂ :=
      ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall h12) hIf₁_ne hf₂_meas.aemeasurable
        hIf₁₂_eq.ge
    have hae23 : f₂ =ᵐ[m] f₃ :=
      ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall h23) hIf₂_ne hf₃_meas.aemeasurable
        hIf₂_eq.ge
    filter_upwards [hae12, hae23] with ω hω12 hω23
    have hreal23 : (t * ‖u' ω‖ + (1 - t) * ‖v' ω‖) ^ p = t * ‖u' ω‖ ^ p + (1 - t) * ‖v' ω‖ ^ p := by
      rw [hf₃_eq] at hω23
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hω23
    have hnorm_eq : ‖u' ω‖ = ‖v' ω‖ := by
      by_contra hne
      have hlt := (strictConvexOn_rpow hp).2 (norm_nonneg (u' ω)) (norm_nonneg (v' ω)) hne
        ht0 h1t (by ring)
      simp only [smul_eq_mul] at hlt
      linarith
    have hreal12 : ‖t • u' ω + (1 - t) • v' ω‖ ^ p = (t * ‖u' ω‖ + (1 - t) * ‖v' ω‖) ^ p := by
      dsimp only [f₁, f₂] at hω12
      rw [hof] at hω12
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hω12
    have hnorm_conv : ‖t • u' ω + (1 - t) • v' ω‖ = ‖u' ω‖ := by
      have hnn : 0 ≤ t * ‖u' ω‖ + (1 - t) * ‖v' ω‖ :=
        add_nonneg (mul_nonneg ht0.le (norm_nonneg _)) (mul_nonneg h1t.le (norm_nonneg _))
      have h1 : ‖t • u' ω + (1 - t) • v' ω‖ = t * ‖u' ω‖ + (1 - t) * ‖v' ω‖ :=
        (Real.rpow_left_injOn hp0.ne' (norm_nonneg _) hnn) hreal12
      rw [h1, ← hnorm_eq]; ring
    have hu'_eq_v' : u' ω = v' ω := by
      have hsq : ‖t • u' ω + (1 - t) • v' ω‖ ^ 2 = ‖u' ω‖ ^ 2 := by rw [hnorm_conv]
      have htu : ‖t • u' ω‖ = t * ‖u' ω‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1tv : ‖(1 - t) • v' ω‖ = (1 - t) * ‖v' ω‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t]
      rw [norm_add_sq_real, htu, h1tv, real_inner_smul_left, real_inner_smul_right,
        ← hnorm_eq] at hsq
      have hinner : ⟪u' ω, v' ω⟫ = ‖u' ω‖ ^ 2 := by
        have hpos : 0 < 2 * (t * (1 - t)) := by positivity
        nlinarith
      have hdiff : ‖u' ω - v' ω‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← hnorm_eq, hinner]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff))
    -- Convert `a⁻¹ • u ω = b⁻¹ • v ω` into `u ω = t • (u ω + v ω)`.
    have hscale : (1 - t) • u ω = t • v ω := by
      have h1 := congrArg (fun z : X ↦ (t * (1 - t) * W_r) • z) hu'_eq_v'
      simp only [u', v', smul_smul] at h1
      have hl : t * (1 - t) * W_r * a⁻¹ = 1 - t := by
        dsimp only [a]; field_simp [ht0.ne', hWpos.ne']
      have hr : t * (1 - t) * W_r * b⁻¹ = t := by
        dsimp only [b]; field_simp [h1t.ne', hWpos.ne']
      rwa [hl, hr] at h1
    rw [smul_add, ← hscale, sub_smul, one_smul]
    abel

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

-- Internal workhorse for Lemma 7.2.1, also recording equality with `composePlans`.
private theorem geodesic_interior_optimalPlans_aux {p : ℝ} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    {c : ℝ → Wasserstein X p} (hc : EVIPaper.Sec2.IsGeodesic c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (μ₀t μt₁ μ : ProbabilityMeasure (X × X)) (r_t s_t : X → X),
      Measurable r_t ∧ Measurable s_t ∧
      μ₀t ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure ∧
      (∀ γ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure,
        γ = μ₀t) ∧
      μ₀t = (graphPlan (c t).toProbabilityMeasure s_t).map Prod.swap ∧
      μt₁ ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure ∧
      (∀ η ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure,
        η = μt₁) ∧
      μt₁ = graphPlan (c t).toProbabilityMeasure r_t ∧
      μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure ∧
      μ₀t = μ.map (interpPlanLeft t) ∧
      μt₁ = μ.map (interpPlanRight t) ∧
      (c t).toProbabilityMeasure = interpMeasure μ t ∧
      (∀ (hm : μ₀t.toMeasure.snd = μt₁.toMeasure.fst)
        (h₀ : IsTightMeasureSet {μ₀t.toMeasure.fst})
        (h₁ : IsTightMeasureSet {μt₁.toMeasure.snd}),
        μ = composePlans μ₀t μt₁ hm h₀ h₁) := by
  have hp0 : 0 < p := by linarith
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  -- Core step: given any `γ ∈ Γ_o(c 0, c t)` and `η ∈ Γ_o(c t, c 1)`, glue them over `c t`
  -- and extract the collinearity relation `x₂ - x₁ = t (x₃ - x₁)` a.e.
  have hcore :
      ∀ (γ η : ProbabilityMeasure (X × X)),
        γ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure →
        η ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure →
        ∃ (κ κ' : Kernel X X), IsMarkovKernel κ ∧ IsMarkovKernel κ' ∧
          (c t).toProbabilityMeasure.toMeasure ⊗ₘ κ = (γ : Measure (X × X)).map Prod.swap ∧
          (c t).toProbabilityMeasure.toMeasure ⊗ₘ κ' = (η : Measure (X × X)) ∧
          (∀ᵐ q ∂((c t).toProbabilityMeasure.toMeasure ⊗ₘ (κ ×ₖ κ')),
            q.1 - q.2.1 = t • (q.2.2 - q.2.1)) ∧
          (((c t).toProbabilityMeasure.toMeasure ⊗ₘ (κ ×ₖ κ')).map Prod.snd) ∈
            {m : Measure (X × X) | ∃ μ : ProbabilityMeasure (X × X), (μ : Measure (X × X)) = m ∧
              μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure} := by
    intro γ η hγ hη
    obtain ⟨κ, hκ, hκ_eq⟩ := exists_disintegration_prod ((γ : Measure (X × X)).map Prod.swap)
      (by rw [Measure.snd_map_swap, hγ.1.1]; exact hX.isTight _)
    rw [Measure.fst_map_swap, hγ.1.2] at hκ_eq
    obtain ⟨κ', hκ', hκ'_eq⟩ := exists_disintegration_prod (η : Measure (X × X))
      (by rw [hη.1.2]; exact hX.isTight _)
    rw [hη.1.1] at hκ'_eq
    let m : Measure (X × (X × X)) := (c t).toProbabilityMeasure.toMeasure ⊗ₘ (κ ×ₖ κ')
    have hm_prob : IsProbabilityMeasure m := inferInstance
    have hm_left : m.map (fun q : X × X × X ↦ (q.2.1, q.1)) = (γ : Measure (X × X)) := by
      have h1 : m.map (Prod.map id Prod.fst) = (γ : Measure (X × X)).map Prod.swap := by
        rw [(isCommonSourceGluing_prod _ κ κ').1, hκ_eq]
      have h2 := congrArg (Measure.map Prod.swap) h1
      rw [Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at h2
      exact h2
    have hm_right : m.map (fun q : X × X × X ↦ (q.1, q.2.2)) = (η : Measure (X × X)) := by
      rw [← hκ'_eq]
      exact (isCommonSourceGluing_prod _ κ κ').2
    let μ_raw : Measure (X × X) := m.map Prod.snd
    have hμ_prob : IsProbabilityMeasure μ_raw :=
      ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let μ : ProbabilityMeasure (X × X) := ⟨μ_raw, hμ_prob⟩
    have hμ_mem : μ ∈ transportPlans (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure := by
      constructor
      · change (m.map Prod.snd).map Prod.fst = (c 0).toProbabilityMeasure
        rw [Measure.map_map measurable_fst measurable_snd]
        have h1 := congrArg (Measure.map Prod.fst) hm_left
        rw [Measure.map_map measurable_fst (by fun_prop)] at h1
        exact h1.trans hγ.1.1
      · change (m.map Prod.snd).map Prod.snd = (c 1).toProbabilityMeasure
        rw [Measure.map_map measurable_snd measurable_snd]
        have h2 := congrArg (Measure.map Prod.snd) hm_right
        rw [Measure.map_map measurable_snd (by fun_prop)] at h2
        exact h2.trans hη.1.2
    -- Compute the three `L^p` norms on `m`.
    set W := wasserstein p (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure
    have hW_top : W ≠ ⊤ :=
      wasserstein_ne_top hp.out (c 0).hasFiniteMoment (c 1).hasFiniteMoment
    have hA_eq : (∫⁻ q, ‖q.1 - q.2.1‖ₑ ^ p ∂m) ^ (1 / p) = ENNReal.ofReal t * W := by
      have h1 : ∫⁻ q, ‖q.1 - q.2.1‖ₑ ^ p ∂m = planCost (distPowCost p) γ := by
        rw [planCost, ← hm_left, lintegral_map (measurable_distPowCost p) (by fun_prop)]
        refine lintegral_congr fun q ↦ ?_
        simp only [distPowCost, edist_comm q.2.1 q.1, edist_eq_enorm_sub]
      rw [h1, hγ.2]
      change wasserstein p (c 0).toProbabilityMeasure (c t).toProbabilityMeasure = _
      have hd := hc.dist_zero_left ht_icc
      rw [Wasserstein.dist_eq, Wasserstein.dist_eq] at hd
      have h0t_top : wasserstein p (c 0).toProbabilityMeasure (c t).toProbabilityMeasure ≠ ⊤ :=
        wasserstein_ne_top hp.out (c 0).hasFiniteMoment (c t).hasFiniteMoment
      rw [← ENNReal.ofReal_toReal h0t_top, hd, ENNReal.ofReal_mul ht.1.le,
        ENNReal.ofReal_toReal hW_top]
    have hB_eq : (∫⁻ q, ‖q.2.2 - q.1‖ₑ ^ p ∂m) ^ (1 / p) = ENNReal.ofReal (1 - t) * W := by
      have h1 : ∫⁻ q, ‖q.2.2 - q.1‖ₑ ^ p ∂m = planCost (distPowCost p) η := by
        rw [planCost, ← hm_right, lintegral_map (measurable_distPowCost p) (by fun_prop)]
        refine lintegral_congr fun q ↦ ?_
        simp only [distPowCost, edist_comm q.1 q.2.2, edist_eq_enorm_sub]
      rw [h1, hη.2]
      change wasserstein p (c t).toProbabilityMeasure (c 1).toProbabilityMeasure = _
      have hd := hc.dist_one_right ht_icc
      rw [Wasserstein.dist_eq, Wasserstein.dist_eq] at hd
      have ht1_top : wasserstein p (c t).toProbabilityMeasure (c 1).toProbabilityMeasure ≠ ⊤ :=
        wasserstein_ne_top hp.out (c t).hasFiniteMoment (c 1).hasFiniteMoment
      rw [← ENNReal.ofReal_toReal ht1_top, hd, ENNReal.ofReal_mul (sub_nonneg.2 ht.2.le),
        ENNReal.ofReal_toReal hW_top]
    have hC_eq : (∫⁻ q, ‖(q.1 - q.2.1) + (q.2.2 - q.1)‖ₑ ^ p ∂m) ^ (1 / p) =
        planCost (distPowCost p) μ ^ (1 / p) := by
      congr 1
      change _ = ∫⁻ z, distPowCost p z ∂(m.map Prod.snd)
      rw [lintegral_map (measurable_distPowCost p) measurable_snd]
      refine lintegral_congr fun q ↦ ?_
      simp only [distPowCost, edist_comm q.2.1 q.2.2, edist_eq_enorm_sub]
      congr 2
      abel
    have hC_ge : W ≤ (∫⁻ q, ‖(q.1 - q.2.1) + (q.2.2 - q.1)‖ₑ ^ p ∂m) ^ (1 / p) := by
      rw [hC_eq]; exact wasserstein_le_planCost hp0 hμ_mem
    have hC_le : (∫⁻ q, ‖(q.1 - q.2.1) + (q.2.2 - q.1)‖ₑ ^ p ∂m) ^ (1 / p) ≤ W := by
      have htri : ∫⁻ q, ‖(q.1 - q.2.1) + (q.2.2 - q.1)‖ₑ ^ p ∂m ≤
          ∫⁻ q, (‖q.1 - q.2.1‖ₑ + ‖q.2.2 - q.1‖ₑ) ^ p ∂m :=
        lintegral_mono fun q ↦ ENNReal.rpow_le_rpow (enorm_add_le _ _) hp0.le
      have hmink := ENNReal.lintegral_Lp_add_le (μ := m)
        (f := fun q : X × X × X ↦ ‖q.1 - q.2.1‖ₑ) (g := fun q : X × X × X ↦ ‖q.2.2 - q.1‖ₑ)
        (by fun_prop) (by fun_prop) hp.out
      refine (ENNReal.rpow_le_rpow htri (by positivity)).trans (hmink.trans ?_)
      rw [hA_eq, hB_eq, ← add_mul, ← ENNReal.ofReal_add ht.1.le (sub_nonneg.2 ht.2.le),
        add_sub_cancel, ENNReal.ofReal_one, one_mul]
    have hμ_opt : μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure := by
      refine ⟨hμ_mem, ?_⟩
      have heqW : planCost (distPowCost p) μ ^ (1 / p) = W :=
        le_antisymm (hC_eq ▸ hC_le) (hC_eq ▸ hC_ge)
      have := congrArg (· ^ p) heqW
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        wasserstein_rpow hp0] at this
      exact this
    have hae := ae_eq_smul_add_of_lp_eq hp1 ht.1 ht.2
      (u := fun q : X × X × X ↦ q.1 - q.2.1) (v := fun q : X × X × X ↦ q.2.2 - q.1)
      (by fun_prop) (by fun_prop) (by fun_prop) hW_top hA_eq hB_eq hC_ge
    refine ⟨κ, κ', hκ, hκ', hκ_eq, hκ'_eq, ?_, μ, rfl, hμ_opt⟩
    filter_upwards [hae] with q hq
    simpa only [sub_add_sub_cancel'] using hq
  -- Pick one optimal `γ₀ ∈ Γ_o(c 0, c t)` and one optimal `η₀ ∈ Γ_o(c t, c 1)`.
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans hX hX
    (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p).lowerSemicontinuous
    (c 0).toProbabilityMeasure (c t).toProbabilityMeasure
  obtain ⟨η₀, hη₀⟩ := exists_mem_optimalPlans hX hX
    (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p).lowerSemicontinuous
    (c t).toProbabilityMeasure (c 1).toProbabilityMeasure
  -- Fix a disintegration `κ₀` of `γ₀.map Prod.swap` and define the barycenter `z₀` and `r_t`.
  obtain ⟨κ₀, κ'₀, hκ₀, hκ'₀, hκ₀_eq, hκ'₀_eq, hae₀, μ, hμ_raw, hμ_opt⟩ := hcore γ₀ η₀ hγ₀ hη₀
  let z₀ : X → X := fun x₂ ↦ ∫ x₁, x₁ ∂(κ₀ x₂)
  have hz₀_meas : Measurable z₀ :=
    (stronglyMeasurable_id.comp_measurable measurable_snd).integral_kernel_prod_right'.measurable
  let r_t : X → X := fun x₂ ↦ t⁻¹ • x₂ - ((1 - t) / t) • z₀ x₂
  have hr_meas : Measurable r_t :=
    (measurable_const.smul measurable_id).sub (measurable_const.smul hz₀_meas)
  -- Helper: from `q.1 - q.2.1 = t • (q.2.2 - q.2.1)` a.e. under `ν ⊗ₘ (κ ×ₖ κ')`,
  -- both `κ x₂` and `κ' x₂` are Dirac masses and `η = graphPlan ν r`.
  have hgraph_right :
      ∀ (η : ProbabilityMeasure (X × X))
        (hη : η ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure),
        η = graphPlan (c t).toProbabilityMeasure r_t := by
    intro η hη
    obtain ⟨κ, κ', hκ, hκ', hκ_eq, hκ'_eq, hae, -⟩ := hcore γ₀ η hγ₀ hη
    have hκ_ae : ∀ᵐ x₂ ∂(c t).toProbabilityMeasure.toMeasure, κ x₂ = κ₀ x₂ :=
      Kernel.ae_eq_of_compProd_eq (hκ_eq.trans hκ₀_eq.symm)
    have hprod_ae : ∀ᵐ x₂ ∂(c t).toProbabilityMeasure.toMeasure,
        ∀ᵐ p ∂((κ x₂).prod (κ' x₂)), x₂ - p.1 = t • (p.2 - p.1) := by
      have h1 := Measure.ae_ae_of_ae_compProd hae
      filter_upwards [h1] with x₂ hx₂
      simpa only [Kernel.prod_apply] using hx₂
    have hη_ae : ∀ᵐ q ∂(η : Measure (X × X)), q.2 = r_t q.1 := by
      rw [← hκ'_eq]
      refine Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun measurable_snd (hr_meas.comp measurable_fst)) ?_
      filter_upwards [hprod_ae, hκ_ae] with x₂ hx₂ hκx
      have hmeas_rel : MeasurableSet {p : X × X | x₂ - p.1 = t • (p.2 - p.1)} :=
        measurableSet_eq_fun (measurable_const.sub measurable_fst)
          (measurable_const.smul (measurable_snd.sub measurable_fst))
      have hfst_ae : ∀ᵐ x₁ ∂(κ x₂), ∀ᵐ x₃ ∂(κ' x₂), x₂ - x₁ = t • (x₃ - x₁) :=
        (Measure.ae_prod_iff_ae_ae hmeas_rel).1 hx₂
      have hsnd_ae : ∀ᵐ x₃ ∂(κ' x₂), ∀ᵐ x₁ ∂(κ x₂), x₂ - x₁ = t • (x₃ - x₁) := by
        have hswap : ∀ᵐ p ∂((κ' x₂).prod (κ x₂)), x₂ - p.2 = t • (p.1 - p.2) := by
          rw [← Measure.prod_swap]
          exact (ae_map_iff measurable_swap.aemeasurable
            (measurableSet_eq_fun (measurable_const.sub measurable_snd)
              (measurable_const.smul (measurable_fst.sub measurable_snd)))).2 hx₂
        exact (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun (measurable_const.sub measurable_snd)
            (measurable_const.smul (measurable_fst.sub measurable_snd)))).1 hswap
      obtain ⟨x₃₀, hx₃₀⟩ := hsnd_ae.exists
      -- `κ x₂` is concentrated at the single point `a = (1 - t)⁻¹ • (x₂ - t • x₃₀)`.
      set a : X := (1 - t)⁻¹ • (x₂ - t • x₃₀)
      have ha_ae : ∀ᵐ x₁ ∂(κ x₂), x₁ = a := by
        filter_upwards [hx₃₀] with x₁ hx₁
        have h1t : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
        have hlin : (1 - t) • x₁ = x₂ - t • x₃₀ := by
          rw [sub_smul, one_smul]
          rw [smul_sub] at hx₁
          rw [← sub_eq_zero] at hx₁ ⊢
          calc x₁ - t • x₁ - (x₂ - t • x₃₀)
              = -(x₂ - x₁ - (t • x₃₀ - t • x₁)) := by abel
            _ = 0 := by rw [hx₁, neg_zero]
        dsimp only [a]
        rw [← hlin, inv_smul_smul₀ h1t]
      have hz_eq : z₀ x₂ = a := by
        dsimp only [z₀]
        rw [← hκx, integral_congr_ae ha_ae, integral_const, probReal_univ, one_smul]
      obtain ⟨x₁₀, hx₁₀_eq, hx₁₀_rel⟩ := (ha_ae.and hfst_ae).exists
      filter_upwards [hx₁₀_rel] with x₃ hx₃
      have hsolve : x₃ = t⁻¹ • x₂ - ((1 - t) / t) • x₁₀ := by
        have htne : t ≠ 0 := ht.1.ne'
        have htx₃ : t • x₃ = x₂ - (1 - t) • x₁₀ := by
          rw [smul_sub] at hx₃
          rw [sub_smul, one_smul]
          have : t • x₃ = (x₂ - x₁₀) + t • x₁₀ := by rw [hx₃]; abel
          rw [this]; abel
        calc x₃ = t⁻¹ • (t • x₃) := (inv_smul_smul₀ htne x₃).symm
          _ = t⁻¹ • (x₂ - (1 - t) • x₁₀) := by rw [htx₃]
          _ = t⁻¹ • x₂ - ((1 - t) / t) • x₁₀ := by
              rw [smul_sub, smul_smul, div_eq_inv_mul]
      rw [hsolve, hx₁₀_eq, ← hz_eq]
    exact eq_graphPlan_of_ae_snd_eq hη.1 hr_meas hη_ae
  -- Symmetrically, define `s_t` from `κ'₀` and prove every `γ ∈ Γ_o(c 0, c t)` equals
  -- `(graphPlan (c t).1 s_t).map Prod.swap`.
  let w₀ : X → X := fun x₂ ↦ ∫ x₃, x₃ ∂(κ'₀ x₂)
  have hw₀_meas : Measurable w₀ :=
    (stronglyMeasurable_id.comp_measurable measurable_snd).integral_kernel_prod_right'.measurable
  let s_t : X → X := fun x₂ ↦ (1 - t)⁻¹ • (x₂ - t • w₀ x₂)
  have hs_meas : Measurable s_t :=
    measurable_const.smul (measurable_id.sub (measurable_const.smul hw₀_meas))
  have hgraph_left :
      ∀ (γ : ProbabilityMeasure (X × X))
        (hγ : γ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure),
        γ = (graphPlan (c t).toProbabilityMeasure s_t).map Prod.swap := by
    intro γ hγ
    obtain ⟨κ, κ', hκ, hκ', hκ_eq, hκ'_eq, hae, -⟩ := hcore γ η₀ hγ hη₀
    have hκ'_ae : ∀ᵐ x₂ ∂(c t).toProbabilityMeasure.toMeasure, κ' x₂ = κ'₀ x₂ :=
      Kernel.ae_eq_of_compProd_eq (hκ'_eq.trans hκ'₀_eq.symm)
    have hprod_ae : ∀ᵐ x₂ ∂(c t).toProbabilityMeasure.toMeasure,
        ∀ᵐ p ∂((κ x₂).prod (κ' x₂)), x₂ - p.1 = t • (p.2 - p.1) := by
      have h1 := Measure.ae_ae_of_ae_compProd hae
      filter_upwards [h1] with x₂ hx₂
      simpa only [Kernel.prod_apply] using hx₂
    have hγswap_ae : ∀ᵐ q ∂((γ : Measure (X × X)).map Prod.swap), q.2 = s_t q.1 := by
      rw [← hκ_eq]
      refine Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun measurable_snd (hs_meas.comp measurable_fst)) ?_
      filter_upwards [hprod_ae, hκ'_ae] with x₂ hx₂ hκ'x
      have hmeas_rel : MeasurableSet {p : X × X | x₂ - p.1 = t • (p.2 - p.1)} :=
        measurableSet_eq_fun (measurable_const.sub measurable_fst)
          (measurable_const.smul (measurable_snd.sub measurable_fst))
      have hfst_ae : ∀ᵐ x₁ ∂(κ x₂), ∀ᵐ x₃ ∂(κ' x₂), x₂ - x₁ = t • (x₃ - x₁) :=
        (Measure.ae_prod_iff_ae_ae hmeas_rel).1 hx₂
      have hsnd_ae : ∀ᵐ x₃ ∂(κ' x₂), ∀ᵐ x₁ ∂(κ x₂), x₂ - x₁ = t • (x₃ - x₁) := by
        have hswap : ∀ᵐ p ∂((κ' x₂).prod (κ x₂)), x₂ - p.2 = t • (p.1 - p.2) := by
          rw [← Measure.prod_swap]
          exact (ae_map_iff measurable_swap.aemeasurable
            (measurableSet_eq_fun (measurable_const.sub measurable_snd)
              (measurable_const.smul (measurable_fst.sub measurable_snd)))).2 hx₂
        exact (Measure.ae_prod_iff_ae_ae
          (measurableSet_eq_fun (measurable_const.sub measurable_snd)
            (measurable_const.smul (measurable_fst.sub measurable_snd)))).1 hswap
      obtain ⟨x₁₀, hx₁₀⟩ := hfst_ae.exists
      set b : X := t⁻¹ • x₂ - ((1 - t) / t) • x₁₀
      have hb_ae : ∀ᵐ x₃ ∂(κ' x₂), x₃ = b := by
        filter_upwards [hx₁₀] with x₃ hx₃
        have htne : t ≠ 0 := ht.1.ne'
        have htx₃ : t • x₃ = x₂ - (1 - t) • x₁₀ := by
          rw [smul_sub] at hx₃; rw [sub_smul, one_smul]
          have : t • x₃ = (x₂ - x₁₀) + t • x₁₀ := by rw [hx₃]; abel
          rw [this]; abel
        calc x₃ = t⁻¹ • (t • x₃) := (inv_smul_smul₀ htne x₃).symm
          _ = t⁻¹ • (x₂ - (1 - t) • x₁₀) := by rw [htx₃]
          _ = b := by dsimp only [b]; rw [smul_sub, smul_smul, div_eq_inv_mul]
      have hw_eq : w₀ x₂ = b := by
        dsimp only [w₀]
        rw [← hκ'x, integral_congr_ae hb_ae, integral_const, probReal_univ, one_smul]
      obtain ⟨x₃₀, hx₃₀_eq, hx₃₀_rel⟩ := (hb_ae.and hsnd_ae).exists
      filter_upwards [hx₃₀_rel] with x₁ hx₁
      have h1t : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
      have hlin : (1 - t) • x₁ = x₂ - t • x₃₀ := by
        rw [sub_smul, one_smul]; rw [smul_sub] at hx₁
        rw [← sub_eq_zero] at hx₁ ⊢
        calc x₁ - t • x₁ - (x₂ - t • x₃₀)
            = -(x₂ - x₁ - (t • x₃₀ - t • x₁)) := by abel
          _ = 0 := by rw [hx₁, neg_zero]
      dsimp only [s_t]
      rw [hw_eq, ← hx₃₀_eq, ← hlin, inv_smul_smul₀ h1t]
    have hswap_eq : γ.map Prod.swap = graphPlan (c t).toProbabilityMeasure s_t :=
      eq_graphPlan_of_ae_snd_eq (swap_mem_transportPlans hγ.1) hs_meas hγswap_ae
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have h2 := congrArg (fun ν : ProbabilityMeasure (X × X) ↦ (ν : Measure (X × X)).map Prod.swap)
      hswap_eq
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_swap measurable_swap,
      Prod.swap_swap_eq, Measure.map_id] using h2
  -- Finally prove `(7.2.6)`: `γ₀ = μ.map (interpPlanLeft t)`, `η₀ = μ.map (interpPlanRight t)`,
  -- and `(c t).1 = interpMeasure μ t`.
  let m₀ : Measure (X × (X × X)) := (c t).toProbabilityMeasure.toMeasure ⊗ₘ (κ₀ ×ₖ κ'₀)
  have hm₀_interp : ∀ᵐ q ∂m₀, q.1 = interpMap t q.2 := by
    filter_upwards [hae₀] with q hq
    simp only [interpMap, sub_smul, one_smul]
    rw [smul_sub] at hq
    rw [← sub_eq_zero] at hq ⊢
    calc q.1 - (q.2.1 - t • q.2.1 + t • q.2.2)
        = q.1 - q.2.1 - (t • q.2.2 - t • q.2.1) := by abel
      _ = 0 := hq
  have hγ₀_left : γ₀ = μ.map (interpPlanLeft t) := by
    apply Subtype.ext
    change (γ₀ : Measure (X × X)) = (μ : Measure (X × X)).map (interpPlanLeft t)
    rw [hμ_raw, Measure.map_map (measurable_interpPlanLeft t) measurable_snd]
    have h1 : m₀.map (fun q : X × X × X ↦ (q.2.1, q.1)) = (γ₀ : Measure (X × X)) := by
      have ha : m₀.map (Prod.map id Prod.fst) = (γ₀ : Measure (X × X)).map Prod.swap := by
        rw [(isCommonSourceGluing_prod _ κ₀ κ'₀).1, hκ₀_eq]
      have hb := congrArg (Measure.map Prod.swap) ha
      rw [Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hb
      exact hb
    rw [← h1]
    exact Measure.map_congr (hm₀_interp.mono fun q hq ↦ by
      simp only [Function.comp_def, interpPlanLeft, hq])
  have hη₀_right : η₀ = μ.map (interpPlanRight t) := by
    apply Subtype.ext
    change (η₀ : Measure (X × X)) = (μ : Measure (X × X)).map (interpPlanRight t)
    rw [hμ_raw, Measure.map_map (measurable_interpPlanRight t) measurable_snd]
    have h2 : m₀.map (fun q : X × X × X ↦ (q.1, q.2.2)) = (η₀ : Measure (X × X)) := by
      rw [← hκ'₀_eq]
      exact (isCommonSourceGluing_prod _ κ₀ κ'₀).2
    rw [← h2]
    exact Measure.map_congr (hm₀_interp.mono fun q hq ↦ by
      simp only [Function.comp_def, interpPlanRight, hq])
  have hct_eq : (c t).toProbabilityMeasure = interpMeasure μ t := by
    apply Subtype.ext
    change (c t).toProbabilityMeasure.toMeasure = (μ : Measure (X × X)).map (interpMap t)
    rw [← hγ₀.1.2, Measure.snd, hγ₀_left, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd (measurable_interpPlanLeft t)]
    rfl
  have hμ_comp : ∀ (hm : γ₀.toMeasure.snd = η₀.toMeasure.fst)
      (h₀ : IsTightMeasureSet {γ₀.toMeasure.fst})
      (h₁ : IsTightMeasureSet {η₀.toMeasure.snd}),
      μ = composePlans γ₀ η₀ hm h₀ h₁ := by
    intro hm h₀ h₁
    apply ProbabilityMeasure.toMeasure_injective
    have hcomp := composePlans_eq_of_disintegrations γ₀ η₀ hm h₀ h₁ κ₀ κ'₀
      (by rwa [hη₀.1.1]) (by rwa [hη₀.1.1])
    rw [hcomp, hη₀.1.1, hμ_raw]
    exact Measure.snd_compProd _ _
  refine ⟨γ₀, η₀, μ, r_t, s_t, hr_meas, hs_meas,
    hγ₀, fun γ hγ ↦ (hgraph_left γ hγ).trans (hgraph_left γ₀ hγ₀).symm, hgraph_left γ₀ hγ₀,
    hη₀, fun η hη ↦ (hgraph_right η hη).trans (hgraph_right η₀ hη₀).symm, hgraph_right η₀ hη₀,
    hμ_opt, hγ₀_left, hη₀_right, hct_eq, hμ_comp⟩

/-- **AGS Lemma 7.2.1** (pp. 158–159): for a constant-speed geodesic `c` in `P_p(X)` (`X` a
separable Hilbert space, `1 < p`) and `t ∈ (0, 1)`:
- `Γ_o(c t, c 1)` contains a unique plan `μ_{t1}`, induced by a Borel transport map `r_t`;
- `Γ_o(c 0, c t)` contains a unique plan `μ_{0t}`, induced by a Borel transport map `s_t` from
  `c t` to `c 0` (i.e. `μ_{0t} = (graphPlan (c t).1 s_t).map Prod.swap`);
- their composition `μ ∈ Γ_o(c 0, c 1)` satisfies `(7.2.6)`:
  `μ_{0t} = μ.map (interpPlanLeft t)`, `μ_{t1} = μ.map (interpPlanRight t)`, and
  `(c t).1 = interpMeasure μ t`. -/
theorem geodesic_interior_optimalPlans {p : ℝ} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    {c : ℝ → Wasserstein X p} (hc : EVIPaper.Sec2.IsGeodesic c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (μ₀t μt₁ μ : ProbabilityMeasure (X × X)) (r_t s_t : X → X),
      Measurable r_t ∧ Measurable s_t ∧
      μ₀t ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure ∧
      (∀ γ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure,
        γ = μ₀t) ∧
      μ₀t = (graphPlan (c t).toProbabilityMeasure s_t).map Prod.swap ∧
      μt₁ ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure ∧
      (∀ η ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure,
        η = μt₁) ∧
      μt₁ = graphPlan (c t).toProbabilityMeasure r_t ∧
      μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure ∧
      μ₀t = μ.map (interpPlanLeft t) ∧
      μt₁ = μ.map (interpPlanRight t) ∧
      (c t).toProbabilityMeasure = interpMeasure μ t := by
  obtain ⟨μ₀t, μt₁, μ, r_t, s_t, hr, hs, h0, h0u, h0g, h1, h1u, h1g, hμ, hL, hR, hI, -⟩ :=
    geodesic_interior_optimalPlans_aux hp1 hc ht
  exact ⟨μ₀t, μt₁, μ, r_t, s_t, hr, hs, h0, h0u, h0g, h1, h1u, h1g, hμ, hL, hR, hI⟩

/-- **AGS Lemma 7.2.1 (composition identification)**: for any optimal plans
`μ₀t ∈ Γ_o(c 0, c t)` and `μt₁ ∈ Γ_o(c t, c 1)` from an interior point `t ∈ (0, 1)` of a
constant-speed geodesic `c` in `P_p(X)` (`X` a separable Hilbert space, `1 < p`), their
composition `μ := composePlans μ₀t μt₁ hm h₀ h₁` belongs to `Γ_o(c 0, c 1)` and satisfies
`(7.2.6)`: `μ₀t = μ.map (interpPlanLeft t)`, `μt₁ = μ.map (interpPlanRight t)`, and
`(c t).1 = interpMeasure μ t`. -/
theorem geodesic_interior_composePlans {p : ℝ} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    {c : ℝ → Wasserstein X p} (hc : EVIPaper.Sec2.IsGeodesic c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {μ₀t μt₁ : ProbabilityMeasure (X × X)}
    (hμ₀t : μ₀t ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c t).toProbabilityMeasure)
    (hμt₁ : μt₁ ∈ optimalPlans (distPowCost p) (c t).toProbabilityMeasure (c 1).toProbabilityMeasure)
    (hm : μ₀t.toMeasure.snd = μt₁.toMeasure.fst)
    (h₀ : IsTightMeasureSet {μ₀t.toMeasure.fst})
    (h₁ : IsTightMeasureSet {μt₁.toMeasure.snd}) :
    let μ := composePlans μ₀t μt₁ hm h₀ h₁
    μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure ∧
    μ₀t = μ.map (interpPlanLeft t) ∧
    μt₁ = μ.map (interpPlanRight t) ∧
    (c t).toProbabilityMeasure = interpMeasure μ t := by
  obtain ⟨γ₀, η₀, μ, -, -, -, -, -, hγ_uniq, -, -, hη_uniq, -, hμ_opt, hL, hR, hI, hcomp⟩ :=
    geodesic_interior_optimalPlans_aux hp1 hc ht
  obtain rfl : μ₀t = γ₀ := hγ_uniq μ₀t hμ₀t
  obtain rfl : μt₁ = η₀ := hη_uniq μt₁ hμt₁
  rw [← hcomp hm h₀ h₁]
  exact ⟨hμ_opt, hL, hR, hI⟩

/-! ### §7.2.2 (converse): Every constant-speed geodesic is a displacement interpolation -/

/-- **AGS Theorem 7.2.2 (converse)**: every constant-speed geodesic `c` in `P_p(X)` (`X` a
separable Hilbert space, `1 < p`) is represented as `c t = interpMeasure μ t` for all `t ∈ [0, 1]`
by an optimal plan `μ ∈ Γ_o(c 0, c 1)`. -/
theorem exists_optimalPlan_eq_interp_of_isGeodesic {p : ℝ} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    {c : ℝ → Wasserstein X p} (hc : EVIPaper.Sec2.IsGeodesic c) :
    ∃ μ ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure,
      ∀ t ∈ Icc (0 : ℝ) 1, (c t).toProbabilityMeasure = interpMeasure μ t := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨μ₀h, μh₁, μ, -, -, -, -, hμ₀h_opt, hμ₀h_uniq, -, hμh₁_opt, hμh₁_uniq, -, hμ_opt,
    hμ₀h_eq, hμh₁_eq, hch_eq⟩ := geodesic_interior_optimalPlans hp1 hc hhalf
  refine ⟨μ, hμ_opt, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact (interpMeasure_zero hμ_opt.1).symm
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact (interpMeasure_one hμ_opt.1).symm
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · -- `0 < t < 1/2`: restrict `c` to `[0, 1/2]` via `s ↦ c (s / 2)` and apply Lemma 7.2.1 at `2t`.
    let cL : ℝ → Wasserstein X p := fun s ↦ c (s / 2)
    have hcL : EVIPaper.Sec2.IsGeodesic cL := ⟨fun s hs u hu ↦ by
      have hs' : s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hu' : u / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [cL, zero_div]
      rw [hc.dist_eq (s / 2) hs' (u / 2) hu', hc.dist_zero_left (Ioo_subset_Icc_self hhalf)]
      have heq : |u / 2 - s / 2| = |u - s| * (1 / 2) := by
        rw [show u / 2 - s / 2 = (u - s) * (1 / 2) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [heq]; ring⟩
    have h2t : 2 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, ν, -, -, -, -, -, -, -, -, -, -, hν_opt, -, -, hν_ct⟩ :=
      geodesic_interior_optimalPlans hp1 hcL h2t
    have hν_eq : ν = μ₀h := by
      have hν_opt' : ν ∈ optimalPlans (distPowCost p) (c 0).toProbabilityMeasure
          (c (1 / 2)).toProbabilityMeasure := by
        simpa [cL] using hν_opt
      exact hμ₀h_uniq ν hν_opt'
    have hctL : (c t).toProbabilityMeasure = interpMeasure ν (2 * t) := by
      have := hν_ct
      simp only [cL, show 2 * t / 2 = t by ring] at this
      exact this
    rw [hctL, hν_eq, hμ₀h_eq]
    apply Subtype.ext
    change ((μ : Measure (X × X)).map (interpPlanLeft (1 / 2))).map (interpMap (2 * t)) =
      (μ : Measure (X × X)).map (interpMap t)
    rw [Measure.map_map (measurable_interpMap (2 * t)) (measurable_interpPlanLeft (1 / 2))]
    congr 1
    funext q
    simp only [Function.comp_def, interpMap_comp_interpPlanLeft,
      show 2 * t * (1 / 2) = t by ring]
  · exact hch_eq
  · -- `1/2 < t < 1`: restrict `c` to `[1/2, 1]` via `s ↦ c (1/2 + s / 2)` and apply Lemma 7.2.1.
    let cR : ℝ → Wasserstein X p := fun s ↦ c (1 / 2 + s / 2)
    have hcR : EVIPaper.Sec2.IsGeodesic cR := ⟨fun s hs u hu ↦ by
      have hs' : 1 / 2 + s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hu' : 1 / 2 + u / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [cR, zero_div, add_zero, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      rw [hc.dist_eq (1 / 2 + s / 2) hs' (1 / 2 + u / 2) hu',
        hc.dist_one_right (Ioo_subset_Icc_self hhalf)]
      have heq : |(1 / 2 + u / 2) - (1 / 2 + s / 2)| = |u - s| * (1 - 1 / 2) := by
        rw [show (1 / 2 + u / 2) - (1 / 2 + s / 2) = (u - s) * (1 - 1 / 2) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
      rw [heq]; ring⟩
    have hs_in : 2 * t - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, ν, -, -, -, -, -, -, -, -, -, -, hν_opt, -, -, hν_ct⟩ :=
      geodesic_interior_optimalPlans hp1 hcR hs_in
    have hν_eq : ν = μh₁ := by
      have hν_opt' : ν ∈ optimalPlans (distPowCost p) (c (1 / 2)).toProbabilityMeasure
          (c 1).toProbabilityMeasure := by
        simpa [cR, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num] using hν_opt
      exact hμh₁_uniq ν hν_opt'
    have hctR : (c t).toProbabilityMeasure = interpMeasure ν (2 * t - 1) := by
      have := hν_ct
      simp only [cR, show 1 / 2 + (2 * t - 1) / 2 = t by ring] at this
      exact this
    rw [hctR, hν_eq, hμh₁_eq]
    apply Subtype.ext
    change ((μ : Measure (X × X)).map (interpPlanRight (1 / 2))).map (interpMap (2 * t - 1)) =
      (μ : Measure (X × X)).map (interpMap t)
    rw [Measure.map_map (measurable_interpMap (2 * t - 1)) (measurable_interpPlanRight (1 / 2))]
    congr 1
    funext q
    simp only [Function.comp_def, interpMap_comp_interpPlanRight,
      show 1 / 2 + (2 * t - 1) * (1 - 1 / 2) = t by ring]

/-- **AGS Theorem 7.2.2** (full iff characterization): for `1 < p` on a separable Hilbert space `X`,
a curve `c : ℝ → Wasserstein X p` is a constant-speed geodesic between `μ₀` and `μ₁` iff there
exists `μ ∈ Γ_o(μ₀, μ₁)` with `(c t).toProbabilityMeasure = interpMeasure μ t` for all `t ∈ [0, 1]`. -/
theorem isGeodesicBetween_iff_exists_optimalPlan {p : ℝ} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    {μ₀ μ₁ : Wasserstein X p} {c : ℝ → Wasserstein X p} :
    EVIPaper.Sec2.IsGeodesicBetween c μ₀ μ₁ ↔
      ∃ μ ∈ optimalPlans (distPowCost p) μ₀.toProbabilityMeasure μ₁.toProbabilityMeasure,
        ∀ t ∈ Icc (0 : ℝ) 1, (c t).toProbabilityMeasure = interpMeasure μ t := by
  constructor
  · rintro ⟨hc, rfl, rfl⟩
    exact exists_optimalPlan_eq_interp_of_isGeodesic hp1 hc
  · rintro ⟨μ, hμ, hct⟩
    have hg := isGeodesicBetween_interpWasserstein (hp := hp) (μ := μ₀) (ν := μ₁) hμ
    have hce : ∀ t ∈ Icc (0 : ℝ) 1, c t = interpWasserstein hp.out hμ.1 t := fun t ht ↦
      Wasserstein.ext' (hct t ht)
    refine ⟨⟨fun s hs t ht ↦ ?_⟩,
      (hce 0 ⟨le_rfl, zero_le_one⟩).trans hg.2.1,
      (hce 1 ⟨zero_le_one, le_rfl⟩).trans hg.2.2⟩
    rw [hce s hs, hce t ht, hce 0 ⟨le_rfl, zero_le_one⟩, hce 1 ⟨zero_le_one, le_rfl⟩]
    exact hg.1.dist_eq s hs t ht

end Lemma721

/-! ### §7.2.3: Geodesics on the real line (`(7.2.8)`) -/

section RealLine

/-- `z ↦ |z|^p` is strictly convex on `ℝ` for `1 < p`. -/
private theorem strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun z : ℝ ↦ |z| ^ p) := by
  have hp0 : 0 < p := by linarith
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_ne |x| |y| with h | h
  · -- `|x| = |y|` and `x ≠ y` forces `y = -x ≠ 0`, so `|a x + b y| = |a - b| |x| < |x|`.
    have hyx : y = -x := by linarith [(abs_eq_abs.1 h).resolve_left hxy]
    have hx0 : x ≠ 0 := fun h0 ↦ hxy (by rw [hyx, h0, neg_zero])
    have habs_lt : |a * x + b * y| < |x| := by
      rw [hyx, mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul]
      have h1 : |a - b| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      calc |a - b| * |x| < 1 * |x| := mul_lt_mul_of_pos_right h1 (abs_pos.2 hx0)
        _ = |x| := one_mul _
    calc |a * x + b * y| ^ p
        < |x| ^ p := Real.rpow_lt_rpow (abs_nonneg _) habs_lt hp0
      _ = a * |x| ^ p + b * |y| ^ p := by rw [← h, ← add_mul, hab, one_mul]
  · have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have hlt := (strictConvexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) h ha hb hab
    simp only [smul_eq_mul] at hlt
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans_lt hlt

/-- For `1 < p` and `μ, ν ∈ P_p(ℝ)`, every `W_p`-optimal plan equals `quantilePlan μ ν`. -/
theorem eq_quantilePlan_of_mem_optimalPlans_distPowCost {p : ℝ} (hp : 1 < p)
    {μ ν : ProbabilityMeasure ℝ}
    (hμ : HasFiniteMoment p (μ : Measure ℝ)) (hν : HasFiniteMoment p (ν : Measure ℝ))
    {γ : ProbabilityMeasure (ℝ × ℝ)} (hγ : γ ∈ optimalPlans (distPowCost p) μ ν) :
    γ = quantilePlan μ ν := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 ≤ p := by linarith
  have hcost_eq : (distPowCost p : ℝ × ℝ → ℝ≥0∞) =
      fun z ↦ ENNReal.ofReal (|z.1 - z.2| ^ p) := by
    funext z
    rw [distPowCost, ← ofReal_dist_rpow hp0, Real.dist_eq]
  rw [hcost_eq] at hγ
  have hfin : planCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ p)) γ ≠ ⊤ := by
    rw [hγ.2, ← hcost_eq]
    exact wassersteinPow_ne_top hp1 hμ hν
  have hk_cont : Continuous (fun z : ℝ × ℝ ↦ |z.1 - z.2| ^ p) :=
    ((continuous_fst.sub continuous_snd).abs).rpow_const fun _ ↦ Or.inr hp0
  exact eq_quantilePlan_of_strict_swap hk_cont (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun hx hy ↦ strictConvex_displacement_swap_lt (strictConvexOn_abs_rpow hp) hx hy) hγ hfin

/-- The quantile of the pushforward of Lebesgue measure on `(0, 1)` by a function `g` that is
monotone on `(0, 1)` agrees with `g` Lebesgue-a.e. on `(0, 1)`. -/
theorem quantile_map_quantileLevels_ae {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ioo 0 1))
    (hg_meas : Measurable g) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), quantile (quantileLevels.map g) s = g s := by
  set ν : ProbabilityMeasure ℝ := quantileLevels.map g
  have hcont_ae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ContinuousWithinAt g (Ioo 0 1) s := by
    have hcount := hg_mono.countable_not_continuousWithinAt
    have hnull : volume {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Ioo 0 1) x} = 0 :=
      hcount.measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hmem : ∀ᵐ x ∂(volume : Measure ℝ),
        x ∉ {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Ioo 0 1) x} :=
      measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [hmem] with s hs hsIoo
    by_contra hnc
    exact hs ⟨hsIoo, hnc⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hcont_ae] with s hs hcs
  have hcont : ContinuousAt g s := hcs.continuousAt (isOpen_Ioo.mem_nhds hs)
  refine le_antisymm ?_ ?_
  · -- `quantile ν s ≤ g s`: show `quantile ν s ≤ b` for every `b > g s`.
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hlt : ∀ᶠ u in 𝓝 s, g u < b := hcont.eventually (gt_mem_nhds hb)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlt
    set s' := min ((s + 1) / 2) (s + δ / 2)
    have hs_lt : s < s' := lt_min (by linarith [hs.2]) (by linarith)
    have hs'_lt : s' < 1 := (min_le_left _ _).trans_lt (by linarith [hs.2])
    have hs'_le : s' ≤ cdf (ν : Measure ℝ) b := by
      have hsub : Ioo (0 : ℝ) s' ⊆ g ⁻¹' Iic b ∩ Ioo 0 1 := by
        intro u hu
        refine ⟨?_, hu.1, hu.2.trans hs'_lt⟩
        have hs'_dist : dist s' s < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs_lt)]
          have : s' ≤ s + δ / 2 := min_le_right _ _
          linarith
        have hgs' : g s' < b := hball hs'_dist
        exact (hg_mono ⟨hu.1, hu.2.trans hs'_lt⟩ ⟨hs.1.trans hs_lt, hs'_lt⟩ hu.2.le).trans hgs'.le
      have hmeas : (ν : Measure ℝ) (Iic b) ≥ ENNReal.ofReal s' := by
        change ((volume.restrict (Ioo (0 : ℝ) 1)).map g) (Iic b) ≥ _
        rw [Measure.map_apply hg_meas measurableSet_Iic, Measure.restrict_apply (hg_meas measurableSet_Iic)]
        calc ENNReal.ofReal s' = volume (Ioo (0 : ℝ) s') := by simp [Real.volume_Ioo]
          _ ≤ volume (g ⁻¹' Iic b ∩ Ioo 0 1) := measure_mono hsub
      rw [cdf_eq_real]
      have hfin : (ν : Measure ℝ) (Iic b) ≠ ⊤ := measure_ne_top _ _
      have := ENNReal.toReal_mono hfin hmeas
      rwa [ENNReal.toReal_ofReal (by linarith [hs.1, hs_lt])] at this
    exact quantile_le_of_lt_cdf ν hs (hs_lt.trans_le hs'_le)
  · -- `g s ≤ quantile ν s`: show `b < quantile ν s` for every `b < g s`.
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hgt : ∀ᶠ u in 𝓝 s, b < g u := hcont.eventually (lt_mem_nhds hb)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgt
    set s' := max (s / 2) (s - δ / 2)
    have hs'_pos : 0 < s' := lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _)
    have hs'_lt : s' < s := max_lt (by linarith [hs.1]) (by linarith)
    have hcdf_le : cdf (ν : Measure ℝ) b ≤ s' := by
      have hsub : g ⁻¹' Iic b ∩ Ioo 0 1 ⊆ Ioo (0 : ℝ) s' := by
        intro u ⟨hub, hu0, hu1⟩
        refine ⟨hu0, ?_⟩
        by_contra hge
        push Not at hge
        have hs'_dist : dist s' s < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs'_lt), neg_sub]
          have : s - δ / 2 ≤ s' := le_max_right _ _
          linarith
        have hgs' : b < g s' := hball hs'_dist
        have hle := hg_mono ⟨hs'_pos, hs'_lt.trans hs.2⟩ ⟨hu0, hu1⟩ hge
        exact (hgs'.trans_le hle).not_ge hub
      have hmeas : (ν : Measure ℝ) (Iic b) ≤ ENNReal.ofReal s' := by
        change ((volume.restrict (Ioo (0 : ℝ) 1)).map g) (Iic b) ≤ _
        rw [Measure.map_apply hg_meas measurableSet_Iic, Measure.restrict_apply (hg_meas measurableSet_Iic)]
        calc volume (g ⁻¹' Iic b ∩ Ioo 0 1) ≤ volume (Ioo (0 : ℝ) s') := measure_mono hsub
          _ = ENNReal.ofReal s' := by simp [Real.volume_Ioo]
      rw [cdf_eq_real]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      rwa [ENNReal.toReal_ofReal hs'_pos.le] at this
    exact (lt_quantile_of_cdf_lt ν hs (hcdf_le.trans_lt hs'_lt)).le

/-- **AGS `(7.2.8)`**: on `X = ℝ` with `1 < p`, for any `μ₁, μ₂ ∈ P_p(ℝ)`, any `W_p`-optimal plan
`γ ∈ Γ_o(μ₁, μ₂)`, and any `t ∈ [0, 1]`, the quantile function of the geodesic `μ_t = interpMeasure γ t`
interpolates linearly:
`quantile (interpMeasure γ t) s = (1 - t) * quantile μ₁ s + t * quantile μ₂ s` for a.e. `s ∈ (0, 1)`. -/
theorem quantile_interpMeasure_ae {p : ℝ} (hp : 1 < p)
    {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (hμ₁ : HasFiniteMoment p (μ₁ : Measure ℝ)) (hμ₂ : HasFiniteMoment p (μ₂ : Measure ℝ))
    {γ : ProbabilityMeasure (ℝ × ℝ)} (hγ : γ ∈ optimalPlans (distPowCost p) μ₁ μ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      quantile (interpMeasure γ t) s = (1 - t) * quantile μ₁ s + t * quantile μ₂ s := by
  have hγ_eq : γ = quantilePlan μ₁ μ₂ :=
    eq_quantilePlan_of_mem_optimalPlans_distPowCost hp hμ₁ hμ₂ hγ
  let g : ℝ → ℝ := fun s ↦ (1 - t) * quantile μ₁ s + t * quantile μ₂ s
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_quantile μ₁)).add
      (measurable_const.mul (measurable_quantile μ₂))
  have hg_mono : MonotoneOn g (Ioo 0 1) := fun a ha b hb hab ↦
    add_le_add
      (mul_le_mul_of_nonneg_left (monotoneOn_quantile μ₁ ha hb hab) (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left (monotoneOn_quantile μ₂ ha hb hab) ht.1)
  have hinterp : interpMeasure γ t = quantileLevels.map g := by
    rw [hγ_eq]
    apply Subtype.ext
    change ((quantileLevels : Measure ℝ).map (fun s ↦ (quantile μ₁ s, quantile μ₂ s))).map
        (interpMap t) = (quantileLevels : Measure ℝ).map g
    rw [Measure.map_map (measurable_interpMap t)
      ((measurable_quantile μ₁).prodMk (measurable_quantile μ₂))]
    rfl
  rw [hinterp]
  exact quantile_map_quantileLevels_ae hg_mono hg_meas

end RealLine

end GradientFlows
