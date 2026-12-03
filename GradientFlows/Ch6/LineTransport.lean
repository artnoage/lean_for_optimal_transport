module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch6.Quantile
public import GradientFlows.Ch6.SupportMonotone
public import GradientFlows.Ch5.UnifIntegrable
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Optimal transport on the real line

AGS, second edition, Theorem 6.0.2 and (6.0.3), pp. 134–135. Uncrossing two pairs decreases
the sum of convex displacement costs. A bounded strictly ordered perturbation selects the
common quantile plan for costs with ties and lets us remove the perturbation without a moment
assumption. Strict convexity gives uniqueness at finite cost.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace GradientFlows

private theorem crossing_weights {x X y Y : ℝ} (hx : x < X) (hy : y < Y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      a * (x - Y) + b * (X - y) = x - y ∧ b * (x - Y) + a * (X - y) = X - Y := by
  have hd : 0 < (X - x) + (Y - y) := by linarith
  refine ⟨(X - x) / ((X - x) + (Y - y)), (Y - y) / ((X - x) + (Y - y)),
    div_pos (sub_pos.2 hx) hd, div_pos (sub_pos.2 hy) hd, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem add_weighted_pair (u v a b : ℝ) (hab : a + b = 1) :
    (a * u + b * v) + (b * u + a * v) = u + v := by
  calc _ = (a + b) * (u + v) := by ring
       _ = _ := by rw [hab, one_mul]

/-- Sorting two pairs lowers every convex displacement cost. -/
theorem convex_displacement_swap_le {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h) {x X y Y : ℝ}
    (hx : x < X) (hy : y < Y) : h (x - y) + h (X - Y) ≤ h (x - Y) + h (X - y) := by
  obtain ⟨a, b, ha, hb, hab, h₁, h₂⟩ := crossing_weights hx hy
  have H := add_le_add
    (hh.2 (mem_univ (x - Y)) (mem_univ (X - y)) ha.le hb.le hab)
    (hh.2 (mem_univ (x - Y)) (mem_univ (X - y)) hb.le ha.le ((add_comm b a).trans hab))
  simpa only [smul_eq_mul, h₁, h₂, add_weighted_pair _ _ _ _ hab] using H

/-- With a strictly convex displacement cost each strict crossing gives a strict decrease. -/
theorem strictConvex_displacement_swap_lt {h : ℝ → ℝ} (hh : StrictConvexOn ℝ univ h)
    {x X y Y : ℝ} (hx : x < X) (hy : y < Y) :
    h (x - y) + h (X - Y) < h (x - Y) + h (X - y) := by
  obtain ⟨a, b, ha, hb, hab, h₁, h₂⟩ := crossing_weights hx hy
  have hne : x - Y ≠ X - y := by linarith
  have H := add_lt_add
    (hh.2 (mem_univ (x - Y)) (mem_univ (X - y)) hne ha hb hab)
    (hh.2 (mem_univ (x - Y)) (mem_univ (X - y)) hne hb ha ((add_comm b a).trans hab))
  simpa only [smul_eq_mul, h₁, h₂, add_weighted_pair _ _ _ _ hab] using H

/-- A finite-cost optimizer for a cost strictly decreased by uncrossing is uniquely determined
by its marginals. -/
theorem eq_quantilePlan_of_strict_swap {μ ν : ProbabilityMeasure ℝ} {k : ℝ × ℝ → ℝ}
    (hk : Continuous k) (h₀ : ∀ z, 0 ≤ k z)
    (hs : ∀ {x X y Y : ℝ}, x < X → y < Y → k (x, y) + k (X, Y) < k (x, Y) + k (X, y))
    {γ : ProbabilityMeasure (ℝ × ℝ)} (hγ : γ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (k z)) μ ν)
    (hfin : planCost (fun z ↦ ENNReal.ofReal (k z)) γ ≠ ⊤) : γ = quantilePlan μ ν := by
  have hcyc := cMonotone_support_of_mem_optimalPlans (ENNReal.continuous_ofReal.comp hk)
    (fun _ ↦ ENNReal.ofReal_ne_top) hγ hfin
  apply eq_quantilePlan_of_ordered_support hγ.1
  intro z hz w hw hx
  by_contra! hy
  have hmem : ∀ i : Fin 2, ![z, w] i ∈ (γ : Measure (ℝ × ℝ)).support := by
    intro i
    fin_cases i <;> assumption
  have H := hcyc 2 ![z, w] hmem (Equiv.swap 0 1)
  have H' : ENNReal.ofReal (k z) + ENNReal.ofReal (k w) ≤
      ENNReal.ofReal (k (z.1, w.2)) + ENNReal.ofReal (k (w.1, z.2)) := by
    simpa [Fin.sum_univ_two, Equiv.swap_apply_def] using H
  rw [← ENNReal.ofReal_add (h₀ _) (h₀ _), ← ENNReal.ofReal_add (h₀ _) (h₀ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (h₀ _) (h₀ _))] at H'
  exact (hs hx hy).not_ge H'

private noncomputable def tieCost (z : ℝ × ℝ) : ℝ :=
  Real.sigmoid z.1 * Real.sigmoid (-z.2)

private theorem tieCost_nonneg (z : ℝ × ℝ) : 0 ≤ tieCost z :=
  mul_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)

private theorem tieCost_le_one (z : ℝ × ℝ) : tieCost z ≤ 1 :=
  (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans
    (Real.sigmoid_le_one _)

private theorem tieCost_strict_swap {x X y Y : ℝ} (hx : x < X) (hy : y < Y) :
    tieCost (x, y) + tieCost (X, Y) < tieCost (x, Y) + tieCost (X, y) := by
  dsimp only [tieCost]
  nlinarith [mul_pos (sub_pos.2 (Real.sigmoid_lt hx)) (sub_pos.2 (Real.sigmoid_lt (neg_lt_neg hy)))]

/-- The common quantile plan minimizes any continuous nonnegative cost for which uncrossing
never increases cost. The bounded perturbation costs at most `ε` under every probability law. -/
theorem quantilePlan_optimal_of_swap {k : ℝ × ℝ → ℝ} (hk : Continuous k) (hk₀ : ∀ z, 0 ≤ k z)
    (hs : ∀ {x X y Y : ℝ}, x < X → y < Y → k (x, y) + k (X, Y) ≤ k (x, Y) + k (X, y))
    (μ ν : ProbabilityMeasure ℝ) : quantilePlan μ ν ∈ optimalPlans (fun z ↦ ENNReal.ofReal
      (k z)) μ ν := by
  let c (z : ℝ × ℝ) := ENNReal.ofReal (k z)
  have hq := quantilePlan_mem_transportPlans μ ν
  refine ⟨hq, le_antisymm (le_iInf₂ fun γ hγ ↦ ?_) (kantorovichCost_le_planCost hq)⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hγfin
  let g (z : ℝ × ℝ) := k z + ε * tieCost z
  have hg : Continuous g := hk.add (continuous_const.mul (by unfold tieCost; fun_prop))
  have hg₀ z : 0 ≤ g z := add_nonneg (hk₀ z) (mul_nonneg ε.coe_nonneg (tieCost_nonneg z))
  have hgS {x X y Y : ℝ} (hx : x < X) (hy : y < Y) :
      g (x, y) + g (X, Y) < g (x, Y) + g (X, y) := by
    have H := mul_lt_mul_of_pos_left (tieCost_strict_swap hx hy)
      (show (0 : ℝ) < ε by exact_mod_cast hε)
    dsimp [g]
    linarith [hs hx hy]
  let d (z : ℝ × ℝ) := ENNReal.ofReal (g z)
  have hlow z : c z ≤ d z :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg ε.coe_nonneg (tieCost_nonneg z)))
  have hupp (z : ℝ × ℝ) : d z ≤ c z + ε := by
    change ENNReal.ofReal (k z + (ε : ℝ) * tieCost z) ≤ _
    rw [ENNReal.ofReal_add (hk₀ z) (mul_nonneg ε.coe_nonneg (tieCost_nonneg z))]
    apply add_le_add_right
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ε.coe_nonneg (tieCost_le_one z))
  have hupper (π : ProbabilityMeasure (ℝ × ℝ)) : planCost d π ≤ planCost c π + ε := by
    calc
      _ ≤ ∫⁻ z, (c z + ε) ∂(π : Measure _) := lintegral_mono hupp
      _ = _ := by rw [lintegral_add_right c measurable_const]; simp [planCost]
  obtain ⟨π, hπ⟩ := exists_mem_optimalPlans radonSpace_of_polishSpace radonSpace_of_polishSpace
    (ENNReal.continuous_ofReal.comp hg).lowerSemicontinuous μ ν
  have hcomp : planCost d π ≤ planCost c γ + ε :=
    (le_planCost_of_mem_optimalPlans hπ hγ).trans (hupper γ)
  have hfin : planCost d π ≠ ⊤ :=
    (hcomp.trans_lt (ENNReal.add_lt_top.2 ⟨hγfin, ENNReal.coe_lt_top⟩)).ne
  rw [← eq_quantilePlan_of_strict_swap hg hg₀ (fun hx hy ↦ hgS hx hy) hπ hfin]
  exact (lintegral_mono (μ := (π : Measure _)) hlow).trans hcomp

/-- **AGS Theorem 6.0.2(ii).** The common quantile plan attains the optimal cost for every
nonnegative convex displacement cost. -/
theorem quantilePlan_optimal_convex {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h) (h₀ : ∀ t, 0 ≤ h t)
    (μ ν : ProbabilityMeasure ℝ) :
    quantilePlan μ ν ∈ optimalPlans (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν := by
  have hc : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  exact quantilePlan_optimal_of_swap (hc.comp (continuous_fst.sub continuous_snd)) (fun z ↦ h₀ _)
    (fun hx hy ↦ convex_displacement_swap_le hh hx hy) μ ν

/-- **AGS (6.0.3).** The Kantorovich cost equals the integral of the two quantiles. -/
theorem kantorovichCost_eq_lintegral_quantiles {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h)
    (h₀ : ∀ t, 0 ≤ h t) (μ ν : ProbabilityMeasure ℝ) :
    kantorovichCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h (quantile μ s - quantile ν s)) := by
  have hc : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  rw [← (quantilePlan_optimal_convex hh h₀ μ ν).2, planCost, quantilePlan,
    ProbabilityMeasure.toMeasure_map]
  exact lintegral_map (ENNReal.continuous_ofReal.comp (hc.comp (continuous_fst.sub
    continuous_snd))).measurable ((measurable_quantile μ).prodMk (measurable_quantile ν))

/-- **AGS Theorem 6.0.2(i), existence.** For an atomless source the optimal quantile plan is
the graph of the quantile of the target composed with the distribution of the source. -/
theorem graphPlan_quantile_optimal {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h) (h₀ : ∀ t, 0 ≤ h t)
    (μ ν : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    graphPlan μ (quantile ν ∘ leftCDF μ) ∈ optimalPlans
      (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν := by
  rw [graphPlan_quantile_leftCDF]
  exact quantilePlan_optimal_convex hh h₀ μ ν

/-- In the atomless case the quantile map also attains the infimum in the Monge problem. -/
theorem mongeCost_eq_kantorovichCost_convex_line {h : ℝ → ℝ} (hh : ConvexOn ℝ univ h)
    (h₀ : ∀ t, 0 ≤ h t) (μ ν : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    mongeCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν =
      kantorovichCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν := by
  let c (z : ℝ × ℝ) := ENNReal.ofReal (h (z.1 - z.2))
  have hh' : Continuous h := continuousOn_univ.1 (hh.continuousOn isOpen_univ)
  have hc : Measurable c :=
    (ENNReal.continuous_ofReal.comp (hh'.comp (continuous_fst.sub continuous_snd))).measurable
  have ht := (measurable_quantile ν).comp (monotone_leftCDF μ).measurable
  apply le_antisymm _ (kantorovichCost_le_mongeCost c hc μ ν)
  rw [← (graphPlan_quantile_optimal hh h₀ μ ν).2, planCost_graphPlan c hc _ ht]
  exact iInf_le_of_le (quantile ν ∘ leftCDF μ) (iInf_le_of_le ht
    (iInf_le _ (map_quantile_leftCDF μ ν)))

/-- Every coupling of two laws with finite `p`-th moments has finite cost for a displacement
cost with at most `p`-growth. -/
theorem planCost_lt_top_of_displacement_growth {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    {h : ℝ → ℝ} (hgrowth : ∀ t, h t ≤ K * (1 + |t| ^ p)) {μ ν : ProbabilityMeasure ℝ}
    (hμ : HasFiniteMoment p (μ : Measure ℝ)) (hν : HasFiniteMoment p (ν : Measure ℝ))
    {γ : ProbabilityMeasure (ℝ × ℝ)} (hγ : γ ∈ transportPlans μ ν) :
    planCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) γ < ⊤ := by
  let F (x : ℝ) := ENNReal.ofReal (dist x 0 ^ p)
  let A := ENNReal.ofReal K
  let B := ENNReal.ofReal ((2 : ℝ) ^ p)
  have hB : 0 ≤ (2 : ℝ) ^ p := by positivity
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp)).measurable
  have hxy (z : ℝ × ℝ) : ENNReal.ofReal (h (z.1 - z.2)) ≤
      A * (1 + B * (F z.1 + F z.2)) := by
    have hd := dist_rpow_le z.1 (0 : ℝ) z.2 hp
    rw [dist_comm (0 : ℝ) z.2, Real.dist_eq z.1 z.2] at hd
    have hb : h (z.1 - z.2) ≤ K * (1 + (2 : ℝ) ^ p * (dist z.1 0 ^ p + dist z.2 0 ^ p)) := by
      apply (hgrowth _).trans
      gcongr
      linarith
    apply (ENNReal.ofReal_le_ofReal hb).trans_eq
    have h₁ : 0 ≤ dist z.1 0 ^ p := Real.rpow_nonneg dist_nonneg _
    have h₂ : 0 ≤ dist z.2 0 ^ p := Real.rpow_nonneg dist_nonneg _
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add zero_le_one (mul_nonneg hB (add_nonneg h₁ h₂)),
      ENNReal.ofReal_one, ENNReal.ofReal_mul hB, ENNReal.ofReal_add h₁ h₂]
  have hfst : ∫⁻ z, F z.1 ∂(γ : Measure (ℝ × ℝ)) = ∫⁻ x, F x ∂(μ : Measure ℝ) := by
    rw [← hγ.1]
    exact (lintegral_map hF measurable_fst).symm
  have hsnd : ∫⁻ z, F z.2 ∂(γ : Measure (ℝ × ℝ)) = ∫⁻ y, F y ∂(ν : Measure ℝ) := by
    rw [← hγ.2]
    exact (lintegral_map hF measurable_snd).symm
  have hμF : ∫⁻ x, F x ∂(μ : Measure ℝ) < ⊤ := hμ.lintegral_lt_top hp 0
  have hνF : ∫⁻ y, F y ∂(ν : Measure ℝ) < ⊤ := hν.lintegral_lt_top hp 0
  calc
    _ ≤ ∫⁻ z, A * (1 + B * (F z.1 + F z.2)) ∂(γ : Measure (ℝ × ℝ)) := lintegral_mono hxy
    _ = A * (1 + B * ((∫⁻ x, F x ∂(μ : Measure ℝ)) + ∫⁻ y, F y ∂(ν : Measure ℝ))) := by
      rw [lintegral_const_mul A (by fun_prop), lintegral_add_left measurable_const,
        lintegral_const_mul B (by fun_prop), lintegral_add_left
          (show Measurable (fun z : ℝ × ℝ ↦ F z.1) from hF.comp measurable_fst),
        hfst, hsnd]
      simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hμF, hνF⟩)⟩)

/-- Strict convexity determines the entire optimal coupling whenever its cost is finite. -/
theorem eq_quantilePlan_of_strictConvex {h : ℝ → ℝ} (hh : StrictConvexOn ℝ univ h)
    (h₀ : ∀ t, 0 ≤ h t) {μ ν : ProbabilityMeasure ℝ} {γ : ProbabilityMeasure (ℝ × ℝ)}
    (hγ : γ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν)
    (hfin : planCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) γ ≠ ⊤) : γ = quantilePlan μ ν := by
  have hc : Continuous h := continuousOn_univ.1 (hh.convexOn.continuousOn isOpen_univ)
  exact eq_quantilePlan_of_strict_swap (hc.comp (continuous_fst.sub continuous_snd)) (fun z ↦ h₀ _)
    (fun hx hy ↦ strictConvex_displacement_swap_lt hh hx hy) hγ hfin

/-- **AGS Theorem 6.0.2(i), uniqueness.** For atomless `μ`, any optimal measurable map agrees
`μ`-almost everywhere with `Qν ∘ Fμ` under the strict convexity and moment hypotheses. -/
theorem ae_eq_quantile_of_optimal_map {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ univ h) (h₀ : ∀ t, 0 ≤ h t)
    (hgrowth : ∀ t, h t ≤ K * (1 + |t| ^ p)) {μ ν : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)] (hμ : HasFiniteMoment p (μ : Measure ℝ))
    (hν : HasFiniteMoment p (ν : Measure ℝ)) {t : ℝ → ℝ} (ht : Measurable t)
    (hopt : graphPlan μ t ∈ optimalPlans (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν) :
    t =ᵐ[(μ : Measure ℝ)] quantile ν ∘ leftCDF μ := by
  have hfin := planCost_lt_top_of_displacement_growth hp hK hgrowth hμ hν hopt.1
  have he := (eq_quantilePlan_of_strictConvex hh h₀ hopt hfin.ne).trans
    (graphPlan_quantile_leftCDF μ ν).symm
  let g := quantile ν ∘ leftCDF μ
  have hg : Measurable g := (measurable_quantile ν).comp (monotone_leftCDF μ).measurable
  have hE : MeasurableSet {z : ℝ × ℝ | z.2 = g z.1} :=
    measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  have hgraph : ∀ᵐ z ∂(graphPlan μ g : Measure (ℝ × ℝ)), z.2 = g z.1 :=
    (ae_map_iff (measurable_id.prodMk hg).aemeasurable hE).2 (by simp)
  rw [← he] at hgraph
  exact ae_of_ae_map (measurable_id.prodMk ht).aemeasurable hgraph

/-- Uniqueness stated directly for a measurable map attaining the Monge infimum. -/
theorem ae_eq_quantile_of_monge_minimizer {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ univ h) (h₀ : ∀ t, 0 ≤ h t)
    (hgrowth : ∀ t, h t ≤ K * (1 + |t| ^ p)) {μ ν : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)] (hμ : HasFiniteMoment p (μ : Measure ℝ))
    (hν : HasFiniteMoment p (ν : Measure ℝ)) {t : ℝ → ℝ} (ht : Measurable t)
    (hmap : (μ : Measure ℝ).map t = ν)
    (hmin : (∫⁻ x, ENNReal.ofReal (h (x - t x)) ∂(μ : Measure ℝ)) =
      mongeCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν) :
    t =ᵐ[(μ : Measure ℝ)] quantile ν ∘ leftCDF μ := by
  apply ae_eq_quantile_of_optimal_map hp hK hh h₀ hgrowth hμ hν ht
  have hg := graphPlan_mem_transportPlans μ ht.aemeasurable
  refine ⟨⟨hg.1, hg.2.trans hmap⟩, ?_⟩
  have hc : Continuous h := continuousOn_univ.1 (hh.convexOn.continuousOn isOpen_univ)
  let c (z : ℝ × ℝ) := ENNReal.ofReal (h (z.1 - z.2))
  have hm : Measurable c :=
    (ENNReal.continuous_ofReal.comp (hc.comp (continuous_fst.sub continuous_snd))).measurable
  exact (planCost_graphPlan c hm μ ht).trans
    (hmin.trans (mongeCost_eq_kantorovichCost_convex_line hh.convexOn h₀ μ ν))

/-- Convert the two constants and arbitrary base point of AGS (5.1.21) to the growth bound
at the origin used above. -/
theorem exists_displacement_growth_bound {p A B b : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {h : ℝ → ℝ} (hgrowth : ∀ t, |h t| ≤ A + B * dist b t ^ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, h t ≤ K * (1 + |t| ^ p) := by
  let D := B * (2 : ℝ) ^ p
  let C := A + D * dist b 0 ^ p
  have hD : 0 ≤ D := mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)
  have hC : 0 ≤ C := add_nonneg hA (mul_nonneg hD (Real.rpow_nonneg dist_nonneg _))
  refine ⟨max C D, le_trans hC (le_max_left _ _), fun t ↦ ?_⟩
  have hd := dist_rpow_le b 0 t hp
  rw [dist_zero_left, Real.norm_eq_abs] at hd
  calc
    h t ≤ A + B * dist b t ^ p := (le_abs_self _).trans (hgrowth t)
    _ ≤ C + D * |t| ^ p := by
      dsimp [C, D]
      linarith [mul_le_mul_of_nonneg_left hd hB]
    _ ≤ max C D + max C D * |t| ^ p := by
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = _ := by ring

end GradientFlows
