module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.GaussianRademacher
public import GradientFlows.Ch6.Potentials
public import GradientFlows.Ch6.OptimalMap

/-!
# AGS Theorem 6.2.10: optimal transport maps in Hilbert spaces

`X` is a separable real Hilbert space and `c(x, y) = ‖x − y‖^p / p` with `p > 1`.

## Analysis of the cost
* `hasFDerivAt_pCost`: `∇ₓ c(x, y) = ‖x − y‖^{p−2}(x − y)`.
* `inner_gradient_eq_of_isMinOn`: if `x` minimises `c(·, y) − ϕ` and `ϕ` is Gâteaux differentiable
  at `x` with differential `L`, then `L = ⟪‖x − y‖^{p−2}(x − y), ·⟫`.
* `rpow_smul_rpow_smul_eq`: the duality maps `w ↦ ‖w‖^{p−2} w` and `g ↦ ‖g‖^{q−2} g` are inverse,
  so `y = x − ‖g‖^{q−2} g` is determined by the gradient `g` (`eq_sub_of_isMinOn`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

section Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `p`-cost `‖x − y‖^p / p`. -/
noncomputable def pCost (p : ℝ) (z : X × X) : ℝ := ‖z.1 - z.2‖ ^ p / p

theorem hasFDerivAt_pCost {p : ℝ} (hp : 1 < p) (x y : X) :
    HasFDerivAt (fun x' ↦ pCost p (x', y)) (innerSL ℝ (‖x - y‖ ^ (p - 2) • (x - y))) x := by
  have h1 : HasFDerivAt (fun x' : X ↦ ‖x' - y‖ ^ p)
      ((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)) x := by
    have := (hasFDerivAt_norm_rpow (x - y) hp).comp x ((hasFDerivAt_id x).sub_const y)
    convert this using 1
    · rfl
    · exact ((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)).comp_id.symm
  have h := h1.mul_const p⁻¹
  have hp0 : p ≠ 0 := by linarith
  have hfun : (fun x' ↦ pCost p (x', y)) = fun x' : X ↦ ‖x' - y‖ ^ p * p⁻¹ := by
    funext x'; simp [pCost, div_eq_mul_inv]
  rw [hfun]
  convert h using 1
  ext v
  simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
  field_simp

/-- **First-order condition.** If `x` minimises `c(·, y) − ϕ` and `ϕ` has Gâteaux differential `L`
at `x`, then `L` is the gradient of the cost. -/
theorem inner_gradient_eq_of_isMinOn {p : ℝ} (hp : 1 < p) {ϕ : X → ℝ} {L : StrongDual ℝ X}
    {x y : X} (hL : ∀ v, HasLineDerivAt ℝ ϕ (L v) x v)
    (hmin : ∀ x', pCost p (x, y) - ϕ x ≤ pCost p (x', y) - ϕ x') :
    L = innerSL ℝ (‖x - y‖ ^ (p - 2) • (x - y)) := by
  ext v
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hc : HasDerivAt (fun t : ℝ ↦ pCost p (x + t • v, y))
      (innerSL ℝ (‖x - y‖ ^ (p - 2) • (x - y)) v) 0 := by
    have h0 : HasFDerivAt (fun x' ↦ pCost p (x', y)) (innerSL ℝ (‖x - y‖ ^ (p - 2) • (x - y)))
        (x + (0 : ℝ) • v) := by simpa using hasFDerivAt_pCost hp x y
    exact h0.comp_hasDerivAt (0 : ℝ) hline
  have hh := hc.sub (hL v)
  have hloc : IsLocalMin (fun t : ℝ ↦ pCost p (x + t • v, y) - ϕ (x + t • v)) 0 :=
    Eventually.of_forall fun t ↦ by simpa using hmin (x + t • v)
  have := hloc.hasDerivAt_eq_zero hh
  linarith

/-- The duality maps of exponents `p` and `q` are inverse to each other. -/
theorem rpow_smul_rpow_smul_eq {p q : ℝ} (hpq : p.HolderConjugate q) (w : X) :
    ‖‖w‖ ^ (p - 2) • w‖ ^ (q - 2) • (‖w‖ ^ (p - 2) • w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have ha : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnorm : ‖‖w‖ ^ (p - 2) • w‖ = ‖w‖ ^ (p - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le _),
      ← Real.rpow_add_one ha.ne']
    ring_nf
  have hexp : (p - 1) * (q - 2) + (p - 2) = 0 := by
    have h1 := hpq.inv_add_inv_eq_one
    have hp0 : p ≠ 0 := hpq.ne_zero
    have hq0 : q ≠ 0 := hpq.symm.ne_zero
    field_simp at h1
    nlinarith [h1]
  rw [hnorm, smul_smul, ← Real.rpow_mul ha.le, ← Real.rpow_add ha, hexp, Real.rpow_zero,
    one_smul]

/-- **The target point is determined by the gradient.** -/
theorem eq_sub_of_isMinOn {p q : ℝ} (hpq : p.HolderConjugate q) {ϕ : X → ℝ}
    {L : StrongDual ℝ X} {x y : X} [CompleteSpace X] (hL : ∀ v, HasLineDerivAt ℝ ϕ (L v) x v)
    (hmin : ∀ x', pCost p (x, y) - ϕ x ≤ pCost p (x', y) - ϕ x') :
    y = x - ‖(InnerProductSpace.toDual ℝ X).symm L‖ ^ (q - 2) •
      (InnerProductSpace.toDual ℝ X).symm L := by
  have hL' := inner_gradient_eq_of_isMinOn hpq.lt hL hmin
  have hg : (InnerProductSpace.toDual ℝ X).symm L = ‖x - y‖ ^ (p - 2) • (x - y) := by
    rw [hL', LinearIsometryEquiv.symm_apply_eq]
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hg, rpow_smul_rpow_smul_eq hpq]
  abel

end Analysis

section Truncation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

omit [InnerProductSpace ℝ X] in
theorem pCost_nonneg {p : ℝ} (hp : 0 < p) (z : X × X) : 0 ≤ pCost p z :=
  div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp.le

omit [InnerProductSpace ℝ X] in
theorem pCost_le {p : ℝ} (hp : 0 < p) {x y : X} {ρ R : ℝ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ R) :
    pCost p (x, y) ≤ (ρ + R) ^ p / p := by
  refine div_le_div_of_nonneg_right ?_ hp.le
  exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le x y).trans (add_le_add hx hy)) hp.le

/-- The `p`-cost is Lipschitz in `x` on balls, uniformly for `y` in a ball. -/
theorem abs_pCost_sub_le {p : ℝ} (hp : 1 < p) {x x' y : X} {ρ R : ℝ} (hx : ‖x‖ ≤ ρ)
    (hx' : ‖x'‖ ≤ ρ) (hy : ‖y‖ ≤ R) :
    |pCost p (x, y) - pCost p (x', y)| ≤ (ρ + R) ^ (p - 1) * ‖x - x'‖ := by
  have hbound : ∀ w ∈ Metric.closedBall (0 : X) ρ,
      ‖innerSL ℝ (‖w - y‖ ^ (p - 2) • (w - y))‖ ≤ (ρ + R) ^ (p - 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_ne (w - y) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]
      exact Real.rpow_nonneg ((norm_nonneg _).trans (hw.trans (le_add_of_nonneg_right
        ((norm_nonneg _).trans hy)))) _
    have hpos : 0 < ‖w - y‖ := norm_pos_iff.2 h0
    rw [← Real.rpow_add_one hpos.ne']
    have : p - 2 + 1 = p - 1 := by ring
    rw [this]
    exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le w y).trans (add_le_add hw hy))
      (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ pCost p (w, y)) (fun w _ ↦ (hasFDerivAt_pCost hp w y).hasFDerivWithinAt)
    hbound (convex_closedBall 0 ρ) (mem_closedBall_zero_iff.2 hx') (mem_closedBall_zero_iff.2 hx)
  rwa [Real.norm_eq_abs] at h

/-- The points of `S` where `ψ` is finite. -/
def finSet (ψ : X → EReal) (S : Set X) : Set X := {y | y ∈ S ∧ ψ y ≠ ⊥ ∧ ψ y ≠ ⊤}

/-- The potential `x ↦ inf {c(x, y) − ψ(y) : y ∈ S, ψ(y) finite}`, real valued. -/
noncomputable def infPot (p : ℝ) (ψ : X → EReal) (S : Set X) (x : X) : ℝ :=
  ⨅ y : finSet ψ S, (pCost p (x, y) - (ψ y).toReal)

/-- The finite points of `ψ` in the ball of radius `R`. -/
abbrev truncSet (ψ : X → EReal) (R : ℝ) : Set X := finSet ψ {y | ‖y‖ ≤ R}

/-- The truncated potential `ϕ_R(x) = inf {c(x, y) − ψ(y) : ‖y‖ ≤ R, ψ(y) finite}`. -/
noncomputable abbrev truncPot (p : ℝ) (ψ : X → EReal) (R : ℝ) : X → ℝ := infPot p ψ {y | ‖y‖ ≤ R}

variable {p : ℝ} {ψ : X → EReal} {S : Set X} {R : ℝ} {x₀ : X} {a : ℝ}

omit [InnerProductSpace ℝ X] in
theorem bddBelow_infPot (hp : 0 < p) (hS : ∀ y ∈ S, ‖y‖ ≤ R)
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ pCost p (x₀, y) - a) (x : X) :
    BddBelow (range fun y : finSet ψ S ↦ pCost p (x, y) - (ψ y).toReal) := by
  refine ⟨-((‖x₀‖ + R) ^ p / p - a), ?_⟩
  rintro _ ⟨⟨y, hyS, hy1, hy2⟩, rfl⟩
  have hyR := hS y hyS
  have h1 := hb y hy1 hy2
  have h2 := pCost_le hp (le_refl ‖x₀‖) hyR
  have h3 := pCost_nonneg hp (x, y)
  simp only
  linarith

omit [InnerProductSpace ℝ X] in
theorem infPot_le (hp : 0 < p) (hS : ∀ y ∈ S, ‖y‖ ≤ R)
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ pCost p (x₀, y) - a) (x : X) {y : X}
    (hy : y ∈ finSet ψ S) : infPot p ψ S x ≤ pCost p (x, y) - (ψ y).toReal :=
  ciInf_le (bddBelow_infPot hp hS hb x) ⟨y, hy⟩

/-- Infima over bounded sets of `p`-costs are locally Lipschitz. -/
theorem locallyLipschitz_infPot (hp : 1 < p) (hR : 0 ≤ R) (hS : ∀ y ∈ S, ‖y‖ ≤ R)
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ pCost p (x₀, y) - a) :
    LocallyLipschitz (infPot p ψ S) := by
  have hp0 : 0 < p := by linarith
  intro x
  set ρ := ‖x‖ + 1 with hρ
  have hρR : 0 ≤ ρ + R := by positivity
  refine ⟨⟨(ρ + R) ^ (p - 1), Real.rpow_nonneg hρR _⟩, Metric.closedBall 0 ρ,
    Metric.closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [mem_closedBall_zero_iff] at hx₁ hx₂
  rw [Real.dist_eq, dist_eq_norm]
  change |infPot p ψ S x₁ - infPot p ψ S x₂| ≤ (ρ + R) ^ (p - 1) * ‖x₁ - x₂‖
  rcases isEmpty_or_nonempty (finSet ψ S) with hE | hN
  · simp only [infPot, Real.iInf_of_isEmpty, sub_self, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hρR _) (norm_nonneg (x₁ - x₂))
  have key : ∀ {u v : X}, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      infPot p ψ S u - (ρ + R) ^ (p - 1) * ‖u - v‖ ≤ infPot p ψ S v := by
    intro u v hu hv
    refine le_ciInf fun y ↦ ?_
    have h1 := infPot_le hp0 hS hb u y.2
    have h2 := abs_le.1 (abs_pCost_sub_le hp hu hv (hS _ y.2.1))
    linarith [h2.1, h2.2]
  have k1 := key hx₁ hx₂
  have k2 := key hx₂ hx₁
  rw [norm_sub_rev x₂ x₁] at k2
  rw [abs_le]
  constructor <;> linarith

end Truncation

section Main

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem continuous_pCost {p : ℝ} (hp : 0 < p) : Continuous (pCost p : X × X → ℝ) :=
  ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hp.le).div_const p

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
/-- `‖x − y‖^p / p ≤ 2^{p−1}/p (‖x‖^p + ‖y‖^p)`. -/
theorem pCost_le_add {p : ℝ} (hp : 1 ≤ p) (x y : X) :
    pCost p (x, y) ≤ 2 ^ (p - 1) / p * ‖x‖ ^ p + 2 ^ (p - 1) / p * ‖y‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖₊ ‖y‖₊ hp
  have h' : (‖x‖ + ‖y‖) ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
    have := NNReal.coe_le_coe.2 h
    simpa [NNReal.coe_rpow] using this
  have h1 : ‖x - y‖ ^ p ≤ (‖x‖ + ‖y‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hp0.le
  unfold pCost
  rw [div_le_iff₀ hp0]
  have e : (2 ^ (p - 1) / p * ‖x‖ ^ p + 2 ^ (p - 1) / p * ‖y‖ ^ p) * p =
      2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by field_simp
  rw [e]
  exact h1.trans h'

/-- **AGS Theorem 6.2.10** (existence and uniqueness): on a separable Hilbert space, for
`c(x, y) = ‖x − y‖^p / p` with `p > 1`, a regular `μ` and `μ, ν ∈ P_p(X)`, the optimal plan is
unique and induced by a Borel map `r ∈ L^p(μ; X)`. -/
theorem existsUnique_optimalMap_hilbert {p q : ℝ} (hpq : p.HolderConjugate q)
    {μ ν : ProbabilityMeasure X} (hreg : IsRegularMeasure (μ : Measure X))
    (hμp : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(μ : Measure X) ≠ ⊤)
    (hνp : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂(ν : Measure X) ≠ ⊤) :
    ∃ r : X → X, Measurable r ∧ (μ : Measure X).map r = ν ∧
      ∫⁻ x, ENNReal.ofReal (‖r x‖ ^ p) ∂(μ : Measure X) ≠ ⊤ ∧
      graphPlan μ r ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν ∧
      ∀ γ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν, γ = graphPlan μ r := by
  classical
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  set c : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pCost p z) with hc
  have hcont : Continuous c := ENNReal.continuous_ofReal.comp (continuous_pCost hp0)
  have hcm : Measurable c := hcont.measurable
  have hfin : ∀ z, c z ≠ ⊤ := fun z ↦ ENNReal.ofReal_ne_top
  have hcE : ∀ z, (c z).toReal = pCost p z := fun z ↦ ENNReal.toReal_ofReal (pCost_nonneg hp0 z)
  have hX : RadonSpace X := radonSpace_of_polishSpace
  -- (6.1.8), hence (6.1.3)–(6.1.4) and a finite cost
  have hint : ∀ ρ : ProbabilityMeasure X, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(ρ : Measure X) ≠ ⊤ →
      Integrable (fun x : X ↦ 2 ^ (p - 1) / p * ‖x‖ ^ p) (ρ : Measure X) := by
    intro ρ hρ
    refine Integrable.const_mul ?_ _
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)).1 hρ
  have h68 : ∫⁻ z, c z ∂((μ : Measure X).prod (ν : Measure X)) ≠ ⊤ :=
    lintegral_prod_ne_top_of_le_add (μ : Measure X) (ν : Measure X) (hint μ hμp) (hint ν hνp)
      fun x y ↦ ENNReal.ofReal_le_ofReal (pCost_le_add hp.le x y)
  obtain ⟨h613, h614⟩ := pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top hcm
    (μ : Measure X) (ν : Measure X) h68
  have hcost : kantorovichCost c μ ν ≠ ⊤ := by
    let γp : ProbabilityMeasure (X × X) := ⟨(μ : Measure X).prod (ν : Measure X), inferInstance⟩
    have hγp : γp ∈ transportPlans μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
    exact ne_top_of_le_ne_top h68 (kantorovichCost_le_planCost hγp)
  -- a c-concave maximal Kantorovich potential
  obtain ⟨φ, -, hφ⟩ := exists_isMaximalKantorovichPotential hX hX hcont.lowerSemicontinuous hfin
    h613 h614 hcost
  set ψ := cTransform c φ with hψ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ := hφ.ae_ne.exists
  have hbψ : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ pCost p (x₀, y) - (φ x₀).toReal := by
    intro y h1 h2
    have := toReal_add_toReal_cTransform_le hfin hx₀.1 hx₀.2 h1 h2
    rw [hcE] at this
    linarith
  -- the truncated potentials are Gâteaux differentiable `μ`-a.e. (Theorem 6.2.3)
  have hgat : ∀ᵐ x ∂(μ : Measure X), ∀ n : ℕ, x ∈ gateauxSet (infPot p ψ {y : X | ‖y‖ ≤ (n : ℝ)}) := by
    rw [ae_all_iff]
    intro n
    exact mem_ae_iff.2 (hreg _ (isGaussianNull_compl_gateauxSet
      (locallyLipschitz_infPot (S := {y : X | ‖y‖ ≤ (n : ℝ)}) hp (Nat.cast_nonneg n) (fun _ h ↦ h) hbψ)))
  -- at a good `x`, the point `y` with `φ x + ψ y = c(x, y)` is unique
  have hcore : ∀ x, (φ x ≠ ⊥ ∧ φ x ≠ ⊤) → (∀ n : ℕ, x ∈ gateauxSet (infPot p ψ {y : X | ‖y‖ ≤ (n : ℝ)})) →
      ∀ y y', φ x + ψ y = c (x, y) → φ x + ψ y' = c (x, y') → y = y' := by
    intro x hx hg y y' hy hy'
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖y‖ ‖y'‖)
    obtain ⟨L, hL⟩ := hg n
    have key : ∀ z, φ x + ψ z = c (x, z) → ‖z‖ ≤ n →
        z = x - ‖(InnerProductSpace.toDual ℝ X).symm L‖ ^ (q - 2) •
          (InnerProductSpace.toDual ℝ X).symm L := by
      intro z hz hzn
      refine eq_sub_of_isMinOn hpq hL ?_
      have h' : φ x + ψ z = ((pCost p (x, z) : ℝ) : EReal) := by
        rw [hz, ← hcE, EReal.coe_ennreal_toReal (hfin _)]
      obtain ⟨hz1, hz2, hz3⟩ := EReal.finite_of_add_eq hx.1 hx.2 h'
      have hzS : z ∈ finSet ψ {y : X | ‖y‖ ≤ (n : ℝ)} := ⟨hzn, hz1, hz2⟩
      have heqx : infPot p ψ {y : X | ‖y‖ ≤ (n : ℝ)} x = (φ x).toReal := by
        refine le_antisymm ?_ ?_
        · have := infPot_le (S := {y : X | ‖y‖ ≤ (n : ℝ)}) hp0 (fun _ h ↦ h) hbψ x hzS
          linarith
        · have : Nonempty (finSet ψ {y : X | ‖y‖ ≤ (n : ℝ)}) := ⟨⟨z, hzS⟩⟩
          refine le_ciInf fun w ↦ ?_
          have := toReal_add_toReal_cTransform_le hfin hx.1 hx.2 w.2.2.1 w.2.2.2
          rw [hcE] at this
          linarith
      intro x'
      have := infPot_le (S := {y : X | ‖y‖ ≤ (n : ℝ)}) hp0 (fun _ h ↦ h) hbψ x' hzS
      rw [heqx]
      linarith
    rw [key y hy ((le_max_left _ _).trans hn), key y' hy' ((le_max_right _ _).trans hn)]
  -- every optimal plan lies on one graph
  set r₀ : X → X := fun x ↦ if h : ∃ y, φ x + ψ y = c (x, y) then h.choose else x with hr₀
  have hgraph : ∀ γ ∈ optimalPlans c μ ν, ∀ᵐ z ∂(γ : Measure (X × X)), z.2 = r₀ z.1 := by
    intro γ hγ
    have h617 := hφ.ae_add_cTransform_eq hcm hfin hγ
    have h1 : (γ : Measure (X × X)).map Prod.fst = μ := hγ.1.1
    have hgood : ∀ᵐ z ∂(γ : Measure (X × X)), (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧
        ∀ n : ℕ, z.1 ∈ gateauxSet (infPot p ψ {y : X | ‖y‖ ≤ (n : ℝ)}) :=
      ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ (hφ.ae_ne.and hgat))
    filter_upwards [h617, hgood] with z hz hg
    have hex : ∃ y, φ z.1 + ψ y = c (z.1, y) := ⟨z.2, hz⟩
    have hr : r₀ z.1 = hex.choose := by simp [hr₀, hex]
    rw [hr]
    exact hcore z.1 hg.1 hg.2 _ _ hz hex.choose_spec
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans hX hX hcont.lowerSemicontinuous μ ν
  obtain ⟨r, hrm, hrr₀, hγ₀r⟩ := exists_measurable_graphPlan_of_ae_eq hγ₀.1 (hgraph γ₀ hγ₀)
  have hall : ∀ γ ∈ optimalPlans c μ ν, γ = graphPlan μ r := by
    intro γ hγ
    refine eq_graphPlan_of_ae_snd_eq hγ.1 hrm ?_
    have h1 : (γ : Measure (X × X)).map Prod.fst = μ := hγ.1.1
    have hr' : ∀ᵐ z ∂(γ : Measure (X × X)), r z.1 = r₀ z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hrr₀)
    filter_upwards [hgraph γ hγ, hr'] with z hz1 hz2
    rw [hz1, hz2]
  have hmap : (μ : Measure X).map r = ν := by
    have h2 : (γ₀ : Measure (X × X)).snd = ν := hγ₀.1.2
    rw [hγ₀r] at h2
    rw [← h2, graphPlan, ProbabilityMeasure.toMeasure_map, Measure.snd,
      Measure.map_map measurable_snd (measurable_id'.prodMk hrm)]
    rfl
  refine ⟨r, hrm, hmap, ?_, hγ₀r ▸ hγ₀, hall⟩
  rw [← hmap] at hνp
  rwa [lintegral_map ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).measurable.ennreal_ofReal)
    hrm] at hνp

end Main

section Canonical

/-- An extended real below every value of a real family is below its infimum. -/
theorem le_coe_ciInf_of_forall {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    {t : EReal} (h : ∀ i, t ≤ f i) : t ≤ ((⨅ i, f i : ℝ) : EReal) := by
  induction t using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h (Classical.arbitrary ι)) (by simp)
  | coe s => exact EReal.coe_le_coe_iff.2 (le_ciInf fun i ↦ EReal.coe_le_coe_iff.1 (h i))

/-- The infimum of a continuous function over a dense sequence is its infimum. -/
theorem iInf_denseSeq_le {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.SeparableSpace Z]
    [Nonempty Z] {g : Z → EReal} (hg : Continuous g) (z : Z) :
    ⨅ n, g (TopologicalSpace.denseSeq Z n) ≤ g z := by
  have hclosed : IsClosed {w | ⨅ n, g (TopologicalSpace.denseSeq Z n) ≤ g w} :=
    isClosed_le continuous_const hg
  have hsub : range (TopologicalSpace.denseSeq Z) ⊆
      {w | ⨅ n, g (TopologicalSpace.denseSeq Z n) ≤ g w} := by
    rintro _ ⟨n, rfl⟩
    show ⨅ m, g (TopologicalSpace.denseSeq Z m) ≤ g (TopologicalSpace.denseSeq Z n)
    exact iInf_le (fun m ↦ g (TopologicalSpace.denseSeq Z m)) n
  have hz : z ∈ closure (range (TopologicalSpace.denseSeq Z)) := by
    rw [(TopologicalSpace.denseRange_denseSeq Z).closure_eq]; exact mem_univ z
  exact hclosed.closure_subset_iff.2 hsub hz

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **AGS Theorem 6.2.10, (6.2.7)–(6.2.8)**: if `ν` has bounded support and `φ` is a maximal
Kantorovich potential, the canonical potential `ϕ(x) = inf_{y ∈ supp ν} c(x, y) − φ^c(y)`
(`infPot p φ^c (supp ν)`) is a locally Lipschitz, c-concave, maximal Kantorovich potential, and
every optimal transport map satisfies `r(x) = x − ‖∇ϕ(x)‖^{q−2} ∇ϕ(x)` for `μ`-a.e. `x`, `∇ϕ` the
Gâteaux gradient. -/
theorem canonicalPotential_hilbert {p q : ℝ} (hpq : p.HolderConjugate q)
    {μ ν : ProbabilityMeasure X} (hreg : IsRegularMeasure (μ : Measure X))
    (hνp : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂(ν : Measure X) ≠ ⊤)
    (hνb : Bornology.IsBounded (ν : Measure X).support) {φ : X → EReal}
    (hφ : IsMaximalKantorovichPotential (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν φ) :
    LocallyLipschitz
        (infPot p (cTransform (fun z ↦ ENNReal.ofReal (pCost p z)) φ) (ν : Measure X).support) ∧
      CConcave (fun z ↦ ENNReal.ofReal (pCost p z)) (fun x ↦
        (infPot p (cTransform (fun z ↦ ENNReal.ofReal (pCost p z)) φ) (ν : Measure X).support x :
          EReal)) ∧
      IsMaximalKantorovichPotential (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν (fun x ↦
        (infPot p (cTransform (fun z ↦ ENNReal.ofReal (pCost p z)) φ) (ν : Measure X).support x :
          EReal)) ∧
      ∀ r : X → X, Measurable r →
        graphPlan μ r ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν →
        ∀ᵐ x ∂(μ : Measure X), ∃ L : StrongDual ℝ X, (∀ v, HasLineDerivAt ℝ
          (infPot p (cTransform (fun z ↦ ENNReal.ofReal (pCost p z)) φ) (ν : Measure X).support)
            (L v) x v) ∧
          r x = x - ‖(InnerProductSpace.toDual ℝ X).symm L‖ ^ (q - 2) •
            (InnerProductSpace.toDual ℝ X).symm L := by
  classical
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  set c : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pCost p z) with hc
  have hcont : Continuous c := ENNReal.continuous_ofReal.comp (continuous_pCost hp0)
  have hcm : Measurable c := hcont.measurable
  have hfin : ∀ z, c z ≠ ⊤ := fun z ↦ ENNReal.ofReal_ne_top
  have hcE : ∀ z, (c z).toReal = pCost p z := fun z ↦ ENNReal.toReal_ofReal (pCost_nonneg hp0 z)
  have hcE' : ∀ z, (c z : EReal) = ((pCost p z : ℝ) : EReal) := fun z ↦ by
    rw [← hcE, EReal.coe_ennreal_toReal (hfin _)]
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hint : Integrable (fun x : X ↦ 2 ^ (p - 1) / p * ‖x‖ ^ p) (ν : Measure X) := by
    refine Integrable.const_mul ?_ _
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)).1 hνp
  have hcost : kantorovichCost c μ ν ≠ ⊤ := hφ.cost_ne_top
  set ψ := cTransform c φ with hψ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ := hφ.ae_ne.exists
  have hbψ : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ pCost p (x₀, y) - (φ x₀).toReal := by
    intro y h1 h2
    have := toReal_add_toReal_cTransform_le hfin hx₀.1 hx₀.2 h1 h2
    rw [hcE] at this
    linarith
  -- the canonical potential
  set S := (ν : Measure X).support with hSdef
  obtain ⟨R₀, hR₀⟩ := hνb.subset_closedBall 0
  have hS : ∀ y ∈ S, ‖y‖ ≤ max R₀ 0 := fun y hy ↦
    (mem_closedBall_zero_iff.1 (hR₀ hy)).trans (le_max_left _ _)
  set ϕ := infPot p ψ S with hϕdef
  have hϕL : LocallyLipschitz ϕ := locallyLipschitz_infPot hp (le_max_right _ _) hS hbψ
  have hϕc : Continuous ϕ := hϕL.continuous
  have hϕle : ∀ x {y}, y ∈ finSet ψ S → ϕ x ≤ pCost p (x, y) - (ψ y).toReal :=
    fun x _ hy ↦ infPot_le hp0 hS hbψ x hy
  have hνS : ∀ᵐ y ∂(ν : Measure X), y ∈ finSet ψ S := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure X)), hφ.ae_ne_cTransform]
      with y hy1 hy2 using ⟨hy1, hy2⟩
  have hne : Nonempty (finSet ψ S) := by
    obtain ⟨y, hy⟩ := hνS.exists
    exact ⟨⟨y, hy⟩⟩
  have hφϕ : ∀ x, φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ≤ ϕ x := fun x h1 h2 ↦ le_ciInf fun w ↦ by
    have := toReal_add_toReal_cTransform_le hfin h1 h2 w.2.2.1 w.2.2.2
    rw [hcE] at this
    linarith
  -- admissibility of `(ϕ, ψ)` on `finSet ψ S`
  have hadm : ∀ x y, y ∈ finSet ψ S → (ϕ x : EReal) + ψ y ≤ c (x, y) := by
    intro x y hy
    rw [← EReal.coe_toReal hy.2.2 hy.2.1, ← EReal.coe_add, hcE']
    exact EReal.coe_le_coe_iff.2 (by linarith [hϕle x hy])
  -- along every optimal plan
  have hplan : ∀ γ ∈ optimalPlans c μ ν, ∀ᵐ z ∂(γ : Measure (X × X)),
      (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧ z.2 ∈ finSet ψ S ∧ ϕ z.1 = (φ z.1).toReal ∧
        ∀ x', pCost p (z.1, z.2) - ϕ z.1 ≤ pCost p (x', z.2) - ϕ x' := by
    intro γ hγ
    have h1 : (γ : Measure (X × X)).map Prod.fst = μ := hγ.1.1
    have h2 : (γ : Measure (X × X)).map Prod.snd = ν := hγ.1.2
    have hfst : ∀ᵐ z ∂(γ : Measure (X × X)), φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤ :=
      ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hφ.ae_ne)
    have hsnd : ∀ᵐ z ∂(γ : Measure (X × X)), z.2 ∈ S :=
      ae_of_ae_map measurable_snd.aemeasurable
        (h2 ▸ (Measure.support_mem_ae (μ := (ν : Measure X))))
    filter_upwards [hφ.ae_add_cTransform_eq hcm hfin hγ, hfst, hsnd] with z hz hf hs
    have h' : φ z.1 + ψ z.2 = ((pCost p (z.1, z.2) : ℝ) : EReal) := by rw [hz, hcE']
    obtain ⟨e1, e2, e3⟩ := EReal.finite_of_add_eq hf.1 hf.2 h'
    have hzS : z.2 ∈ finSet ψ S := ⟨hs, e1, e2⟩
    have heq : ϕ z.1 = (φ z.1).toReal :=
      le_antisymm (by have := hϕle z.1 hzS; linarith) (hφϕ z.1 hf.1 hf.2)
    refine ⟨hf, hzS, heq, fun x' ↦ ?_⟩
    have := hϕle x' hzS
    rw [heq]
    linarith
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans hX hX hcont.lowerSemicontinuous μ ν
  -- `ϕ = φ` `μ`-a.e.
  have hϕeq : ∀ᵐ x ∂(μ : Measure X), ϕ x = (φ x).toReal := by
    have h1 : (γ₀ : Measure (X × X)).map Prod.fst = μ := hγ₀.1.1
    have hmeas : MeasurableSet {x | ϕ x = (φ x).toReal} :=
      measurableSet_eq_fun hϕc.measurable hφ.measurable.ereal_toReal
    rw [← h1]
    exact (ae_map_iff measurable_fst.aemeasurable hmeas).2
      ((hplan γ₀ hγ₀).mono fun z hz ↦ hz.2.2.1)
  have hϕint : Integrable ϕ (μ : Measure X) := hφ.integrable.congr (hϕeq.mono fun x hx ↦ hx.symm)
  -- the transform `χ = ϕ^c`
  set ϕE : X → EReal := fun x ↦ (ϕ x : EReal) with hϕE
  set χ := cTransform c ϕE with hχ
  have hχform : ∀ y, χ y = ⨅ x, ((pCost p (x, y) - ϕ x : ℝ) : EReal) := by
    intro y
    refine iInf_congr fun x ↦ ?_
    rw [csub_of_ne_top (hfin _), hcE', EReal.coe_sub]
  have hχle : ∀ x y, χ y ≤ ((pCost p (x, y) - ϕ x : ℝ) : EReal) := fun x y ↦ by
    rw [hχform]; exact iInf_le _ x
  have hχge : ∀ y ∈ finSet ψ S, ψ y ≤ χ y := fun y hy ↦
    le_cTransform_iff.2 fun x ↦ hadm x y hy
  have hχfin : ∀ y ∈ finSet ψ S, χ y ≠ ⊥ ∧ χ y ≠ ⊤ := fun y hy ↦
    ⟨ne_bot_of_le_ne_bot hy.2.1 (hχge y hy),
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hχle x₀ y)⟩
  have hχm : Measurable χ := by
    have heq : χ = fun y ↦ ⨅ n, ((pCost p (TopologicalSpace.denseSeq X n, y) -
        ϕ (TopologicalSpace.denseSeq X n) : ℝ) : EReal) := by
      funext y
      refine le_antisymm (le_iInf fun n ↦ hχle _ y) ?_
      rw [hχform]
      refine le_iInf fun x ↦ iInf_denseSeq_le
        (g := fun x ↦ ((pCost p (x, y) - ϕ x : ℝ) : EReal)) ?_ x
      exact continuous_coe_real_ereal.comp (((continuous_pCost hp0).comp
        (continuous_id.prodMk continuous_const)).sub hϕc)
    rw [heq]
    refine Measurable.iInf fun n ↦ (continuous_coe_real_ereal.comp ?_).measurable
    exact ((continuous_pCost hp0).comp (continuous_const.prodMk continuous_id)).sub
      continuous_const
  have hcx₀ : Integrable (fun y ↦ pCost p (x₀, y)) (ν : Measure X) := by
    refine Integrable.mono' ((integrable_const (2 ^ (p - 1) / p * ‖x₀‖ ^ p)).add hint)
      ((continuous_pCost hp0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pCost_nonneg hp0 _)]
    exact pCost_le_add hp.le x₀ y
  have hχbounds : ∀ᵐ y ∂(ν : Measure X), (ψ y).toReal ≤ (χ y).toReal ∧
      (χ y).toReal ≤ pCost p (x₀, y) - ϕ x₀ := by
    filter_upwards [hνS] with y hy
    refine ⟨EReal.toReal_le_toReal (hχge y hy) hy.2.1 (hχfin y hy).2, ?_⟩
    have := EReal.toReal_le_toReal (hχle x₀ y) (hχfin y hy).1 (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at this
  have hχint : Integrable (fun y ↦ (χ y).toReal) (ν : Measure X) := by
    refine Integrable.mono' ((hφ.integrable_cTransform.abs.add hcx₀).add
      (integrable_const |ϕ x₀|)) hχm.ereal_toReal.aestronglyMeasurable ?_
    filter_upwards [hχbounds] with y hy
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (ψ y).toReal, abs_nonneg (ϕ x₀), pCost_nonneg hp0 (x₀, y)]
    · linarith [abs_nonneg (ψ y).toReal, neg_abs_le (ϕ x₀)]
  have hcint : Integrable (fun z ↦ (c z).toReal) (γ₀ : Measure (X × X)) :=
    integrable_toReal_of_lintegral_ne_top hcm.aemeasurable (by
      show planCost c γ₀ ≠ ⊤
      rw [hγ₀.2]; exact hcost)
  have hle : ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, (χ y).toReal ∂(ν : Measure X) ≤
      (kantorovichCost c μ ν).toReal := by
    rw [← integral_fst_add_snd_of_integrable hγ₀.1 hϕint hχint]
    have h2 : (γ₀ : Measure (X × X)).map Prod.snd = ν := hγ₀.1.2
    have hsnd : ∀ᵐ z ∂(γ₀ : Measure (X × X)), z.2 ∈ finSet ψ S :=
      ae_of_ae_map measurable_snd.aemeasurable (h2 ▸ hνS)
    calc ∫ z, (ϕ z.1 + (χ z.2).toReal) ∂(γ₀ : Measure (X × X))
        ≤ ∫ z, (c z).toReal ∂(γ₀ : Measure (X × X)) := by
          refine integral_mono_ae ((hγ₀.1.1 ▸ hϕint).comp_measurable measurable_fst |>.add
            ((hγ₀.1.2 ▸ hχint).comp_measurable measurable_snd)) hcint ?_
          filter_upwards [hsnd] with z hz
          have := toReal_add_toReal_cTransform_le hfin (EReal.coe_ne_bot (ϕ z.1))
            (EReal.coe_ne_top (ϕ z.1)) (hχfin z.2 hz).1 (hχfin z.2 hz).2
          simpa only [hϕE, EReal.toReal_coe] using this
      _ = (kantorovichCost c μ ν).toReal := by
          rw [integral_toReal hcm.aemeasurable
            (Eventually.of_forall fun z ↦ (hfin z).lt_top), ← hγ₀.2]
          rfl
  have hge : ∫ y, (ψ y).toReal ∂(ν : Measure X) ≤ ∫ y, (χ y).toReal ∂(ν : Measure X) :=
    integral_mono_ae hφ.integrable_cTransform hχint (hχbounds.mono fun y hy ↦ hy.1)
  have hint_eq : ∫ x, ϕ x ∂(μ : Measure X) = ∫ x, (φ x).toReal ∂(μ : Measure X) :=
    integral_congr_ae hϕeq
  have hmax : IsMaximalKantorovichPotential c μ ν ϕE :=
    { measurable := (continuous_coe_real_ereal.comp hϕc).measurable
      ae_ne := Eventually.of_forall fun x ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      ae_ne_cTransform := hνS.mono fun y hy ↦ hχfin y hy
      integrable := by simpa only [hϕE, EReal.toReal_coe] using hϕint
      integrable_cTransform := hχint
      cost_ne_top := hcost
      integral_eq := by
        simp only [hϕE, EReal.toReal_coe]
        refine le_antisymm hle ?_
        linarith [hφ.integral_eq] }
  -- c-concavity
  set ψ' : X → EReal := fun y ↦ if y ∈ finSet ψ S then ψ y else ⊥ with hψ'
  have hconc : ϕE = cTransform' c ψ' := by
    funext x
    refine le_antisymm ?_ ?_
    · rw [le_cTransform'_iff]
      intro y
      by_cases hy : y ∈ finSet ψ S
      · simp only [hψ', hy, ↓reduceIte]
        exact hadm x y hy
      · simp only [hψ', hy, ↓reduceIte, EReal.add_bot, bot_le]
    · show cTransform' c ψ' x ≤ ((⨅ y : finSet ψ S, (pCost p (x, y) - (ψ y).toReal) : ℝ) : EReal)
      refine le_coe_ciInf_of_forall fun w ↦ ?_
      have hw : csub (c (x, w)) (ψ' w) = ((pCost p (x, w) - (ψ w).toReal : ℝ) : EReal) := by
        simp only [hψ', w.2, ↓reduceIte]
        rw [csub_of_ne_top (hfin _), hcE', ← EReal.coe_toReal w.2.2.2 w.2.2.1, ← EReal.coe_sub,
          EReal.toReal_coe]
      exact (iInf_le (fun y ↦ csub (c (x, y)) (ψ' y)) (w : X)).trans_eq hw
  have hconc' : CConcave c fun x ↦ (ϕ x : EReal) := by
    have h : (fun x ↦ (ϕ x : EReal)) = cTransform' c ψ' := hconc
    rw [h]
    exact cConcave_cTransform' c ψ'
  refine ⟨hϕL, hconc', hmax, fun r hr hopt ↦ ?_⟩
  -- (6.2.7)
  have hgat : ∀ᵐ x ∂(μ : Measure X), x ∈ gateauxSet ϕ :=
    mem_ae_iff.2 (hreg _ (isGaussianNull_compl_gateauxSet hϕL))
  have h1 : ((graphPlan μ r : ProbabilityMeasure (X × X)) : Measure (X × X)).map Prod.fst = μ :=
    hopt.1.1
  have hgf : ∀ᵐ z ∂((graphPlan μ r : ProbabilityMeasure (X × X)) : Measure (X × X)),
      z.1 ∈ gateauxSet ϕ := ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hgat)
  have hP : ∀ᵐ z ∂((graphPlan μ r : ProbabilityMeasure (X × X)) : Measure (X × X)),
      ∃ L : StrongDual ℝ X, (∀ v, HasLineDerivAt ℝ ϕ (L v) z.1 v) ∧
        z.2 = z.1 - ‖(InnerProductSpace.toDual ℝ X).symm L‖ ^ (q - 2) •
          (InnerProductSpace.toDual ℝ X).symm L := by
    filter_upwards [hplan _ hopt, hgf] with z hz hgz
    obtain ⟨L, hL⟩ := hgz
    exact ⟨L, hL, eq_sub_of_isMinOn hpq hL hz.2.2.2⟩
  have hg : ((graphPlan μ r : ProbabilityMeasure (X × X)) : Measure (X × X)) =
      (μ : Measure X).map (fun x ↦ (x, r x)) := by
    rw [graphPlan, ProbabilityMeasure.toMeasure_map]
  rw [hg] at hP
  exact ae_of_ae_map (measurable_id'.prodMk hr).aemeasurable hP

/-- **AGS Theorem 6.2.10, (6.2.7)–(6.2.8), existence form**: if `ν` has bounded support there is
a locally Lipschitz, c-concave, maximal Kantorovich potential `ϕ` with
`r(x) = x − ‖∇ϕ(x)‖^{q−2} ∇ϕ(x)` `μ`-a.e. for every optimal map `r`
(see `canonicalPotential_hilbert` for the construction). -/
theorem exists_canonicalPotential_hilbert {p q : ℝ} (hpq : p.HolderConjugate q)
    {μ ν : ProbabilityMeasure X} (hreg : IsRegularMeasure (μ : Measure X))
    (hμp : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(μ : Measure X) ≠ ⊤)
    (hνp : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂(ν : Measure X) ≠ ⊤)
    (hνb : Bornology.IsBounded (ν : Measure X).support) :
    ∃ ϕ : X → ℝ, LocallyLipschitz ϕ ∧
      CConcave (fun z ↦ ENNReal.ofReal (pCost p z)) (fun x ↦ (ϕ x : EReal)) ∧
      IsMaximalKantorovichPotential (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν
        (fun x ↦ (ϕ x : EReal)) ∧
      ∀ r : X → X, Measurable r →
        graphPlan μ r ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν →
        ∀ᵐ x ∂(μ : Measure X), ∃ L : StrongDual ℝ X, (∀ v, HasLineDerivAt ℝ ϕ (L v) x v) ∧
          r x = x - ‖(InnerProductSpace.toDual ℝ X).symm L‖ ^ (q - 2) •
            (InnerProductSpace.toDual ℝ X).symm L := by
  classical
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  set c : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pCost p z) with hc
  have hcont : Continuous c := ENNReal.continuous_ofReal.comp (continuous_pCost hp0)
  have hcm : Measurable c := hcont.measurable
  have hfin : ∀ z, c z ≠ ⊤ := fun z ↦ ENNReal.ofReal_ne_top
  have hcE : ∀ z, (c z).toReal = pCost p z := fun z ↦ ENNReal.toReal_ofReal (pCost_nonneg hp0 z)
  have hcE' : ∀ z, (c z : EReal) = ((pCost p z : ℝ) : EReal) := fun z ↦ by
    rw [← hcE, EReal.coe_ennreal_toReal (hfin _)]
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hint : ∀ ρ : ProbabilityMeasure X, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(ρ : Measure X) ≠ ⊤ →
      Integrable (fun x : X ↦ 2 ^ (p - 1) / p * ‖x‖ ^ p) (ρ : Measure X) := by
    intro ρ hρ
    refine Integrable.const_mul ?_ _
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)).1 hρ
  have h68 : ∫⁻ z, c z ∂((μ : Measure X).prod (ν : Measure X)) ≠ ⊤ :=
    lintegral_prod_ne_top_of_le_add (μ : Measure X) (ν : Measure X) (hint μ hμp) (hint ν hνp)
      fun x y ↦ ENNReal.ofReal_le_ofReal (pCost_le_add hp.le x y)
  obtain ⟨h613, h614⟩ := pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top hcm
    (μ : Measure X) (ν : Measure X) h68
  have hcost : kantorovichCost c μ ν ≠ ⊤ := by
    let γp : ProbabilityMeasure (X × X) := ⟨(μ : Measure X).prod (ν : Measure X), inferInstance⟩
    have hγp : γp ∈ transportPlans μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
    exact ne_top_of_le_ne_top h68 (kantorovichCost_le_planCost hγp)
  obtain ⟨φ, -, hφ⟩ := exists_isMaximalKantorovichPotential hX hX hcont.lowerSemicontinuous hfin
    h613 h614 hcost
  exact ⟨_, canonicalPotential_hilbert hpq hreg hνp hνb hφ⟩

end Canonical

end GradientFlows
