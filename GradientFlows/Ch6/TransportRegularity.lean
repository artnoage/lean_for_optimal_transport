module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). -/

public import GradientFlows.Ch6.SemiconcaveHessian
public import GradientFlows.Ch6.RockafellarMeasurable

/-!
# AGS Theorem 6.2.7: Approximate differentiability of the optimal transport map

This module formalises Theorem 6.2.7 of Ambrosio–Gigli–Savaré (*Gradient Flows*, 2nd ed., 2008,
pp. 142–144) in any finite-dimensional real inner product space `E` (in particular `ℝᵈ`):

If `μ ∈ P^r(E)` (`μ ≪ volume`), `ν ∈ P(E)`, `c(x, y) = h(x - y)` with `h : E → [0, +∞)` strictly
convex, `h ∈ C¹(E) ∩ C²(E \ {0})`, `∇²h(z)` positive definite for all `z ≠ 0`, and the Kantorovich
minimum is finite, then:
1. There is a unique optimal plan `γ ∈ Γ_o(μ, ν)`, induced by a Borel measurable transport map
   `r : E → E` (`γ = graphPlan μ r`, `r_# μ = ν`), without assuming `(6.1.3)`–`(6.1.4)` or
   superlinear growth of `h`.
2. For `μ`-a.e. `x ∈ E`, `r` is approximately differentiable at `x` (`ApproxDifferentiableAt volume r x`)
   and its approximate differential `∇̃r(x) = approxFDeriv volume r x` is diagonalizable with
   nonnegative eigenvalues.

## Main theorems
* `GradientFlows.existsUnique_optimalPlan_and_map_of_finiteCost` — unconditional existence and
  uniqueness of the Borel optimal transport map and a Borel `c`-concave potential under finite
  minimum cost alone.
* `GradientFlows.ae_approxDifferentiableAt_and_diagonalizable_optimalMap` — **AGS Theorem 6.2.7**.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Unconditional Borel `c`-concave potential and optimal map under finite cost -/

section UnconditionalMap

/-- From an optimal plan `γ` of finite cost for a continuous real-valued cost `c(x, y) = h(x - y)`,
Rockafellar's potential on `supp γ` yields a Borel measurable `c`-concave potential `φ` with
`φ(x) + φ^c(y) = c(x, y)` on `supp γ` (hence `γ`-a.e.) without requiring `(6.1.3)`–`(6.1.4)`. -/
private theorem exists_borel_cConcave_potential_of_mem_optimalPlans
    {h : E → ℝ} (hh : ConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E}
    {γ : ProbabilityMeasure (E × E)}
    (hγ : γ ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν)
    (hcost : planCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) γ ≠ ⊤) :
    ∃ φ : E → EReal,
      CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ ∧
      Measurable φ ∧
      (∀ᵐ x ∂(μ : Measure E), φ x ≠ ⊥ ∧ φ x ≠ ⊤) ∧
      (∀ᵐ y ∂(ν : Measure E),
        cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊥ ∧
        cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊤) ∧
      (∀ᵐ z ∂(γ : Measure (E × E)),
        φ z.1 + cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ z.2 =
          ENNReal.ofReal (h (z.1 - z.2))) := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh
  have hc_cont : Continuous c :=
    ENNReal.continuous_ofReal.comp (hcont_h.comp (continuous_fst.sub continuous_snd))
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  set Γ₀ : Set (E × E) := (γ : Measure (E × E)).support
  have hmono : CMonotone c Γ₀ := cMonotone_support_of_mem_optimalPlans hc_cont hfin hγ hcost
  obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support (μ := (γ : Measure (E × E)))
    (IsProbabilityMeasure.ne_zero _)
  -- Exhaust `Γ₀` by compact sets `L m = Γ₀ ∩ closedBall 0 m`.
  let L : ℕ → Set (E × E) := fun m ↦ Γ₀ ∩ closedBall (0 : E × E) (m : ℝ)
  have hLmono : Monotone L := fun m n hmn ↦
    inter_subset_inter_right _ (closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hLc : ∀ m, IsCompact (L m) := fun m ↦
    (isCompact_closedBall (0 : E × E) (m : ℝ)).inter_left (Measure.isClosed_support)
  have hLcont : ∀ m, ContinuousOn (fun z : E × E ↦ (c z).toReal) (L m) := fun m ↦ by
    have hEq : (fun z : E × E ↦ (c z).toReal) = fun z ↦ h (z.1 - z.2) := by
      funext z; exact ENNReal.toReal_ofReal (hh0 _)
    rw [hEq]
    exact (hcont_h.comp (continuous_fst.sub continuous_snd)).continuousOn
  have hUnion : ⋃ m : ℕ, L m = Γ₀ := by
    ext z
    simp only [L, mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, hz, _⟩; exact hz
    · intro hz
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      exact ⟨m, hz, hm⟩
  set φ : E → EReal := rockafellarPotential c Γ₀ z₀
  have hφ_meas : Measurable φ := by
    rw [show φ = rockafellarPotential c (⋃ m, L m) z₀ by rw [hUnion]]
    exact measurable_rockafellarPotential hc_cont.lowerSemicontinuous hfin hLmono hLc hLcont z₀
  have hcc : CConcave c φ := cConcave_rockafellarPotential hfin
  have htop : ∀ x, φ x ≠ ⊤ := rockafellarPotential_ne_top hz₀
  have hbot : ∀ z ∈ Γ₀, φ z.1 ≠ ⊥ := fun z hz ↦ rockafellarPotential_ne_bot hfin hmono hz₀ hz
  have hadd : ∀ z ∈ Γ₀, φ z.1 + cTransform c φ z.2 = c z :=
    fun z hz ↦ rockafellarPotential_add_cTransform hfin hmono hz₀ hz
  have hsupp_ae : ∀ᵐ z ∂(γ : Measure (E × E)), z ∈ Γ₀ :=
    Measure.support_mem_ae (μ := (γ : Measure (E × E)))
  have hfst : (γ : Measure (E × E)).map Prod.fst = (μ : Measure E) := hγ.1.1
  have hsnd : (γ : Measure (E × E)).map Prod.snd = (ν : Measure E) := hγ.1.2
  have hφ_fin : ∀ᵐ x ∂(μ : Measure E), φ x ≠ ⊥ ∧ φ x ≠ ⊤ := by
    have hSm : MeasurableSet {x : E | φ x ≠ ⊥ ∧ φ x ≠ ⊤} :=
      (measurableSet_eq_fun hφ_meas measurable_const).compl.inter
        (measurableSet_eq_fun hφ_meas measurable_const).compl
    rw [← hfst]
    refine (ae_map_iff measurable_fst.aemeasurable hSm).mpr ?_
    filter_upwards [hsupp_ae] with z hz
    exact ⟨hbot z hz, htop z.1⟩
  have hψ_fin : ∀ᵐ y ∂(ν : Measure E), cTransform c φ y ≠ ⊥ ∧ cTransform c φ y ≠ ⊤ := by
    -- Extract a Borel `ν`-conull set from `γ` on which `cTransform c φ` is finite.
    have hψ_on : ∀ z ∈ Γ₀, cTransform c φ z.2 ≠ ⊥ ∧ cTransform c φ z.2 ≠ ⊤ := by
      intro z hz
      have h1 := hadd z hz
      rw [← EReal.coe_ennreal_toReal (hfin z)] at h1
      obtain ⟨e1, e2, _⟩ := EReal.finite_of_add_eq (hbot z hz) (htop z.1) h1
      exact ⟨e1, e2⟩
    -- Use `hsupp_ae` pushed via `Prod.snd`: `cTransform c φ` is finite on `Prod.snd '' Γ₀`.
    -- Show `{y | cTransform c φ y ≠ ⊥ ∧ cTransform c φ y ≠ ⊤}ᶜ` has `ν`-measure 0 via outer measure.
    have hsub : {y : E | cTransform c φ y ≠ ⊥ ∧ cTransform c φ y ≠ ⊤}ᶜ ⊆ (Prod.snd '' Γ₀)ᶜ := by
      intro y hy hyimg
      rcases hyimg with ⟨z, hz, rfl⟩
      exact hy (hψ_on z hz)
    have hnull : (ν : Measure E) (Prod.snd '' Γ₀)ᶜ = 0 := by
      have hmeas_img : MeasurableSet (⋃ m : ℕ, Prod.snd '' L m) :=
        MeasurableSet.iUnion fun m ↦ ((hLc m).image continuous_snd).isClosed.measurableSet
      have himg_eq : Prod.snd '' Γ₀ = ⋃ m : ℕ, Prod.snd '' L m := by
        rw [← hUnion, image_iUnion]
      rw [himg_eq, ← hsnd, Measure.map_apply measurable_snd hmeas_img.compl]
      refine measure_mono_null (fun z hz ↦ ?_) (show (γ : Measure (E × E)) Γ₀ᶜ = 0 from hsupp_ae)
      intro hzΓ
      exact hz (by rw [← himg_eq]; exact mem_image_of_mem Prod.snd hzΓ)
    exact measure_mono_null hsub hnull
  have h617 : ∀ᵐ z ∂(γ : Measure (E × E)), φ z.1 + cTransform c φ z.2 = c z :=
    hsupp_ae.mono hadd
  exact ⟨φ, hcc, hφ_meas, hφ_fin, hψ_fin, h617⟩

/-- Formula `(6.2.2)` for any Borel `c`-concave potential satisfying `(6.1.7)` along a plan `γ`,
without requiring `L¹` integrability of `φ` or `φ^c`. -/
private theorem ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_borel_potential
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    {γ : ProbabilityMeasure (E × E)} (hγ : γ ∈ transportPlans μ ν)
    {φ : E → EReal}
    (hcc : CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ)
    (hφm : Measurable φ)
    (hφfin : ∀ᵐ x ∂(μ : Measure E), φ x ≠ ⊥ ∧ φ x ≠ ⊤)
    (hψfin : ∀ᵐ y ∂(ν : Measure E),
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊥ ∧
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊤)
    (h617 : ∀ᵐ z ∂(γ : Measure (E × E)),
      φ z.1 + cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ z.2 =
        ENNReal.ofReal (h (z.1 - z.2))) :
    (∀ᵐ x ∂(μ : Measure E), ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x) ∧
    ∀ᵐ z ∂(γ : Measure (E × E)),
      z.2 = z.1 - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) z.1) := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  set ψ : E → EReal := cTransform c φ
  have hφ_eq : φ = cTransform' c ψ := (cConcave_iff.mp hcc).symm
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hac : (μ : Measure E) ≪ volume :=
    isRegularMeasure_iff_absolutelyContinuous_volume.mp hreg
  obtain ⟨x₀, hx₀bot, hx₀top⟩ := hφfin.exists
  obtain ⟨z₀, hz₀bot, hz₀top⟩ := hψfin.exists
  have hψ_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : E) R,
      ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M := by
    intro R
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      (hcont_h.comp (continuous_const.sub continuous_id)).continuousOn
    refine ⟨M - (φ x₀).toReal, fun z hz hzbot hztop ↦ ?_⟩
    have h1 := toReal_add_toReal_cTransform_le hfin hx₀bot hx₀top hzbot hztop
    have h2 : h (x₀ - z) ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
    have h3 : (c (x₀, z)).toReal = h (x₀ - z) := ENNReal.toReal_ofReal (hh0 _)
    linarith
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖z₀‖
  have hz₀_mem : ∀ R : ℕ, R₀ ≤ R → z₀ ∈ closedBall (0 : E) (R : ℝ) := fun R hR ↦ by
    rw [mem_closedBall_zero_iff]
    exact hR₀.trans (Nat.cast_le.mpr hR)
  let A : ℕ → Set E := fun R ↦ {x : E | φ x = (cTruncPotential h ψ (R : ℝ) x : EReal)}
  have hA_meas : ∀ R : ℕ, R₀ ≤ R → MeasurableSet (A R) := by
    intro R hR
    obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
    have hcontR : Continuous (cTruncPotential h ψ (R : ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨K, hK⟩ := lipschitzOnWith_cTruncPotential hh.convexOn hh0 hM (hz₀_mem R hR) hz₀bot
        hz₀top (‖x‖ + 1)
      exact hK.continuousOn.continuousAt
        (closedBall_mem_nhds_of_mem (by simp [mem_ball, dist_zero_right]))
    exact measurableSet_eq_fun hφm (EReal.continuous_coe_iff.mpr hcontR).measurable
  have hgood_R : ∀ R : ℕ, R₀ ≤ R → ∀ᵐ x ∂(μ : Measure E),
      (x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0) ∧
      DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
    intro R hR
    obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
    have hdens : ∀ᵐ x ∂(volume : Measure E),
        x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0 :=
      (ae_restrict_iff' (hA_meas R hR)).mp
        (ae_hasDensity_zero_compl (hA_meas R hR).nullMeasurableSet)
    have hdiff : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x :=
      ae_differentiableAt_cTruncPotential hh.convexOn hh0 hM (hz₀_mem R hR) hz₀bot hz₀top
    exact hac.ae_le (hdens.and hdiff)
  have hfst : (γ : Measure (E × E)).map Prod.fst = (μ : Measure E) := hγ.1
  have hsnd : (γ : Measure (E × E)).map Prod.snd = (ν : Measure E) := hγ.2
  have hfa : ∀ᵐ z ∂(γ : Measure (E × E)),
      (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧ (ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤) :=
    (ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hφfin)).and
      (ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hψfin))
  have hcover : ∀ᵐ x ∂(μ : Measure E), ∃ R : ℕ, R₀ ≤ R ∧ x ∈ A R := by
    have hγ_mem : ∀ᵐ z ∂(γ : Measure (E × E)), z.1 ∈ ⋃ (R : ℕ) (_ : R₀ ≤ R), A R := by
      filter_upwards [h617, hfa] with z hz hzf
      obtain ⟨R, hR⟩ := exists_nat_ge (max ‖z.2‖ (R₀ : ℝ))
      have hR0 : R₀ ≤ R := Nat.cast_le.mp ((le_max_right _ _).trans hR)
      have hz2R : z.2 ∈ closedBall (0 : E) (R : ℝ) := by
        rw [mem_closedBall_zero_iff]
        exact (le_max_left _ _).trans hR
      obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
      have heqR := eq_cTruncPotential_of_add_eq hh0 hφ_eq hM hz2R hzf.1.1 hzf.1.2 hzf.2.1 hzf.2.2 hz
      exact mem_iUnion₂.mpr ⟨R, hR0, heqR⟩
    have hU_meas : MeasurableSet (⋃ (R : ℕ) (_ : R₀ ≤ R), A R) :=
      MeasurableSet.iUnion fun R ↦ MeasurableSet.iUnion fun hR ↦ hA_meas R hR
    have hμ_mem : ∀ᵐ x ∂(μ : Measure E), x ∈ ⋃ (R : ℕ) (_ : R₀ ≤ R), A R := by
      rw [← hfst]
      exact (ae_map_iff measurable_fst.aemeasurable hU_meas).mpr hγ_mem
    filter_upwards [hμ_mem] with x hx
    simpa [mem_iUnion] using hx
  have hmain_ae : ∀ᵐ x ∂(μ : Measure E),
      ∃ R : ℕ, R₀ ≤ R ∧ x ∈ A R ∧
        HasDensity (volume : Measure E) (A R)ᶜ x 0 ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
    have hall : ∀ᵐ x ∂(μ : Measure E), ∀ R : ℕ, R₀ ≤ R →
        (x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0) ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
      rw [ae_all_iff]
      intro R
      by_cases hR : R₀ ≤ R
      · filter_upwards [hgood_R R hR] with x hx _ using hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hR
    filter_upwards [hcover, hall] with x ⟨R, hR, hxA⟩ hxall
    obtain ⟨hdens, hdiff⟩ := hxall R hR
    exact ⟨R, hR, hxA, hdens hxA, hdiff⟩
  have happ : ∀ᵐ x ∂(μ : Measure E),
      ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x := by
    filter_upwards [hmain_ae] with x ⟨R, _, _, hdens, hdiff⟩
    have hcongr : Set.EqOn (fun w ↦ (φ w).toReal) (cTruncPotential h ψ (R : ℝ)) (A R) := by
      intro w hw
      have hw' : φ w = (cTruncPotential h ψ (R : ℝ) w : EReal) := hw
      simp [hw']
    refine ⟨cTruncPotential h ψ (R : ℝ) x, fderiv ℝ (cTruncPotential h ψ (R : ℝ)) x,
      cTruncPotential h ψ (R : ℝ), hdiff.hasFDerivAt, rfl, ?_⟩
    exact hasDensity_zero_mono (fun w hw hmem ↦ hw (hcongr hmem)) hdens
  refine ⟨happ, ?_⟩
  have hmain_γ : ∀ᵐ z ∂(γ : Measure (E × E)),
      ∃ R : ℕ, R₀ ≤ R ∧ z.1 ∈ A R ∧
        HasDensity (volume : Measure E) (A R)ᶜ z.1 0 ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hmain_ae)
  filter_upwards [h617, hfa, hmain_γ] with z hz hzf ⟨R, _, hxA, hdens, hdiff⟩
  set g := cTruncPotential h ψ (R : ℝ)
  set L := fderiv ℝ g z.1
  have hcongr : Set.EqOn (fun w ↦ (φ w).toReal) g (A R) := by
    intro w hw
    have hw' : φ w = (g w : EReal) := hw
    simp [hw']
  have happ_z : HasApproxFDerivAt (volume : Measure E) (fun w ↦ (φ w).toReal) (g z.1) L z.1 :=
    ⟨g, hdiff.hasFDerivAt, rfl, hasDensity_zero_mono (fun w hw hmem ↦ hw (hcongr hmem)) hdens⟩
  have hle_AR : ∀ x' ∈ A R, g x' - g z.1 ≤ h (x' - z.2) - h (z.1 - z.2) := by
    intro x' hx'
    have hx'eq : φ x' = (g x' : EReal) := hx'
    have hx'bot : φ x' ≠ ⊥ := by rw [hx'eq]; exact EReal.coe_ne_bot _
    have hx'top : φ x' ≠ ⊤ := by rw [hx'eq]; exact EReal.coe_ne_top _
    have h1 := toReal_add_toReal_cTransform_le hfin hx'bot hx'top hzf.2.1 hzf.2.2
    have h2 : (c (x', z.2)).toReal = h (x' - z.2) := ENNReal.toReal_ofReal (hh0 _)
    have h3 : (φ z.1).toReal + (ψ z.2).toReal = h (z.1 - z.2) := by
      have htmp : φ z.1 + ψ z.2 = c z := hz
      rw [← EReal.coe_toReal hzf.1.2 hzf.1.1, ← EReal.coe_toReal hzf.2.2 hzf.2.1,
        ← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (hh0 _),
        EReal.coe_eq_coe_iff] at htmp
      exact htmp
    have hgx' : (φ x').toReal = g x' := hcongr hx'
    have hgz1 : (φ z.1).toReal = g z.1 := hcongr hxA
    linarith
  have hsubg : HasSubgradientAt h ((InnerProductSpace.toDual ℝ E).symm L) (z.1 - z.2) :=
    hasSubgradientAt_of_hasFDerivAt_of_density_one hh.convexOn hdens hdiff.hasFDerivAt hle_AR
  have hgrad : approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) z.1 =
      (InnerProductSpace.toDual ℝ E).symm L := happ_z.approxGrad_eq
  rw [hgrad, hsubg.subdiffInv_eq hh]
  abel

/-- **Unconditional existence and uniqueness of the optimal transport map under finite cost**:
for `μ ∈ P^r(E)`, `ν ∈ P(E)`, `h : E → [0, +∞)` strictly convex, and finite Kantorovich cost
(without assuming `(6.1.3)`–`(6.1.4)`), the optimal plan is unique and induced by a Borel
measurable map `r : E → E`, and there exists a Borel `c`-concave potential `φ` with
`φ x + φ^c (r x) = h (x - r x)` and `r x = x - (∂h)⁻¹(∇̃φ(x))` for `μ`-a.e. `x`. -/
theorem existsUnique_optimalPlan_and_map_of_finiteCost
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    (hfin_cost : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ≠ ⊤) :
    ∃ (r : E → E) (φ : E → EReal),
      Measurable r ∧
      (μ : Measure E).map r = ν ∧
      graphPlan μ r ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ∧
      (∀ γ ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν,
        γ = graphPlan μ r) ∧
      CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ ∧
      Measurable φ ∧
      (∀ᵐ x ∂(μ : Measure E),
        φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) ≠ ⊥ ∧
        cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) ≠ ⊤ ∧
        φ x + cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) =
          ENNReal.ofReal (h (x - r x)) ∧
        ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x ∧
        r x = x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x)) := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hc_lsc : LowerSemicontinuous c :=
    (ENNReal.continuous_ofReal.comp
      (hcont_h.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans
    radonSpace_of_polishSpace radonSpace_of_polishSpace hc_lsc μ ν
  have hcost₀ : planCost c γ₀ ≠ ⊤ := by rw [hγ₀.2]; exact hfin_cost
  obtain ⟨φ, hcc, hφm, hφfin, hψfin, h617⟩ :=
    exists_borel_cConcave_potential_of_mem_optimalPlans hh.convexOn hh0 hγ₀ hcost₀
  have hres := ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_borel_potential
    hh hh0 hreg hγ₀.1 hcc hφm hφfin hψfin h617
  obtain ⟨r, hr_meas, hr_ae, hγ₀_eq⟩ := exists_measurable_graphPlan_of_ae_eq hγ₀.1
    (r₀ := fun x ↦ x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x))
    hres.2
  have hmap : (μ : Measure E).map r = ν := by
    have h2 : (graphPlan μ r : Measure (E × E)).map Prod.snd = (ν : Measure E) :=
      hγ₀_eq ▸ hγ₀.1.2
    change ((μ : Measure E).map (fun x ↦ (id x, r x))).map Prod.snd = (ν : Measure E) at h2
    rwa [Measure.map_map measurable_snd (measurable_id.prodMk hr_meas)] at h2
  have hopt_r : graphPlan μ r ∈ optimalPlans c μ ν := hγ₀_eq ▸ hγ₀
  -- Uniqueness of the optimal plan via convex midpoint `γ_mid = (1/2) γ₀ + (1/2) γ`.
  have huniq : ∀ γ ∈ optimalPlans c μ ν, γ = graphPlan μ r := by
    intro γ hγ
    have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hhalf_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hhalf_sum : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
    let γm_raw : Measure (E × E) :=
      (1 / 2 : ℝ≥0∞) • (γ₀ : Measure (E × E)) + (1 / 2 : ℝ≥0∞) • (γ : Measure (E × E))
    have hprob : IsProbabilityMeasure γm_raw := ⟨by
      simp only [γm_raw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
        hhalf_sum]⟩
    have hfst₀ : (γ₀ : Measure (E × E)).map Prod.fst = μ := hγ₀.1.1
    have hfst₁ : (γ : Measure (E × E)).map Prod.fst = μ := hγ.1.1
    have hsnd₀ : (γ₀ : Measure (E × E)).map Prod.snd = ν := hγ₀.1.2
    have hsnd₁ : (γ : Measure (E × E)).map Prod.snd = ν := hγ.1.2
    let γm : ProbabilityMeasure (E × E) := ⟨γm_raw, hprob⟩
    have hγm_mem : γm ∈ transportPlans μ ν := by
      constructor
      · ext s hs
        change γm_raw.map Prod.fst s = (μ : Measure E) s
        rw [Measure.map_apply measurable_fst hs]
        have h1 : (γ₀ : Measure (E × E)) (Prod.fst ⁻¹' s) = (μ : Measure E) s := by
          rw [← Measure.map_apply measurable_fst hs, hfst₀]
        have h2 : (γ : Measure (E × E)) (Prod.fst ⁻¹' s) = (μ : Measure E) s := by
          rw [← Measure.map_apply measurable_fst hs, hfst₁]
        simp only [γm_raw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2,
          ← add_mul, hhalf_sum, one_mul]
      · ext s hs
        change γm_raw.map Prod.snd s = (ν : Measure E) s
        rw [Measure.map_apply measurable_snd hs]
        have h1 : (γ₀ : Measure (E × E)) (Prod.snd ⁻¹' s) = (ν : Measure E) s := by
          rw [← Measure.map_apply measurable_snd hs, hsnd₀]
        have h2 : (γ : Measure (E × E)) (Prod.snd ⁻¹' s) = (ν : Measure E) s := by
          rw [← Measure.map_apply measurable_snd hs, hsnd₁]
        simp only [γm_raw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2,
          ← add_mul, hhalf_sum, one_mul]
    have hγm_opt : γm ∈ optimalPlans c μ ν := by
      refine ⟨hγm_mem, ?_⟩
      change ∫⁻ z, c z ∂γm_raw = kantorovichCost c μ ν
      simp only [γm_raw, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      change (1 / 2 : ℝ≥0∞) * planCost c γ₀ + (1 / 2 : ℝ≥0∞) * planCost c γ = _
      rw [hγ₀.2, hγ.2, ← add_mul, hhalf_sum, one_mul]
    have hcost_m : planCost c γm ≠ ⊤ := by rw [hγm_opt.2]; exact hfin_cost
    obtain ⟨φm, hccm, hφmm, hφmfin, hψmfin, h617m⟩ :=
      exists_borel_cConcave_potential_of_mem_optimalPlans hh.convexOn hh0 hγm_opt hcost_m
    have hresm := ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_borel_potential
      hh hh0 hreg hγm_mem hccm hφmm hφmfin hψmfin h617m
    obtain ⟨r', hr'_meas, _, hγm_eq⟩ := exists_measurable_graphPlan_of_ae_eq hγm_mem
      (r₀ := fun x ↦ x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φm w).toReal) x))
      hresm.2
    have hγm_graph : ∀ᵐ z ∂(γm : Measure (E × E)), z.2 = r' z.1 := by
      rw [hγm_eq]
      have hEm : MeasurableSet {z : E × E | z.2 = r' z.1} :=
        measurableSet_eq_fun measurable_snd (hr'_meas.comp measurable_fst)
      exact (ae_map_iff (measurable_id.prodMk hr'_meas).aemeasurable hEm).mpr
        (Eventually.of_forall fun _ ↦ rfl)
    have hac₀ : (γ₀ : Measure (E × E)) ≪ (γm : Measure (E × E)) :=
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        simp only [γm, ProbabilityMeasure.coe_mk, γm_raw, Measure.add_apply, Measure.smul_apply,
          smul_eq_mul, add_eq_zero, mul_eq_zero, hhalf, false_or] at hs
        exact hs.1
    have hac₁ : (γ : Measure (E × E)) ≪ (γm : Measure (E × E)) :=
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        simp only [γm, ProbabilityMeasure.coe_mk, γm_raw, Measure.add_apply, Measure.smul_apply,
          smul_eq_mul, add_eq_zero, mul_eq_zero, hhalf, false_or] at hs
        exact hs.2
    have hγ₀_r' : γ₀ = graphPlan μ r' := eq_graphPlan_of_ae_snd_eq hγ₀.1 hr'_meas (hac₀.ae_le hγm_graph)
    have hγ_r' : γ = graphPlan μ r' := eq_graphPlan_of_ae_snd_eq hγ.1 hr'_meas (hac₁.ae_le hγm_graph)
    rw [hγ_r', ← hγ₀_r', hγ₀_eq]
  -- Pull back `(6.1.7)` and finiteness of `φ^c (r x)` along `x ↦ (x, r x)`.
  have hψr_fin : ∀ᵐ x ∂(μ : Measure E),
      cTransform c φ (r x) ≠ ⊥ ∧ cTransform c φ (r x) ≠ ⊤ :=
    ae_of_ae_map hr_meas.aemeasurable (hmap.symm ▸ hψfin)
  have h617_r : ∀ᵐ x ∂(μ : Measure E), φ x + cTransform c φ (r x) = c (x, r x) := by
    rw [hγ₀_eq] at h617
    exact ae_of_ae_map (measurable_id.prodMk hr_meas).aemeasurable h617
  refine ⟨r, φ, hr_meas, hmap, hopt_r, huniq, hcc, hφm, ?_⟩
  filter_upwards [hφfin, hψr_fin, h617_r, hres.1, hr_ae] with x ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end UnconditionalMap

/-! ### Annulus-localized semiconcave potential and AGS Theorem 6.2.7 -/

section Theorem627

/-- Localized potential on a set `S`: `φ_S(x) = inf {h(x - y) - ψ(y) : y ∈ S, ψ(y) finite}`. -/
private noncomputable def cSetPotential (h : E → ℝ) (ψ : E → EReal) (S : Set E) (x : E) : ℝ :=
  sInf {t : ℝ | ∃ y ∈ S, ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ ∧ t = h (x - y) - (ψ y).toReal}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cSetPotential_bddBelow {h : E → ℝ} (hh0 : ∀ z, 0 ≤ h z) {ψ : E → EReal}
    {S : Set E} {M : ℝ} (hM : ∀ y ∈ S, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ M) (x : E) :
    BddBelow {t : ℝ | ∃ y ∈ S, ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ ∧ t = h (x - y) - (ψ y).toReal} := by
  refine ⟨-M, ?_⟩
  rintro t ⟨y, hy, hybot, hytop, rfl⟩
  linarith [hh0 (x - y), hM y hy hybot hytop]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cSetPotential_nonempty {h : E → ℝ} {ψ : E → EReal} {S : Set E}
    {y₀ : E} (hy₀ : y₀ ∈ S) (hbot : ψ y₀ ≠ ⊥) (htop : ψ y₀ ≠ ⊤) (x : E) :
    {t : ℝ | ∃ y ∈ S, ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ ∧ t = h (x - y) - (ψ y).toReal}.Nonempty :=
  ⟨h (x - y₀) - (ψ y₀).toReal, y₀, hy₀, hbot, htop, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Lipschitzness of `cSetPotential h ψ S` on `closedBall c₀ r₁` when `S ⊆ closedBall c₀ r₃`. -/
private lemma lipschitzOnWith_cSetPotential {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    (hh0 : ∀ z, 0 ≤ h z) {ψ : E → EReal} {c₀ : E} {r₁ r₃ M : ℝ} {S : Set E}
    (hS_sub : S ⊆ closedBall c₀ r₃)
    (hM : ∀ y ∈ S, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ M)
    {y₀ : E} (hy₀ : y₀ ∈ S) (hbot : ψ y₀ ≠ ⊥) (htop : ψ y₀ ≠ ⊤) :
    ∃ L : ℝ≥0, LipschitzOnWith L (cSetPotential h ψ S) (closedBall c₀ r₁) := by
  obtain ⟨K, hK⟩ := ConvexOn.exists_lipschitzOnWith_closedBall hh (0 : E) (r₁ + r₃)
  refine ⟨K, ?_⟩
  have hstep : ∀ x ∈ closedBall c₀ r₁, ∀ x' ∈ closedBall c₀ r₁,
      cSetPotential h ψ S x - cSetPotential h ψ S x' ≤ K * dist x x' := by
    intro x hx x' hx'
    have hbd := cSetPotential_bddBelow hh0 hM x
    have hne := cSetPotential_nonempty (h := h) hy₀ hbot htop x'
    suffices cSetPotential h ψ S x - K * dist x x' ≤ cSetPotential h ψ S x' by linarith
    refine le_csInf hne ?_
    rintro t ⟨y, hy, hybot, hytop, rfl⟩
    have hyc : dist y c₀ ≤ r₃ := mem_closedBall.mp (hS_sub hy)
    have hxy : x - y ∈ closedBall (0 : E) (r₁ + r₃) := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (dist_triangle x c₀ y).trans (add_le_add (mem_closedBall.mp hx) (by rwa [dist_comm]))
    have hx'y : x' - y ∈ closedBall (0 : E) (r₁ + r₃) := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (dist_triangle x' c₀ y).trans (add_le_add (mem_closedBall.mp hx') (by rwa [dist_comm]))
    have hlip : |h (x - y) - h (x' - y)| ≤ K * dist x x' := by
      have h1 := hK.dist_le_mul (x - y) hxy (x' - y) hx'y
      simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using h1
    have hle_inf : cSetPotential h ψ S x ≤ h (x - y) - (ψ y).toReal :=
      csInf_le hbd ⟨y, hy, hybot, hytop, rfl⟩
    linarith [(abs_le.mp hlip).2]
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor
  · have h1 := hstep x' hx' x hx
    rw [dist_comm] at h1
    linarith
  · exact hstep x hx x' hx'

omit [MeasurableSpace E] [BorelSpace E] in
/-- Semiconcavity of `cSetPotential h ψ S` on `closedBall c₀ r₁` when `S ⊆ closedBall c₀ r₃ \ ball c₀ r₂`
with `r₁ < r₂` and `h ∈ C²(E \ {0})`. -/
private lemma semiconcave_cSetPotential {h : E → ℝ} (hh0 : ∀ z, 0 ≤ h z)
    (hh_c2 : ContDiffOn ℝ 2 h ({(0 : E)}ᶜ))
    {ψ : E → EReal} {c₀ : E} {r₁ r₂ r₃ M : ℝ} {S : Set E}
    (hr₁₂ : r₁ < r₂) (hS_sub : S ⊆ closedBall c₀ r₃ \ ball c₀ r₂)
    (hM : ∀ y ∈ S, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ M)
    {y₀ : E} (hy₀ : y₀ ∈ S) (hbot : ψ y₀ ≠ ⊥) (htop : ψ y₀ ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ConvexOn ℝ (closedBall c₀ r₁) (fun x ↦ (C / 2) * ‖x‖ ^ 2 - cSetPotential h ψ S x) := by
  have hopen : IsOpen ({(0 : E)}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  -- Compact annulus `A_ring = closedBall 0 (r₁ + r₃) \ ball 0 (r₂ - r₁) ⊆ {0}ᶜ`.
  let A_ring : Set E := closedBall (0 : E) (r₁ + r₃) \ ball (0 : E) (r₂ - r₁)
  have hA_comp : IsCompact A_ring :=
    (isCompact_closedBall (0 : E) (r₁ + r₃)).diff isOpen_ball
  have hA_sub : A_ring ⊆ ({(0 : E)}ᶜ : Set E) := by
    intro w hw h0
    rw [mem_singleton_iff] at h0
    subst h0
    exact hw.2 (mem_ball_self (sub_pos.mpr hr₁₂))
  -- `w ↦ fderiv ℝ (gradient h) w` is continuous on `{0}ᶜ`, hence bounded on `A_ring`.
  have hgrad_c1 : ContDiffOn ℝ 1 (gradient h) ({(0 : E)}ᶜ) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hh_c2.fderiv_of_isOpen hopen (by norm_num))
  have hhess_cont : ContinuousOn (fun w : E ↦ fderiv ℝ (gradient h) w) ({(0 : E)}ᶜ) :=
    hgrad_c1.continuousOn_fderiv_of_isOpen hopen (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hA_comp.exists_bound_of_continuousOn (hhess_cont.mono hA_sub)
  set C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ w ∈ A_ring, ‖fderiv ℝ (gradient h) w‖ ≤ C :=
    fun w hw ↦ (hC₀ w hw).trans (le_max_left C₀ 0)
  refine ⟨C, hC0, convex_closedBall c₀ r₁, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set x := a • x₁ + b • x₂
  have hx : x ∈ closedBall c₀ r₁ := convex_closedBall c₀ r₁ hx₁ hx₂ ha hb hab
  -- For each `y ∈ S` with `ψ y` finite, `u_y(w) := (C/2)‖w‖² - (h(w - y) - (ψ y).toReal)` is convex on `closedBall c₀ r₁`.
  have hconv_y : ∀ y ∈ S, ψ y ≠ ⊥ → ψ y ≠ ⊤ →
      ConvexOn ℝ (closedBall c₀ r₁) (fun w ↦ (C / 2) * ‖w‖ ^ 2 - (h (w - y) - (ψ y).toReal)) := by
    intro y hy _ _
    have hshift_sub : (fun w ↦ w - y) '' closedBall c₀ r₁ ⊆ A_ring := by
      rintro _ ⟨w, hw, rfl⟩
      have hys := hS_sub hy
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (dist_triangle w c₀ y).trans
          (add_le_add (mem_closedBall.mp hw) (by rw [dist_comm]; exact mem_closedBall.mp hys.1))
      · rw [mem_ball_zero_iff, not_lt, ← dist_eq_norm]
        have h1 : r₂ ≤ dist y c₀ := by
          have := hys.2; rwa [mem_ball, not_lt] at this
        have h2 : dist w c₀ ≤ r₁ := mem_closedBall.mp hw
        have h3 := dist_triangle y w c₀
        rw [dist_comm y w] at h3
        linarith
    have hshift_conv : Convex ℝ ((fun w ↦ w - y) '' closedBall c₀ r₁) := by
      have h1 : (fun w ↦ w - y) '' closedBall c₀ r₁ = (-y + ·) '' closedBall c₀ r₁ := by
        ext u; simp [sub_eq_neg_add]
      rw [h1]
      exact (convex_closedBall c₀ r₁).translate (-y)
    have hbase := convexOn_quad_sub_of_norm_hessian_le hopen (hshift_sub.trans hA_sub)
      hshift_conv hh_c2 (fun w hw ↦ hC_bd w (hshift_sub hw))
    refine ⟨convex_closedBall c₀ r₁, fun w₁ hw₁ w₂ hw₂ a' b' ha' hb' hab' ↦ ?_⟩
    have h1 := hbase.2 (mem_image_of_mem _ hw₁) (mem_image_of_mem _ hw₂) ha' hb' hab'
    simp only [smul_eq_mul] at h1 ⊢
    have hcomb : a' • (w₁ - y) + b' • (w₂ - y) = (a' • w₁ + b' • w₂) - y := by
      have h2 : a' • (w₁ - y) + b' • (w₂ - y) = (a' • w₁ + b' • w₂) - (a' + b') • y := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [h2, hab', one_smul]
    rw [hcomb] at h1
    -- Difference `(C/2)‖w‖² - (C/2)‖w - y‖² = C⟪w, y⟫ - (C/2)‖y‖²` is affine in `w`.
    have haff : ∀ w : E, (C / 2) * ‖w‖ ^ 2 - (C / 2) * ‖w - y‖ ^ 2 =
        C * ⟪w, y⟫ - (C / 2) * ‖y‖ ^ 2 := fun w ↦ by
      rw [norm_sub_sq_real]; ring
    have ha1 := haff w₁
    have ha2 := haff w₂
    have ha12 := haff (a' • w₁ + b' • w₂)
    have hlin_in : ⟪a' • w₁ + b' • w₂, y⟫ = a' * ⟪w₁, y⟫ + b' * ⟪w₂, y⟫ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
    rw [hlin_in] at ha12
    have hscale : a' * (ψ y).toReal + b' * (ψ y).toReal = (ψ y).toReal := by
      rw [← add_mul, hab', one_mul]
    have hscale_y : a' * ((C / 2) * ‖y‖ ^ 2) + b' * ((C / 2) * ‖y‖ ^ 2) = (C / 2) * ‖y‖ ^ 2 := by
      rw [← add_mul, hab', one_mul]
    nlinarith
  -- Show `(C/2)‖x‖² - φ_S(x) ≤ a((C/2)‖x₁‖² - φ_S(x₁)) + b((C/2)‖x₂‖² - φ_S(x₂))` by `le_csInf`.
  have hne_x := cSetPotential_nonempty (h := h) hy₀ hbot htop x
  have hbd₁ := cSetPotential_bddBelow hh0 hM x₁
  have hbd₂ := cSetPotential_bddBelow hh0 hM x₂
  suffices (C / 2) * ‖x‖ ^ 2 -
      (a * ((C / 2) * ‖x₁‖ ^ 2 - cSetPotential h ψ S x₁) +
       b * ((C / 2) * ‖x₂‖ ^ 2 - cSetPotential h ψ S x₂)) ≤ cSetPotential h ψ S x by linarith
  refine le_csInf hne_x ?_
  rintro t ⟨y, hy, hybot, hytop, rfl⟩
  have hcy := (hconv_y y hy hybot hytop).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hcy
  have hle₁ : cSetPotential h ψ S x₁ ≤ h (x₁ - y) - (ψ y).toReal :=
    csInf_le hbd₁ ⟨y, hy, hybot, hytop, rfl⟩
  have hle₂ : cSetPotential h ψ S x₂ ≤ h (x₂ - y) - (ψ y).toReal :=
    csInf_le hbd₂ ⟨y, hy, hybot, hytop, rfl⟩
  have ha1 : a * cSetPotential h ψ S x₁ ≤ a * (h (x₁ - y) - (ψ y).toReal) :=
    mul_le_mul_of_nonneg_left hle₁ ha
  have hb2 : b * cSetPotential h ψ S x₂ ≤ b * (h (x₂ - y) - (ψ y).toReal) :=
    mul_le_mul_of_nonneg_left hle₂ hb
  linarith

/-- Second-order minimum principle on a density-1 set `Np`: if `h` is `C²` at `x - y`,
`φS` has a classical second-order Taylor expansion at `x` with symmetric Hessian `H_φ`,
and `φS w - φS x ≤ h (w - y) - h (x - y)` on `Np` (with `HasDensity volume Npᶜ x 0`),
then `⟪H_φ v, v⟫ ≤ ⟪∇²h(x - y) v, v⟫` for every `v`. -/
private lemma quad_le_of_second_order_min
    {h φS : E → ℝ} {x y : E} {H_φ : E →L[ℝ] E} {Np : Set E}
    (hh_c2_x : ContDiffAt ℝ 2 h (x - y))
    (hHφ_sym : H_φ.toLinearMap.IsSymmetric)
    (hφS_tay : (fun w ↦ φS w - φS x - ⟪gradient φS x, w - x⟫ -
      ⟪H_φ (w - x), w - x⟫ / 2) =o[𝓝 x] fun w ↦ ‖w - x‖ ^ 2)
    (hx_dNp : HasDensity (volume : Measure E) Npᶜ x 0)
    (hle_Np : ∀ w ∈ Np, φS w - φS x ≤ h (w - y) - h (x - y)) :
    ∀ v : E, -⟪(-H_φ) v, v⟫ ≤ ⟪fderiv ℝ (gradient h) (x - y) v, v⟫ := by
  set H_h : E →L[ℝ] E := fderiv ℝ (gradient h) (x - y)
  have hHh_sym : H_h.toLinearMap.IsSymmetric := isSymmetric_fderiv_gradient_of_contDiffAt hh_c2_x
  have hh_tay : (fun w ↦ h (w - y) - h (x - y) - ⟪gradient h (x - y), w - x⟫ -
      ⟪H_h (w - x), w - x⟫ / 2) =o[𝓝 x] fun w ↦ ‖w - x‖ ^ 2 := by
    have h1 := isLittleO_taylor_of_contDiffAt hh_c2_x
    have htend : Tendsto (fun w : E ↦ w - y) (𝓝 x) (𝓝 (x - y)) :=
      (continuous_id.sub continuous_const).continuousAt
    have h2 := h1.comp_tendsto htend
    simpa only [Function.comp_def, sub_sub_sub_cancel_right] using h2
  have h2nd_h : HasApproxSecondOrderAt (volume : Measure E) (fun w ↦ h (w - y))
      (h (x - y)) (gradient h (x - y)) H_h x := by
    refine hasApproxSecondOrderAt_of_isLittleO hHh_sym ?_
    simpa only [div_eq_inv_mul] using hh_tay
  have h2nd_φS : HasApproxSecondOrderAt (volume : Measure E) φS
      (φS x) (gradient φS x) H_φ x := by
    refine hasApproxSecondOrderAt_of_isLittleO hHφ_sym ?_
    simpa only [div_eq_inv_mul] using hφS_tay
  have h2nd_F : HasApproxSecondOrderAt (volume : Measure E) (fun w ↦ h (w - y) - φS w)
      (h (x - y) - φS x) (gradient h (x - y) - gradient φS x) (H_h - H_φ) x :=
    h2nd_h.sub h2nd_φS
  have hF_ge : ∀ᶠ w in 𝓝[Np \ {x}] x, h (x - y) - φS x ≤ h (w - y) - φS w :=
    eventually_nhdsWithin_of_forall fun w hw ↦ by linarith [hle_Np w hw.1]
  have hmin := (h2nd_F.min_principle_of_eventually_ge hx_dNp hF_ge).2
  intro v
  have hv := hmin v
  simp only [sub_apply, neg_apply, inner_neg_left, neg_neg, inner_sub_left] at hv ⊢
  linarith

/-- Pointwise regularity on a single annulus piece `N_p = {x ∈ ball c₀ r₁ | r x ∈ S} ∩ G₀`. -/
private theorem ae_on_annulus_triple
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    (hh_c1 : ContDiff ℝ 1 h) (hh_c2 : ContDiffOn ℝ 2 h ({(0 : E)}ᶜ))
    (hh_posDef : ∀ z : E, z ≠ 0 → ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient h) z v, v⟫)
    {μ : ProbabilityMeasure E} (hac : (μ : Measure E) ≪ volume)
    {r : E → E} {φ : E → EReal} {G₀ : Set E}
    (hG₀_sub : ∀ x ∈ G₀,
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) ≠ ⊥ ∧
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) ≠ ⊤ ∧
      φ x + cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ (r x) =
        ENNReal.ofReal (h (x - r x)) ∧
      r x = x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x))
    {c₀ : E} {r₁ r₂ r₃ M : ℝ} (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hM₀ : ∀ y ∈ closedBall c₀ r₃,
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊥ →
      cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y ≠ ⊤ →
      (cTransform (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ y).toReal ≤ M)
    (hN_meas : MeasurableSet
      ({x : E | x ∈ ball c₀ r₁ ∧ r x ∈ closedBall c₀ r₃ \ ball c₀ r₂} ∩ G₀)) :
    ∀ᵐ x ∂(μ : Measure E),
      x ∈ ({x : E | x ∈ ball c₀ r₁ ∧ r x ∈ closedBall c₀ r₃ \ ball c₀ r₂} ∩ G₀) →
      ApproxDifferentiableAt (volume : Measure E) r x ∧
      ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (eig : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ eig i) ∧
        (∀ i, approxFDeriv (volume : Measure E) r x (w i) = eig i • w i) ∧
        LinearMap.toMatrix w w (approxFDeriv (volume : Measure E) r x).toLinearMap =
          Matrix.diagonal eig ∧
        (∀ lam : ℝ, Module.End.HasEigenvalue
          (approxFDeriv (volume : Measure E) r x).toLinearMap lam → 0 ≤ lam) := by
  classical
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  set ψ : E → EReal := cTransform c φ
  set S : Set E := closedBall c₀ r₃ \ ball c₀ r₂
  set Np : Set E := {x : E | x ∈ ball c₀ r₁ ∧ r x ∈ S} ∩ G₀
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  by_cases hne_p : Np.Nonempty
  · obtain ⟨xp₀, ⟨_, hrxp₀_S⟩, hxp₀_G⟩ := hne_p
    set y₀ := r xp₀
    have hy₀_S : y₀ ∈ S := hrxp₀_S
    have hy₀_bot : ψ y₀ ≠ ⊥ := (hG₀_sub xp₀ hxp₀_G).2.2.1
    have hy₀_top : ψ y₀ ≠ ⊤ := (hG₀_sub xp₀ hxp₀_G).2.2.2.1
    have hM : ∀ y ∈ S, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ M :=
      fun y hy ↦ hM₀ y hy.1
    set φS : E → ℝ := cSetPotential h ψ S
    obtain ⟨L_lip, hlip_φS⟩ := lipschitzOnWith_cSetPotential hh.convexOn hh0
      (fun y hy ↦ hy.1) hM hy₀_S hy₀_bot hy₀_top
    obtain ⟨C, hC0, hsemi_φS⟩ := semiconcave_cSetPotential hh0 hh_c2 hr₁₂
      Subset.rfl hM hy₀_S hy₀_bot hy₀_top
    obtain ⟨g_sel, hg_sel_eq, halek⟩ :=
      aleksandrov_of_semiconcaveOn_closedBall hr₁_pos hC0 hlip_φS hsemi_φS
    -- `φ = φS` on `Np`.
    have hφ_eq_φS : ∀ w ∈ Np, φ w = (φS w : EReal) := by
      intro w ⟨⟨_, hrw_S⟩, hwG⟩
      have hw_g := hG₀_sub w hwG
      have hbd := cSetPotential_bddBelow hh0 hM w
      have hne := cSetPotential_nonempty (h := h) hy₀_S hy₀_bot hy₀_top w
      apply le_antisymm
      · rw [← EReal.coe_toReal hw_g.2.1 hw_g.1, EReal.coe_le_coe_iff]
        refine le_csInf hne ?_
        rintro t ⟨y, _, hybot, hytop, rfl⟩
        have h1 := toReal_add_toReal_cTransform_le hfin hw_g.1 hw_g.2.1 hybot hytop
        have h2 : (c (w, y)).toReal = h (w - y) := ENNReal.toReal_ofReal (hh0 _)
        linarith
      · have h617w : (φ w).toReal + (ψ (r w)).toReal = h (w - r w) := by
          have htmp : φ w + ψ (r w) = c (w, r w) := hw_g.2.2.2.2.1
          rw [← EReal.coe_toReal hw_g.2.1 hw_g.1, ← EReal.coe_toReal hw_g.2.2.2.1 hw_g.2.2.1,
            ← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (hh0 _),
            EReal.coe_eq_coe_iff] at htmp
          exact htmp
        rw [← EReal.coe_toReal hw_g.2.1 hw_g.1, EReal.coe_le_coe_iff]
        have h1 : φS w ≤ h (w - r w) - (ψ (r w)).toReal :=
          csInf_le hbd ⟨r w, hrw_S, hw_g.2.2.1, hw_g.2.2.2.1, rfl⟩
        linarith
    -- `N_good := {w ∈ Np | HasDensity volume Npᶜ w 0 ∧ DifferentiableAt ℝ φS w}`.
    let N_good : Set E :=
      {w ∈ Np | HasDensity (volume : Measure E) Npᶜ w 0 ∧ DifferentiableAt ℝ φS w}
    have hdens_Np : ∀ᵐ x ∂(volume : Measure E),
        x ∈ Np → HasDensity (volume : Measure E) Npᶜ x 0 :=
      (ae_restrict_iff' hN_meas).mp (ae_hasDensity_zero_compl (μ := volume) hN_meas.nullMeasurableSet)
    have hdiff_null : (volume : Measure E) (Np \ N_good) = 0 := by
      have h3 : ∀ᵐ w ∂(volume : Measure E), w ∉ Np \ N_good := by
        filter_upwards [hdens_Np, halek] with w hw1 hw2 ⟨hmem, hnot⟩
        exact hnot ⟨hmem, hw1 hmem, (hw2 hmem.1.1).1⟩
      have h4 : {a : E | ¬a ∉ Np \ N_good} = Np \ N_good := by ext a; simp
      rw [← h4]
      exact ae_iff.mp h3
    -- At every `w ∈ N_good`, `r w = w - subdiffInv h (g_sel w)`.
    have hr_on_good : ∀ w ∈ N_good, r w = w - subdiffInv h (g_sel w) := by
      intro w ⟨hwN, hwdens, hwdiff⟩
      have hcongr : Set.EqOn (fun u ↦ (φ u).toReal) φS Np := fun u hu ↦ by
        dsimp only; rw [hφ_eq_φS u hu, EReal.toReal_coe]
      have happ_w : HasApproxFDerivAt (volume : Measure E) (fun u ↦ (φ u).toReal)
          (φS w) (fderiv ℝ φS w) w :=
        ⟨φS, hwdiff.hasFDerivAt, rfl,
          hasDensity_zero_mono (fun u hu hmem ↦ hu (hcongr hmem)) hwdens⟩
      have hgrad_w : approxGrad (volume : Measure E) (fun u ↦ (φ u).toReal) w = g_sel w := by
        rw [happ_w.approxGrad_eq]
        exact (hg_sel_eq w hwN.1.1 hwdiff).symm
      rw [← hgrad_w]
      exact (hG₀_sub w hwN.2).2.2.2.2.2
    filter_upwards [hac.ae_le (halek.and hdens_Np)] with x ⟨hx_alek, hx_dNp⟩ hxN
    obtain ⟨hx_diff, H_φ, hHφ_sym, hgsel_fd, hφS_tay⟩ := hx_alek hxN.1.1
    have hx_dNp' : HasDensity (volume : Measure E) Npᶜ x 0 := hx_dNp hxN
    have hx_dgood' : HasDensity (volume : Measure E) N_goodᶜ x 0 := by
      have hsub : N_goodᶜ ⊆ Npᶜ ∪ (Np \ N_good) := fun w hw ↦ by
        by_cases hmem : w ∈ Np
        · exact Or.inr ⟨hmem, hw⟩
        · exact Or.inl hmem
      exact hasDensity_zero_mono hsub
        (hasDensity_zero_union hx_dNp' (hasDensity_zero_of_measure_zero hdiff_null))
    have hx_good : x ∈ N_good := ⟨hxN, hx_dNp', hx_diff⟩
    -- Show `x - r x ≠ 0` and `gradient φS x = gradient h (x - r x)`.
    have hxr_ne : x - r x ≠ 0 := by
      intro h0
      have heq : x = r x := sub_eq_zero.mp h0
      have h1 : dist x c₀ < r₁ := mem_ball.mp hxN.1.1
      have h2 : r₂ ≤ dist (r x) c₀ := by
        have := hxN.1.2.2; rwa [mem_ball, not_lt] at this
      rw [← heq] at h2
      linarith
    have hle_Np : ∀ x' ∈ Np, φS x' - φS x ≤ h (x' - r x) - h (x - r x) := by
      intro x' hx'
      have hx'g := hG₀_sub x' hx'.2
      have hxg := hG₀_sub x hxN.2
      have h1 := toReal_add_toReal_cTransform_le hfin hx'g.1 hx'g.2.1 hxg.2.2.1 hxg.2.2.2.1
      have h2 : (c (x', r x)).toReal = h (x' - r x) := ENNReal.toReal_ofReal (hh0 _)
      have h3 : (φ x).toReal + (ψ (r x)).toReal = h (x - r x) := by
        have htmp : φ x + ψ (r x) = c (x, r x) := hxg.2.2.2.2.1
        rw [← EReal.coe_toReal hxg.2.1 hxg.1, ← EReal.coe_toReal hxg.2.2.2.1 hxg.2.2.1,
          ← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (hh0 _),
          EReal.coe_eq_coe_iff] at htmp
        exact htmp
      have hφx' : (φ x').toReal = φS x' := by rw [hφ_eq_φS x' hx', EReal.toReal_coe]
      have hφx : (φ x).toReal = φS x := by rw [hφ_eq_φS x hxN, EReal.toReal_coe]
      linarith
    have hsubg_x : HasSubgradientAt h (gradient φS x) (x - r x) :=
      hasSubgradientAt_of_hasFDerivAt_of_density_one hh.convexOn hx_dNp' hx_diff.hasFDerivAt hle_Np
    have hgrad_eq_h : gradient φS x = gradient h (x - r x) :=
      hsubg_x.eq_gradient_of_differentiableAt ((hh_c1.differentiable one_ne_zero) (x - r x))
    have hgsel_x : g_sel x = gradient h (x - r x) := by
      rw [hg_sel_eq x hxN.1.1 hx_diff, hgrad_eq_h]
    -- Inverse Function Theorem for `subdiffInv h` at `g_sel x = gradient h (x - r x)`.
    obtain ⟨A, hA_sym, hA_pos, hAH, _, hsubInv_fd⟩ :=
      hasFDerivAt_subdiffInv_of_ne_zero hh hh_c1 hh_c2 hh_posDef hxr_ne
    set H_h : E →L[ℝ] E := fderiv ℝ (gradient h) (x - r x)
    -- Classical chain rule for `w ↦ w - subdiffInv h (g_sel w)` at `x`.
    have hcomp_fd : HasFDerivAt (fun w : E ↦ w - subdiffInv h (g_sel w))
        (ContinuousLinearMap.id ℝ E + A.comp (-H_φ)) x := by
      have h1 : HasFDerivAt (fun w : E ↦ subdiffInv h (g_sel w)) (A.comp H_φ) x := by
        rw [← hgsel_x] at hsubInv_fd
        exact hsubInv_fd.comp x hgsel_fd
      have h2 := (hasFDerivAt_id x).sub h1
      refine h2.congr_fderiv ?_
      ext v
      simp [sub_eq_add_neg]
    set T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + A.comp (-H_φ)
    have hr_app : HasApproxFDerivAt (volume : Measure E) r (r x) T x := by
      refine ⟨fun w ↦ w - subdiffInv h (g_sel w), hcomp_fd, (hr_on_good x hx_good).symm, ?_⟩
      exact hasDensity_zero_mono (fun w hw hmem ↦ hw (hr_on_good w hmem)) hx_dgood'
    have hT_eq : approxFDeriv (volume : Measure E) r x = T := hr_app.approxFDeriv_eq
    -- Second-order minimum principle: `∀ v, -⟪(-H_φ) v, v⟫ ≤ ⟪H_h v, v⟫`.
    have hquad_le : ∀ v : E, -⟪(-H_φ) v, v⟫ ≤ ⟪H_h v, v⟫ :=
      quad_le_of_second_order_min
        (hh_c2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hxr_ne))
        hHφ_sym hφS_tay hx_dNp' hle_Np
    have hnegHφ_sym : (-H_φ).toLinearMap.IsSymmetric := fun u v ↦ by
      change ⟪-H_φ u, v⟫ = ⟪u, -H_φ v⟫
      rw [inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hHφ_sym u v)
    obtain ⟨w, eig, heig_nonneg, hw_eig, hmat, hspec⟩ :=
      diagonalizable_id_add_comp_clm hA_sym hA_pos hAH hnegHφ_sym hquad_le
    refine ⟨⟨r x, T, hr_app⟩, w, eig, heig_nonneg, ?_, ?_, ?_⟩
    · intro i; rw [hT_eq]; exact hw_eig i
    · rw [hT_eq]; exact hmat
    · rw [hT_eq]; exact hspec
  · rw [Set.not_nonempty_iff_eq_empty] at hne_p
    exact Eventually.of_forall fun _ hx ↦ by rw [hne_p] at hx; exact hx.elim

/-- **AGS Theorem 6.2.7 (Approximate differentiability and diagonalizability of the optimal
transport map)**:
Let `μ ∈ P^r(E)` (`μ ≪ volume`), `ν ∈ P(E)` on a finite-dimensional real inner product space `E`,
and `c(x, y) = h(x - y)` with `h : E → [0, +∞)` strictly convex, `h ∈ C¹(E) ∩ C²(E \ {0})`,
`∇²h(z)` positive definite for every `z ≠ 0`, and finite Kantorovich minimum.
Then for `μ`-a.e. `x ∈ E`, the unique optimal transport map `r` is approximately differentiable
at `x`, and its approximate differential `T = approxFDeriv volume r x` is diagonalizable with
nonnegative eigenvalues (there exists a basis `w` of eigenvectors with nonnegative eigenvalues
`λ`, `toMatrix w w T = diagonal λ`, and every eigenvalue of `T` is nonnegative). -/
theorem ae_approxDifferentiableAt_and_diagonalizable_optimalMap
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    (hh_c1 : ContDiff ℝ 1 h) (hh_c2 : ContDiffOn ℝ 2 h ({(0 : E)}ᶜ))
    (hh_posDef : ∀ z : E, z ≠ 0 → ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient h) z v, v⟫)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    (hfin_cost : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ≠ ⊤)
    {r : E → E} (hr_meas : Measurable r)
    (hopt : graphPlan μ r ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν) :
    ∀ᵐ x ∂(μ : Measure E),
      ApproxDifferentiableAt (volume : Measure E) r x ∧
      ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (eig : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ eig i) ∧
        (∀ i, approxFDeriv (volume : Measure E) r x (w i) = eig i • w i) ∧
        LinearMap.toMatrix w w (approxFDeriv (volume : Measure E) r x).toLinearMap =
          Matrix.diagonal eig ∧
        (∀ lam : ℝ, Module.End.HasEigenvalue
          (approxFDeriv (volume : Measure E) r x).toLinearMap lam → 0 ≤ lam) := by
  classical
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hac : (μ : Measure E) ≪ volume :=
    isRegularMeasure_iff_absolutelyContinuous_volume.mp hreg
  -- Obtain the canonical optimal map `r₀` (agreeing with `r` `μ`-a.e.) and Borel `c`-concave `φ`.
  obtain ⟨r₀, φ, hr₀_meas, _, _, huniq, _, _, hgood₀⟩ :=
    existsUnique_optimalPlan_and_map_of_finiteCost hh hh0 hreg hfin_cost
  set ψ : E → EReal := cTransform c φ
  have hr_eq_r₀ : r =ᵐ[(μ : Measure E)] r₀ := by
    have hgraph_eq : graphPlan μ r = graphPlan μ r₀ := huniq (graphPlan μ r) hopt
    have hEm : MeasurableSet {z : E × E | z.2 = r₀ z.1} :=
      measurableSet_eq_fun measurable_snd (hr₀_meas.comp measurable_fst)
    have h1 : ∀ᵐ z ∂(graphPlan μ r₀ : Measure (E × E)), z.2 = r₀ z.1 :=
      (ae_map_iff (measurable_id.prodMk hr₀_meas).aemeasurable hEm).mpr
        (Eventually.of_forall fun _ ↦ rfl)
    rw [← hgraph_eq] at h1
    exact ae_of_ae_map (measurable_id.prodMk hr_meas).aemeasurable h1
  -- Extract a single Borel `μ`-conull set `G₀` on which all pointwise properties hold for `r`.
  have hgood_r : ∀ᵐ x ∂(μ : Measure E),
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ψ (r x) ≠ ⊥ ∧ ψ (r x) ≠ ⊤ ∧
      φ x + ψ (r x) = c (x, r x) ∧
      r x = x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x) := by
    filter_upwards [hgood₀, hr_eq_r₀] with x hx hrr
    rw [hrr]
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.2⟩
  obtain ⟨G₀, hG₀_ae, hG₀_meas, hG₀_sub⟩ := hgood_r.exists_measurable_mem
  obtain ⟨x₀, hx₀bot, hx₀top, _⟩ := hgood_r.exists
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  -- Uniform upper bound on `ψ` on any closed ball `closedBall c₀ R`.
  have hψ_bdd : ∀ (c₀ : E) (R : ℝ), ∃ M : ℝ, ∀ y ∈ closedBall c₀ R,
      ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ M := by
    intro c₀ R
    obtain ⟨M, hM⟩ := (isCompact_closedBall c₀ R).exists_bound_of_continuousOn
      (hcont_h.comp (continuous_const.sub continuous_id)).continuousOn
    refine ⟨M - (φ x₀).toReal, fun y hy hybot hytop ↦ ?_⟩
    have h1 := toReal_add_toReal_cTransform_le hfin hx₀bot hx₀top hybot hytop
    have h2 : h (x₀ - y) ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy)
    have h3 : (c (x₀, y)).toReal = h (x₀ - y) := ENNReal.toReal_ofReal (hh0 _)
    linarith
  -- Step 1: On `Nᶜ = {x | r x = x}`, `r` has approximate derivative `id` (`μ`-a.e.).
  let N : Set E := {x : E | r x ≠ x}
  have hNc_meas : MeasurableSet Nᶜ := by
    have : Nᶜ = {x : E | r x = x} := by ext x; simp [N]
    rw [this]
    exact measurableSet_eq_fun hr_meas measurable_id
  have hfixed_ae : ∀ᵐ x ∂(μ : Measure E), x ∈ Nᶜ →
      ApproxDifferentiableAt (volume : Measure E) r x ∧
      ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (eig : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ eig i) ∧
        (∀ i, approxFDeriv (volume : Measure E) r x (w i) = eig i • w i) ∧
        LinearMap.toMatrix w w (approxFDeriv (volume : Measure E) r x).toLinearMap =
          Matrix.diagonal eig ∧
        (∀ lam : ℝ, Module.End.HasEigenvalue
          (approxFDeriv (volume : Measure E) r x).toLinearMap lam → 0 ≤ lam) := by
    have hdens_Nc : ∀ᵐ x ∂(volume : Measure E), x ∈ Nᶜ → HasDensity (volume : Measure E) N x 0 := by
      have h1 := (ae_restrict_iff' hNc_meas).mp
        (ae_hasDensity_zero_compl (μ := volume) hNc_meas.nullMeasurableSet)
      simpa only [compl_compl] using h1
    filter_upwards [hac.ae_le hdens_Nc] with x hdx hxNc
    have happ : HasApproxFDerivAt (volume : Measure E) r x (ContinuousLinearMap.id ℝ E) x := by
      refine ⟨id, hasFDerivAt_id x, rfl, ?_⟩
      exact hasDensity_zero_mono (fun y hy ↦ by
        simp only [mem_ofPred_eq, id_eq] at hy; exact hy) (hdx hxNc)
    have hfd_eq : approxFDeriv (volume : Measure E) r x = ContinuousLinearMap.id ℝ E :=
      happ.approxFDeriv_eq
    refine ⟨⟨x, ContinuousLinearMap.id ℝ E, happ⟩, (stdOrthonormalBasis ℝ E).toBasis,
      fun _ ↦ 1, fun _ ↦ zero_le_one, fun i ↦ by simp [hfd_eq], ?_, ?_⟩
    · rw [hfd_eq]
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.diagonal]
    · intro lam hlam
      rw [hfd_eq] at hlam
      obtain ⟨v, hv_eig⟩ := hlam.exists_hasEigenvector
      have hv_ne : v ≠ 0 := hv_eig.2
      have hv1 : v = lam • v := by simpa using hv_eig.apply_eq_smul
      have hlam1 : lam = 1 := by
        have hsub : (1 - lam) • v = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hv1
        rcases smul_eq_zero.mp hsub with h0 | h0
        · linarith
        · exact absurd h0 hv_ne
      linarith
  -- Step 2: Cover `N = {x | r x ≠ x}` by countably many ball triples `(D k, q₁, q₂, q₃)`.
  have : Nonempty E := nonempty_of_isProbabilityMeasure (μ : Measure E)
  obtain ⟨D, hD_dense⟩ := TopologicalSpace.exists_dense_seq E
  let Idx := {p : ℕ × ℚ × ℚ × ℚ // (0 : ℝ) < p.2.1 ∧ (p.2.1 : ℝ) < p.2.2.1 ∧
    (p.2.2.1 : ℝ) < p.2.2.2}
  let N_of : Idx → Set E := fun p ↦
    {x : E | x ∈ ball (D p.1.1) (p.1.2.1 : ℝ) ∧
      r x ∈ closedBall (D p.1.1) (p.1.2.2.2 : ℝ) \ ball (D p.1.1) (p.1.2.2.1 : ℝ)} ∩ G₀
  have hN_meas : ∀ p : Idx, MeasurableSet (N_of p) := fun p ↦ by
    have hS_meas : MeasurableSet
        (closedBall (D p.1.1) (p.1.2.2.2 : ℝ) \ ball (D p.1.1) (p.1.2.2.1 : ℝ)) :=
      isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
    exact (isOpen_ball.measurableSet.inter (hS_meas.preimage hr_meas)).inter hG₀_meas
  have hN_cover : ∀ x ∈ N ∩ G₀, ∃ p : Idx, x ∈ N_of p := by
    intro x ⟨hxN, hxG⟩
    have hδ : 0 < dist x (r x) := dist_pos.mpr (Ne.symm hxN)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show (0 : ℝ) < dist x (r x) / 4 by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn
      (show (q₁ : ℝ) < dist x (r x) / 2 by linarith)
    obtain ⟨k, hk⟩ := (Metric.denseRange_iff.mp hD_dense) x (q₁ : ℝ) hq₁_lo
    obtain ⟨q₃, hq₃⟩ := exists_rat_gt (max (q₂ : ℝ) (dist (r x) (D k)))
    have hq₂₃ : (q₂ : ℝ) < (q₃ : ℝ) := (le_max_left _ _).trans_lt hq₃
    have hrx_in : r x ∈ closedBall (D k) (q₃ : ℝ) :=
      mem_closedBall.mpr ((le_max_right _ _).trans hq₃.le)
    have hrx_out : r x ∉ ball (D k) (q₂ : ℝ) := by
      rw [mem_ball, not_lt]
      have htri := dist_triangle x (D k) (r x)
      rw [dist_comm (D k) (r x)] at htri
      linarith
    refine ⟨⟨(k, q₁, q₂, q₃), hq₁_lo, hq₂_lo, hq₂₃⟩, ⟨?_, hrx_in, hrx_out⟩, hxG⟩
    exact mem_ball.mpr hk
  -- Step 3: Apply `ae_on_annulus_triple` to every countable index `p : Idx` and combine.
  have hpiece : ∀ p : Idx, ∀ᵐ x ∂(μ : Measure E), x ∈ N_of p →
      ApproxDifferentiableAt (volume : Measure E) r x ∧
      ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (eig : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ eig i) ∧
        (∀ i, approxFDeriv (volume : Measure E) r x (w i) = eig i • w i) ∧
        LinearMap.toMatrix w w (approxFDeriv (volume : Measure E) r x).toLinearMap =
          Matrix.diagonal eig ∧
        (∀ lam : ℝ, Module.End.HasEigenvalue
          (approxFDeriv (volume : Measure E) r x).toLinearMap lam → 0 ≤ lam) := by
    intro p
    obtain ⟨M, hM₀⟩ := hψ_bdd (D p.1.1) (p.1.2.2.2 : ℝ)
    exact ae_on_annulus_triple hh hh0 hh_c1 hh_c2 hh_posDef hac hG₀_sub p.2.1 p.2.2.1 hM₀
      (hN_meas p)
  have hall_pieces : ∀ᵐ x ∂(μ : Measure E), ∀ p : Idx, x ∈ N_of p →
      ApproxDifferentiableAt (volume : Measure E) r x ∧
      ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (eig : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, 0 ≤ eig i) ∧
        (∀ i, approxFDeriv (volume : Measure E) r x (w i) = eig i • w i) ∧
        LinearMap.toMatrix w w (approxFDeriv (volume : Measure E) r x).toLinearMap =
          Matrix.diagonal eig ∧
        (∀ lam : ℝ, Module.End.HasEigenvalue
          (approxFDeriv (volume : Measure E) r x).toLinearMap lam → 0 ≤ lam) :=
    ae_all_iff.mpr hpiece
  filter_upwards [hfixed_ae, hall_pieces, hG₀_ae] with x hfix hp hxG
  by_cases hxN : x ∈ N
  · obtain ⟨p, hxp⟩ := hN_cover x ⟨hxN, hxG⟩
    exact hp p hxp
  · exact hfix hxN

end Theorem627

end GradientFlows
