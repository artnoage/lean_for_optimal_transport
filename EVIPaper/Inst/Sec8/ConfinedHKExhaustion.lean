module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec7.ConfinedExhaustionBounds
public import EVIPaper.Inst.Sec7.ConfinedCompactHKFlow
public import EVIPaper.Inst.Sec7.ConfinedSHKTopology
public import EVIPaper.Found.E.ClosedBallAuxiliaryUpperCap
import Mathlib.Tactic

/-!
# Exhaustion of the confined HK flow by closed balls

For admissible negative powers and polynomial confinement, the intrinsic
flows on sufficiently large closed balls determine the unique ambient flow.
An eventual outward normal derivative supplies the needed ball estimates. Compactly supported finite-energy data have an
explicit rate in the ball radius. A positive potential gives the stationary
density and the contraction estimate to equilibrium.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec6
open scoped ENNReal NNReal

section Density
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **Density of `dom (confinedNegPowerEnergy m q V)` in `(HKMeasure X, HK)`.**
Proved by truncating any `μ : HKMeasure X` to `{x | |V x| ≤ n}`. -/
theorem dense_dom_confinedNegPowerEnergy_hk_exhaustion
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    Dense (dom (confinedNegPowerEnergy m q V)) :=
  dense_dom_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int

end Density

/-! ## Part 5: Theorem 3.1(1)–(4) via Reparametrized `EVIPaper.Sec6.Exhaustion` (`[on actual measures]`) -/

section GlobalHKExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **E6 Theorem 3.1(1)–(4): Global `HK` ball exhaustion `R → ∞` on `(HKMeasure E, HK)`.**
Let `m` be a Haar measure on a finite-dimensional real inner product space `E`, `(finrank ℝ E, q) ∈ QRange`,
`V ∈ C²(E)` with `ConeHessianLowerBound Set.univ V lam`, polynomial confinement
`a₀ * ‖x‖ ^ p - B₀ ≤ V x` with `a₀ > 0` and `p > (finrank ℝ E) * (1 - q) / q`, shift `C0` with
`∀ x, 0 < V x + C0`, and a family `F R` (`R ≥ Rmin`) of intrinsic compact-ball `EVI_lam` flows of
`confinedNegPowerEnergy` on `HKMeasure (Metric.closedBall 0 R)`.
Set `β := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ)) > 0`. Then:
1. **(Global flow, uniqueness, contraction, and locally uniform approximation)** There exists a global
   `IsEVIFlow (confinedNegPowerEnergy m q V) lam Set.univ S` on ALL of `HKMeasure E`, unique among
   all `IsEVISolution`s, `lam`-contractive, and approximated uniformly on `[0, T]` by
   `extendFlow HKMeasure.extend (F R) t ⟨μ₀.restrict (closedBall 0 R)⟩` as `R → ∞`;
2. **(Exact polynomial exhaustion rate `(3.5)`)** For every `R₀ : ℝ`, every `μ₀ ∈ dom` supported in
   `closedBall 0 R₀`, and every `T > 0`, there exist `C₂ ≥ 0` and `R₁ ≥ max R₀ 1` such that for all
   `R ≥ R₁` and `t ∈ Icc 0 T`,
   `dist (extendFlow HKMeasure.extend (F R) t μ₀) (S t μ₀) ≤ C₂ * R ^ (-(β / 6))`;
3. **(MM convergence and exact JKO steps)** `FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) lam S`
   holds (giving `O(τ^{1/4})` error and convergence), the finite-slope `O(τ^{1/2})` error holds, and
   exact JKO minimisers exist for every `μ₀ : HKMeasure E` and every `τ > 0` with `2 * C0 * τ < 1`;
4. **(Global equilibrium and `e^{-lam t}` contraction `(3.6)`)** Whenever `∀ x : E, 0 < V x`, there
   exists the unique global minimiser `μ_inf` with density `(q / V x) ^ (1 / (1 - q))` such that
   `S t μ_inf = μ_inf` and `dist (S t μ₀) μ_inf ≤ Real.exp (-lam * t) * dist μ₀ μ_inf` for ALL
   `μ₀ : HKMeasure E` and ALL `t ≥ 0` (exponential convergence when `lam > 0`). -/
theorem confinedNegPowerEnergy_global_hk_exhaustion
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (F : (R : ℝ) → ℝ → HKMeasure (Metric.closedBall (0 : E) R) →
      HKMeasure (Metric.closedBall (0 : E) R))
    (hF : ∀ R : ℝ, Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      IsEVIFlow (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)))
        lam Set.univ (F R)) :
    let φ := confinedNegPowerEnergy m q V
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    0 < β ∧
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow φ lam Set.univ S ∧
      (∀ μ₀ : HKMeasure E, ∀ u : ℝ → HKMeasure E, IsEVISolution φ lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ μ₀ ν₀ : HKMeasure E, ∀ t : ℝ, 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀) ∧
      (∀ μ₀ : HKMeasure E, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T,
          dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t
              ⟨μ₀.toFiniteMeasure.restrict (Metric.closedBall (0 : E) R)⟩) (S t μ₀) ≤ η) ∧
      (∀ R₀ : ℝ, ∀ μ₀ ∈ dom φ, (μ₀.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
        ∀ T : ℝ, 0 < T →
          ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
            ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
              dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t μ₀)
                (S t μ₀) ≤ C₂ * R ^ (-(β / 6))) ∧
      FiniteEnergyMMFlow φ lam S ∧
      (∀ {τ : ℝ}, 0 < τ → 2 * C0 * τ < 1 → ∀ μ₀ : HKMeasure E,
        ∃ μ : HKMeasure E, IsMMStep φ τ μ₀ μ ∧ μ ∈ dom φ) ∧
      ((∀ x : E, 0 < V x) →
        ∃ μ_inf : HKMeasure E,
          (μ_inf.toFiniteMeasure : Measure E) =
            m.withDensity (fun x ↦ ENNReal.ofReal ((q / V x) ^ (1 / (1 - q)))) ∧
          (∀ μ : HKMeasure E, φ μ_inf ≤ φ μ) ∧
          (∀ μ : HKMeasure E, φ μ = φ μ_inf → μ = μ_inf) ∧
          (∀ t : ℝ, 0 ≤ t → S t μ_inf = μ_inf) ∧
          (∀ μ₀ : HKMeasure E, ∀ t : ℝ, 0 ≤ t →
            dist (S t μ₀) μ_inf ≤ Real.exp (-lam * t) * dist μ₀ μ_inf)) := by
  intro φ β
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := q / (1 - q)
  obtain ⟨hd, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr_pos : 0 < r := div_pos hq0 h1q
  have hp_pos : 0 < p := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) * (1 - q) / q := by positivity
    exact hnn.trans_lt hp
  have hdr : (d : ℝ) < p * r := by
    dsimp only [r, d]
    have h1 : (Module.finrank ℝ E : ℝ) * (1 - q) < p * q := (div_lt_iff₀ hq0).mp hp
    rw [mul_div_assoc', lt_div_iff₀ h1q]
    linarith
  have hβ_pos : 0 < β := lt_min hp_pos (sub_pos.mpr hdr)
  have hβ_le_p : β ≤ p := min_le_left _ _
  have hβ_le_prd : β ≤ p * r - (d : ℝ) := min_le_right _ _
  have hV_cont : Continuous V := hV.continuous
  have hconf : Tendsto V (cocompact E) atTop := tendsto_cocompact_of_power_growth ha₀ hp_pos hgrow
  -- Automatic global integrability of `(V + C0)^{-q/(1-q)}`
  have hW_conf : Tendsto (fun x : E ↦ V x + C0) (cocompact E) atTop :=
    hconf.atTop_add tendsto_const_nhds
  obtain ⟨c_min, hcmin_pos, hW_lo⟩ :=
    exists_pos_lower_bound_of_tendsto_atTop (hV_cont.add continuous_const) hW_pos hW_conf
  have hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    integrable_power_weight_of_growth (B₀ := B₀ - C0) m hq0 hq1 hcmin_pos ha₀ hp
      (hV_cont.add continuous_const).aestronglyMeasurable (fun x ↦ hW_lo x)
      (fun x ↦ by linarith [hgrow x])
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV_cont hW_pos hW_int
  have hdense : Dense (dom φ) :=
    dense_dom_confinedNegPowerEnergy_hk_exhaustion m hq0 hq1 hV_cont hW_pos hW_int
  have hclos_univ : closure (dom φ) = Set.univ := hdense.closure_eq
  -- Exterior growth radius and polynomial tail decay constant
  obtain ⟨hf_int, C_tail, R_tail, hC_tail_nn, hR_tail_ge1, hR_tail_prop, htail_decay⟩ :=
    setIntegral_exterior_power_weight_le m hq0 hq1 ha₀ hp hV_cont.aestronglyMeasurable hgrow
  obtain ⟨R_grow, hR_grow_ge1, hR_grow_prop⟩ :=
    exists_exterior_growth_radius (C0 := C0) ha₀ hp_pos hgrow
  let R_V : ℝ := max R_tail R_grow
  have hR_V_ge1 : 1 ≤ R_V := hR_tail_ge1.trans (le_max_left _ _)
  let R_base : ℝ := max (max Rmin R_V) 1
  have hR_base_ge1 : 1 ≤ R_base := le_max_right _ _
  have hR_base_min : Rmin ≤ R_base := (le_max_left _ _).trans (le_max_left _ _)
  have hR_base_V : R_V ≤ R_base := (le_max_right _ _).trans (le_max_left _ _)
  -- Radius reparametrization `R_of u = (max u 0) ^ (1 / β)`
  let R_of : ℝ → ℝ := fun u ↦ (max u 0) ^ (1 / β)
  have hR_of_mono : Monotone R_of := fun u₁ u₂ hu ↦
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hu) (by positivity)
  have hR_of_pow : ∀ R : ℝ, 0 ≤ R → R_of (R ^ β) = R := fun R hR ↦ by
    dsimp only [R_of]
    rw [max_eq_left (Real.rpow_nonneg hR β), ← Real.rpow_mul hR,
      mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
  have hR_of_ge_one_pow_neg : ∀ u : ℝ, 1 ≤ u → R_of u ^ (-β) = 1 / u := fun u hu ↦ by
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    dsimp only [R_of]
    rw [max_eq_left hu_pos.le, ← Real.rpow_mul hu_pos.le,
      show (1 / β) * (-β) = (-1 : ℝ) by field_simp [hβ_pos.ne'],
      Real.rpow_neg_one, one_div]
  have hR_of_ge1 : ∀ u : ℝ, 1 ≤ u → 1 ≤ R_of u := fun u hu ↦ by
    dsimp only [R_of]
    rw [max_eq_left (zero_le_one.trans hu)]
    exact Real.one_le_rpow hu (by positivity)
  have hR_of_tendsto : Tendsto R_of atTop atTop := by
    rw [tendsto_atTop]
    intro M
    refine eventually_atTop.mpr ⟨(max M 0) ^ β, fun u hu ↦ ?_⟩
    calc
      M ≤ max M 0 := le_max_left _ _
      _ = R_of ((max M 0) ^ β) := (hR_of_pow (max M 0) (le_max_right _ _)).symm
      _ ≤ R_of u := hR_of_mono hu
  let u_min : ℝ := R_base ^ β
  have hu_min_ge1 : 1 ≤ u_min := Real.one_le_rpow hR_base_ge1 hβ_pos.le
  have hR_of_umin : ∀ u : ℝ, u_min ≤ u → R_base ≤ R_of u := fun u hu ↦ by
    calc
      R_base = R_of u_min := (hR_of_pow R_base (zero_le_one.trans hR_base_ge1)).symm
      _ ≤ R_of u := hR_of_mono hu
  -- Construct canonical `Exhaustion φ lam` in the reparametrized coordinate `u`
  let c_q : ℝ := (1 - q) * q ^ r
  have hc_q_nn : 0 ≤ c_q := by dsimp only [c_q]; positivity
  let Exh : Exhaustion φ lam := {
    XR := fun u ↦ {μ : HKMeasure E | (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ = 0}
    S := fun u ↦ extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u))) (F (R_of u))
    P := fun u μ ↦ ⟨μ.toFiniteMeasure.restrict (Metric.closedBall (0 : E) (R_of u))⟩
    tail := fun u μ ↦
      ((μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
        c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m
    Rmin := u_min
    δ := 1
    K := 1
    K_nonneg := zero_le_one
    neverBot := hbot
    closed := fun u ↦
      (FiniteMeasureOps.isClosed_concentrated Metric.isClosed_closedBall).preimage
        HKMeasure.continuous_toFiniteMeasure
    mono := fun u₁ u₂ hu μ hμ ↦
      measure_mono_null (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (hR_of_mono hu))) hμ
    flow := fun u hu ↦ by
      have hRu_min : Rmin ≤ R_of u := hR_base_min.trans (hR_of_umin u hu)
      let B : Set E := Metric.closedBall (0 : E) (R_of u)
      let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u)).completeSpace_coe
      let _ := sigmaFinite_subdomainReference
        (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u)).measurableSet m
      have hFlow_u := hF (R_of u) hRu_min
      dsimp only at hFlow_u
      have heq_φ : confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) =
          φ ∘ (HKMeasure.extend (s := B)) := by
        funext μ
        exact (confinedNegPowerEnergy_extend m Metric.isClosed_closedBall.measurableSet hq0 V μ).symm
      rw [heq_φ] at hFlow_u
      have htrans := isEVIFlow_extendFlow (HKMeasure.isometry_extend Metric.isClosed_closedBall.measurableSet)
        hFlow_u
      simpa only [image_univ, HKMeasure.range_extend Metric.isClosed_closedBall.measurableSet] using htrans
    P_mem := fun u _ μ ↦ by
      change ((μ.toFiniteMeasure : Measure E).restrict (Metric.closedBall (0 : E) (R_of u)))
        (Metric.closedBall (0 : E) (R_of u))ᶜ = 0
      rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl,
        compl_inter_self, measure_empty]
    tail_nonneg := fun u μ ↦
      add_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
          fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _))
    tail_tendsto := fun μ ↦ by
      have h1 : Tendsto (fun u : ℝ ↦
          ((μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal)
          atTop (𝓝 0) := by
        have ht := (tendsto_hkExhaustionTail (X := E) continuous_norm.measurable μ).comp hR_of_tendsto
        refine ht.congr fun u ↦ ?_
        have hset : hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u) = Metric.closedBall (0 : E) (R_of u) := by
          ext x
          simp [hkExhaustionSet, Metric.mem_closedBall, dist_zero_right]
        change (μ.toFiniteMeasure : Measure E).real (hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u))ᶜ = _
        rw [hset, Measure.real]
      have h2 : Tendsto (fun u : ℝ ↦
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m)
          atTop (𝓝 0) := by
        have hup : Tendsto (fun u : ℝ ↦ c_q * (C_tail * (R_of u) ^ (-(p * r - (d : ℝ))))) atTop (𝓝 0) := by
          have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hdr)).comp hR_of_tendsto
          have hmul := (hpow.const_mul C_tail).const_mul c_q
          simpa only [Function.comp_def, mul_zero] using hmul
        refine squeeze_zero' (Eventually.of_forall fun u ↦
          mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
            fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _)) ?_ hup
        filter_upwards [eventually_ge_atTop u_min] with u hu
        have hR_tail_le : R_tail ≤ R_of u :=
          (le_max_left _ _).trans (hR_base_V.trans (hR_of_umin u hu))
        exact mul_le_mul_of_nonneg_left (htail_decay (R_of u) hR_tail_le) hc_q_nn
      simpa only [add_zero] using h1.add h2
    trunc_dist := fun u _ μ ↦ by
      rw [one_pow, one_mul, dist_comm]
      have h1 : dist μ ⟨μ.toFiniteMeasure.restrict (Metric.closedBall (0 : E) (R_of u))⟩ ^ 2 ≤
          ((μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal :=
        hkDistance_restrict_sq_le μ Metric.isClosed_closedBall.measurableSet
      have h2 : 0 ≤ c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m :=
        mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
          fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _)
      linarith
    trunc_energy := fun u hu μ hμ ↦ by
      have hR_tail_le : R_tail ≤ R_of u :=
        (le_max_left _ _).trans (hR_base_V.trans (hR_of_umin u hu))
      have hV_ge1 : ∀ x ∈ (Metric.closedBall (0 : E) (R_of u))ᶜ, 1 ≤ V x := fun x hx ↦ by
        have hgt : R_of u < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact (hR_tail_prop x (hR_tail_le.trans hgt.le)).1
      have hV_pos_c : ∀ x ∈ (Metric.closedBall (0 : E) (R_of u))ᶜ, 0 < V x := fun x hx ↦
        zero_lt_one.trans_le (hV_ge1 x hx)
      have heq_on : Set.EqOn (fun x : E ↦ V x ^ (-r)) (fun x : E ↦ (max (V x) 1) ^ (-r))
          (Metric.closedBall (0 : E) (R_of u))ᶜ := fun x hx ↦ by
        dsimp only
        rw [max_eq_left (hV_ge1 x hx)]
      have hW_c_int : IntegrableOn (fun x : E ↦ V x ^ (-r)) (Metric.closedBall (0 : E) (R_of u))ᶜ m :=
        hf_int.integrableOn.congr_fun heq_on.symm Metric.isClosed_closedBall.measurableSet.compl
      have htrunc := (confinedNegPowerEnergy_restrict_le m hq0 hq1
        Metric.isClosed_closedBall.measurableSet hV_pos_c hW_c_int hμ).2
      have hint_eq : ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, V x ^ (-r) ∂m =
          ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m :=
        setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl heq_on
      rw [hint_eq] at htrunc
      refine htrunc.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))
      rw [one_mul]
      dsimp only [c_q, r]
      linarith [ENNReal.toReal_nonneg (a := (μ.toFiniteMeasure : Measure E)
        (Metric.closedBall (0 : E) (R_of u))ᶜ)]
    tight := by
      intro u₀ hu₀ μ₀ hμ₀ T hT
      let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
      let M_T : ℝ := Real.exp (max (2 * C0 - lam) 0 * T) * ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T)
      let E_W : ℝ := max (2 * ((φ μ₀).toReal + max C0 0 * M_T + K0)) 0
      let C₁ : ℝ := E_W / (a₀ / 2) + c_q * C_tail
      let D : ℝ := |(φ μ₀).toReal| + max C0 0 * M_T + K0
      have hK0_nn : 0 ≤ K0 := by
        dsimp only [K0]
        exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
      have hMT_nn : 0 ≤ M_T := mul_nonneg (Real.exp_pos _).le
        (add_nonneg μ₀.toFiniteMeasure.mass.coe_nonneg (by positivity))
      have hC₁_nn : 0 ≤ C₁ := by
        dsimp only [C₁, E_W]
        exact add_nonneg (div_nonneg (le_max_right _ _) (by positivity))
          (mul_nonneg hc_q_nn hC_tail_nn)
      have hD_nn : 0 ≤ D := by
        dsimp only [D]
        exact add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (le_max_right _ _) hMT_nn)) hK0_nn
      have hflow_u : ∀ u' : ℝ, u₀ ≤ u' →
          IsEVIFlow (restrictTo φ {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0})
            lam {μ : HKMeasure E |
              (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0}
            (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u'))) (F (R_of u'))) := by
        intro u' hu'
        have hRu'_min : Rmin ≤ R_of u' := hR_base_min.trans (hR_of_umin u' (hu₀.trans hu'))
        let B : Set E := Metric.closedBall (0 : E) (R_of u')
        let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u')).completeSpace_coe
        let _ := sigmaFinite_subdomainReference
          (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u')).measurableSet m
        have hFlow_u' := hF (R_of u') hRu'_min
        dsimp only at hFlow_u'
        have heq_φ : confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) =
            φ ∘ (HKMeasure.extend (s := B)) := by
          funext μ
          exact (confinedNegPowerEnergy_extend m Metric.isClosed_closedBall.measurableSet hq0 V μ).symm
        rw [heq_φ] at hFlow_u'
        have htrans := isEVIFlow_extendFlow (HKMeasure.isometry_extend Metric.isClosed_closedBall.measurableSet)
          hFlow_u'
        simpa only [image_univ, HKMeasure.range_extend Metric.isClosed_closedBall.measurableSet] using htrans
      refine ⟨C₁, D, u₀, hC₁_nn, hD_nn, le_rfl, hu_min_ge1.trans hu₀, ?_, ?_⟩
      · intro u u' hu hu' t ht
        have hu'_ge : u₀ ≤ u' := hu.trans hu'
        have hA'_closed : IsClosed {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} :=
          (FiniteMeasureOps.isClosed_concentrated Metric.isClosed_closedBall).preimage
            HKMeasure.continuous_toFiniteMeasure
        have h0A' : (⟨0⟩ : HKMeasure E) ∈ {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} := by
          change (0 : Measure E) _ = 0
          simp
        have hμ₀_in' : μ₀ ∈ {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} ∩ dom φ :=
          ⟨measure_mono_null (compl_subset_compl.mpr
            (Metric.closedBall_subset_closedBall (hR_of_mono hu'_ge))) hμ₀.1, hμ₀.2⟩
        obtain ⟨_, _, _, hW_bd⟩ := confinedNegPowerEnergy_restrictedFlow_gronwall_bounds
          m hq0 hq1 hV_cont hW_pos hW_int hA'_closed h0A' (hflow_u u' hu'_ge) hμ₀_in' hT.le ht
        let ν_t : HKMeasure E :=
          extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u'))) (F (R_of u')) t μ₀
        have hdom_t : ν_t ∈ dom φ :=
          (restrictedFlow_mem (hflow_u u' hu'_ge) hμ₀_in'.1 hμ₀_in'.2 ht.1).2
        have hVt_int : Integrable V (ν_t.toFiniteMeasure : Measure E) :=
          (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int ν_t).mp hdom_t
        have hWt_int : Integrable (fun x : E ↦ V x + C0) (ν_t.toFiniteMeasure : Measure E) :=
          hVt_int.add (integrable_const C0)
        have hu_ge1 : 1 ≤ u := (hu_min_ge1.trans hu₀).trans hu
        have hRu_ge1 : 1 ≤ R_of u := hR_of_ge1 u hu_ge1
        have hRu_pos : 0 < R_of u := zero_lt_one.trans_le hRu_ge1
        have hRu_V : R_V ≤ R_of u := hR_base_V.trans (hR_of_umin u (hu₀.trans hu))
        have hRu_tail : R_tail ≤ R_of u := (le_max_left _ _).trans hRu_V
        have hRu_grow : R_grow ≤ R_of u := (le_max_right _ _).trans hRu_V
        -- Markov bound on the measure tail
        have hmarkov : ((a₀ / 2) * (R_of u) ^ p) *
            ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤ E_W := by
          have hconst : ((a₀ / 2) * (R_of u) ^ p) *
              ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal =
              ∫ _ in (Metric.closedBall (0 : E) (R_of u))ᶜ, ((a₀ / 2) * (R_of u) ^ p)
                ∂(ν_t.toFiniteMeasure : Measure E) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
            rfl
          rw [hconst]
          calc
            ∫ _ in (Metric.closedBall (0 : E) (R_of u))ᶜ, ((a₀ / 2) * (R_of u) ^ p)
                ∂(ν_t.toFiniteMeasure : Measure E)
                ≤ ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (V x + C0)
                    ∂(ν_t.toFiniteMeasure : Measure E) := by
                  refine setIntegral_mono_on (integrable_const _).integrableOn hWt_int.integrableOn
                    Metric.isClosed_closedBall.measurableSet.compl fun x hx ↦ ?_
                  have hgt : R_of u < ‖x‖ := by
                    simpa [Metric.mem_closedBall, dist_zero_right] using hx
                  calc
                    (a₀ / 2) * (R_of u) ^ p ≤ (a₀ / 2) * ‖x‖ ^ p :=
                      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRu_pos.le hgt.le hp_pos.le) (by positivity)
                    _ ≤ V x + C0 := (hR_grow_prop x (hRu_grow.trans hgt.le)).2.2
            _ ≤ ∫ x, (V x + C0) ∂(ν_t.toFiniteMeasure : Measure E) :=
                  setIntegral_le_integral hWt_int (Eventually.of_forall fun x ↦ (hW_pos x).le)
            _ ≤ E_W := (by linarith : ∫ x, (V x + C0) ∂(ν_t.toFiniteMeasure : Measure E) ≤
                  2 * ((φ μ₀).toReal + max C0 0 * M_T + K0)).trans (le_max_left _ _)
        have hterm1 :
            ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
              (E_W / (a₀ / 2)) / u := by
          have hcoeff_pos : 0 < (a₀ / 2) * (R_of u) ^ p := by positivity
          have h1 : ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
              E_W / ((a₀ / 2) * (R_of u) ^ p) := by
            rw [le_div_iff₀ hcoeff_pos, mul_comm]
            exact hmarkov
          have h2 : E_W / ((a₀ / 2) * (R_of u) ^ p) = (E_W / (a₀ / 2)) * (R_of u) ^ (-p) := by
            rw [Real.rpow_neg hRu_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
          have h3 : (R_of u) ^ (-p) ≤ 1 / u := by
            calc
              (R_of u) ^ (-p) ≤ (R_of u) ^ (-β) :=
                Real.rpow_le_rpow_of_exponent_le hRu_ge1 (neg_le_neg hβ_le_p)
              _ = 1 / u := hR_of_ge_one_pow_neg u hu_ge1
          rw [h2] at h1
          have hEW_nn : 0 ≤ E_W / (a₀ / 2) := div_nonneg (le_max_right _ _) (by positivity)
          calc
            ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal
                ≤ (E_W / (a₀ / 2)) * (R_of u) ^ (-p) := h1
            _ ≤ (E_W / (a₀ / 2)) * (1 / u) := mul_le_mul_of_nonneg_left h3 hEW_nn
            _ = (E_W / (a₀ / 2)) / u := by ring
        have hterm2 :
            c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m ≤
              (c_q * C_tail) / u := by
          have h1 := mul_le_mul_of_nonneg_left (htail_decay (R_of u) hRu_tail) hc_q_nn
          have h2 : (R_of u) ^ (-(p * r - (d : ℝ))) ≤ 1 / u := by
            calc
              (R_of u) ^ (-(p * r - (d : ℝ))) ≤ (R_of u) ^ (-β) :=
                Real.rpow_le_rpow_of_exponent_le hRu_ge1 (neg_le_neg hβ_le_prd)
              _ = 1 / u := hR_of_ge_one_pow_neg u hu_ge1
          calc
            c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m
                ≤ c_q * (C_tail * (R_of u) ^ (-(p * r - (d : ℝ)))) := h1
            _ = (c_q * C_tail) * (R_of u) ^ (-(p * r - (d : ℝ))) := by ring
            _ ≤ (c_q * C_tail) * (1 / u) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_q_nn hC_tail_nn)
            _ = (c_q * C_tail) / u := by ring
        change ((ν_t.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
            c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m ≤ C₁ / u
        dsimp only [C₁]
        rw [add_div]
        linarith
      · intro u' hu' t ht
        have hA'_closed : IsClosed {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} :=
          (FiniteMeasureOps.isClosed_concentrated Metric.isClosed_closedBall).preimage
            HKMeasure.continuous_toFiniteMeasure
        have h0A' : (⟨0⟩ : HKMeasure E) ∈ {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} := by
          change (0 : Measure E) _ = 0
          simp
        have hμ₀_in' : μ₀ ∈ {μ : HKMeasure E |
            (μ.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u'))ᶜ = 0} ∩ dom φ :=
          ⟨measure_mono_null (compl_subset_compl.mpr
            (Metric.closedBall_subset_closedBall (hR_of_mono hu'))) hμ₀.1, hμ₀.2⟩
        obtain ⟨_, _, hlow, _⟩ := confinedNegPowerEnergy_restrictedFlow_gronwall_bounds
          m hq0 hq1 hV_cont hW_pos hW_int hA'_closed h0A' (hflow_u u' hu') hμ₀_in' hT.le ht
        dsimp only [D]
        linarith [le_abs_self (φ μ₀).toReal]
  }
  -- Invoke canonical `Exhaustion.main`
  obtain ⟨S, hS_clos, huniq_clos, hcontr_clos, hconv_u, hrate_u⟩ := Exh.main hlsc
  rw [hclos_univ] at hS_clos
  -- Translate convergence and rate back from `u` to physical radius `R`
  have hS_congr : ∀ {R₁ R₂ : ℝ}, R₁ = R₂ →
      extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R₁)) (F R₁) =
        extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R₂)) (F R₂) := by
    rintro _ _ rfl
    rfl
  have hconv_R : ∀ μ₀ : HKMeasure E, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
      ∀ t ∈ Icc (0 : ℝ) T,
        dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t
            ⟨μ₀.toFiniteMeasure.restrict (Metric.closedBall (0 : E) R)⟩) (S t μ₀) ≤ η := by
    intro μ₀ T hT η hη
    obtain ⟨us, hus⟩ := hconv_u μ₀ (by rw [hclos_univ]; exact mem_univ μ₀) T hT η hη
    refine ⟨max (R_of us) 1, fun R hR t ht ↦ ?_⟩
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    have hu_ge : us ≤ R ^ β := by
      rcases le_total us 0 with hus0 | hus0
      · exact hus0.trans (Real.rpow_nonneg hR0 β)
      · have h1 : us ^ (1 / β) ≤ R := by
          have := (le_max_left (R_of us) 1).trans hR
          dsimp only [R_of] at this
          rwa [max_eq_left hus0] at this
        calc
          us = (us ^ (1 / β)) ^ β := by
                rw [← Real.rpow_mul hus0, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
          _ ≤ R ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hus0 _) h1 hβ_pos.le
    have h1 := hus (R ^ β) hu_ge t ht
    have hReq : R_of (R ^ β) = R := hR_of_pow R hR0
    change dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) (R_of (R ^ β))))
      (F (R_of (R ^ β))) t ⟨μ₀.toFiniteMeasure.restrict (Metric.closedBall (0 : E) (R_of (R ^ β)))⟩)
      (S t μ₀) ≤ η at h1
    rw [hS_congr hReq, hReq] at h1
    exact h1
  have hrate_R : ∀ R₀ : ℝ, ∀ μ₀ ∈ dom φ,
      (μ₀.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
      ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
          ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
            dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t μ₀)
              (S t μ₀) ≤ C₂ * R ^ (-(β / 6)) := by
    intro R₀ μ₀ hμ₀ hsupp T hT
    let R₀' : ℝ := max R₀ R_base
    have hR₀'_base : R_base ≤ R₀' := le_max_right _ _
    have hR₀'_ge1 : 1 ≤ R₀' := hR_base_ge1.trans hR₀'_base
    let u₀ : ℝ := R₀' ^ β
    have hu₀_ge : Exh.Rmin ≤ u₀ :=
      Real.rpow_le_rpow (zero_le_one.trans hR_base_ge1) hR₀'_base hβ_pos.le
    have hR_of_u₀ : R_of u₀ = R₀' := hR_of_pow R₀' (zero_le_one.trans hR₀'_ge1)
    have hμ₀_in : μ₀ ∈ Exh.XR u₀ ∩ dom φ := by
      refine ⟨?_, hμ₀⟩
      change (μ₀.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u₀))ᶜ = 0
      rw [hR_of_u₀]
      exact measure_mono_null (compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (le_max_left R₀ R_base))) hsupp
    obtain ⟨C₂, u₁, hC₂_nn, hu₀_u₁, hu₁_ge1, hrate_u₁⟩ := hrate_u u₀ hu₀_ge μ₀ hμ₀_in T hT
    let R₁ : ℝ := R_of u₁
    have hR₁_ge_R₀' : R₀' ≤ R₁ := by
      rw [← hR_of_u₀]
      exact hR_of_mono hu₀_u₁
    refine ⟨C₂, R₁, hC₂_nn, (le_max_left R₀ R_base).trans hR₁_ge_R₀', hR₀'_ge1.trans hR₁_ge_R₀', ?_⟩
    intro R hR t ht
    have hR_ge1 : 1 ≤ R := (hR₀'_ge1.trans hR₁_ge_R₀').trans hR
    have hR_nn : 0 ≤ R := zero_le_one.trans hR_ge1
    have hu_ge : u₁ ≤ R ^ β := by
      have hu₁_nn : 0 ≤ u₁ := zero_le_one.trans hu₁_ge1
      calc
        u₁ = (u₁ ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul hu₁_nn, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        _ = R₁ ^ β := by
              dsimp only [R₁, R_of]
              rw [max_eq_left hu₁_nn]
        _ ≤ R ^ β := Real.rpow_le_rpow (zero_le_one.trans (hR₀'_ge1.trans hR₁_ge_R₀')) hR hβ_pos.le
    have h1 := hrate_u₁ (R ^ β) hu_ge t ht
    have hReq : R_of (R ^ β) = R := hR_of_pow R hR_nn
    have hexp : (R ^ β) ^ (-(1 / 6) : ℝ) = R ^ (-(β / 6)) := by
      rw [← Real.rpow_mul hR_nn]
      congr 1
      ring
    change dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) (R_of (R ^ β))))
      (F (R_of (R ^ β))) t μ₀) (S t μ₀) ≤ C₂ * (R ^ β) ^ (-(1 / 6) : ℝ) at h1
    rw [hS_congr hReq, hexp] at h1
    exact h1
  -- Theorem 3.1(3): `FiniteEnergyMMFlow` and exact JKO attainment
  let _ : Sec2.GeodesicSpace (HKMeasure E) := hk_geodesicSpace_normed
  have hstrong : StronglyGeodesicallyConvex φ lam :=
    confinedNegPowerEnergy_stronglyGeodesicallyConvex m hr hV hH hW_pos hW_int
  have hweak : WeaklyGeodesicallyConvex φ lam := prelim_rem_convexity_i_strong_weak hstrong
  have hFE : FiniteEnergyMMFlow φ lam S := finiteEnergyMMFlow_of_flow hbot hlsc hweak hS_clos
  -- Theorem 3.1(4): global equilibrium and `e^{-lam t}` contraction when `∀ x, 0 < V x`
  have heq_part : (∀ x : E, 0 < V x) →
      ∃ μ_inf : HKMeasure E,
        (μ_inf.toFiniteMeasure : Measure E) =
          m.withDensity (fun x ↦ ENNReal.ofReal ((q / V x) ^ (1 / (1 - q)))) ∧
        (∀ μ : HKMeasure E, φ μ_inf ≤ φ μ) ∧
        (∀ μ : HKMeasure E, φ μ = φ μ_inf → μ = μ_inf) ∧
        (∀ t : ℝ, 0 ≤ t → S t μ_inf = μ_inf) ∧
        (∀ μ₀ : HKMeasure E, ∀ t : ℝ, 0 ≤ t →
          dist (S t μ₀) μ_inf ≤ Real.exp (-lam * t) * dist μ₀ μ_inf) := by
    intro hV_pos
    obtain ⟨v_min, hv_pos, hV_ge⟩ :=
      exists_pos_lower_bound_of_tendsto_atTop hV_cont hV_pos hconf
    have hV_pow_int : Integrable (fun x : E ↦ V x ^ (-(q / (1 - q)))) m :=
      integrable_power_weight_of_growth m hq0 hq1 hv_pos ha₀ hp hV_cont.aestronglyMeasurable
        hV_ge hgrow
    obtain ⟨μ_inf, hμ_eq, hμ_val, hmin, huniq_min⟩ :=
      confinedNegPowerEnergy_unique_global_minimiser m hq0 hq1 hv_pos hV_cont.measurable
        hV_ge hV_pow_int
    have hμ_dom : μ_inf ∈ dom φ := by
      change confinedNegPowerEnergy m q V μ_inf < ⊤
      rw [hμ_val]
      exact EReal.coe_lt_top _
    obtain ⟨_, hconst_sol, hconst_start⟩ :=
      isEVISolution_const_of_minimiser hbot hweak hμ_dom hmin
    have hstat : ∀ t : ℝ, 0 ≤ t → S t μ_inf = μ_inf := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | ht0
      · exact hS_clos.map_zero μ_inf (mem_univ μ_inf)
      · exact (huniq_clos μ_inf (by rw [hclos_univ]; exact mem_univ μ_inf)
          (fun _ ↦ μ_inf) hconst_sol hconst_start t ht0).symm
    refine ⟨μ_inf, hμ_eq, hmin, huniq_min, hstat, fun μ₀ t ht ↦ ?_⟩
    calc
      dist (S t μ₀) μ_inf = dist (S t μ₀) (S t μ_inf) := by rw [hstat t ht]
      _ ≤ Real.exp (-lam * t) * dist μ₀ μ_inf :=
        hcontr_clos μ₀ (by rw [hclos_univ]; exact mem_univ μ₀)
          μ_inf (by rw [hclos_univ]; exact mem_univ μ_inf) t ht
  refine ⟨hβ_pos, S, hS_clos,
    fun μ₀ u hu hst t ht ↦ huniq_clos μ₀ (by rw [hclos_univ]; exact mem_univ μ₀) u hu hst t ht,
    fun μ₀ ν₀ t ht ↦ hcontr_clos μ₀ (by rw [hclos_univ]; exact mem_univ μ₀)
      ν₀ (by rw [hclos_univ]; exact mem_univ ν₀) t ht,
    hconv_R, hrate_R, hFE,
    fun hτ hsmall μ₀ ↦ confinedNegPowerEnergy_exists_mmStep m hq0 hq1 hV_cont hW_pos hW_int
      hconf hτ hsmall μ₀,
    heq_part⟩

/-- `[on actual measures]` **Concrete E6 Theorem 3.1(1)–(4) for `V(x) = α + β_V * (1 + ‖x‖²)^{p/2}`.**
Covers ALL admissible `(finrank ℝ E, q) ∈ QRange` (including BOTH critical endpoints `(d = 1, q = 1/3)`
and `(d = 2, q = 1/2)`), every `α : ℝ`, `β_V > 0`, and `p > (finrank ℝ E) * (1 - q) / q`, with
curvature `lam = 2 * α`, polynomial exhaustion rate `R ^ (-(β / 6))` (`β = min p (p * q / (1 - q) - d)`),
`FiniteEnergyMMFlow`, exact JKO minimisers for `2 * (-(α + β_V)) * τ < 1`, and the equilibrium estimate
`dist (S t μ₀) μ_∞ ≤ exp (-(2 * α) * t) * dist μ₀ μ_∞` whenever `0 < α + β_V` (exponential decay
when `0 < α`). -/
theorem confinedNegPowerEnergy_smoothPower_global_hk_exhaustion
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β_V p Rmin : ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hβV : 0 < β_V) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (F : (R : ℝ) → ℝ → HKMeasure (Metric.closedBall (0 : E) R) →
      HKMeasure (Metric.closedBall (0 : E) R))
    (hF : ∀ R : ℝ, Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      let V : E → ℝ := fun x ↦ α + β_V * (1 + ‖x‖ ^ 2) ^ (p / 2)
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      IsEVIFlow (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)))
        (2 * α) Set.univ (F R)) :
    let V : E → ℝ := fun x ↦ α + β_V * (1 + ‖x‖ ^ 2) ^ (p / 2)
    let φ := confinedNegPowerEnergy m q V
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    0 < β ∧
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow φ (2 * α) Set.univ S ∧
      (∀ μ₀ : HKMeasure E, ∀ u : ℝ → HKMeasure E, IsEVISolution φ (2 * α) u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ μ₀ ν₀ : HKMeasure E, ∀ t : ℝ, 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-(2 * α) * t) * dist μ₀ ν₀) ∧
      (∀ μ₀ : HKMeasure E, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T,
          dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t
              ⟨μ₀.toFiniteMeasure.restrict (Metric.closedBall (0 : E) R)⟩) (S t μ₀) ≤ η) ∧
      (∀ R₀ : ℝ, ∀ μ₀ ∈ dom φ, (μ₀.toFiniteMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
        ∀ T : ℝ, 0 < T →
          ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
            ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
              dist (extendFlow (HKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t μ₀)
                (S t μ₀) ≤ C₂ * R ^ (-(β / 6))) ∧
      FiniteEnergyMMFlow φ (2 * α) S ∧
      (∀ {τ : ℝ}, 0 < τ → 2 * (-(α + β_V)) * τ < 1 → ∀ μ₀ : HKMeasure E,
        ∃ μ : HKMeasure E, IsMMStep φ τ μ₀ μ ∧ μ ∈ dom φ) ∧
      (0 < α + β_V →
        ∃ μ_inf : HKMeasure E,
          (μ_inf.toFiniteMeasure : Measure E) =
            m.withDensity (fun x ↦ ENNReal.ofReal ((q / V x) ^ (1 / (1 - q)))) ∧
          (∀ μ : HKMeasure E, φ μ_inf ≤ φ μ) ∧
          (∀ μ : HKMeasure E, φ μ = φ μ_inf → μ = μ_inf) ∧
          (∀ t : ℝ, 0 ≤ t → S t μ_inf = μ_inf) ∧
          (∀ μ₀ : HKMeasure E, ∀ t : ℝ, 0 ≤ t →
            dist (S t μ₀) μ_inf ≤ Real.exp (-(2 * α) * t) * dist μ₀ μ_inf)) := by
  intro V φ β
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβV.le
  have hgrow : ∀ x : E, β_V * ‖x‖ ^ p - (-α) ≤ V x := fun x ↦ by
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      calc
        ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
          congr 1; ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    dsimp only [V]
    nlinarith
  have hW_pos : ∀ x : E, 0 < V x + (1 - (α + β_V)) := fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    dsimp only [V]
    nlinarith
  obtain ⟨hβ_pos, S, hS, huniq, hcontr, hconv, hrate, hFE, _, heq⟩ :=
    confinedNegPowerEnergy_global_hk_exhaustion m hr hV_c2 hV_H hβV hp hgrow hW_pos F hF
  refine ⟨hβ_pos, S, hS, huniq, hcontr, hconv, hrate, hFE,
    fun hτ hsmall μ₀ ↦ confinedNegPowerEnergy_smoothPower_exists_mmStep m hq0 hq1 hβV hp hτ hsmall μ₀,
    fun hpos ↦ heq fun x ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
  nlinarith

/-- Density horizons on all sufficiently large balls give the ambient EVI flow.
Both the density class and the step cutoff may depend on the ball. -/
theorem confinedNegPowerEnergy_global_flow_of_eventual_density_horizons
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1-q)/q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) (hW : ∀ x, 0 < V x + C0)
    (hD : ∀ (R : ℝ), Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let mB : Measure B := m.comap Subtype.val
      let φB := confinedNegPowerEnergy mB q (V ∘ Subtype.val)
      ∀ j₀ : ℕ, ∀ μ₀ : HKMeasure B, recoveryDensityClass mB j₀ μ₀ → ∀ T : ℝ, 0 < T →
        ∃ j τs, Horizon φB (ell lam) {z | recoveryDensityClass mB j z} μ₀ T τs) :
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow (confinedNegPowerEnergy m q V) lam Set.univ S ∧
      FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) lam S := by
  classical
  let Ball (R : ℝ) := Metric.closedBall (0 : E) R
  let Local (R : ℝ) (F : ℝ → HKMeasure (Ball R) → HKMeasure (Ball R)) : Prop :=
    letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
    IsEVIFlow (confinedNegPowerEnergy (m.comap (Subtype.val : Ball R → E)) q (V ∘ Subtype.val))
      lam Set.univ F
  let Rbase := max 1 Rmin
  have ball (R : ℝ) (hR : Rbase ≤ R) : ∃ F, Local R F := by
    obtain ⟨⟨F, hF, _⟩, _⟩ := confinedNegPowerEnergy_closedBall_hk_flow m (0 : E)
      (zero_lt_one.trans_le ((le_max_left 1 Rmin).trans hR)) isOpen_univ (subset_univ _) hr hV.contDiffOn
      (fun x _ ↦ hH x (mem_univ x)) (hD R ((le_max_right 1 Rmin).trans hR))
    exact ⟨F, hF⟩
  let F (R : ℝ) : ℝ → HKMeasure (Ball R) → HKMeasure (Ball R) :=
    if h : Rbase ≤ R then Classical.choose (ball R h) else fun _ ↦ id
  have hF (R : ℝ) (hR : Rbase ≤ R) : Local R (F R) := by
    simpa only [F, dite_eq_left hR] using Classical.choose_spec (ball R hR)
  obtain ⟨_, S, hs, _, _, _, _, hmm, _⟩ :=
    confinedNegPowerEnergy_global_hk_exhaustion m hr hV hH ha₀ hp hgrow hW F hF
  exact ⟨S, hs, hmm⟩

/-- Density horizons on every ball of radius at least one give the ambient
EVI flow without specifying a compatible family of local semigroups.
The step estimates on each ball may depend on its radius. -/
theorem confinedNegPowerEnergy_global_flow_of_density_horizons
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1-q)/q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) (hW : ∀ x, 0 < V x + C0)
    (hD : ∀ (R : ℝ), 1 ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let mB : Measure B := m.comap Subtype.val
      let φB := confinedNegPowerEnergy mB q (V ∘ Subtype.val)
      ∀ j₀ : ℕ, ∀ μ₀ : HKMeasure B, recoveryDensityClass mB j₀ μ₀ → ∀ T : ℝ, 0 < T →
        ∃ j τs, Horizon φB (ell lam) {z | recoveryDensityClass mB j z} μ₀ T τs) :
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow (confinedNegPowerEnergy m q V) lam Set.univ S ∧
      FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) lam S := by
  exact confinedNegPowerEnergy_global_flow_of_eventual_density_horizons
    (Rmin := 1) m hr hV hH ha₀ hp hgrow hW hD

/-- Radius-dependent upper density estimates suffice for the ambient flow
under the same confinement and curvature assumptions as the exhaustion theorem. -/
theorem confinedNegPowerEnergy_global_flow_of_upperCaps
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1-q)/q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) (hW : ∀ x, 0 < V x + C0)
    (hcap : ∀ (R : ℝ), Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let mB : Measure B := m.comap Subtype.val
      let φB := confinedNegPowerEnergy mB q (V ∘ Subtype.val)
      ∀ j₀ : ℕ, HKStepUpperCap mB φB ((j₀ : ℝ) + 2)) :
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow (confinedNegPowerEnergy m q V) lam Set.univ S ∧
      FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) lam S := by
  apply confinedNegPowerEnergy_global_flow_of_eventual_density_horizons (Rmin := Rmin) m hr hV hH ha₀ hp hgrow hW
  intro R hR B
  let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  intro mB φB j₀ μ₀ hμ₀ T hT
  have hfin : IsFiniteMeasure mB := finiteMeasure_comap_compact m (isCompact_closedBall (0 : E) R)
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  obtain ⟨j, τstar, hor⟩ := confinedNegPowerEnergy_compact_density_horizon_of_upperCap
    mB hq0 hq1 (hV.continuous.comp continuous_subtype_val) (ell_nonneg lam) hT j₀ (hcap R hR j₀)
  exact ⟨j, τstar, hor μ₀ hμ₀⟩

end GlobalHKExhaustion

section OutwardAmbientHK

open EVIPaper.LogEntropyTransport
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Unconditional ambient `HK` `EVI` flow and `FiniteEnergyMMFlow` on
`HKMeasure E`** under `QRange (finrank ℝ E) q`, `ContDiff ℝ 2 V`,
`ConeHessianLowerBound Set.univ V lam`, power growth `a₀ ‖x‖^p - B₀ ≤ V x` (`0 < a₀`,
`d (1 - q) / q < p`), global shifted positivity `∀ x, 0 < V x + C0`, and eventual outward
boundary normal `∀ R ≥ Rmin, 0 < R → ∀ y ∈ Metric.sphere 0 R, 0 ≤ fderiv ℝ V y y`. -/
theorem confinedNegPowerEnergy_global_hk_flow_unconditional
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) (hW : ∀ x, 0 < V x + C0)
    (hV_out : ∀ R : ℝ, Rmin ≤ R → 0 < R →
      ∀ y ∈ Metric.sphere (0 : E) R, 0 ≤ fderiv ℝ V y y) :
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow (confinedNegPowerEnergy m q V) lam Set.univ S ∧
      FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) lam S := by
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  refine confinedNegPowerEnergy_global_flow_of_upperCaps (Rmin := max Rmin 1)
    m hr hV hH ha₀ hp hgrow hW fun R hR j₀ ↦ ?_
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right Rmin 1).trans hR)
  have hR_min : Rmin ≤ R := (le_max_left Rmin 1).trans hR
  exact confinedNegPowerEnergy_closedBall_hkStepUpperCap m (0 : E) hR_pos isOpen_univ (subset_univ _)
    hq0 hq1 (by positivity) hV.contDiffOn fun y hy ↦ by
      simpa only [sub_zero] using hV_out R hR_min hR_pos y hy

/-- `[on actual measures]` **Unconditional ambient `HK` `EVI_{2α}` flow and `FiniteEnergyMMFlow`
on `HKMeasure E` for `V(x) = α + β (1 + ‖x‖²)^{p/2}`** (`QRange`, `0 < β`, `d(1-q)/q < p`). -/
theorem confinedNegPowerEnergy_smoothPower_global_hk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q)
    (hβ : 0 < β) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    ∃ S : ℝ → HKMeasure E → HKMeasure E,
      IsEVIFlow (confinedNegPowerEnergy m q V) (2 * α) Set.univ S ∧
      FiniteEnergyMMFlow (confinedNegPowerEnergy m q V) (2 * α) S := by
  intro V
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβ.le
  have hgrow : ∀ x : E, β * ‖x‖ ^ p - (-α) ≤ V x := fun x ↦ by
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      calc ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
            rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    dsimp only [V]; nlinarith
  have hW_pos : ∀ x : E, 0 < V x + (1 - (α + β)) := fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    dsimp only [V]; nlinarith
  exact confinedNegPowerEnergy_global_hk_flow_unconditional (Rmin := 1)
    m hr hV_c2 hV_H hβ hp hgrow hW_pos fun _ _ _ y _ ↦
      smoothPowerPotential_outward_normal hβ.le hp_pos.le y

end OutwardAmbientHK

end EVIPaper.E6
