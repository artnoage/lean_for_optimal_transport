module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETRelaxedCosine
public import EVIPaper.Found.E.WeakDuality
import Mathlib.Tactic

/-!
# Sufficiency of the LET density optimality conditions

codex, 2026-11-22. For an ordinary plan, the contact equation for its
Radon–Nikodym densities identifies its full extended objective with the
finite relaxed cone cost of its inverse lift. A factor bound on a conull
rectangle then proves optimality as in LMS23 Theorem 2.14.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The density contact equation places the active lift at unit matched weight
and its transported pairs at distance strictly below a right angle. -/
theorem ae_inversePair_matched_and_short_of_rnDeriv_contact (γ : OrdinaryPlan μ ν)
    (hcontact : ∀ᵐ z ∂γ.1.toMeasure, γ.1.toMeasure.fst.rnDeriv μ z.1 *
      γ.1.toMeasure.snd.rnDeriv ν z.2 =
        ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2)) :
    ∀ᵐ z ∂γ.1.toMeasure, let p := inversePair μ ν γ.1 z
      matchedWeight (radius p.1) (radius p.2) z = 1 ∧ dist z.1 z.2 < Real.pi / 2 := by
  let η := γ.1.toMeasure
  have h₀ : ∀ᵐ x ∂η.fst, (η.fst.rnDeriv μ x).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.1)
  have h₁ : ∀ᵐ y ∂η.snd, (η.snd.rnDeriv ν y).toReal ≠ 0 :=
    ae_iff.mpr (measure_compl_activeSet γ.2.2)
  filter_upwards [hcontact, ae_of_ae_map measurable_fst.aemeasurable h₀,
    ae_of_ae_map measurable_snd.aemeasurable h₁] with z hxy hx hy
  let c := Real.cos (min (dist z.1 z.2) (Real.pi / 2))
  have hc : (η.fst.rnDeriv μ z.1).toReal * (η.snd.rnDeriv ν z.2).toReal = c ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using
      congrArg ENNReal.toReal hxy
  have hd : dist z.1 z.2 < Real.pi / 2 := by
    by_contra! hd
    have hpos : 0 < c ^ 2 := hc ▸ mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg hx.symm)
      (lt_of_le_of_ne ENNReal.toReal_nonneg hy.symm)
    simp [c, min_eq_right hd] at hpos
  have hcpos : 0 < c := by
    rw [show c = Real.cos (dist z.1 z.2) by simp [c, min_eq_left hd.le]]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [dist_nonneg (x := z.1) (y := z.2), Real.pi_pos], hd⟩
  refine ⟨?_, hd⟩
  change √(inverseWeight η.fst μ z.1) * √(inverseWeight η.snd ν z.2) * c = 1
  have hs : (√(inverseWeight η.fst μ z.1) * √(inverseWeight η.snd ν z.2) * c) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (inverseWeight_pos _ _ _).le,
      Real.sq_sqrt (inverseWeight_pos _ _ _).le, ← hc]
    rw [inverseWeight, ite_eq_right hx, inverseWeight, ite_eq_right hy]
    field_simp
  have hk : 0 ≤ √(inverseWeight η.fst μ z.1) * √(inverseWeight η.snd ν z.2) * c := by positivity
  exact (sq_eq_one_iff.mp hs).resolve_right (ne_of_gt (by linarith))

/-- Contact for the canonical marginal densities alone implies finiteness of
the candidate's LET objective and the mass balance of its transported part. -/
theorem objective_add_twice_mass_of_rnDeriv_contact (γ : OrdinaryPlan μ ν)
    (hcontact : ∀ᵐ z ∂γ.1.toMeasure, γ.1.toMeasure.fst.rnDeriv μ z.1 *
      γ.1.toMeasure.snd.rnDeriv ν z.2 =
        ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2)) :
    objective μ ν γ.1 ≠ ⊤ ∧
      objective μ ν γ.1 + (γ.1.toMeasure univ + γ.1.toMeasure univ) =
        μ.toMeasure univ + ν.toMeasure univ := by
  let η := γ.1.toMeasure
  let A := activeSet η.fst μ
  let B := activeSet η.snd ν
  let pair := inversePair μ ν γ.1
  let β := γ.1.map pair
  have hmatch := ae_inversePair_matched_and_short_of_rnDeriv_contact γ hcontact
  have ha := inversePair_admissible μ ν γ.1 γ.2.1 γ.2.2
  have hm : homogeneousMarginalAt 0 β = μ.toMeasure.restrict A := ha.1
  have hn : homogeneousMarginalAt 1 β = ν.toMeasure.restrict B := ha.2
  have hc : conePlanCost β = ∫⁻ z, inversePairObjective μ ν γ.1 z ∂η := by
    rw [conePlanCost, FiniteMeasure.toMeasure_map,
      lintegral_map PhysicalCone.measurable_cost (measurable_inversePair μ ν γ.1)]
    exact lintegral_congr_ae (hmatch.mono fun z hz ↦ (inversePair_cost_comparison μ ν γ.1 z).2.mpr hz.1)
  have hres (m : Measure X) [IsFiniteMeasure m] {S : Set X} (hS : MeasurableSet S) :
      m - m.restrict S = m.restrict Sᶜ := by
    calc
      _ = (m.restrict Sᶜ + m.restrict S) - m.restrict S :=
        congrArg (· - m.restrict S) (Measure.restrict_compl_add_restrict hS).symm
      _ = _ := Measure.add_sub_cancel
  have hobj : relaxedConeCost μ ν β = objective μ ν γ.1 := by
    rw [relaxedConeCost, hm, hn, hc, hres (μ : Measure X) (measurableSet_activeSet η.fst μ),
      hres (ν : Measure X) (measurableSet_activeSet η.snd ν), Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, objective_eq_inversePairObjective_add_residuals μ ν γ.1 γ.2.1 γ.2.2]
  obtain ⟨hi, hfin, hv⟩ := relaxedConeCost_add_integral_physicalInteraction
    (hm.le.trans Measure.restrict_le_self) (hn.le.trans Measure.restrict_le_self)
  have hphys : ∫ z, physicalInteraction (pair z) ∂η = 2 * η.real univ := by
    calc
      _ = ∫ _, (2 : ℝ) ∂η := by
        apply integral_congr_ae
        filter_upwards [hmatch] with z hz
        obtain ⟨hw, hd⟩ := hz
        change matchedWeight (radius (pair z).1) (radius (pair z).2) z = 1 at hw
        rw [matchedWeight, min_eq_left hd.le] at hw
        rw [physicalInteraction_eq_cos z.1]
        change 2 * radius (pair z).1 * radius (pair z).2 *
          Real.cos (min (dist z.1 z.2) Real.pi) = 2
        rw [min_eq_left (by linarith [Real.pi_pos] : dist z.1 z.2 ≤ Real.pi)]
        linear_combination 2 * hw
      _ = _ := by simp [mul_comm]
  rw [hobj] at hfin hv
  rw [FiniteMeasure.toMeasure_map,
    integral_map (measurable_inversePair μ ν γ.1).aemeasurable hi.aestronglyMeasurable] at hv
  rw [show (∫ z, physicalInteraction (inversePair μ ν γ.1 z) ∂γ.1.toMeasure) = _ from hphys] at hv
  have hmFin := measure_ne_top η univ
  refine ⟨hfin, (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr
    ⟨hfin, ENNReal.add_ne_top.mpr ⟨hmFin, hmFin⟩⟩)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mp ?_⟩
  simpa only [ENNReal.toReal_add hfin (ENNReal.add_ne_top.mpr ⟨hmFin, hmFin⟩),
    ENNReal.toReal_add hmFin hmFin, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_def, two_mul, η] using hv

/-- The product inequality on a conull rectangle and equality along any ordinary
candidate plan suffice for global LET minimality, including finite objective. -/
theorem minimizes_of_rnDeriv_contact (γ : OrdinaryPlan μ ν) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hμ : μ.toMeasure Sᶜ = 0)
    (hν : ν.toMeasure Tᶜ = 0)
    (hprod : ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2)
      ≤ γ.1.toMeasure.fst.rnDeriv μ x * γ.1.toMeasure.snd.rnDeriv ν y)
    (hcontact : ∀ᵐ z ∂γ.1.toMeasure, γ.1.toMeasure.fst.rnDeriv μ z.1 *
      γ.1.toMeasure.snd.rnDeriv ν z.2 =
        ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2)) :
    ∀ π : FiniteMeasure (X × X), objective μ ν γ.1 ≤ objective μ ν π := by
  have hm := (objective_add_twice_mass_of_rnDeriv_contact γ hcontact).2
  have hweak := hkCostInf_ennreal_factor_bound_on (⟨μ⟩ : HKMeasure X) ⟨ν⟩
    (Measure.measurable_rnDeriv γ.1.toMeasure.fst μ) (Measure.measurable_rnDeriv γ.1.toMeasure.snd ν)
    hS hT hμ hν (fun x hx y hy _ _ ↦ hprod x hx y hy)
  change μ.toMeasure univ + ν.toMeasure univ ≤
    ((∫⁻ x, γ.1.toMeasure.fst.rnDeriv μ x ∂μ.toMeasure) +
      ∫⁻ y, γ.1.toMeasure.snd.rnDeriv ν y ∂ν.toMeasure) + hkCostInf ⟨μ⟩ ⟨ν⟩ at hweak
  rw [Measure.lintegral_rnDeriv γ.2.1, Measure.lintegral_rnDeriv γ.2.2, Measure.fst_univ,
    Measure.snd_univ] at hweak
  have hle : objective μ ν γ.1 ≤ hkCostInf ⟨μ⟩ ⟨ν⟩ :=
    WithTop.le_of_add_le_add_right
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top γ.1.toMeasure _, measure_ne_top _ _⟩)
      (hm.le.trans (hweak.trans_eq (add_comm _ _)))
  intro π
  exact (hle.trans_eq (hkDistance_sq _ _).symm).trans (hkDistance_sq_le_objective μ ν π)

/-- The sufficiency criterion also accepts arbitrary Borel representatives
of the two marginal densities, including their exceptional values off the
chosen full-measure rectangle. -/
theorem minimizes_of_density_contact (η : FiniteMeasure (X × X)) {a b : X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b)
    (hfst : μ.toMeasure.withDensity a = η.toMeasure.fst)
    (hsnd : ν.toMeasure.withDensity b = η.toMeasure.snd) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hμ : μ.toMeasure Sᶜ = 0)
    (hν : ν.toMeasure Tᶜ = 0)
    (hprod : ∀ x ∈ S, ∀ y ∈ T,
      ENNReal.ofReal (Real.cos (min (dist x y) (Real.pi / 2)) ^ 2) ≤ a x * b y)
    (hcontact : ∀ᵐ z ∂η.toMeasure, a z.1 * b z.2 =
      ENNReal.ofReal (Real.cos (min (dist z.1 z.2) (Real.pi / 2)) ^ 2)) :
    ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π := by
  let γ : OrdinaryPlan μ ν := ⟨η, hfst ▸ withDensity_absolutelyContinuous _ _,
    hsnd ▸ withDensity_absolutelyContinuous _ _⟩
  have hf : η.toMeasure.fst.rnDeriv μ =ᵐ[μ.toMeasure] a := by
    rw [← hfst]
    exact Measure.rnDeriv_withDensity _ ha
  have hg : η.toMeasure.snd.rnDeriv ν =ᵐ[ν.toMeasure] b := by
    rw [← hsnd]
    exact Measure.rnDeriv_withDensity _ hb
  apply minimizes_of_rnDeriv_contact γ
    (hS.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv η.toMeasure.fst μ) ha))
    (hT.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv η.toMeasure.snd ν) hb))
    ((show ∀ᵐ x ∂μ.toMeasure, x ∈ S from hμ).and hf)
    ((show ∀ᵐ y ∂ν.toMeasure, y ∈ T from hν).and hg)
  · intro x hx y hy
    change _ ≤ η.toMeasure.fst.rnDeriv μ x * η.toMeasure.snd.rnDeriv ν y
    rw [show η.toMeasure.fst.rnDeriv μ x = a x from hx.2,
      show η.toMeasure.snd.rnDeriv ν y = b y from hy.2]
    exact hprod x hx.1 y hy.1
  · filter_upwards [hcontact, ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le hf),
      ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hg)] with z hh h₀ h₁
    exact (congrArg₂ (· * ·) h₀ h₁).trans hh

end EVIPaper.LogEntropyTransport
