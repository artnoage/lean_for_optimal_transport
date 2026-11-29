module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETUnusedSource
public import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec2.MeasureGeometry
import Mathlib.Tactic

/-!
# Source regions used by an HK minimizing step

A finite linear energy cost for reinserting source mass rules out a region
of positive source mass ignored by an optimal ordinary plan. Author: codex.
-/

@[expose] public section
noncomputable section
namespace EVIPaper.LogEntropyTransport

open EVIPaper.Sec2 MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompleteSpace X]
  [SecondCountableTopology X]

/-- For an exact HK minimizing step, an optimizer cannot ignore a source restriction
along which the energy grows at most linearly in the amount of mass reinserted. -/
theorem null_unused_source_of_linear_insertion
    {φ : HKMeasure X → EReal} {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep φ τ μ ν) (hbot : NeverBot φ) (hν : ν ∈ dom φ)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hunused : γ.toMeasure.fst A = 0)
    (hinsert : ∃ C : ℝ, ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
      let z : HKMeasure X := ⟨ν.toFiniteMeasure + r ^ 2 • μ.toFiniteMeasure.restrict A⟩
      z ∈ dom φ ∧ (φ z).toReal ≤ (φ ν).toReal + C * (r : ℝ) ^ 2 * (μ.toFiniteMeasure.restrict A).mass) :
    μ.toFiniteMeasure.toMeasure A = 0 := by
  by_contra hn
  let a := μ.toFiniteMeasure.restrict A
  have ha : 0 < (a.mass : ℝ) := by
    apply NNReal.coe_pos.mpr
    rw [FiniteMeasure.restrict_mass]
    exact pos_iff_ne_zero.mpr (fun h ↦ hn ((μ.toFiniteMeasure.null_iff_toMeasure_null A).mp h))
  obtain ⟨C, hC⟩ := hinsert
  let L := 1 + 2 * τ * max C 0
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let r : ℝ≥0 := ⟨L⁻¹, (inv_pos.mpr hLp).le⟩
  have hr : 0 < (r : ℝ) := inv_pos.mpr hLp
  have hr1 : r ≤ 1 := NNReal.coe_le_coe.mp (inv_le_one_of_one_le₀ hL)
  let z : HKMeasure X := ⟨ν.toFiniteMeasure + r ^ 2 • a⟩
  obtain ⟨hz, hinc⟩ := hC r (NNReal.coe_pos.mp hr) hr1
  change (φ z).toReal ≤ (φ ν).toReal + C * (r : ℝ) ^ 2 * a.mass at hinc
  have hoptz := hstep.toReal_le hbot hν (W := z) hz
  rw [HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance] at hoptz
  have ht2 : 0 < 2 * τ := by positivity
  have hdiff : ((φ ν).toReal - (φ z).toReal) * (2 * τ) ≤
      hkDistance μ z ^ 2 - hkDistance μ ν ^ 2 := by
    apply (le_div_iff₀ ht2).mp
    rw [sub_div]
    linarith only [hoptz]
  have hcost := hkDistance_sq_add_unused_source hopt hA hunused r
  change hkDistance μ z ^ 2 ≤ hkDistance μ ν ^ 2 + ((r : ℝ) ^ 2 - 2 * r) * a.mass at hcost
  have hcoeff : (1 + 2 * τ * C) * r ≤ 1 := by
    change (1 + 2 * τ * C) * L⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one hLp]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left C 0) ht2.le) 1
  have hneg := mul_neg_of_neg_of_pos (show (1 + 2 * τ * C) * r - 2 < 0 by linarith)
    (mul_pos hr ha)
  nlinarith only [hdiff, hcost, mul_le_mul_of_nonneg_right hinc ht2.le, hneg]

end EVIPaper.LogEntropyTransport
