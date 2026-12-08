module

public import CurvatureSign.Metric.Variational
public import MetricFlows.LocalLimit
public import EVIPaper.Sec5.ResolventRecovery

/-!
# Positive-relaxation minimizing movements

Both inequalities of Muratori–Savaré, Definition 5.1, are imposed at each step.
A quadratic lower bound gives one mesh threshold for every finite-energy starting point.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {τ ρ : ℝ} {a x : X}

/-- The two inequalities of an Ekeland-relaxed implicit Euler step with relaxation bound `ρ`. -/
structure IsRelaxedMMStep (φ : X → EReal) (τ ρ : ℝ) (a x : X) : Prop where
  minimal : ∀ z, mmFunctional φ τ a x ≤ mmFunctional φ τ a z +
    ((ρ / 2 * dist a x * dist x z : ℝ) : EReal)
  descent : mmFunctional φ τ a x ≤ φ a

/-- At zero relaxation one recovers precisely the exact steps. -/
theorem isRelaxedMMStep_zero_iff : IsRelaxedMMStep φ τ 0 a x ↔ IsMMStep φ τ a x := by
  constructor
  · intro h z
    simpa using h.minimal z
  · intro h
    exact ⟨fun z ↦ by simpa using h z, h.le_self⟩

/-- A relaxation bound can be raised separately at any step. -/
theorem IsRelaxedMMStep.mono (h : IsRelaxedMMStep φ τ ρ a x) {ρ' : ℝ} (hρ : ρ ≤ ρ') :
    IsRelaxedMMStep φ τ ρ' a x := by
  refine ⟨fun z ↦ (h.minimal z).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)), h.descent⟩
  gcongr

theorem IsRelaxedMMStep.energy_le (h : IsRelaxedMMStep φ τ ρ a x) (hτ : 0 < τ) :
    φ x ≤ φ a := by
  refine le_trans ?_ h.descent
  exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))

theorem IsRelaxedMMStep.mem_dom (h : IsRelaxedMMStep φ τ ρ a x) (hτ : 0 < τ) (ha : a ∈ dom φ) :
    x ∈ dom φ := (h.energy_le hτ).trans_lt ha

/-- The variational inequality with a penalty proportional to the distance from the anchor.
On a strictly lower sublevel, lower semicontinuity at the anchor bounds that distance below. -/
private theorem exists_relative_penalty_min [CompleteSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (hb : ∃ m : ℝ, ∀ z, (m : EReal) ≤ f z)
    {a : X} (ha : f a < ⊤) {κ : ℝ} (hκ : 0 < κ) :
    ∃ x, f x ≤ f a ∧ ∀ z, f x ≤ f z + ((κ * dist a x * dist x z : ℝ) : EReal) := by
  classical
  by_cases hmin : ∀ z, f a ≤ f z
  · exact ⟨a, le_rfl, fun z ↦ by simpa using hmin z⟩
  push Not at hmin
  obtain ⟨b, hb'⟩ := hmin
  let s := {z | f z ≤ f b}
  have hs : IsClosed s := hf.isClosed_preimage _
  let _ : CompleteSpace s := hs.isComplete.completeSpace_coe
  obtain ⟨m, hm⟩ := hb
  have hcoe (z : s) : ((f z).toReal : EReal) = f z :=
    EReal.coe_toReal (lt_of_le_of_lt z.property (hb'.trans ha)).ne
      ((EReal.bot_lt_coe m).trans_le (hm z)).ne'
  let g := fun z : s ↦ (f z).toReal
  have hg : LowerSemicontinuous g := by
    intro z v hv
    have hv' : (v : EReal) < f z := (EReal.coe_lt_coe_iff.2 hv).trans_eq (hcoe z)
    have hh := continuous_subtype_val.continuousAt (hf z (v : EReal) hv')
    filter_upwards [hh] with y hy
    exact EReal.coe_lt_coe_iff.1 ((show (v : EReal) < f y from hy).trans_eq (hcoe y).symm)
  have hgb : BddBelow (range g) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact EReal.coe_le_coe_iff.1 ((hm z).trans_eq (hcoe z).symm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf a (f b) hb')
  obtain ⟨x, _, htest⟩ := exists_dist_penalty_min hg hgb (⟨b, le_refl (f b)⟩ : s) (mul_pos hκ hδ)
  have hsep : δ ≤ dist a x := by
    by_contra! h
    exact (hball (by rwa [dist_comm])).not_ge x.property
  refine ⟨x, x.property.trans hb'.le, fun z ↦ ?_⟩
  by_cases hz : z ∈ s
  · let z' : s := ⟨z, hz⟩
    have h := EReal.coe_le_coe_iff.2 (htest z')
    rw [EReal.coe_add] at h
    change (g x : EReal) ≤ (g z' : EReal) + _ at h
    change ((f x).toReal : EReal) ≤ ((f z').toReal : EReal) + _ at h
    rw [hcoe x, hcoe z'] at h
    apply h.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep hκ.le) dist_nonneg
  · exact (x.property.trans (le_of_not_ge hz)).trans
      (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

/-- Under endpoint convexity, every sufficiently small mesh admits positive-relaxation steps
at all points of finite energy. The threshold is independent of the anchor and relaxation. -/
theorem exists_relaxedMMStep_small [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {lam : ℝ} (hw : MSConvex φ lam) {x₀ : X} (hx₀ : x₀ ∈ dom φ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ ρ : ℝ, 0 < ρ →
      ∀ a ∈ dom φ, ∃ x, IsRelaxedMMStep φ τ ρ a x := by
  obtain ⟨A, B, _, hB, _, hminor⟩ := exists_quadratic_lower_bound hbot hlsc hw hx₀
  have hden : 0 < 4 * B + 1 := by linarith
  refine ⟨1 / (4 * B + 1), by positivity, fun τ hτ hsmall ρ hρ a ha ↦ ?_⟩
  have hcoef : 2 * B ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hden] at hsmall
    linarith
  have bounded : ∀ z, ((-A - 2 * B * dist a x₀ ^ 2 : ℝ) : EReal) ≤ mmFunctional φ τ a z := by
    intro z
    have hsq : dist z x₀ ^ 2 ≤ 2 * dist a z ^ 2 + 2 * dist a x₀ ^ 2 := by
      have ht := dist_triangle z a x₀
      rw [dist_comm z a] at ht
      nlinarith only [pow_le_pow_left₀ dist_nonneg ht 2, sq_nonneg (dist a z - dist a x₀)]
    unfold mmFunctional
    refine le_trans ?_ (add_le_add (hminor z) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, div_eq_mul_inv]
    rw [one_div] at hcoef
    nlinarith only [mul_le_mul_of_nonneg_left hsq hB,
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg (dist a z))]
  obtain ⟨x, hdesc, hmin⟩ := exists_relative_penalty_min (lowerSemicontinuous_mmFunctional hlsc τ a)
    ⟨_, bounded⟩ (a := a) (by rwa [mmFunctional_self]) (show 0 < ρ / 2 by positivity)
  exact ⟨x, hmin, by rwa [mmFunctional_self] at hdesc⟩

/-- An entire sequence with prescribed starting point exists at every sufficiently small mesh. -/
theorem exists_relaxedMMScheme_small [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {lam : ℝ} (hw : MSConvex φ lam) {x₀ : X} (hx₀ : x₀ ∈ dom φ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ ρ : ℝ, 0 < ρ → ∀ a ∈ dom φ,
      ∃ U : ℕ → X, U 0 = a ∧ ∀ n, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1)) := by
  classical
  obtain ⟨τ₀, hτ₀, hres⟩ := exists_relaxedMMStep_small hbot hlsc hw hx₀
  refine ⟨τ₀, hτ₀, fun τ hτ hs ρ hρ a ha ↦ ?_⟩
  have step (z : dom φ) : ∃ y : dom φ, IsRelaxedMMStep φ τ ρ z y := by
    obtain ⟨y, hy⟩ := hres τ hτ hs ρ hρ z z.property
    exact ⟨⟨y, hy.mem_dom hτ z.property⟩, hy⟩
  choose J hJ using step
  let U : ℕ → dom φ := Nat.rec ⟨a, ha⟩ (fun _ z ↦ J z)
  exact ⟨fun n ↦ (U n).val, rfl, fun n ↦ hJ (U n)⟩

end CurvatureSign
