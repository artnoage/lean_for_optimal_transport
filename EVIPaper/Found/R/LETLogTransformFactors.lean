module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.BorelWeakDuality
public import EVIPaper.Found.G.HopfLaxKernel
import Mathlib.Tactic

/-!
# Scalar changes of variables in the logarithmic dual problem

codex. At unit scale the target transform sends a logarithmic short-pair candidate to
the actual Hopf–Lax kernel applied to the source transform. Both calculations at the
poles use the extended-real operators.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open scoped ENNReal Topology
open Filter

theorem dualSourcePotential_one_coe (a : ℝ) :
    dualSourcePotential 1 (a : EReal) = (((Real.exp (2 * a) - 1) / 2 : ℝ) : EReal) := by
  simp only [dualSourcePotential, dualSourceFactor, mul_one, ← EReal.coe_mul, EReal.exp_coe,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _)]
  simp only [div_eq_mul_inv, EReal.coe_mul, EReal.coe_sub, EReal.coe_one]

theorem dualTargetPotential_one_coe (a : ℝ) :
    dualTargetPotential 1 (a : EReal) = (((1 - Real.exp (-2 * a)) / 2 : ℝ) : EReal) := by
  simp only [dualTargetPotential, dualTargetFactor, mul_one, ← EReal.coe_mul, EReal.exp_coe,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _)]
  simp only [div_eq_mul_inv, EReal.coe_mul, EReal.coe_sub, EReal.coe_one]

@[simp] theorem dualSourcePotential_one_top : dualSourcePotential 1 ⊤ = ⊤ := by
  rw [dualSourcePotential, dualSourceFactor, EReal.coe_mul_top_of_pos (by norm_num), EReal.exp_top,
    EReal.coe_ennreal_top, ← EReal.coe_one, EReal.top_sub_coe, EReal.top_mul_coe_of_pos (by norm_num)]

@[simp] theorem dualSourcePotential_one_bot : dualSourcePotential 1 ⊥ = ((-1 / 2 : ℝ) : EReal) := by
  simp [dualSourcePotential, dualSourceFactor, EReal.coe_mul_bot_of_pos]
  norm_num

@[simp] theorem dualTargetPotential_one_bot : dualTargetPotential 1 ⊥ = ⊥ := by
  rw [dualTargetPotential, dualTargetFactor, EReal.coe_mul_bot_of_neg (by norm_num), EReal.exp_top,
    EReal.coe_ennreal_top, EReal.sub_top, EReal.bot_mul_coe_of_pos (by norm_num)]

@[simp] theorem dualTargetPotential_one_top : dualTargetPotential 1 ⊤ = ((1 / 2 : ℝ) : EReal) := by
  rw [dualTargetPotential, dualTargetFactor, EReal.coe_mul_top_of_neg (by norm_num), EReal.exp_bot,
    EReal.coe_ennreal_zero, sub_zero, one_mul]
  norm_num

/-- Reflection exchanges the source and target changes of variables even at the poles. -/
theorem dualSourcePotential_neg (τ : ℝ) (a : EReal) :
    dualSourcePotential τ (-a) = -dualTargetPotential τ a := by
  have he : dualSourceFactor τ (-a) = dualTargetFactor τ a := by
    unfold dualSourceFactor dualTargetFactor
    rw [EReal.coe_neg, mul_neg, neg_mul]
  rw [dualSourcePotential, he, dualTargetPotential, ← EReal.neg_mul,
    EReal.neg_sub (x := (1 : EReal)) (Or.inl (EReal.coe_ne_bot (1 : ℝ)))
      (Or.inl (EReal.coe_ne_top (1 : ℝ))), sub_eq_add_neg, add_comm]

/-- The target change of variables is continuous on all of the extended real line. -/
theorem continuous_dualTargetPotential (τ : ℝ) : Continuous (dualTargetPotential τ) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have hm : ContinuousAt (fun b : EReal ↦ (((-(2 * τ)) : ℝ) : EReal) * b) a :=
    EReal.Tendsto.const_mul tendsto_id (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hb : ContinuousAt (fun b : EReal ↦ (dualTargetFactor τ b : EReal)) a :=
    continuous_coe_ennreal_ereal.continuousAt.comp (ENNReal.continuous_exp.continuousAt.comp hm)
  have hpair : ContinuousAt (fun b : EReal ↦ ((1 : EReal), -(dualTargetFactor τ b : EReal))) a :=
    continuousAt_const.prodMk hb.neg
  have hs : ContinuousAt (fun b : EReal ↦ (1 : EReal) + -(dualTargetFactor τ b : EReal)) a :=
    (EReal.continuousAt_add (p := ((1 : EReal), -(dualTargetFactor τ a : EReal)))
      (Or.inl (EReal.coe_ne_top (1 : ℝ))) (Or.inl (EReal.coe_ne_bot (1 : ℝ)))).tendsto.comp hpair
  exact EReal.Tendsto.mul_const hs (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- Unit-scale strict monotonicity, including at the cap attained only by the top input. -/
theorem strictMono_dualTargetPotential_one : StrictMono (dualTargetPotential 1) := by
  intro a b h
  induction a using EReal.rec with
  | bot =>
    rw [dualTargetPotential_one_bot]
    induction b using EReal.rec with
    | bot => exact h.false.elim
    | coe b => rw [dualTargetPotential_one_coe]; exact EReal.bot_lt_coe _
    | top => rw [dualTargetPotential_one_top]; exact EReal.bot_lt_coe _
  | coe a =>
    induction b using EReal.rec with
    | bot => exact (not_lt_bot h).elim
    | coe b =>
      rw [dualTargetPotential_one_coe, dualTargetPotential_one_coe, EReal.coe_lt_coe_iff]
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith [EReal.coe_lt_coe_iff.mp h])) 1
    | top =>
      rw [dualTargetPotential_one_coe, dualTargetPotential_one_top, EReal.coe_lt_coe_iff]
      linarith only [Real.exp_pos (-2 * a)]
  | top => exact (not_top_lt h).elim

theorem strictMono_dualSourcePotential_one : StrictMono (dualSourcePotential 1) := by
  intro a b hab
  simpa only [← dualSourcePotential_neg, neg_neg] using
    EReal.neg_lt_neg_iff.mpr (strictMono_dualTargetPotential_one (EReal.neg_lt_neg_iff.mpr hab))

theorem continuous_dualSourcePotential (τ : ℝ) : Continuous (dualSourcePotential τ) := by
  have he : dualSourcePotential τ = fun a : EReal ↦ -dualTargetPotential τ (-a) := by
    funext a
    simpa only [neg_neg] using dualSourcePotential_neg τ (-a)
  rw [he]
  exact ((continuous_dualTargetPotential τ).comp continuous_neg).neg

theorem lowerSemicontinuous_dualSourcePotential_one {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ dualSourcePotential 1 (f x)) :=
  (continuous_dualSourcePotential 1).comp_lowerSemicontinuous hf strictMono_dualSourcePotential_one.monotone

theorem upperSemicontinuous_dualTargetPotential_one {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hg : UpperSemicontinuous g) :
    UpperSemicontinuous (fun y ↦ dualTargetPotential 1 (g y)) :=
  (continuous_dualTargetPotential 1).comp_upperSemicontinuous hg strictMono_dualTargetPotential_one.monotone

theorem half_floor_le_dualSourcePotential_one (a : EReal) :
    ((-1 / 2 : ℝ) : EReal) ≤ dualSourcePotential 1 a :=
  dualSourcePotential_one_bot ▸ strictMono_dualSourcePotential_one.monotone (bot_le (a := a))

theorem dualTargetPotential_one_le_half_cap (a : EReal) :
    dualTargetPotential 1 a ≤ ((1 / 2 : ℝ) : EReal) :=
  dualTargetPotential_one_top ▸ strictMono_dualTargetPotential_one.monotone (le_top (a := a))

/-- The source transform has no negative-denominator branch at unit time. -/
theorem dualSourcePotential_one_admissible (a : EReal) :
    dualSourcePotential 1 a ≠ ⊥ ∧ 0 ≤ 1 + 2 * 1 * (dualSourcePotential 1 a).toReal := by
  induction a using EReal.rec with
  | bot => rw [dualSourcePotential_one_bot]; norm_num
  | top => rw [dualSourcePotential_one_top]; norm_num
  | coe a =>
    rw [dualSourcePotential_one_coe, EReal.toReal_coe]
    exact ⟨EReal.coe_ne_bot _, by nlinarith only [Real.exp_pos (2 * a)]⟩

/-- For a short pair the transformed logarithmic candidate is its Hopf–Lax kernel candidate. -/
theorem dualTargetPotential_one_add_shortCost (a : EReal) {d : ℝ} (hd : 0 ≤ d)
    (hshort : d < Real.pi / 2) :
    dualTargetPotential 1 (a + ((-Real.log (Real.cos d) : ℝ) : EReal)) =
      hopfLaxKernel 1 (hopfLaxCos d) (dualSourcePotential 1 a) := by
  induction a using EReal.rec with
  | bot =>
    rw [EReal.bot_add, dualTargetPotential_one_bot, dualSourcePotential_one_bot,
      hopfLaxKernel_critical_pos (by norm_num) (hopfLaxCos_pos hd hshort)]
  | top => simp
  | coe a =>
    have hcos : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
    have hden : 1 + 2 * 1 * ((Real.exp (2 * a) - 1) / 2) = Real.exp (2 * a) := by ring
    have hexp : Real.exp (-2 * (a + -Real.log (Real.cos d))) = Real.cos d ^ 2 / Real.exp (2*a) := by
      rw [show -2 * (a + -Real.log (Real.cos d)) = 2 * Real.log (Real.cos d) - 2 * a by ring,
        Real.exp_sub, two_mul (Real.log _), Real.exp_add, Real.exp_log hcos, pow_two]
    rw [← EReal.coe_add, dualTargetPotential_one_coe, dualSourcePotential_one_coe,
      hopfLaxKernel_regular (hden.trans_gt (Real.exp_pos _)), hden, hexp, hopfLaxCos,
      min_eq_left hshort.le, EReal.coe_eq_coe_iff]
    ring

end EVIPaper.LogEntropyTransport
