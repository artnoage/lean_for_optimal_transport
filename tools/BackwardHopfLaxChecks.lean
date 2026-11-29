/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.BackwardHopfLaxFlow
import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Tactic.NormNum

/-! codex. Physical-time regression checks for LMS23 Corollary 4.2. -/

namespace EVIPaper.BackwardHopfLaxChecks

open scoped Topology

/-- With terminal value `2 / 5`, the value at physical time `1 / 4` exceeds the printed
upper bound `2 / 3` in (4.31). -/
theorem two_fifths_at_one_quarter (x : ℝ) :
    let u : ℝ → EReal := fun _ ↦ ((2 / 5 : ℝ) : EReal)
    backwardHopfLax (1 - 1 / 4) u x = 1 ∧
      ((2 / 3 : ℝ) : EReal) < backwardHopfLax (1 - 1 / 4) u x := by
  dsimp only
  have hv : backwardHopfLax (1 - 1 / 4) (fun _ : ℝ ↦ ((2 / 5 : ℝ) : EReal)) x = 1 := by
    rw [backwardHopfLax_const (by norm_num), ← EReal.coe_neg,
      hopfLaxKernel_one_regular (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hv, ?_⟩
  rw [hv, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  norm_num

/-- Terminal value `−∞` is retained at time one and becomes the finite floor at time one half. -/
theorem bottom_terminal_and_half (x : ℝ) :
    backwardHopfLax (1 - 1) (fun _ : ℝ ↦ ⊥) x = ⊥ ∧
      backwardHopfLax (1 - 1 / 2) (fun _ : ℝ ↦ ⊥) x = -1 := by
  constructor
  · rw [sub_self, backwardHopfLax_zero]
  · rw [backwardHopfLax_of_forall_eq_bot (by norm_num) (fun _ ↦ rfl)]
    norm_num

/-- At equal spatial points the unguarded product (4.35) fails for the saturated
all-bottom terminal datum, with physical times `s = 1 / 2` and `t = 1`. -/
theorem saturated_terminal_product_fails (x : ℝ) :
    let τ : ℝ := 1 - 1 / 2
    let u : ℝ → EReal := fun _ ↦ ⊥
    ¬ ((hopfLaxCos (dist x x) ^ 2 : ℝ) : EReal) ≤
      (1 - ((2 * τ : ℝ) : EReal) * backwardHopfLax (1 - 1) u x) *
        (1 + ((2 * τ : ℝ) : EReal) * backwardHopfLax (1 - 1 / 2) u x) := by
  dsimp only
  obtain ⟨hterminal, hhalf⟩ := bottom_terminal_and_half x
  have hz : (1 : EReal) + -1 = 0 := calc
    _ = (((1 : ℝ) + -1 : ℝ) : EReal) := by simp only [EReal.coe_add, EReal.coe_neg, EReal.coe_one]
    _ = 0 := by rw [add_neg_cancel, EReal.coe_zero]
  rw [hterminal, hhalf, show ((2 * (1 - 1 / 2) : ℝ) : EReal) = 1 by norm_num,
    one_mul, one_mul, hz, mul_zero, dist_self, hopfLaxCos_zero, one_pow, EReal.coe_one]
  exact not_le.mpr zero_lt_one

private noncomputable def peak (x : ℝ) : EReal := if x = 0 then ((1 / 2 : ℝ) : EReal) else 0

private theorem peak_upper (x : ℝ) : peak x ≤ ((1 / 2 : ℝ) : EReal) := by
  by_cases hx : x = 0 <;> norm_num [peak, hx]

private theorem peak_upperSemicontinuous : UpperSemicontinuous peak := by
  intro x a ha
  by_cases hx : x = 0
  · exact Filter.Eventually.of_forall fun z ↦
      (peak_upper z).trans_lt (by simpa only [peak, ite_eq_left hx] using ha)
  · have hn : ∀ᶠ z in 𝓝 x, z ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hx
    exact hn.mono fun z hz ↦ by simpa only [peak, ite_eq_right hx, ite_eq_right hz] using ha

/-- A terminal spike reaches the finite ceiling at physical time one half and `+∞`
at physical time zero. Evolving in two half steps attains the same critical value. -/
theorem peak_at_physical_zero :
    backwardHopfLax (1 / 2) peak 0 = 1 ∧ backwardHopfLax 1 peak 0 = ⊤ ∧
      backwardHopfLax (1 / 2) (backwardHopfLax (1 / 2) peak) 0 = ⊤ := by
  have hh := (backwardHopfLax_eq_ceiling_iff (t := 1 / 2) (by norm_num) (by norm_num)
    peak_upperSemicontinuous peak_upper 0).mpr (by simp [peak])
  have hzero : backwardHopfLax 1 peak 0 = ⊤ := by
    have h := forwardHopfLax_le_kernel zero_lt_one (-peak) 0 0
    have hp : (-peak) 0 = ((-(1 / 2) : ℝ) : EReal) := by simp [peak]
    rw [dist_self, hopfLaxCos_zero, hp, hopfLaxKernel_critical_pos (by norm_num) zero_lt_one] at h
    rw [backwardHopfLax, le_bot_iff.mp h, EReal.neg_bot]
  have hcomp := congrFun (backwardHopfLax_between (s := 0) (t := 1 / 2)
    le_rfl (by norm_num) (by norm_num) peak peak_upper) 0
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hhalf, show 1 / (2 * (1 / 2 : ℝ)) = 1 by norm_num, EReal.coe_one] at hh
  simp only [sub_zero, hhalf] at hcomp
  exact ⟨hh, hzero, hcomp.symm.trans hzero⟩

#print axioms two_fifths_at_one_quarter
#print axioms bottom_terminal_and_half
#print axioms saturated_terminal_product_fails
#print axioms peak_at_physical_zero

end EVIPaper.BackwardHopfLaxChecks
