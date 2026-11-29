module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactGradient
public import EVIPaper.Found.G.RadialTrigonometry
import Mathlib.Tactic

/-! codex. The signed characteristic formulas of LMS23 (4.43)–(4.44). -/

@[expose] public section

namespace EVIPaper

/-- The real component of the characteristic with signed elapsed time `τ`. -/
def hopfLaxCharFactor (τ a : ℝ) : ℝ := 1 + 2 * τ * a

section Formulas

variable {E : Type*} [NormedAddCommGroup E]

/-- The characteristic target. At a vanishing factor the quotient is zero and the target is x. -/
noncomputable def hopfLaxCharTarget [NormedSpace ℝ E] (τ a : ℝ) (p x : E) : E :=
  x + radialArctan ((τ / hopfLaxCharFactor τ a) • p)

/-- The radius of the characteristic started at radius one. -/
noncomputable def hopfLaxCharGrowth (τ a : ℝ) (p : E) : ℝ :=
  Real.sqrt ((hopfLaxCharFactor τ a) ^ 2 + τ ^ 2 * ‖p‖ ^ 2)

theorem hopfLaxCharGrowth_sq (τ a : ℝ) (p : E) :
    hopfLaxCharGrowth τ a p ^ 2 = (hopfLaxCharFactor τ a) ^ 2 + τ ^ 2 * ‖p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem hopfLaxCharGrowth_nonneg (τ a : ℝ) (p : E) : 0 ≤ hopfLaxCharGrowth τ a p :=
  Real.sqrt_nonneg _

theorem hopfLaxCharGrowth_pos {τ a : ℝ} (p : E) (h : 0 < hopfLaxCharFactor τ a) :
    0 < hopfLaxCharGrowth τ a p := Real.sqrt_pos.2 (by positivity)

@[simp] theorem hopfLaxCharTarget_zero [NormedSpace ℝ E] (a : ℝ) (p x : E) :
    hopfLaxCharTarget 0 a p x = x := by
  simp [hopfLaxCharTarget]

@[simp] theorem hopfLaxCharGrowth_zero (a : ℝ) (p : E) : hopfLaxCharGrowth 0 a p = 1 := by
  simp [hopfLaxCharGrowth, hopfLaxCharFactor]

@[simp] theorem hopfLaxCharTarget_zero_gradient [NormedSpace ℝ E] (τ a : ℝ) (x : E) :
    hopfLaxCharTarget τ a 0 x = x := by simp [hopfLaxCharTarget]

theorem hopfLaxCharGrowth_zero_gradient (τ a : ℝ) :
    hopfLaxCharGrowth τ a (0 : E) = |hopfLaxCharFactor τ a| := by
  simp [hopfLaxCharGrowth, Real.sqrt_sq_eq_abs]

/-- Lower bound uniform in the starting potential. The two ratios correspond to the two
time directions and are both positive at interior target times. -/
theorem min_le_hopfLaxCharFactor {s t a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlo : -1 / (2 * (1 - s)) ≤ a) (hhi : a ≤ 1 / (2 * s)) :
    min ((1 - t) / (1 - s)) (t / s) ≤ hopfLaxCharFactor (t - s) a := by
  unfold hopfLaxCharFactor
  rcases le_total s t with h | h
  · calc
      _ ≤ (1 - t) / (1 - s) := min_le_left _ _
      _ = 1 + 2 * (t - s) * (-1 / (2 * (1 - s))) := by
        field_simp [(sub_pos.mpr hs').ne']; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlo (by linarith))
  · calc
      _ ≤ t / s := min_le_right _ _
      _ = 1 + 2 * (t - s) * (1 / (2 * s)) := by field_simp [hs.ne']; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonpos_left hhi (by linarith))

end Formulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The base component of the Hopf–Lax characteristic on its contact set. -/
noncomputable def hopfLaxCharacteristicMap (s t : ℝ) (u : E → EReal) (x : E) : E :=
  hopfLaxCharTarget (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x) x

/-- The radius component of the Hopf–Lax characteristic on its contact set. -/
noncomputable def hopfLaxCharacteristicGrowth (s t : ℝ) (u : E → EReal) (x : E) : ℝ :=
  hopfLaxCharGrowth (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x)

@[simp] theorem hopfLaxCharacteristicMap_self (s : ℝ) (u : E → EReal) (x : E) :
    hopfLaxCharacteristicMap s s u x = x := by simp [hopfLaxCharacteristicMap]

@[simp] theorem hopfLaxCharacteristicGrowth_self (s : ℝ) (u : E → EReal) (x : E) :
    hopfLaxCharacteristicGrowth s s u x = 1 := by simp [hopfLaxCharacteristicGrowth]

end EVIPaper
