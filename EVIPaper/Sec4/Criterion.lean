module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced

/-!
# Section 4.3: a sufficient criterion in every dimension (`ex:Kd`)

Paper: `sec-examples.tex`, Theorem `ex:Kd`, the sum-of-squares identity `ex:eq-sos`.

`Bform_sos` is the identity `ex:eq-sos` for the quadratic form of `B_{2e₀}`;
`ex_Kd` concludes the Sec2 `LMSCondition d (2 e₀) E` through the bridge of
`Sec4/Reduced.lean`.  The hypotheses `R ≥ 0` and `e₀ u ≤ E(u)` are those the paper derives
from convexity, `E(0) = 0` and `e₀ = E'(0⁺) > -∞`; the second is stated with the Sec2
slope as `(e₀ : EReal) ≤ slopeZero E`.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2

variable {d : ℕ} {E E1 E2 : ℝ → ℝ}

/-- **The sum-of-squares identity `ex:eq-sos`**, with `κ_d = (3d-2)/(2(d+2))` and
`H = E - e₀ u`. -/
theorem Bform_sos (hd : d ≠ 0) (e0 u x y : ℝ) :
    Bform d (2 * e0) E E1 E2 u x y
      = (Aq E2 u - (3 * d - 2) / (2 * (d + 2)) * Rq E E1 u) * (x + y) ^ 2
        + Rq E E1 u / (2 * d * (d + 2)) * ((d - 2) * x + 2 * d * y) ^ 2
        + (E u - e0 * u) / 2 * y ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp only [Bform, Tq, Rq, Aq]
  field_simp
  ring

/-- **Theorem `ex:Kd` (sufficient criterion).**  Let `E` be twice differentiable on `(0,∞)`
with `R = uE' - E ≥ 0`, `e₀ u ≤ E(u)` (i.e. `e₀ ≤ E'(0⁺)`), and
`u² E''(u) ≥ κ_d (u E'(u) - E(u))`, `κ_d = (3d-2)/(2(d+2))`.  Then `E` satisfies the LMS
condition with constant `λ = 2 e₀`. -/
theorem ex_Kd (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ Rq E E1 u) {e0 : ℝ} (he0 : (e0 : EReal) ≤ slopeZero E)
    (hK : ∀ u : ℝ, 0 < u → (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq E E1 u ≤ Aq E2 u) :
    LMSCondition d (2 * e0) E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  refine lmsCondition_of_hessForm_nonneg hE1 hE2
    (fun u hu => mul_nonneg (by linarith) (hR u hu)) ?_
  intro u hu X Y
  rw [hessForm_eq_Bform hd, Bform_sos hd]
  have hH : 0 ≤ E u - e0 * u := by
    have := coe_le_slopeZero_iff.1 he0 u hu
    linarith
  have hR' := hR u hu
  have hA : 0 ≤ Aq E2 u - (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq E E1 u := by
    linarith [hK u hu]
  have h1 : 0 ≤ Rq E E1 u / (2 * d * (d + 2)) := div_nonneg hR' (by positivity)
  have h2 : 0 ≤ (E u - e0 * u) / 2 := by linarith
  refine mul_nonneg (by norm_num) ?_
  exact add_nonneg (add_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_nonneg h1 (sq_nonneg _)))
    (mul_nonneg h2 (sq_nonneg _))

end EVIPaper.Sec4
