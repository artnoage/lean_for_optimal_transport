module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicComposition
public import EVIPaper.Found.E.HopfLaxCharacteristicTime
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! codex. The actual characteristic radius satisfies both time equations (4.62b)
at every interior time and every starting contact. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology

/-- A local multiplicative change of time origin transfers the first two
derivatives of a scalar path. -/
theorem hasDerivAt_pair_of_recentered_mul {f g : ℝ → ℝ} {t c a b : ℝ}
    (heq : f =ᶠ[𝓝 t] fun r ↦ g (r - t) * c)
    (h₁ : HasDerivAt g a 0) (h₂ : HasDerivAt (deriv g) b 0) :
    HasDerivAt f (a * c) t ∧ HasDerivAt (deriv f) (b * c) t := by
  have hshift {G : ℝ → ℝ} {v : ℝ} (h : HasDerivAt G v 0) :
      HasDerivAt (fun r ↦ G (r - t) * c) (v * c) t := by
    have h' : HasDerivAt G v (t - t) := by simpa using h
    exact (h'.comp_sub_const t t).mul_const c
  refine ⟨(hshift h₁).congr_of_eventuallyEq heq, (hshift h₂).congr_of_eventuallyEq ?_⟩
  exact heq.deriv.trans (Eventually.of_forall fun r ↦ by
    rw [deriv_mul_const_field, deriv_comp_sub_const])

variable {E : Type*} [NormedAddCommGroup E]

/-- The time derivative and second time derivative of the explicit radius
at elapsed time zero are 2a and the squared norm of the starting gradient. -/
theorem hasDerivAt_pair_hopfLaxCharGrowth_zero (a : ℝ) (p : E) :
    HasDerivAt (fun h ↦ hopfLaxCharGrowth h a p) (2 * a) 0 ∧
      HasDerivAt (deriv fun h ↦ hopfLaxCharGrowth h a p) (‖p‖ ^ 2) 0 := by
  let P (h : ℝ) := (1 + 2 * h * a) ^ 2 + h ^ 2 * ‖p‖ ^ 2
  let L (h : ℝ) := 4 * a + 2 * (4 * a ^ 2 + ‖p‖ ^ 2) * h
  let G (h : ℝ) := hopfLaxCharGrowth h a p
  have hP (h : ℝ) : HasDerivAt P (L h) h := by
    have hl := (((hasDerivAt_id' h).const_mul 2).mul_const a).const_add 1
    convert! (hl.fun_pow 2).add (((hasDerivAt_id' h).fun_pow 2).mul_const (‖p‖ ^ 2)) using 1
    dsimp [L]
    ring
  have hv : P 0 = 1 := by simp [P]
  have hG (h : ℝ) (hn : P h ≠ 0) : HasDerivAt G (L h / (2 * G h)) h :=
    (hP h).sqrt hn
  have h₁ : HasDerivAt G (2 * a) 0 := by
    simpa [G, L, hv, show 4 * a / 2 = 2 * a by ring] using hG 0 (by simp [hv])
  have hL : HasDerivAt L (2 * (4 * a ^ 2 + ‖p‖ ^ 2)) 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * (4 * a ^ 2 + ‖p‖ ^ 2))).const_add (4 * a)
  have hD : deriv G =ᶠ[𝓝 0] fun h ↦ L h / (2 * G h) := by
    filter_upwards [(hP 0).continuousAt.eventually_ne (show P 0 ≠ 0 by simp [hv])] with h hn
    exact (hG h hn).deriv
  refine ⟨h₁, (HasDerivAt.congr_of_eventuallyEq ?_ hD)⟩
  convert! hL.div (h₁.const_mul 2) (by simp [G]) using 1
  simp [L, G]
  ring

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radius is strictly positive at every interior target, even before
restricting the source point to the contact fibre. -/
theorem hopfLaxCharacteristicGrowth_pos {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (x : E) :
    0 < hopfLaxCharacteristicGrowth s t u x :=
  hopfLaxCharGrowth_pos _ (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x)

/-- Both radius equations (4.62b), evaluated at the actual intermediate contact. -/
theorem hasDerivAt_pair_hopfLaxCharacteristicGrowth {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    let y := hopfLaxCharacteristicMap s t u x
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
    HasDerivAt γ ((2 * (forwardHopfLax t u y).toReal) * γ t) t ∧
      HasDerivAt (deriv γ) (‖hopfLaxContactGradient t u y‖ ^ 2 * γ t) t := by
  intro y γ
  have h₀ := hasDerivAt_pair_hopfLaxCharGrowth_zero (forwardHopfLax t u y).toReal
    (hopfLaxContactGradient t u y)
  refine hasDerivAt_pair_of_recentered_mul ?_ h₀.1 h₀.2
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 1 from ⟨ht, ht'⟩)] with r hr
  exact (hopfLaxCharacteristic_comp_interior hs hs' ht ht' hr.1 hr.2 hu huv hx).2.symm

end EVIPaper
