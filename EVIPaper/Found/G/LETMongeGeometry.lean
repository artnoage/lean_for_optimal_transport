module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.LETLogContact
public import EVIPaper.Found.G.LogCosContact
public import EVIPaper.Found.G.RadialArctanSmooth
public import EVIPaper.Found.R.DualFactors
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-!
# The transport point and growth at a differentiable logarithmic potential

codex. The finite logarithmic contact condition in LMS23, Corollary 3.5,
determines the transport point from the source gradient at every positive scale.
The extended potential is only required to be finite in a neighborhood of this point.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set Filter InnerProductSpace
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The transport point on the chosen differentiability set, with identity extension. -/
noncomputable def logMongeTarget (τ : ℝ) (f : E → EReal) (D : Set E) (x : E) : E := by
  classical
  exact if x ∈ D then x + radialArctan (τ • gradient (fun z ↦ (f z).toReal) x) else x

/-- The growth on the chosen differentiability set, with zero extension. -/
noncomputable def logMongeGrowth (τ : ℝ) (f : E → EReal) (D : Set E) (x : E) : ℝ≥0 := by
  classical
  exact if x ∈ D then Real.toNNReal ((dualSourceFactor τ (f x)).toReal *
    Real.sqrt (1 + τ ^ 2 * ‖gradient (fun z ↦ (f z).toReal) x‖ ^ 2)) else 0

variable {τ : ℝ} {f g : E → EReal} {D : Set E} {x y : E}

theorem logMongeTarget_of_mem (hx : x ∈ D) :
    logMongeTarget τ f D x = x + radialArctan (τ • gradient (fun z ↦ (f z).toReal) x) := by
  simp [logMongeTarget, hx]

theorem logMongeTarget_of_notMem (hx : x ∉ D) : logMongeTarget τ f D x = x := by
  simp [logMongeTarget, hx]

theorem logMongeGrowth_coe_of_mem (hx : x ∈ D) :
    (logMongeGrowth τ f D x : ℝ) = (dualSourceFactor τ (f x)).toReal *
      Real.sqrt (1 + τ ^ 2 * ‖gradient (fun z ↦ (f z).toReal) x‖ ^ 2) := by
  simp [logMongeGrowth, hx, Real.coe_toNNReal _ (mul_nonneg ENNReal.toReal_nonneg
    (Real.sqrt_nonneg _))]

theorem logMongeGrowth_of_notMem (hx : x ∉ D) : logMongeGrowth τ f D x = 0 := by
  simp [logMongeGrowth, hx]

theorem logMongeGrowth_pos (hx : x ∈ D) (hxt : f x ≠ ⊤) (hxb : f x ≠ ⊥) :
    0 < logMongeGrowth τ f D x := by
  apply NNReal.coe_pos.mp
  rw [logMongeGrowth_coe_of_mem hx]
  have hfac : 0 < (dualSourceFactor τ (f x)).toReal := by
    rw [← EReal.coe_toReal hxt hxb]
    simp only [dualSourceFactor, ← EReal.coe_mul, EReal.exp_coe,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_pos]
  exact mul_pos hfac (Real.sqrt_pos.2 (by positivity))

/-- The destination always lies strictly inside the interaction ball. -/
theorem dist_logMongeTarget_lt (τ : ℝ) (f : E → EReal) (D : Set E) (x : E) :
    dist x (logMongeTarget τ f D x) < Real.pi / 2 := by
  by_cases hx : x ∈ D
  · rw [logMongeTarget_of_mem hx, dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact norm_radialArctan_lt _
  · simpa [logMongeTarget_of_notMem hx] using (by positivity : (0 : ℝ) < Real.pi / 2)

theorem cos_dist_logMongeTarget (hx : x ∈ D) :
    Real.cos (dist x (logMongeTarget τ f D x)) =
      1 / Real.sqrt (1 + τ ^ 2 * ‖gradient (fun z ↦ (f z).toReal) x‖ ^ 2) := by
  rw [logMongeTarget_of_mem hx, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_radialArctan,
    Real.cos_arctan, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The growth times the clipped cosine gives the source factor on the active set. -/
theorem logMongeGrowth_mul_hopfLaxCos (hx : x ∈ D) :
    (logMongeGrowth τ f D x : ℝ) * hopfLaxCos (dist x (logMongeTarget τ f D x)) =
      (dualSourceFactor τ (f x)).toReal := by
  rw [hopfLaxCos, min_eq_left (dist_logMongeTarget_lt τ f D x).le, cos_dist_logMongeTarget hx,
    logMongeGrowth_coe_of_mem hx, one_div, mul_assoc, mul_inv_cancel₀, mul_one]
  positivity

/-- A finite short contact determines the target from the actual local gradient of the source. -/
theorem eq_logMongeTarget_of_mem_logFiniteContact (hτ : 0 < τ) (hx : x ∈ D)
    (hfin : ∀ᶠ z in 𝓝 x, f z ≠ ⊤ ∧ f z ≠ ⊥)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x)
    (hadm : ∀ z w, dist z w < Real.pi / 2 →
      g w ≤ f z + ((-Real.log (Real.cos (dist z w)) / τ : ℝ) : EReal))
    (hc : (x, y) ∈ logFiniteContact τ f g) : y = logMongeTarget τ f D x := by
  obtain ⟨hshort, a, b, ha, hb, he⟩ := hc
  change dist x y < Real.pi / 2 at hshort
  change f x = (a : EReal) at ha
  change g y = (b : EReal) at hb
  change b - a = -Real.log (Real.cos (dist x y)) / τ at he
  have hd (z : E) : ‖y - z‖ = dist z y := by rw [dist_comm, dist_eq_norm]
  rw [logMongeTarget_of_mem hx]
  apply (gradient_and_eq_add_radialArctan_of_contact hτ (by rwa [hd]) hfin
    hdiff.hasGradientAt (b := b) ?_ ?_).2
  · intro z hz
    rw [← hb, shortLogCosCost, hd]
    exact hadm z y (by rwa [hd] at hz)
  · rw [ha, shortLogCosCost, hd, ← EReal.coe_add]
    exact congrArg ((↑) : ℝ → EReal) (by linarith)

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

/-- The actual gradient of the real representative is Borel, with the usual total derivative at
points of nondifferentiability. -/
theorem measurable_logMongeGradient (f : E → EReal) :
    Measurable (gradient (fun z ↦ (f z).toReal)) :=
  (toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

theorem measurable_logMongeTarget [SecondCountableTopology E] (τ : ℝ) (f : E → EReal)
    (hD : MeasurableSet D) :
    Measurable (logMongeTarget τ f D) := by
  classical
  apply Measurable.ite hD _ measurable_id
  exact measurable_id.add (contDiff_radialArctan.continuous.measurable.comp
    (measurable_const.smul (measurable_logMongeGradient f)))

theorem measurable_logMongeGrowth (τ : ℝ) (hf : Measurable f) (hD : MeasurableSet D) :
    Measurable (logMongeGrowth τ f D) := by
  classical
  apply Measurable.ite hD _ measurable_const
  have hp := measurable_logMongeGradient f
  have hfac := ENNReal.measurable_toReal.comp ((measurable_dualSourceFactor τ).comp hf)
  fun_prop

end Measurability

end EVIPaper.LogEntropyTransport
