module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.LETMongeGeometry
public import EVIPaper.Found.E.BorelWeakDuality
import Mathlib.Tactic

/-!
# Monge coordinates for the transformed source potential

codex. The two expressions in LMS23 (3.34) hold at every differentiability point
of a locally finite logarithmic potential, for arbitrary positive scale.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Filter
open scoped Topology NNReal

theorem dualSourceFactor_toReal_of_finite (τ : ℝ) {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    (dualSourceFactor τ a).toReal = Real.exp (2 * τ * a.toReal) := by
  lift a to ℝ using ⟨ht, hb⟩
  simp only [dualSourceFactor, ← EReal.coe_mul, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), EReal.toReal_coe]

theorem dualSourcePotential_toReal_of_finite (τ : ℝ) {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    (dualSourcePotential τ a).toReal = (Real.exp (2 * τ * a.toReal) - 1) / (2 * τ) := by
  lift a to ℝ using ⟨ht, hb⟩
  simp only [dualSourcePotential, dualSourceFactor, ← EReal.coe_mul, EReal.exp_coe,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _), ← EReal.coe_one, ← EReal.coe_sub,
    EReal.toReal_coe, div_eq_mul_inv]

private theorem hasDerivAt_sourceTransform {τ : ℝ} (hτ : 0 < τ) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.exp (2 * τ * t) - 1) / (2 * τ))
      (Real.exp (2 * τ * a)) a := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * τ * t) (2 * τ) a := by
    simpa using (hasDerivAt_id a).const_mul (2 * τ)
  convert (hd.exp.sub_const 1).div_const (2 * τ) using 1
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ : ℝ} {f : E → EReal} {D : Set E} {x : E}

/-- The derivative of the actual transformed extended potential on a neighborhood of finiteness. -/
theorem hasGradientAt_dualSourcePotential_toReal (hτ : 0 < τ)
    (hfin : ∀ᶠ z in 𝓝 x, f z ≠ ⊤ ∧ f z ≠ ⊥)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) :
    HasGradientAt (fun z ↦ (dualSourcePotential τ (f z)).toReal)
      ((dualSourceFactor τ (f x)).toReal • gradient (fun z ↦ (f z).toReal) x) x := by
  have hx := hfin.self_of_nhds
  rw [dualSourceFactor_toReal_of_finite τ hx.1 hx.2]
  have hreal : HasGradientAt
      (fun z ↦ (Real.exp (2 * τ * (f z).toReal) - 1) / (2 * τ))
      (Real.exp (2 * τ * (f x).toReal) • gradient (fun z ↦ (f z).toReal) x) x := by
    simp only [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasDerivAt_sourceTransform hτ _).comp_hasFDerivAt x hdiff.hasGradientAt.hasFDerivAt
  apply hreal.congr_of_eventuallyEq
  filter_upwards [hfin] with z hz
  exact dualSourcePotential_toReal_of_finite τ hz.1 hz.2

/-- The map and the squared growth in the coordinates of the actual transformed potential. -/
theorem logMonge_coordinates_dualSourcePotential (hτ : 0 < τ) (hx : x ∈ D)
    (hfin : ∀ᶠ z in 𝓝 x, f z ≠ ⊤ ∧ f z ≠ ⊥)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) :
    let ξ := fun z ↦ (dualSourcePotential τ (f z)).toReal
    logMongeTarget τ f D x = x + radialArctan ((τ / (1 + 2 * τ * ξ x)) • gradient ξ x) ∧
      (logMongeGrowth τ f D x : ℝ) ^ 2 = (1 + 2 * τ * ξ x) ^ 2 + τ ^ 2 * ‖gradient ξ x‖ ^ 2 := by
  dsimp only
  have hlocal := hfin.self_of_nhds
  have hfactor := dualSourceFactor_toReal_of_finite τ hlocal.1 hlocal.2
  have hpos : 0 < (dualSourceFactor τ (f x)).toReal := hfactor ▸ Real.exp_pos _
  have hscale : 1 + 2 * τ * (dualSourcePotential τ (f x)).toReal =
      (dualSourceFactor τ (f x)).toReal := by
    rw [dualSourcePotential_toReal_of_finite τ hlocal.1 hlocal.2, hfactor]
    field_simp
    ring
  rw [hscale, (hasGradientAt_dualSourcePotential_toReal hτ hfin hdiff).gradient,
    logMongeTarget_of_mem hx, smul_smul, div_mul_cancel₀ _ hpos.ne', logMongeGrowth_coe_of_mem hx,
    mul_pow, Real.sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
  exact ⟨rfl, by ring⟩

end EVIPaper.LogEntropyTransport
