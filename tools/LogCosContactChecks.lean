/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.LogCosContact

/-! codex. The zero displacement, the angular cutoff and a nonzero finite contact. -/

open EVIPaper Filter Set
open scoped Topology

namespace LogCosContactChecks

/-- The radial cost has zero gradient when the two points coincide, in every dimension. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ : ℝ} (hτ : 0 < τ) : HasGradientAt (shortLogCosCost τ) (0 : E) 0 := by
  simpa using hasGradientAt_shortLogCosCost hτ (v := (0 : E)) (by rw [norm_zero]; exact Real.pi_div_two_pos)

/-- A finite contact with zero displacement forces zero source gradient. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ b : ℝ} (hτ : 0 < τ) {ψ : E → EReal} {x p : E}
    (hfin : ∀ᶠ z in 𝓝 x, ψ z ≠ ⊤ ∧ ψ z ≠ ⊥)
    (hψ : HasGradientAt (fun z ↦ (ψ z).toReal) p x)
    (hbelow : ∀ z, ‖x - z‖ < Real.pi / 2 →
      (b : EReal) ≤ ψ z + (shortLogCosCost τ (x - z) : EReal))
    (htouch : ψ x = (b : EReal)) : p = 0 := by
  have hxy : ‖x - x‖ < Real.pi / 2 := by simpa using half_pos Real.pi_pos
  obtain ⟨hp, _⟩ := gradient_and_eq_add_radialArctan_of_contact hτ hxy hfin hψ hbelow
    (by simpa [shortLogCosCost] using htouch)
  simpa using hp

/-- At exactly π/2, the canonical cost is already infinite. -/
example : LogEntropyTransport.cost ((0 : ℝ), Real.pi / 2) = ⊤ := by
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    rw [dist_zero_left, Real.norm_eq_abs, abs_of_pos Real.pi_div_two_pos]
  rw [LogEntropyTransport.cost, hd, ite_eq_right (lt_irrefl _)]

private noncomputable def a : ℝ := Real.pi / 4

private theorem a_pos : 0 < a := by unfold a; positivity

private theorem a_short : ‖a - 0‖ < Real.pi / 2 := by
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos a_pos]
  unfold a
  linarith [Real.pi_pos]

private noncomputable def source (z : ℝ) : EReal :=
  if ‖a - z‖ < Real.pi / 2 then ((-shortLogCosCost 2 (a - z) : ℝ) : EReal) else ⊤

private noncomputable def target (y : ℝ) : EReal := if y = a then 0 else ⊥

private theorem source_eq_near :
    ∀ᶠ z in 𝓝 (0 : ℝ), source z = ((-shortLogCosCost 2 (a - z) : ℝ) : EReal) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℝ), ‖a - z‖ < Real.pi / 2 :=
    ((continuous_const.sub continuous_id).norm.continuousAt).eventually_lt_const a_short
  filter_upwards [h] with z hz
  rw [source, ite_eq_left hz]

private theorem source_differentiable :
    DifferentiableAt ℝ (fun z ↦ (source z).toReal) 0 := by
  have hc := (hasGradientAt_shortLogCosCost (by norm_num : (0 : ℝ) < 2) a_short).differentiableAt
  have haff : DifferentiableAt ℝ (fun z : ℝ ↦ a - z) 0 :=
    (differentiableAt_const _).sub differentiableAt_id
  have hcomp := (hc.comp 0 haff).neg
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [source_eq_near] with z hz
  rw [hz, EReal.toReal_coe]
  rfl

private theorem source_finite : ∀ᶠ z in 𝓝 (0 : ℝ), source z ≠ ⊤ ∧ source z ≠ ⊥ := by
  filter_upwards [source_eq_near] with z hz
  rw [hz]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private theorem admissible (z y : ℝ) (h : ‖y - z‖ < Real.pi / 2) :
    target y ≤ source z + (((LogEntropyTransport.cost (z, y)).toReal / (2 * 2) : ℝ) : EReal) := by
  by_cases hy : y = a
  · subst y
    rw [← shortLogCosCost_eq_letCost 2 h]
    rw [target, ite_eq_left rfl, source, ite_eq_left h, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  · simp [target, hy]

private theorem contact_at_a : a ∈ finiteLETContactSet 2 source target 0 := by
  refine ⟨a_short, 0, by simp [target], ?_⟩
  rw [← shortLogCosCost_eq_letCost 2 a_short, source_eq_near.self_of_nhds, ← EReal.coe_add]
  simp

/-- At scale two the contact is π/4 to the right of the source and its gradient is +1/2.
The source takes +∞ on the cutoff and the target equals −∞ off the contact point. -/
theorem nonzero_contact_and_orientation :
    gradient (fun z ↦ (source z).toReal) 0 = (1 / 2 : ℝ) ∧
    finiteLETContactSet 2 source target 0 = {Real.pi / 4} ∧ source (a + Real.pi / 2) = ⊤ := by
  obtain ⟨hgrad, _⟩ := gradient_and_eq_add_radialArctan_of_contact (by norm_num : (0 : ℝ) < 2)
    a_short source_finite source_differentiable.hasGradientAt (b := 0)
    (fun z hz ↦ by simpa only [target, ite_true, EReal.coe_zero, shortLogCosCost_eq_letCost 2 hz]
      using admissible z a hz) (by rw [source_eq_near.self_of_nhds, ← EReal.coe_add]; simp)
  have hvalue : gradient (fun z ↦ (source z).toReal) 0 = (1 / 2 : ℝ) := by
    rw [hgrad, sub_zero, radialTan, Real.norm_eq_abs, abs_of_pos a_pos, smul_eq_mul, smul_eq_mul]
    change (2 : ℝ)⁻¹ * (Real.tan (Real.pi / 4) / a * a) = 1 / 2
    rw [Real.tan_pi_div_four, div_mul_cancel₀ _ a_pos.ne']
    norm_num
  refine ⟨hvalue, ?_, ?_⟩
  · change finiteLETContactSet 2 source target 0 = {a}
    have hsub := finiteLETContactSet_subset_singleton (by norm_num : (0 : ℝ) < 2)
      source_finite source_differentiable admissible
    have hpoint := hsub contact_at_a
    rw [← Set.mem_singleton_iff.mp hpoint] at hsub
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr contact_at_a)
  · have hn : ‖a - (a + Real.pi / 2)‖ = Real.pi / 2 := by
      rw [show a - (a + Real.pi / 2) = -(Real.pi / 2) by ring, norm_neg,
        Real.norm_eq_abs, abs_of_pos Real.pi_div_two_pos]
    rw [source, hn, ite_eq_right (lt_irrefl _)]

end LogCosContactChecks

#print axioms LogCosContactChecks.nonzero_contact_and_orientation
