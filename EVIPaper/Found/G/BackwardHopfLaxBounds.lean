module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.BackwardHopfLax
public import EVIPaper.Found.G.HopfLaxSpatial
import Mathlib.Tactic

/-! codex. Order bounds, persistence of the ceiling and spatial regularity for the backward
Hopf–Lax operator. In LMS23 Corollary 4.2, physical time `t` means elapsed time `1 - t`. -/

@[expose] public section

namespace EVIPaper

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- A constant terminal value, including either infinity, evolves by the reflected scalar kernel. -/
theorem backwardHopfLax_const {τ : ℝ} (hτ : 0 < τ) (v : EReal) (x : X) :
    backwardHopfLax τ (fun _ ↦ v) x = -hopfLaxKernel τ 1 (-v) := by
  exact congrArg Neg.neg (forwardHopfLax_const hτ (-v) x)

/-- Comparison with the constant evolutions from the two extended endpoints `-b` and `-a`. -/
theorem backwardHopfLax_sharp_bounds {τ : ℝ} (hτ : 0 < τ) {u : X → EReal} {a b : EReal}
    (hlo : ∀ y, -b ≤ u y) (hhi : ∀ y, u y ≤ -a) (x : X) :
    -hopfLaxKernel τ 1 b ≤ backwardHopfLax τ u x ∧
      backwardHopfLax τ u x ≤ -hopfLaxKernel τ 1 a := by
  obtain ⟨ha, hb⟩ := forwardHopfLax_sharp_bounds hτ (-u)
    (fun y ↦ EReal.le_neg.mp (hhi y)) (fun y ↦ EReal.neg_le.mp (hlo y)) x
  exact ⟨EReal.neg_le_neg_iff.mpr hb, EReal.neg_le_neg_iff.mpr ha⟩

/-- The full chain (4.31), with the two negated kernels and the physical-time denominators. -/
theorem backwardHopfLax_physical_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} {a b : EReal} (ha : ((-1 / 2 : ℝ) : EReal) ≤ a)
    (hlo : ∀ y, -b ≤ u y) (hhi : ∀ y, u y ≤ -a) (x : X) :
    ((-1 / (2 * (1 - t)) : ℝ) : EReal) ≤ -hopfLaxKernel (1 - t) 1 b ∧
      -hopfLaxKernel (1 - t) 1 b ≤ backwardHopfLax (1 - t) u x ∧
      backwardHopfLax (1 - t) u x ≤ -hopfLaxKernel (1 - t) 1 a ∧
      -hopfLaxKernel (1 - t) 1 a ≤ ((1 / (2 * t) : ℝ) : EReal) := by
  have hτ := sub_pos.mpr ht'
  have hτ' : 1 - t < 1 := by linarith
  obtain ⟨hl, hu⟩ := backwardHopfLax_sharp_bounds hτ hlo hhi x
  refine ⟨?_, hl, hu, ?_⟩
  · simpa only [neg_div, EReal.coe_neg] using
      EReal.neg_le_neg_iff.mpr (hopfLaxKernel_le_cap hτ 1 b)
  · have h := EReal.neg_le_neg_iff.mpr (hopfLaxKernel_mono hτ zero_le_one ha)
    rw [hopfLaxKernel_floor hτ hτ'] at h
    simpa only [show 1 - (1 - t) = t by ring, neg_div, EReal.coe_neg, neg_neg] using h

/-- Every interior backward value lies between the two universal finite bounds. -/
theorem backwardHopfLax_real_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    ((-1 / (2 * (1 - t)) : ℝ) : EReal) ≤ backwardHopfLax (1 - t) u x ∧
      backwardHopfLax (1 - t) u x ≤ ((1 / (2 * t) : ℝ) : EReal) := by
  obtain ⟨hl, hh⟩ := forwardHopfLax_real_bounds (sub_pos.mpr ht') (by linarith)
    (neg_terminal_ge_half hu) x
  simpa only [backwardHopfLax, show 1 - (1 - t) = t by ring, neg_div, EReal.coe_neg, neg_neg]
    using And.intro (EReal.neg_le_neg_iff.mpr hh) (EReal.neg_le_neg_iff.mpr hl)

theorem backwardHopfLax_ne_top_and_ne_bot {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    backwardHopfLax (1 - t) u x ≠ ⊤ ∧ backwardHopfLax (1 - t) u x ≠ ⊥ := by
  obtain ⟨hl, hh⟩ := backwardHopfLax_real_bounds ht ht' hu x
  exact ⟨(hh.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe _).trans_le hl).ne'⟩

/-- An upper semicontinuous terminal datum reaches the ceiling at exactly the same base
points at every interior time. This is (4.32). -/
theorem backwardHopfLax_eq_ceiling_iff {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u : Y → EReal} (hu : UpperSemicontinuous u)
    (hu₁ : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) (x : Y) :
    backwardHopfLax (1 - t) u x = ((1 / (2 * t) : ℝ) : EReal) ↔
      u x = ((1 / 2 : ℝ) : EReal) := by
  have h := forwardHopfLax_eq_floor_iff (sub_pos.mpr ht') (by linarith)
    (lowerSemicontinuous_neg_terminal hu) (neg_terminal_ge_half hu₁) x
  simp only [show 1 - (1 - t) = t by ring, neg_div, EReal.coe_neg, Pi.neg_apply, neg_inj] at h
  constructor
  · intro hx
    exact h.mp (by simpa only [backwardHopfLax, neg_neg] using congrArg Neg.neg hx)
  · intro hx
    simpa only [backwardHopfLax, neg_neg] using congrArg Neg.neg (h.mpr hx)

/-- Reflection preserves the stronger Lipschitz bound Λ/2 on every pseudometric base. -/
theorem lipschitzWith_backwardHopfLax {τ a : ℝ} (hτ : 0 < τ) (hD : 0 < 1 + 2 * τ * a)
    {u : X → EReal} (hu : ∀ y, u y ≤ -(a : EReal)) :
    LipschitzWith (Real.toNNReal (hopfLaxLambda τ a / 2))
      (fun x ↦ (backwardHopfLax τ u x).toReal) := by
  have h := lipschitzWith_forwardHopfLax hτ hD (u := -u) (fun y ↦ EReal.le_neg.mp (hu y))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [backwardHopfLax, EReal.toReal_neg_eq, dist_neg_neg] using h.dist_le_mul x y

/-- The semiconvexity estimate with the constant from the terminal upper bound. -/
theorem convexOn_backwardHopfLax_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ a : ℝ} (hτ : 0 < τ) (hD : 0 < 1 + 2 * τ * a)
    {u : E → EReal} (hu : ∀ y, u y ≤ -(a : EReal)) :
    ConvexOn ℝ univ (fun x ↦ (backwardHopfLax τ u x).toReal + hopfLaxLambda τ a / 2 * ‖x‖ ^ 2) := by
  have h := concaveOn_forwardHopfLax_sub_norm_sq hτ hD (u := -u) (fun y ↦ EReal.le_neg.mp (hu y))
  convert h.neg using 1
  funext x
  simp only [Pi.neg_apply, backwardHopfLax, EReal.toReal_neg_eq]
  ring

/-- At an interior physical time, the function is Λ-Lipschitz and Λ-semiconvex as in
Corollary 4.2(2). Here Λ is computed using the elapsed time and the terminal ceiling `-a`. -/
theorem backwardHopfLax_spatial_regularity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : -1 / 2 ≤ a)
    {u : E → EReal} (hu : ∀ y, u y ≤ -(a : EReal)) :
    LipschitzWith (Real.toNNReal (hopfLaxLambda (1 - t) a))
        (fun x ↦ (backwardHopfLax (1 - t) u x).toReal) ∧
      ConvexOn ℝ univ (fun x ↦ (backwardHopfLax (1 - t) u x).toReal +
        hopfLaxLambda (1 - t) a / 2 * ‖x‖ ^ 2) := by
  have hτ := sub_pos.mpr ht'
  have hD : 0 < 1 + 2 * (1 - t) * a := by
    nlinarith only [ht, mul_nonneg hτ.le (sub_nonneg.mpr ha)]
  have hΛ : 0 ≤ hopfLaxLambda (1 - t) a := div_nonneg zero_le_one (mul_nonneg hτ.le hD.le)
  exact ⟨(lipschitzWith_backwardHopfLax hτ hD hu).weaken (Real.toNNReal_mono (by linarith)),
    convexOn_backwardHopfLax_add_norm_sq hτ hD hu⟩

/-- Terminal data constantly equal to −∞ evolve to the universal floor at positive elapsed time. -/
theorem backwardHopfLax_of_forall_eq_bot {τ : ℝ} (hτ : 0 < τ) {u : X → EReal}
    (hu : ∀ y, u y = ⊥) (x : X) :
    backwardHopfLax τ u x = ((-1 / (2 * τ) : ℝ) : EReal) := by
  rw [show u = fun _ ↦ ⊥ from funext hu, backwardHopfLax_const hτ]
  simp only [EReal.neg_bot, hopfLaxKernel_top, neg_div, EReal.coe_neg]

/-- The all-bottom terminal case has both Lipschitz and semiconvexity constant zero. -/
theorem backwardHopfLax_spatial_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) {u : E → EReal} (hu : ∀ y, u y = ⊥) :
    LipschitzWith 0 (fun x ↦ (backwardHopfLax τ u x).toReal) ∧
      ConvexOn ℝ univ (fun x ↦ (backwardHopfLax τ u x).toReal) := by
  have hc : (fun x ↦ (backwardHopfLax τ u x).toReal) = fun _ : E ↦ -1 / (2 * τ) := by
    funext x
    rw [backwardHopfLax_of_forall_eq_bot hτ hu, EReal.toReal_coe]
  rw [hc]
  exact ⟨LipschitzWith.const _, convexOn_const _ convex_univ⟩

end EVIPaper
