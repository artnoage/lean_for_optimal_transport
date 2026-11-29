module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geodesic

/-! codex. A closed-interval speed bound and interior calibration identify the
distance between the specified endpoints of a curve. -/

@[expose] public section

namespace EVIPaper.Sec2

open Set

/-- A curve with squared speed bounded by `c` on the closed interval and attained
on every increasing interior pair is a geodesic of squared speed `c`. -/
theorem isGeodesic_of_dist_sq_bounds {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {c : ℝ} (hc : 0 ≤ c)
    (hupper : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      dist (γ a) (γ b) ^ 2 ≤ (b - a) ^ 2 * c)
    (hlower : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (b - a) ^ 2 * c ≤ dist (γ a) (γ b) ^ 2) :
    IsGeodesic γ ∧ dist (γ 0) (γ 1) ^ 2 = c := by
  let I := Icc (0 : ℝ) 1
  let J := Ioo (0 : ℝ) 1
  have hJI : J ⊆ I := Ioo_subset_Icc_self
  have hL : LipschitzOnWith (Real.sqrt c).toNNReal γ I := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq]
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hc, sq_abs, mul_comm c, ← neg_sq (b - a), neg_sub]
      using hupper a ha b hb
  have hdist (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) :
      dist (γ a) (γ b) ^ 2 = (b - a) ^ 2 * c := by
    apply (hupper a (hJI ha) b (hJI hb)).antisymm
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlower a b ha.1 hab hb.2
    · simp
    · simpa only [dist_comm (γ b), ← neg_sq (a - b), neg_sub] using hlower b a hb.1 hba ha.2
  let f := fun p : ℝ × ℝ ↦ dist (γ p.1) (γ p.2) ^ 2
  let g := fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2 * c
  have hfst : MapsTo Prod.fst (I ×ˢ I) I := fun _ hx ↦ hx.1
  have hsnd : MapsTo Prod.snd (I ×ˢ I) I := fun _ hx ↦ hx.2
  have hf : ContinuousOn f (I ×ˢ I) :=
    (continuous_dist.comp_continuousOn
      ((hL.continuousOn.comp continuous_fst.continuousOn hfst).prodMk
        (hL.continuousOn.comp continuous_snd.continuousOn hsnd))).pow 2
  have hg : ContinuousOn g (I ×ˢ I) :=
    (((continuous_snd.sub continuous_fst).pow 2).mul continuous_const).continuousOn
  have hinter : EqOn f g (J ×ˢ J) := fun p hp ↦ hdist p.1 p.2 hp.1 hp.2
  have hdense : I ×ˢ I ⊆ closure (J ×ˢ J) := by
    simp only [I, J, closure_prod_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1), Subset.rfl]
  have hall := hinter.of_subset_closure hf hg (Set.prod_mono hJI hJI) hdense
  have hends : dist (γ 0) (γ 1) ^ 2 = c := by
    simpa [f, g] using hall (show (0, 1) ∈ I ×ˢ I from ⟨zero_mem_unit, one_mem_unit⟩)
  refine ⟨⟨fun a ha b hb ↦ ?_⟩, hends⟩
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, sq_abs, hends]
  exact hall (show (a, b) ∈ I ×ˢ I from ⟨ha, hb⟩)

end EVIPaper.Sec2
