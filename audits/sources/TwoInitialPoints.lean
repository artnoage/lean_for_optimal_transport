/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec5.Cauchy

/-! Author: codex. The weighted comparison in LaM22 (5.21) for two initial points,
with the hypotheses of the revised Section 5 on each scheme and their common observers. -/

namespace Codex.LaM22
open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

private theorem weighted_dini {G E : ℝ → ℝ} {c T : ℝ}
    (hG : ContinuousOn G (Icc 0 T)) (hE : Integrable E)
    (hErc : ∀ x ∈ Ico 0 T, ContinuousWithinAt E (Ioi x) x)
    (hD : ∀ x ∈ Ico 0 T, ∀ r, c * G x + E x < r → ∃ᶠ y in 𝓝[>] x, slope G x y < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-c * t) * G t ≤ G 0 + ∫ x in (0 : ℝ)..t, Real.exp (-c * x) * E x := by
  have bound := exp_mul_sub_le_integral (G := G) (k := E) (c := -c) (c' := -c) ht.1
    (hG.mono (Icc_subset_Icc_right ht.2)) (hE.intervalIntegrable)
    (fun x hx ↦ hErc x ⟨hx.1, hx.2.trans_le ht.2⟩) (by
      intro a b ha hab hbt
      have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha (hbt.trans ht.2)
      have h := le_add_integral_of_dini (f := G) (h := fun r ↦ E r - -c * G r)
        (hG.mono hsub) (hE.integrableOn.sub ((hG.mono hsub).integrableOn_Icc.const_mul _))
        (fun x hx ↦ by
          have hxT : x ∈ Ico 0 T := ⟨ha.trans hx.1, hx.2.trans_le (hbt.trans ht.2)⟩
          exact (hErc x hxT).sub (continuousWithinAt_const.mul
            (tendsto_right_of_continuousOn hG hxT)))
        (fun x hx r hr ↦ hD x ⟨ha.trans hx.1, hx.2.trans_le (hbt.trans ht.2)⟩ r (by linarith))
        b ⟨hab.le, le_rfl⟩
      linarith)
  simp only [mul_zero, Real.exp_zero, one_mul, sub_self, zero_mul, add_zero] at bound
  linarith

variable {X : Type*} [MetricSpace X]

theorem comparison_two_initial {φ : X → EReal} {K A : Set X}
    {ℓ τ σ κ T : ℝ} {N M : ℕ} {U V : ℕ → X} {f g p q : ℕ → ℝ → X} {u w : ℝ → X}
    (hU : StandingOn φ K ℓ τ N U) (hV : StandingOn φ K ℓ σ M V)
    (hu : IsAdmInterp φ ℓ τ N U f u) (hw : IsAdmInterp φ ℓ σ M V g w)
    (hp : IsBackChoice N U p) (hq : IsBackChoice M V q)
    (hgeo : DerivGeomHyp κ A) (hA : ∀ n ≤ N, U n ∈ A) (hA' : ∀ n ≤ M, V n ∈ A)
    (hT : 0 < T) (hN : N = ⌈T / τ⌉₊) (hM : M = ⌈T / σ⌉₊) :
    let L := -2 * (ℓ + 1)
    let E := fun r ↦ schemeError φ ℓ κ τ T U f p r + schemeError φ ℓ κ σ T V g q r
    ∀ t ∈ Icc 0 T, Real.exp (L * t) * dist (u t) (w t) ≤
      dist (U 0) (V 0) + Real.sqrt (2 * ∫ r in (0 : ℝ)..T, Real.exp (2 * L * r) * E r) := by
  intro L E t ht
  let G := fun r ↦ 1 / 2 * dist (u r) (w r) ^ 2
  have hcG : ContinuousOn G (Icc 0 T) := continuousOn_const.mul
    ((continuousOn_dist_curves (hU.continuousOn_interp hu hT.le hN)
      (hV.continuousOn_interp hw hT.le hM)).pow 2)
  have hi₁ : Integrable (schemeError φ ℓ κ τ T U f p) := integrable_errorFunction _ _ _ _ _ _ _ _
  have hi₂ : Integrable (schemeError φ ℓ κ σ T V g q) := integrable_errorFunction _ _ _ _ _ _ _ _
  have hi : Integrable E := hi₁.add hi₂
  have hrc : ∀ x ∈ Ico 0 T, ContinuousWithinAt E (Ioi x) x := fun x hx ↦
    (errorFunction_continuousWithinAt _ _ _ _ _ _ _ hU.tau_pos hx.1 hx.2).add
      (errorFunction_continuousWithinAt _ _ _ _ _ _ _ hV.tau_pos hx.1 hx.2)
  have hb := weighted_dini (G := G) (c := 4 * (ℓ + 1)) hcG hi hrc
    (fun x hx r hr ↦ pair_dini hU hV hu hw hp hq hgeo hA hA' hN hM hx hr) ht
  have he₁ : ∀ x, 0 ≤ schemeError φ ℓ κ τ T U f p x :=
    errorFunction_nonneg _ _ _ _ _ _ _ _ hU.tau_pos hU.ell_nonneg hgeo.nonneg hU.small
      (fun n hn ↦ by
        have hn' : n + 1 < N := by rw [hN]; omega
        exact DeltaSq_nonneg (hp n hn').1 (hu.between (n + 1) hn').1
          (by rw [(hp n hn').2.1, (hu.between (n + 1) hn').2.1]))
  have he₂ : ∀ x, 0 ≤ schemeError φ ℓ κ σ T V g q x :=
    errorFunction_nonneg _ _ _ _ _ _ _ _ hV.tau_pos hV.ell_nonneg hgeo.nonneg hV.small
      (fun n hn ↦ by
        have hn' : n + 1 < M := by rw [hM]; omega
        exact DeltaSq_nonneg (hq n hn').1 (hw.between (n + 1) hn').1
          (by rw [(hq n hn').2.1, (hw.between (n + 1) hn').2.1]))
  let F := fun x ↦ Real.exp (2 * L * x) * E x
  have hF : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (Real.exp_pos _).le (add_nonneg (he₁ x) (he₂ x))
  have hiF : IntervalIntegrable F volume 0 T :=
    hi.intervalIntegrable.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hmono := intervalIntegral.integral_mono_interval (f := F) le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall hF) hiF
  have hI : 0 ≤ ∫ x in (0 : ℝ)..T, F x := intervalIntegral.integral_nonneg hT.le (fun x _ ↦ hF x)
  have hcoef : -(4 * (ℓ + 1)) = 2 * L := by dsimp [L]; ring
  rw [hcoef] at hb
  change Real.exp (2 * L * t) * G t ≤ G 0 + ∫ x in (0 : ℝ)..t, F x at hb
  dsimp only [G] at hb
  rw [hu.eq_zero (hN ▸ Nat.ceil_pos.mpr (div_pos hT hU.tau_pos)),
    hw.eq_zero (hM ▸ Nat.ceil_pos.mpr (div_pos hT hV.tau_pos))] at hb
  have hexp : Real.exp (2 * L * t) = Real.exp (L * t) ^ 2 := by
    rw [show 2 * L * t = L * t + L * t by ring, Real.exp_add, sq]
  rw [hexp] at hb
  have hsqrt := Real.sq_sqrt (show 0 ≤ 2 * ∫ x in (0 : ℝ)..T, F x by positivity)
  change Real.exp (L * t) * dist (u t) (w t) ≤
    dist (U 0) (V 0) + Real.sqrt (2 * ∫ x in (0 : ℝ)..T, F x)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (add_nonneg dist_nonneg (Real.sqrt_nonneg _))
  nlinarith [mul_nonneg (dist_nonneg (x := U 0) (y := V 0))
    (Real.sqrt_nonneg (2 * ∫ x in (0 : ℝ)..T, F x))]

#print axioms comparison_two_initial
end Codex.LaM22
