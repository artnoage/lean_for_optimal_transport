module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
The determinant of a radial derivative and strict one-dimensional contact for
the radial transport in the proof of Theorem 3.16 (Lemmas 145.3 and 145.4).

Proofs by antigravity. Canonical integration and verification by codex.
-/

@[expose] public section

namespace EVIPaper.RadialContact

open Set Filter Topology Real

/-- Determinant of the rank-1 radial derivative `h ↦ a • h + b • (⟪v, h⟫ • v)`. -/
theorem rankOne_radial_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) (a b : ℝ) :
    let L : E →ₗ[ℝ] E :=
      a • LinearMap.id + b • (innerSL ℝ v).toLinearMap.smulRight v
    LinearMap.det L = (a + b * ‖v‖ ^ 2) * a ^ (Module.finrank ℝ E - 1) := by
  intro L
  let S : Submodule ℝ E := ℝ ∙ v
  have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hv
  let e₀ : E := ‖v‖⁻¹ • v
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let bPerp := stdOrthonormalBasis ℝ Sᗮ
  let n := Module.finrank ℝ Sᗮ
  have hdim : Module.finrank ℝ E = n + 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    omega
  -- Construct an explicit basis `Option (Fin n) → E` (`none ↦ e₀`, `some i ↦ bPerp i`).
  let f : Option (Fin n) → E := fun o ↦ match o with
    | none => e₀
    | some i => (bPerp i : E)
  have hf_ortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (⟨⟩ | i) (⟨⟩ | j)
    · simp [f, he₀_norm]
    · simp only [f, reduceCtorEq, ite_false]
      have hmem : (bPerp j : E) ∈ Sᗮ := (bPerp j).2
      have hvS : e₀ ∈ S := Submodule.smul_mem S _ (Submodule.mem_span_singleton_self v)
      exact (Submodule.mem_orthogonal S _).mp hmem e₀ hvS
    · simp only [f, reduceCtorEq, ite_false]
      have hmem : (bPerp i : E) ∈ Sᗮ := (bPerp i).2
      have hvS : e₀ ∈ S := Submodule.smul_mem S _ (Submodule.mem_span_singleton_self v)
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S _).mp hmem e₀ hvS
    · simp only [f, Option.some.injEq]
      exact orthonormal_iff_ite.mp bPerp.orthonormal i j
  have hcard : Fintype.card (Option (Fin n)) = Module.finrank ℝ E := by
    simp [hdim]
  let B : Module.Basis (Option (Fin n)) ℝ E := basisOfLinearIndependentOfCardEqFinrank
    hf_ortho.linearIndependent hcard
  have hBf : ∀ o, B o = f o := fun o ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hf_ortho.linearIndependent hcard) o
  have hL_none : L (B none) = (a + b * ‖v‖ ^ 2) • B none := by
    rw [hBf none]
    dsimp [f, L, e₀]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
      show ‖v‖ ^ 2 / ‖v‖ = ‖v‖ by field_simp [norm_ne_zero_iff.mpr hv]]
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hv]
  have hL_some (i : Fin n) : L (B (some i)) = a • B (some i) := by
    rw [hBf (some i)]
    dsimp [f, L]
    have h0 : inner ℝ v (bPerp i : E) = 0 :=
      (Submodule.mem_orthogonal S _).mp (bPerp i).2 v (Submodule.mem_span_singleton_self v)
    simp [h0]
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B L = Matrix.diagonal (fun o : Option (Fin n) ↦
      match o with
      | none => a + b * ‖v‖ ^ 2
      | some _ => a) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | none =>
      rw [hL_none, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      cases i with
      | none => simp
      | some _ => simp
    | some k =>
      rw [hL_some k, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      cases i with
      | none => simp
      | some j' =>
        by_cases hkj : k = j' <;> simp [hkj, eq_comm]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_option, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hn : Module.finrank ℝ E - 1 = n := by omega
  rw [hn]

/-- Fréchet derivative of a radial scale away from its center. (codex) -/
theorem hasFDerivAt_radialScale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : v ≠ 0) {ψ : ℝ → ℝ} {k : ℝ} (hψ : HasDerivAt ψ k ‖v‖) :
    HasFDerivAt (fun x : E ↦ ψ ‖x‖ • x)
      (ψ ‖v‖ • ContinuousLinearMap.id ℝ E + ((k / ‖v‖) • innerSL ℝ v).smulRight v) v := by
  have hn : HasFDerivAt (fun x : E ↦ ‖x‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
    have hs := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    have ha : 1 / (2 * ‖v‖) + 1 / (2 * ‖v‖) = ‖v‖⁻¹ := by field_simp; norm_num
    simpa only [Real.sqrt_sq (norm_nonneg _), two_smul, smul_add, ← add_smul, ha] using hs
  have h := (hψ.comp_hasFDerivAt v hn).smul (hasFDerivAt_id v)
  change HasFDerivAt (fun x : E ↦ ψ ‖x‖ • x)
    (ψ ‖v‖ • ContinuousLinearMap.id ℝ E + (k • ‖v‖⁻¹ • innerSL ℝ v).smulRight v) v at h
  simpa only [smul_smul, div_eq_mul_inv] using h

/-- Jacobian of `v ↦ ψ ‖v‖ • v`. Its eigenvalues are the radial derivative of
`u ↦ u * ψ u` and the tangential factor `ψ u` with multiplicity `dim E - 1`. (codex) -/
theorem det_fderiv_radialScale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) {ψ : ℝ → ℝ} {k : ℝ}
    (hψ : HasDerivAt ψ k ‖v‖) :
    (fderiv ℝ (fun x : E ↦ ψ ‖x‖ • x) v).det =
      (ψ ‖v‖ + ‖v‖ * k) * ψ ‖v‖ ^ (Module.finrank ℝ E - 1) := by
  rw [(hasFDerivAt_radialScale hv hψ).fderiv]
  have hl : (ψ ‖v‖ • ContinuousLinearMap.id ℝ E +
      ((k / ‖v‖) • innerSL ℝ v).smulRight v).toLinearMap =
      ψ ‖v‖ • LinearMap.id + (k / ‖v‖) • (innerSL ℝ v).toLinearMap.smulRight v := by
    ext x
    simp [smul_smul]
  have he : k / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * k := by field_simp [norm_ne_zero_iff.mpr hv]
  change LinearMap.det _ = _
  rw [hl, rankOne_radial_det hv, he]

/-! ### Strict one-dimensional contact -/

/-- 1D strict concavity contact inequality on `(-r_*, r_*)` for either sign of `β`. -/
theorem radial_contact_strict {τ β r_star u u' : ℝ}
    (hr_star : 0 < r_star) (hr_pi : 9 * r_star < 2 * Real.pi)
    (hτβ : |τ * β| ≤ 1 / 4)
    (hu0 : 0 ≤ u) (hu : u < r_star) (hu'0 : 0 ≤ u') (hu' : u' < r_star) :
    let ρ₀ := u - arctan (τ * β * u)
    τ * β / 2 * u' ^ 2 + log (cos (ρ₀ - u')) ≤ τ * β / 2 * u ^ 2 + log (cos (ρ₀ - u)) ∧
    (τ * β / 2 * u' ^ 2 + log (cos (ρ₀ - u')) = τ * β / 2 * u ^ 2 + log (cos (ρ₀ - u)) →
      u' = u) := by
  intro ρ₀
  have abs_arctan_le : ∀ x : ℝ, |arctan x| ≤ |x| := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg (arctan_nonneg.mpr h), abs_of_nonneg h]
      exact arctan_le_self h
    · have hneg : arctan x ≤ 0 := by
        have := arctan_nonneg.mpr (neg_nonneg.mpr h)
        rw [arctan_neg] at this; linarith
      rw [abs_of_nonpos hneg, abs_of_nonpos h, ← arctan_neg]
      exact arctan_le_self (neg_nonneg.mpr h)
  have habs_arg_u : |arctan (τ * β * u)| ≤ u / 4 := by
    refine (abs_arctan_le _).trans ?_
    rw [abs_mul, abs_of_nonneg hu0]; nlinarith
  have hρ_le : |ρ₀| ≤ 5 / 4 * r_star := by
    exact abs_le.mpr ⟨by linarith [le_abs_self (arctan (τ * β * u))],
      by linarith [neg_abs_le (arctan (τ * β * u))]⟩
  have hcos_pos : ∀ r ∈ Ioo (-r_star) r_star, 0 < cos (ρ₀ - r) := by
    intro r hr
    have hbd : |ρ₀ - r| < Real.pi / 2 := by
      have h1 : |r| < r_star := abs_lt.mpr hr
      calc |ρ₀ - r| ≤ |ρ₀| + |r| := abs_sub _ _
        _ < 5 / 4 * r_star + r_star := by linarith
        _ = 9 / 4 * r_star := by ring
        _ < Real.pi / 2 := by linarith
    exact cos_pos_of_mem_Ioo (abs_lt.mp hbd)
  let h (r : ℝ) : ℝ := τ * β / 2 * r ^ 2 + log (cos (ρ₀ - r))
  let h' (r : ℝ) : ℝ := τ * β * r + tan (ρ₀ - r)
  have ha_deriv (r : ℝ) : HasDerivAt (fun x : ℝ ↦ ρ₀ - x) (-1) r :=
    (hasDerivAt_id r).const_sub ρ₀
  have hderiv : ∀ r ∈ Ioo (-r_star) r_star, HasDerivAt h (h' r) r := by
    intro r hr
    have hc := (hcos_pos r hr).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ τ * β / 2 * x ^ 2) (τ * β * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (τ * β / 2) using 1; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ cos (ρ₀ - x)) (sin (ρ₀ - r)) r := by
      have hc' := (hasDerivAt_cos (ρ₀ - r)).comp r (ha_deriv r)
      have heq : (cos ∘ fun x : ℝ ↦ ρ₀ - x) = fun x : ℝ ↦ cos (ρ₀ - x) := rfl
      rw [heq] at hc'
      convert hc' using 1; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ log (cos (ρ₀ - x))) (tan (ρ₀ - r)) r := by
      convert h2.log hc using 1
      rw [tan_eq_sin_div_cos]
    exact h1.add h3
  have hderiv2 : ∀ r ∈ Ioo (-r_star) r_star,
      HasDerivAt h' (τ * β - 1 / cos (ρ₀ - r) ^ 2) r := by
    intro r hr
    have hc := (hcos_pos r hr).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ τ * β * x) (τ * β) r := by
      simpa using (hasDerivAt_id r).const_mul (τ * β)
    have h2 : HasDerivAt (fun x : ℝ ↦ tan (ρ₀ - x)) (-(1 / cos (ρ₀ - r) ^ 2)) r := by
      have ht' := (hasDerivAt_tan hc).comp r (ha_deriv r)
      have heq : (tan ∘ fun x : ℝ ↦ ρ₀ - x) = fun x : ℝ ↦ tan (ρ₀ - x) := rfl
      rw [heq] at ht'
      convert ht' using 1; ring
    have hsum : HasDerivAt h' (τ * β + -(1 / cos (ρ₀ - r) ^ 2)) r := h1.add h2
    exact hsum.congr_deriv (by ring)
  have h'u : h' u = 0 := by
    dsimp [h', ρ₀]
    rw [show u - arctan (τ * β * u) - u = -arctan (τ * β * u) by ring, tan_neg, tan_arctan]
    ring
  have h'anti : StrictAntiOn h' (Ioo (-r_star) r_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun r hr ↦ (hderiv2 r hr).continuousAt.continuousWithinAt) ?_
    intro r hr
    have hr' : r ∈ Ioo (-r_star) r_star := interior_subset hr
    rw [(hderiv2 r hr').deriv]
    have hcos_le : cos (ρ₀ - r) ^ 2 ≤ 1 := by
      nlinarith [cos_le_one (ρ₀ - r), neg_one_le_cos (ρ₀ - r)]
    have hsec : 1 ≤ 1 / cos (ρ₀ - r) ^ 2 :=
      (one_le_div (sq_pos_of_pos (hcos_pos r hr'))).mpr hcos_le
    linarith [le_abs_self (τ * β)]
  have humem : u ∈ Ioo (-r_star) r_star := ⟨by linarith, hu⟩
  have hu'mem : u' ∈ Ioo (-r_star) r_star := ⟨by linarith, hu'⟩
  have hlt : ∀ r ∈ Ioo (-r_star) r_star, r ≠ u → h r < h u := by
    intro r hr hne
    rcases lt_or_gt_of_ne hne with hru | hur
    · have hmono : StrictMonoOn h (Icc r u) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun x hx ↦ (hderiv x ⟨by linarith [hr.1, hx.1], by linarith [hu, hx.2]⟩).continuousAt.continuousWithinAt) ?_
        intro x hx
        rw [interior_Icc] at hx
        have hxmem : x ∈ Ioo (-r_star) r_star := ⟨by linarith [hr.1, hx.1], by linarith [hu, hx.2]⟩
        rw [(hderiv x hxmem).deriv]
        have := h'anti hxmem humem hx.2
        linarith
      exact hmono (left_mem_Icc.mpr hru.le) (right_mem_Icc.mpr hru.le) hru
    · have hanti : StrictAntiOn h (Icc u r) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun x hx ↦ (hderiv x ⟨by linarith [humem.1, hx.1], by linarith [hr.2, hx.2]⟩).continuousAt.continuousWithinAt) ?_
        intro x hx
        rw [interior_Icc] at hx
        have hxmem : x ∈ Ioo (-r_star) r_star := ⟨by linarith [humem.1, hx.1], by linarith [hr.2, hx.2]⟩
        rw [(hderiv x hxmem).deriv]
        have := h'anti humem hxmem hx.1
        linarith
      exact hanti (left_mem_Icc.mpr hur.le) (right_mem_Icc.mpr hur.le) hur
  constructor
  · by_cases heq : u' = u
    · rw [heq]
    · exact (hlt u' hu'mem heq).le
  · intro heq
    by_contra hne
    exact (hlt u' hu'mem hne).ne heq

end EVIPaper.RadialContact
