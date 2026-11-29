module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticCenterTest
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! codex. Appendix C, Lemma C.4 and the shear clause of Theorem C.1.
The scalar slope computation follows antigravity §146.7. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Filter MeasureTheory Set
open scoped Topology

/-- The excess at the center of a traceless shear with eigenvalues `τ` and `-τ`. -/
noncomputable def shearExcess (e : ℝ → ℝ) (c τ : ℝ) : ℝ :=
  1 / 2 * (e (c / (1 - τ ^ 2)) * (1 - τ ^ 2)) + 1 / 2 * e c -
    e (c / (1 - τ ^ 2 / 4)) * (1 - τ ^ 2 / 4)

/-- Lemma C.4. A negative value of `c * e' - e c` yields an arbitrarily small shear
with negative midpoint excess and with both test densities in the given open band. -/
theorem nc_clause2 {e : ℝ → ℝ} {c e' τmax : ℝ} {band : Set ℝ} (hopen : IsOpen band)
    (hc : c ∈ band) (hτmax : 0 < τmax) (he : HasDerivAt e e' c) (hR : c * e' - e c < 0) :
    ∃ τ ∈ Ioc 0 τmax, c / (1 - τ ^ 2) ∈ band ∧ c / (1 - τ ^ 2 / 4) ∈ band ∧
      shearExcess e c τ < 0 := by
  let R := c * e' - e c
  let ψ (t : ℝ) := e (c / t) * t
  have hdiv : HasDerivAt (fun t : ℝ ↦ c / t) (-c) 1 :=
    ((hasDerivAt_const (1 : ℝ) c).div (hasDerivAt_id _) one_ne_zero).congr_deriv (by norm_num)
  have hψ : HasDerivAt ψ (-R) 1 := by
    have hcomp := (show HasDerivAt e e' (c / 1) by simpa using he).comp 1 hdiv
    exact (hcomp.mul (hasDerivAt_id _)).congr_deriv (by simp [R]; ring)
  let g (h : ℝ) := 1 / 2 * ψ (1 - h) + 1 / 2 * ψ 1 - ψ (1 - h / 4)
  have hg₀ : g 0 = 0 := by
    simp only [g, zero_div, sub_zero]
    ring
  have hg : HasDerivAt g (R / 4) 0 := by
    have h₁ := (show HasDerivAt ψ (-R) (1 - 0) by simpa using hψ).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    have h₂ := (show HasDerivAt ψ (-R) (1 - 0 / 4) by simpa using hψ).comp 0
      (((hasDerivAt_id (0 : ℝ)).div_const 4).const_sub 1)
    exact (((h₁.const_mul (1 / 2)).add_const (1 / 2 * ψ 1)).sub h₂).congr_deriv (by ring)
  have hslope : Tendsto (fun h : ℝ ↦ g h / h) (𝓝[>] 0) (𝓝 (R / 4)) := by
    simpa only [zero_add, hg₀, sub_zero, smul_eq_mul, inv_mul_eq_div]
      using hg.tendsto_slope_zero_right
  have hneg : ∀ᶠ h in 𝓝[>] (0 : ℝ), g h < 0 := by
    filter_upwards [hslope.eventually_lt_const (show R / 4 < 0 by dsimp [R]; linarith),
      self_mem_nhdsWithin] with h hh (hhpos : 0 < h)
    exact (div_neg_iff.mp hh).resolve_left (fun h' ↦ (not_lt_of_ge hhpos.le) h'.2) |>.1
  have hband (k : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), c / (1 - k * h) ∈ band := by
    have hcont : ContinuousAt (fun h : ℝ ↦ c / (1 - k * h)) 0 := by
      fun_prop (disch := simp)
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using hopen.mem_nhds hc)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < τmax ^ 2 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (sq_pos_of_pos hτmax)
  obtain ⟨h, hh, h₀, hₘ, hhmax, (hhpos : 0 < h)⟩ :=
    (hneg.and ((hband 1).and ((hband (1 / 4)).and (hsmall.and self_mem_nhdsWithin)))).exists
  refine ⟨Real.sqrt h, ⟨Real.sqrt_pos.mpr hhpos, (Real.sqrt_le_iff).mpr ⟨hτmax.le, hhmax.le⟩⟩,
    ?_, ?_, ?_⟩
  · simpa [Real.sq_sqrt hhpos.le] using h₀
  · simpa [Real.sq_sqrt hhpos.le, div_eq_mul_inv, mul_comm] using hₘ
  · simpa [shearExcess, g, ψ, Real.sq_sqrt hhpos.le] using hh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In every dimension at least two there is a symmetric contraction with nonzero eigenvalues
`1` and `-1`, and its centered determinant equals `1 - t ^ 2`. -/
theorem exists_unit_shear (hd : 2 ≤ Module.finrank ℝ V) :
    ∃ A : V →L[ℝ] V, A.toLinearMap.IsSymmetric ∧ ‖A‖ ≤ 1 ∧
      ∀ t : ℝ, (ContinuousLinearMap.id ℝ V - t • A).det = 1 - t ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℝ V
  let i : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ (by simpa [i, j] using congrArg Fin.val h : False)
  let A := InnerProductSpace.rankOne ℝ (b i) (b i) - InnerProductSpace.rankOne ℝ (b j) (b j)
  refine ⟨A, (InnerProductSpace.isSymmetric_rankOne_self (b i)).sub
    (InnerProductSpace.isSymmetric_rankOne_self (b j)), ?_, ?_⟩
  · apply A.opNorm_le_bound zero_le_one
    intro v
    have hsum := b.orthonormal.sum_inner_products_le (s := {i, j}) v
    have hs : ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa [A, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, hij]
        using hsum
    rw [one_mul]
    nlinarith [norm_nonneg (A v), norm_nonneg v]
  · intro t
    let L := ContinuousLinearMap.id ℝ V - t • A
    let d (k : Fin (Module.finrank ℝ V)) : ℝ :=
      (if i = k then 1 - t else 1) * (if j = k then 1 + t else 1)
    have heigen (k : Fin (Module.finrank ℝ V)) : L (b k) = d k • b k := by
      by_cases hik : i = k
      · subst k
        simp [L, A, d, hij.symm, sub_smul]
      by_cases hjk : j = k
      · subst k
        simp [L, A, d, hij, add_smul]
      · simp [L, A, d, hik, hjk]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap = Matrix.diagonal d := by
      ext k l
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (b.toBasis.repr (L (b l))) k = _
      rw [heigen, map_smul, show b l = b.toBasis l from rfl, b.toBasis.repr_self]
      by_cases hkl : k = l <;> simp [hkl]
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
    simp only [d, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    ring

variable [MeasurableSpace V] [BorelSpace V]

/-- Theorem C.1(2). In dimension at least two, weak geodesic convexity on HK forces
`c * e' - e c ≥ 0`. The density may have infinite values off the open band, and the
derivative is required only at `c`. -/
theorem nc_LMS_pointwise_shear (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 2 ≤ Module.finrank ℝ V)
    {c e' lam : ℝ} (hc : 0 < c) {band : Set ℝ} (hopen : IsOpen band)
    (hpos : band ⊆ Ici 0) (hcband : c ∈ band) (E : ℝ → EReal) (Φ : HKMeasure Ω → EReal)
    (hzero : E 0 = 0) (hfinite : ∀ u ∈ band, ((E u).toReal : EReal) = E u)
    (hcont : ContinuousOn (fun u ↦ (E u).toReal) band)
    (hderiv : HasDerivAt (fun u ↦ (E u).toReal) e' c)
    (hagrees : CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ)
    (hw : letI := hΩ.completeSpace_coe
      Sec2.WeaklyGeodesicallyConvex Φ lam) : 0 ≤ c * e' - (E c).toReal := by
  classical
  let _ := hΩ.completeSpace_coe
  by_contra! hR
  obtain ⟨τ, hτ, h₀, hₘ, hneg⟩ :=
    nc_clause2 hopen hcband (by norm_num : (0 : ℝ) < 1 / 4) hderiv hR
  obtain ⟨A, hA, hnorm, hdet⟩ := exists_unit_shear hd
  let M := τ • A
  have hM : ‖M‖ ≤ 1 / 4 := by
    rw [show ‖M‖ = ‖τ‖ * ‖A‖ from norm_smul _ _, Real.norm_of_nonneg hτ.1.le]
    exact (mul_le_of_le_one_right hτ.1.le hnorm).trans hτ.2
  have hsymm : M.toLinearMap.IsSymmetric := LinearMap.IsSymmetric.smul (by simp) hA
  have hJ (s : ℝ) : (ContinuousLinearMap.id ℝ V - fraction M 0 s 0 • M).det =
      1 - ((1 - s) * τ) ^ 2 := by
    have hp : fraction M 0 s 0 = 1 - s := by simp [fraction, horizontal]
    simpa only [hp, M, smul_smul] using hdet ((1 - s) * τ)
  have hJ₀ : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have hJₘ : 0 < 1 - τ ^ 2 / 4 := by nlinarith [hτ.1, hτ.2]
  have hhalf : ((1 - (1 / 2 : ℝ)) * τ) ^ 2 = τ ^ 2 / 4 := by ring
  obtain ⟨x, r, hr, hrπ, hinside⟩ := exists_center_test_ball hi
  apply nc_center_contradiction m hΩ x hr hrπ hinside M hsymm hM 0 c lam hc band hopen hpos
    ?_ ?_ E Φ hzero hfinite hcont hagrees ?_ hw
  · intro s hs
    rw [hJ]
    simp only [sampleTimes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using hJ₀
    · rwa [hhalf]
    · norm_num
  · intro s hs
    rw [hJ]
    simp only [sampleTimes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using h₀
    · rw [hhalf]
      simpa using hₘ
    · simpa using hcband
  · simpa only [shearExcess, centerEnergyTerm, hJ, hhalf, mul_zero, Real.exp_zero, mul_one,
      sub_add_cancel, one_pow, sub_zero, one_mul, add_zero, sub_self,
      zero_pow (by decide : 2 ≠ 0)] using hneg

end EVIPaper.QuadraticTest
