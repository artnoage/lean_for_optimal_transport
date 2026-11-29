module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.EuclideanDomainSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! The domain Sobolev inequality (4.5) for compact convex bodies with nonempty interior.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace Convolution
open DomainSobolev

/-! ## Radial reflection using the smoothed gauge -/

/-- Elementary rank-1 determinant identity `det (id + L.smulRight x) = 1 + L x` on any
finite-dimensional real vector space. -/
private theorem det_id_add_smulRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) (x : E) :
    LinearMap.det (LinearMap.id + L.smulRight x) = 1 + L x := by
  by_cases hL : L = 0
  · subst hL
    have hsr : (0 : E →ₗ[ℝ] ℝ).smulRight x = 0 := by ext; simp
    rw [hsr, add_zero, LinearMap.det_id, LinearMap.zero_apply, add_zero]
  · -- Pick `v₀` with `L v₀ = 1` and build a `Fin (m + 1)` basis from `v₀` and `ker L`.
    obtain ⟨w, hw⟩ : ∃ w : E, L w ≠ 0 := by
      by_contra h; push Not at h; exact hL (LinearMap.ext h)
    let v₀ : E := (L w)⁻¹ • w
    have hLv₀ : L v₀ = 1 := by simp [v₀, inv_mul_cancel₀ hw]
    let m := Module.finrank ℝ (LinearMap.ker L)
    let bK : Module.Basis (Fin m) ℝ (LinearMap.ker L) := Module.finBasis ℝ (LinearMap.ker L)
    let eLin : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] E :=
      { toFun := fun f ↦ f 0 • v₀ + ∑ j : Fin m, f j.succ • (bK j : E)
        invFun := fun z ↦ Fin.cons (L z) (bK.repr ⟨z - L z • v₀, by
          simp [LinearMap.mem_ker, hLv₀]⟩)
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.cons_zero, map_add, map_smul, map_sum, hLv₀, smul_eq_mul, mul_one]
            have h0 : ∑ k : Fin m, f k.succ * L (bK k : E) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by rw [(bK k).2, mul_zero]
            linarith
          · simp only [Fin.cons_succ]
            have hLsum : L (f 0 • v₀ + ∑ k : Fin m, f k.succ • (bK k : E)) = f 0 := by
              simp only [map_add, map_smul, map_sum, hLv₀, smul_eq_mul, mul_one]
              have h0 : ∑ k : Fin m, f k.succ * L (bK k : E) = 0 :=
                Finset.sum_eq_zero fun k _ ↦ by rw [(bK k).2, mul_zero]
              linarith
            have hsub : (⟨f 0 • v₀ + ∑ k : Fin m, f k.succ • (bK k : E) -
                L (f 0 • v₀ + ∑ k : Fin m, f k.succ • (bK k : E)) • v₀,
                by simp [LinearMap.mem_ker, hLv₀]⟩ : LinearMap.ker L) =
                ∑ k : Fin m, f k.succ • bK k := by
              apply Subtype.ext
              dsimp only
              rw [hLsum]
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, add_sub_cancel_left]
            rw [hsub, map_sum]
            simp [bK.repr_self, Finsupp.single_apply]
        right_inv := fun z ↦ by
          have hrep := bK.sum_repr ⟨z - L z • v₀, by simp [LinearMap.mem_ker, hLv₀]⟩
          have hval := congrArg Subtype.val hrep
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hval, add_sub_cancel]
        map_add' := fun f g ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun c f ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum, smul_add] }
    let b : Module.Basis (Fin (m + 1)) ℝ E :=
      Module.Basis.ofEquivFun eLin.symm
    have hb0 : b 0 = v₀ := by
      apply eLin.symm.injective
      funext i
      change (b.repr (b 0)) i = eLin.symm v₀ i
      rw [b.repr_self, Finsupp.single_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [eLin, hLv₀]
      · simp only [eLin, LinearEquiv.coe_symm_mk, Fin.cons_succ, hLv₀, one_smul, sub_self]
        have h0 : (⟨0, by simp⟩ : LinearMap.ker L) = 0 := Subtype.ext rfl
        rw [h0, map_zero, Finsupp.zero_apply]
        simp [(Fin.succ_ne_zero j).symm]
    have hb_succ : ∀ j : Fin m, b j.succ = (bK j : E) := fun j ↦ by
      apply eLin.symm.injective
      funext i
      change (b.repr (b j.succ)) i = eLin.symm (bK j : E) i
      rw [b.repr_self, Finsupp.single_apply]
      have hLj : L (bK j : E) = 0 := (bK j).2
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [eLin, hLj]
      · simp only [Fin.succ_inj, eLin, LinearEquiv.coe_symm_mk, Fin.cons_succ, hLj, zero_smul, sub_zero]
        have heq : (⟨(bK j : E), by simp⟩ : LinearMap.ker L) = bK j :=
          Subtype.ext rfl
        rw [heq, bK.repr_self, Finsupp.single_apply]
    let A : E →ₗ[ℝ] E := LinearMap.id + L.smulRight x
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := LinearMap.toMatrix b b A
    have hM_tri : M.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero i)) (fun k hik ↦ ?_) j hij'
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hb_succ k]
      have hLk : L (bK k : E) = 0 := (bK k).2
      have hmap : A (bK k : E) = b k.succ := by
        simp [A, hb_succ k, hLk]
      rw [hmap, b.repr_self, Finsupp.single_apply]
      simp [(ne_of_lt hik).symm]
    rw [show LinearMap.id + L.smulRight x = A from rfl, ← LinearMap.det_toMatrix b,
      show LinearMap.toMatrix b b A = M from rfl,
      Matrix.det_of_isLowerTriangular M hM_tri, Fin.prod_univ_succ]
    have hdiag0 : M 0 0 = 1 + L x := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hb0]
      change eLin.symm (v₀ + L v₀ • x) 0 = 1 + L x
      simp [eLin, hLv₀]
    have hdiag_succ : ∀ j : Fin m, M j.succ j.succ = 1 := fun j ↦ by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hb_succ j]
      have hLj : L (bK j : E) = 0 := (bK j).2
      have hmap : A (bK j : E) = b j.succ := by
        simp [A, hb_succ j, hLj]
      rw [hmap, b.repr_self, Finsupp.single_apply]
      simp
    rw [hdiag0]
    simp [hdiag_succ]

private theorem det_smul_id_add_smulRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (ha : a ≠ 0) (L : E →ₗ[ℝ] ℝ) (x : E)
    (hd : 1 ≤ Module.finrank ℝ E) :
    LinearMap.det (a • LinearMap.id + L.smulRight x) =
      a ^ (Module.finrank ℝ E - 1) * (a + L x) := by
  have h1 : a • LinearMap.id + L.smulRight x =
      a • (LinearMap.id + (a⁻¹ • L).smulRight x) := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, smul_eq_mul, smul_add, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [h1, LinearMap.det_smul, det_id_add_smulRight]
  have hpow : a ^ Module.finrank ℝ E = a ^ (Module.finrank ℝ E - 1) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hpow, mul_assoc]
  congr 1
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private theorem continuous_mollify {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ContDiffBump (0 : E)) {g : E → F} (hg : Integrable g volume) :
    Continuous (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
  φ.hasCompactSupport_normed.continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg.locallyIntegrable

private theorem hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := h1.const_add x
  have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hf.differentiable (by simp) x).hasFDerivAt
  exact h3.comp_hasDerivAt 0 h2

private theorem hasDerivAt_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (s • x)) (fderiv ℝ f (t • x) x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  exact (hf.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t h1

private theorem hasFDerivAt_radial_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (c : ℝ) {x : E} (hpos : 0 < h x) :
    HasFDerivAt (fun z ↦ (2 * c / h z - 1) • z)
      ((2 * c / h x - 1) • ContinuousLinearMap.id ℝ E +
        (-(2 * c / h x ^ 2) • fderiv ℝ h x).smulRight x) x := by
  have hinv : HasFDerivAt (fun z : E ↦ (h z)⁻¹) (-(h x ^ 2)⁻¹ • fderiv ℝ h x) x :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hh.differentiable (by simp) x).hasFDerivAt
  have hα : HasFDerivAt (fun z : E ↦ 2 * c / h z - 1)
      (-(2 * c / h x ^ 2) • fderiv ℝ h x) x := by
    have hmul := (hinv.const_mul (2 * c)).sub_const 1
    have heq : (fun z : E ↦ 2 * c / h z - 1) = fun z ↦ 2 * c * (h z)⁻¹ - 1 := by
      funext z; rw [div_eq_mul_inv]
    rw [heq]
    convert hmul using 1
    ext v
    simp [div_eq_mul_inv]
    ring
  exact hα.smul (hasFDerivAt_id x)

private theorem hasFDerivAt_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {f : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) :
    HasFDerivAt (fun z ↦ g (f z)) (deriv g (f x) • fderiv ℝ f x) x :=
  ((hg.differentiable (by simp) (f x)).hasDerivAt).comp_hasFDerivAt x
    (hf.differentiable (by simp) x).hasFDerivAt

private theorem hasFDerivAt_comp_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {T : E → E} {DT : E →L[ℝ] E} (hu : ContDiff ℝ (⊤ : ℕ∞) u) {x : E}
    (hT : HasFDerivAt T DT x) :
    HasFDerivAt (fun z ↦ u (T z)) ((fderiv ℝ u (T x)).comp DT) x :=
  (hu.differentiable (by simp) (T x)).hasFDerivAt.comp x hT

private theorem hasFDerivAt_radial_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} {h u : E → ℝ} {T : E → E} {DT : E →L[ℝ] E}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : E} (hT : HasFDerivAt T DT x) :
    HasFDerivAt (fun z ↦ χ (h z) * u (T z))
      (χ (h x) • ((fderiv ℝ u (T x)).comp DT) + u (T x) • (deriv χ (h x) • fderiv ℝ h x)) x :=
  (hasFDerivAt_comp_real hχ hh x).mul (hasFDerivAt_comp_map hu hT)

private theorem continuousOn_radial_extension_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} {h u : E → ℝ} {L : ℝ → E} {c : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : 0 < c) (hL : Continuous L) (v : E) :
    ContinuousOn (fun t : ℝ ↦
      fderiv ℝ (fun z ↦ χ (h z) * u ((2 * c / h z - 1) • z)) (L t) v)
      {t : ℝ | c < h (L t)} := by
  let α : E → ℝ := fun x ↦ 2 * c / h x - 1
  let T : E → E := fun x ↦ α x • x
  let DT : E → (E →L[ℝ] E) := fun x ↦
    α x • ContinuousLinearMap.id ℝ E + (-(2 * c / h x ^ 2) • fderiv ℝ h x).smulRight x
  let q : ℝ → ℝ := fun s ↦ h (L s)
  have hq_cont : Continuous q := hh.continuous.comp hL
  have heq : ∀ s ∈ {s : ℝ | c < q s},
      fderiv ℝ (fun z ↦ χ (h z) * u (T z)) (L s) v =
        (χ (h (L s)) • ((fderiv ℝ u (T (L s))).comp (DT (L s))) +
          u (T (L s)) • (deriv χ (h (L s)) • fderiv ℝ h (L s))) v := by
    intro s hs
    have hh_s : 0 < h (L s) := hc.trans hs
    rw [(hasFDerivAt_radial_extension hχ hh hu (hasFDerivAt_radial_reflection hh c hh_s)).fderiv]
  have hT_c : ContinuousOn (fun s ↦ T (L s)) {s : ℝ | c < q s} :=
    (((continuousOn_const.div hq_cont.continuousOn fun s hs ↦ (hc.trans hs).ne').sub
      continuousOn_const).smul hL.continuousOn)
  have hDT_c : ContinuousOn (fun s ↦ DT (L s) v) {s : ℝ | c < q s} := by
    have h1 : ContinuousOn (fun s ↦ α (L s) • v) {s : ℝ | c < q s} :=
      (((continuousOn_const.div hq_cont.continuousOn fun s hs ↦ (hc.trans hs).ne').sub
        continuousOn_const).smul continuousOn_const)
    have h2 : ContinuousOn (fun s ↦ (-(2 * c / h (L s) ^ 2) * fderiv ℝ h (L s) v) • L s)
        {s : ℝ | c < q s} :=
      (((continuousOn_const.div (hq_cont.pow 2).continuousOn fun s hs ↦
        pow_ne_zero 2 (hc.trans hs).ne').neg.mul
        (((hh.continuous_fderiv (by simp)).comp hL).clm_apply continuous_const).continuousOn).smul
          hL.continuousOn)
    exact (h1.add h2).congr fun s _ ↦ by simp [DT]
  have hterm1 : ContinuousOn (fun s ↦ χ (h (L s)) * (fderiv ℝ u (T (L s)) (DT (L s) v)))
      {s : ℝ | c < q s} :=
    (hχ.continuous.comp hq_cont).continuousOn.mul
      (((hu.continuous_fderiv (by simp)).comp_continuousOn hT_c).clm_apply hDT_c)
  have hterm2 : ContinuousOn (fun s ↦ u (T (L s)) * (deriv χ (h (L s)) * fderiv ℝ h (L s) v))
      {s : ℝ | c < q s} :=
    (hu.continuous.comp_continuousOn hT_c).mul
      (((hχ.continuous_deriv (by simp)).comp hq_cont).continuousOn.mul
        (((hh.continuous_fderiv (by simp)).comp hL).clm_apply continuous_const).continuousOn)
  have hcont_rhs : ContinuousOn (fun s ↦
      (χ (h (L s)) • ((fderiv ℝ u (T (L s))).comp (DT (L s))) +
        u (T (L s)) • (deriv χ (h (L s)) • fderiv ℝ h (L s))) v) {s : ℝ | c < q s} :=
    (hterm1.add hterm2).congr fun s _ ↦ by
      simp [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  exact hcont_rhs.congr heq

/-- **Smoothed Minkowski gauge on a centered compact convex body `K ⊆ EuclideanSpace ℝ (Fin d)`
(`d ≥ 2`).** -/
private theorem compact_centered_smoothed_gauge {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hc : Convex ℝ K)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball_in : ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ interior K)
    (hball_out : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ r / 16) :
    let E := EuclideanSpace ℝ (Fin d)
    let c : ℝ := 1 - 2 * η / r
    ∃ h : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ x, 0 ≤ h x) ∧
      (∀ x, |h x - gauge K x| ≤ η / r) ∧
      h 0 ≤ η / r ∧
      ConvexOn ℝ univ h ∧
      (∀ x, ‖fderiv ℝ h x‖ ≤ 1 / r) ∧
      (∀ x, h x - η / r ≤ fderiv ℝ h x x) ∧
      (∀ x, h x ≤ c → closedBall x (η / 2) ⊆ interior K) ∧
      (∀ x, h x ≤ 4 / 3 * c → ‖x‖ ≤ 2 * R) := by
    intro E c
    have hK_nhds : K ∈ 𝓝 (0 : E) :=
      mem_nhds_iff.mpr ⟨ball 0 r, hball_in.trans interior_subset, isOpen_ball, mem_ball_self hr⟩
    have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
    let γ : E → ℝ := gauge K
    have hγ_nn : ∀ x, 0 ≤ γ x := gauge_nonneg
    have hγ_upper : ∀ x : E, γ x ≤ ‖x‖ / r := by
      intro x
      calc γ x ≤ gauge (ball (0 : E) r) x :=
            gauge_mono (absorbent_ball_zero hr) (hball_in.trans interior_subset) x
        _ = ‖x‖ / r := gauge_ball hr.le x
    have hγ_lower : ∀ x : E, ‖x‖ / R ≤ γ x := by
      intro x
      calc ‖x‖ / R = gauge (closedBall (0 : E) R) x := (gauge_closedBall hR.le x).symm
        _ ≤ γ x := gauge_mono hK_abs hball_out x
    have hγ_lip : ∀ x y : E, |γ x - γ y| ≤ ‖x - y‖ / r := by
      intro x y
      have h1 : γ x ≤ γ y + γ (x - y) := by
        simpa [sub_add_cancel] using gauge_add_le hc hK_abs y (x - y)
      have h2 : γ y ≤ γ x + γ (y - x) := by
        simpa [sub_add_cancel] using gauge_add_le hc hK_abs x (y - x)
      rw [abs_le]
      constructor
      · have := hγ_upper (y - x); rw [norm_sub_rev] at this; linarith
      · have := hγ_upper (x - y); linarith
    have hγ_cont : Continuous γ :=
      (LipschitzWith.of_dist_le_mul (K := (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : ℝ≥0)) fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        change |γ x - γ y| ≤ r⁻¹ * ‖x - y‖
        rw [← div_eq_inv_mul]
        exact hγ_lip x y).continuous
    have hγ_lt_int : ∀ x : E, γ x < 1 ↔ x ∈ interior K :=
      fun x ↦ gauge_lt_one_iff_mem_interior hc hK_nhds
    have hηr : η / r ≤ 1 / 16 := (div_le_iff₀ hr).mpr (by linarith)
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      have hpos2 : 0 < 2 * η / r := by positivity
      linarith
    let φη : ContDiffBump (0 : E) :=
      { rIn := η / 2, rOut := η, rIn_pos := half_pos hη_pos, rIn_lt_rOut := half_lt_self hη_pos }
    let ρη : E → ℝ := φη.normed volume
    let h : E → ℝ := ρη ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] γ
    have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h :=
      (φη.hasCompactSupport_normed (μ := (volume : Measure E))).contDiff_convolution_left _
        (φη.contDiff_normed (μ := (volume : Measure E))) hγ_cont.locallyIntegrable
    have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
      integral_nonneg fun y ↦ mul_nonneg (φη.nonneg_normed y) (hγ_nn (x - y))
    have hh_diff : ∀ x : E, |h x - γ x| ≤ η / r := by
      intro x
      have hint1 : Integrable (fun y ↦ ρη y * γ (x - y)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable x
      have hint2 : Integrable (fun y ↦ ρη y * γ x) volume := φη.integrable_normed.mul_const _
      have h1 : h x - γ x = ∫ y, ρη y * (γ (x - y) - γ x) ∂volume := by
        have heq : (fun y ↦ ρη y * (γ (x - y) - γ x)) = fun y ↦ ρη y * γ (x - y) - ρη y * γ x := by
          funext y; ring
        rw [heq, integral_sub hint1 hint2, integral_mul_const, φη.integral_normed, one_mul]
        rfl
      rw [h1]
      have hdom : Integrable (fun y ↦ ρη y * (η / r)) volume := φη.integrable_normed.mul_const _
      calc |∫ y, ρη y * (γ (x - y) - γ x) ∂volume|
          ≤ ∫ y, ‖ρη y * (γ (x - y) - γ x)‖ ∂volume := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ y, ρη y * (η / r) ∂volume := by
            refine integral_mono ((hint1.sub hint2).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring) |>.norm)
              hdom fun y ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φη.nonneg_normed y), Real.norm_eq_abs]
            by_cases hy : y ∈ ball (0 : E) η
            · have hy' : ‖y‖ ≤ η := (mem_ball_zero_iff.mp hy).le
              have hlip := hγ_lip (x - y) x
              rw [sub_sub_cancel_left, norm_neg] at hlip
              exact mul_le_mul_of_nonneg_left (hlip.trans (div_le_div_of_nonneg_right hy' hr.le))
                (φη.nonneg_normed y)
            · have h0 : ρη y = 0 := by
                by_contra hne
                have hmem : y ∈ Function.support ρη := hne
                rw [φη.support_normed_eq] at hmem
                exact hy hmem
              change ρη y * |γ (x - y) - γ x| ≤ ρη y * (η / r)
              simp [h0]
        _ = η / r := by rw [integral_mul_const, φη.integral_normed, one_mul]
    have hh0 : h 0 ≤ η / r := by
      have := (abs_le.mp (hh_diff 0)).2
      dsimp [γ] at this
      rw [gauge_zero, sub_zero] at this
      exact this
    have hh_conv : Convex ℝ (univ : Set E) → ConvexOn ℝ univ h := fun _ ↦ by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hint_x : Integrable (fun z ↦ ρη z * γ (x - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable x
      have hint_y : Integrable (fun z ↦ ρη z * γ (y - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable y
      have hint_xy : Integrable (fun z ↦ ρη z * γ (a • x + b • y - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable (a • x + b • y)
      calc h (a • x + b • y)
          = ∫ z, ρη z * γ (a • x + b • y - z) ∂volume := rfl
        _ ≤ ∫ z, (a * (ρη z * γ (x - z)) + b * (ρη z * γ (y - z))) ∂volume := by
            refine integral_mono hint_xy ((hint_x.const_mul a).add (hint_y.const_mul b)) fun z ↦ ?_
            have hlin : a • x + b • y - z = a • (x - z) + b • (y - z) := by
              rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
            have hg_sub : γ (a • (x - z) + b • (y - z)) ≤ a * γ (x - z) + b * γ (y - z) := by
              calc γ (a • (x - z) + b • (y - z))
                  ≤ γ (a • (x - z)) + γ (b • (y - z)) := gauge_add_le hc hK_abs _ _
                _ = a * γ (x - z) + b * γ (y - z) := by
                    dsimp [γ]; rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]; simp only [smul_eq_mul]
            rw [hlin]
            exact (mul_le_mul_of_nonneg_left hg_sub (φη.nonneg_normed z)).trans_eq (by ring)
        _ = a * h x + b * h y := by
            rw [integral_add (hint_x.const_mul a) (hint_y.const_mul b),
              integral_const_mul, integral_const_mul]; rfl
    have hh_convex : ConvexOn ℝ univ h := hh_conv convex_univ
    have hh_lip : ∀ x y : E, |h x - h y| ≤ ‖x - y‖ / r := by
      intro x y
      have hint_x : Integrable (fun z ↦ ρη z * γ (x - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable x
      have hint_y : Integrable (fun z ↦ ρη z * γ (y - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable y
      have hsub : h x - h y = ∫ z, ρη z * (γ (x - z) - γ (y - z)) ∂volume := by
        change (∫ z, ρη z * γ (x - z) ∂volume) - (∫ z, ρη z * γ (y - z) ∂volume) = _
        rw [← integral_sub hint_x hint_y]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
      rw [hsub]
      calc |∫ z, ρη z * (γ (x - z) - γ (y - z)) ∂volume|
          ≤ ∫ z, ‖ρη z * (γ (x - z) - γ (y - z))‖ ∂volume := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ z, ρη z * (‖x - y‖ / r) ∂volume := by
            refine integral_mono ((hint_x.sub hint_y).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring) |>.norm)
              (φη.integrable_normed.mul_const _) fun z ↦ ?_
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φη.nonneg_normed z), Real.norm_eq_abs]
            have h1 := hγ_lip (x - z) (y - z)
            rw [sub_sub_sub_cancel_right] at h1
            exact mul_le_mul_of_nonneg_left h1 (φη.nonneg_normed z)
        _ = ‖x - y‖ / r := by rw [integral_mul_const, φη.integral_normed, one_mul]
    have hh_fderiv_le : ∀ x : E, ‖fderiv ℝ h x‖ ≤ 1 / r := by
      intro x
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hd_v : HasDerivAt (fun t : ℝ ↦ h (x + t • v)) (fderiv ℝ h x v) 0 :=
        hasDerivAt_comp_add_smul hh_sm x v
      have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd_v).2
      have hnorm_lim : Tendsto (fun t : ℝ ↦ |slope (fun s ↦ h (x + s • v)) 0 t|) (𝓝[>] 0)
          (𝓝 |fderiv ℝ h x v|) := hslope.abs
      apply le_of_tendsto hnorm_lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [slope_def_field, sub_zero, zero_smul, add_zero, abs_div, abs_of_pos (a := t) ht0]
      have h1 := hh_lip (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h1
      rw [div_le_iff₀ ht0]
      linarith [show t * ‖v‖ / r = 1 / r * ‖v‖ * t by ring]
    -- Euler radial lower bound: `fderiv ℝ h x x ≥ h x - η / r`.
    have hh_euler : ∀ x : E, h x - η / r ≤ fderiv ℝ h x x := by
      intro x
      have hd_x : HasDerivAt (fun t : ℝ ↦ h (t • x)) (fderiv ℝ h x x) 1 := by
        simpa only [one_smul] using hasDerivAt_comp_smul hh_sm x 1
      have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd_x).2
      apply ge_of_tendsto hslope
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [slope_def_field, one_smul, le_div_iff₀ (sub_pos.mpr ht1)]
      have hint_tx : Integrable (fun z ↦ ρη z * γ (t • x - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable (t • x)
      have hint_x : Integrable (fun z ↦ ρη z * γ (x - z)) volume :=
        (φη.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φη.continuous_normed (μ := (volume : Measure E)))
          hγ_cont.locallyIntegrable x
      have hineq : t * h x - (t - 1) * (η / r) ≤ h (t • x) := by
        have hlhs : t * h x - (t - 1) * (η / r) =
            ∫ z, ρη z * (t * γ (x - z) - (t - 1) * (η / r)) ∂volume := by
          have hsub_eq : (fun z ↦ ρη z * (t * γ (x - z) - (t - 1) * (η / r))) =
              fun z ↦ t * (ρη z * γ (x - z)) - ρη z * ((t - 1) * (η / r)) := by
            funext z; ring
          rw [hsub_eq, integral_sub (hint_x.const_mul t) (φη.integrable_normed.mul_const _),
            integral_const_mul, integral_mul_const, φη.integral_normed, one_mul]
          rfl
        rw [hlhs]
        refine integral_mono (((hint_x.const_mul t).sub
            (φη.integrable_normed.mul_const ((t - 1) * (η / r)))).congr
          (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)) hint_tx fun z ↦ ?_
        by_cases hz : z ∈ ball (0 : E) η
        · have hz_norm : ‖z‖ ≤ η := (mem_ball_zero_iff.mp hz).le
          have hscale : γ (t • x - z) = t * γ (x - t⁻¹ • z) := by
            dsimp [γ]
            rw [← smul_eq_mul, ← gauge_smul_of_nonneg ht0.le, smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
          have hlip_z := (abs_le.mp (hγ_lip (x - t⁻¹ • z) (x - z))).1
          have hsub_norm : ‖(x - t⁻¹ • z) - (x - z)‖ = (1 - t⁻¹) * ‖z‖ := by
            have heq : (x - t⁻¹ • z) - (x - z) = (1 - t⁻¹) • z := by rw [sub_smul, one_smul]; abel
            rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1))]
          rw [hsub_norm] at hlip_z
          have hmul_t : t * (γ (x - z) - (1 - t⁻¹) * ‖z‖ / r) ≤ γ (t • x - z) := by
            rw [hscale]; exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
          have hsimp : t * (γ (x - z) - (1 - t⁻¹) * ‖z‖ / r) = t * γ (x - z) - (t - 1) * ‖z‖ / r := by
            field_simp [ht0.ne', hr.ne']
          rw [hsimp] at hmul_t
          have hle_η : (t - 1) * ‖z‖ / r ≤ (t - 1) * (η / r) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz_norm hr.le) (sub_pos.mpr ht1).le
          exact mul_le_mul_of_nonneg_left (by linarith) (φη.nonneg_normed z)
        · have h0 : ρη z = 0 := by
            by_contra hne
            have hmem : z ∈ Function.support ρη := hne
            rw [φη.support_normed_eq] at hmem
            exact hz hmem
          change ρη z * (t * γ (x - z) - (t - 1) * (η / r)) ≤ ρη z * γ (t • x - z)
          simp [h0]
      linarith
    -- Every `x` with `h x ≤ c` has `closedBall x (η / 2) ⊆ interior K`.
    have hball_sub_int : ∀ x : E, h x ≤ c → closedBall x (η / 2) ⊆ interior K := by
      intro x hx y hy
      rw [← hγ_lt_int]
      have hγx : γ x ≤ 1 - η / r := by
        have := (abs_le.mp (hh_diff x)).1
        dsimp [c] at hx
        linarith [show 2 * η / r = 2 * (η / r) by ring]
      have hxy : ‖y - x‖ ≤ η / 2 := by rwa [mem_closedBall, dist_eq_norm] at hy
      have hγy : γ y ≤ γ x + ‖y - x‖ / r := by
        have := (abs_le.mp (hγ_lip y x)).2; linarith
      have hhalf : ‖y - x‖ / r ≤ η / (2 * r) := by
        calc ‖y - x‖ / r ≤ (η / 2) / r := div_le_div_of_nonneg_right hxy hr.le
          _ = η / (2 * r) := by ring
      have hpos_half : 0 < η / (2 * r) := by positivity
      linarith [show η / r = 2 * (η / (2 * r)) by ring]
    -- Every `x` with `h x ≤ 4 / 3 * c` has `‖x‖ ≤ 2 * R`.
    have hnorm_shell : ∀ x : E, h x ≤ 4 / 3 * c → ‖x‖ ≤ 2 * R := by
      intro x hx
      have h1 : ‖x‖ / R ≤ γ x := hγ_lower x
      have h2 : γ x ≤ h x + η / r := by linarith [(abs_le.mp (hh_diff x)).1]
      have h3 : ‖x‖ / R ≤ 2 := by linarith
      exact (div_le_iff₀ hR).mp h3
    exact ⟨h, hh_sm, hh_nn, hh_diff, hh0, hh_convex, hh_fderiv_le, hh_euler, hball_sub_int, hnorm_shell⟩

/-- **Polymorphic global `C^∞` radial reflection `T x = (2c / h x - 1) • x` for any smoothed
convex gauge `h` on a `d`-dimensional normed space `E` (`d ≥ 2`).** -/
private theorem compact_centered_reflection_of_gauge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : 2 ≤ d) (hfin : Module.finrank ℝ E = d)
    {r R η : ℝ} (hr : 0 < r) (hR : 0 < R) (_hη_pos : 0 < η) (hη_le : η ≤ r / 16)
    {h : E → ℝ} (hh_sm : ContDiff ℝ (⊤ : ℕ∞) h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh0 : h 0 ≤ η / r) (hh_convex : ConvexOn ℝ univ h)
    (hh_fderiv_le : ∀ x : E, ‖fderiv ℝ h x‖ ≤ 1 / r)
    (hh_euler : ∀ x : E, h x - η / r ≤ fderiv ℝ h x x)
    (hnorm_shell : ∀ x : E, h x ≤ 4 / 3 * (1 - 2 * η / r) → ‖x‖ ≤ 2 * R) :
    let c : ℝ := 1 - 2 * η / r
    let α : E → ℝ := fun x ↦ 2 * c / h x - 1
    let T : E → E := fun x ↦ α x • x
    let DT : E → (E →L[ℝ] E) := fun x ↦
      α x • ContinuousLinearMap.id ℝ E + (-(2 * c / h x ^ 2) • fderiv ℝ h x).smulRight x
    let Sout : Set E := {x : E | c < h x ∧ h x < 4 / 3 * c}
    (∀ x, 0 < h x → HasFDerivAt T (DT x) x) ∧
    (∀ x ∈ Sout, h (T x) < c) ∧
    (∀ x ∈ Sout, ‖DT x‖ ≤ 1 + 5 * R / r) ∧
    (∀ x ∈ Sout, (1 / 2 : ℝ) ^ d ≤ |(DT x).toLinearMap.det|) ∧
    InjOn T Sout := by
    intro c α T DT Sout
    have hηr : η / r ≤ 1 / 16 := (div_le_iff₀ hr).mpr (by linarith)
    have hc_ge : 7 / 8 ≤ c := by dsimp [c]; linarith [show 2 * η / r = 2 * (η / r) by ring]
    have hc_pos : 0 < c := by linarith
    have hT_fderiv : ∀ x : E, 0 < h x → HasFDerivAt T (DT x) x := fun x hpos ↦
      hasFDerivAt_radial_reflection hh_sm c hpos
    -- Range bound: `T '' Sout ⊆ {x | h x < c}`.
    have hT_maps : ∀ x ∈ Sout, h (T x) < c := by
      intro x hx
      have hα_nn : 0 ≤ α x := by
        dsimp [α]; rw [sub_nonneg, le_div_iff₀ (hc_pos.trans hx.1)]; linarith [hx.2]
      have hα_lt1 : α x < 1 := by
        dsimp [α]; rw [sub_lt_iff_lt_add, div_lt_iff₀ (hc_pos.trans hx.1)]; linarith [hx.1]
      have hconv := hh_convex.2 (mem_univ x) (mem_univ (0 : E)) hα_nn (sub_nonneg.mpr hα_lt1.le) (by ring)
      simp only [smul_zero, add_zero, smul_eq_mul] at hconv
      have hαh : α x * h x = 2 * c - h x := by
        dsimp [α]; field_simp [(hc_pos.trans hx.1).ne']
      have h1α : 1 - α x = 2 * (h x - c) / h x := by
        dsimp [α]; field_simp [(hc_pos.trans hx.1).ne']; ring
      have hrem : (1 - α x) * h 0 ≤ (1 / 7) * (h x - c) := by
        rw [h1α]
        have hden : 7 / 8 ≤ h x := hc_ge.trans hx.1.le
        have hfrac : 2 / h x ≤ 16 / 7 := by rw [div_le_iff₀ (by linarith)]; linarith
        calc 2 * (h x - c) / h x * h 0
            = (2 / h x) * h 0 * (h x - c) := by ring
          _ ≤ (16 / 7) * (1 / 16) * (h x - c) := by
              refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hx.1).le
              exact mul_le_mul hfrac (hh0.trans hηr) (hh_nn 0) (by norm_num)
          _ = 1 / 7 * (h x - c) := by ring
      have hdiff_pos : 0 < h x - c := sub_pos.mpr hx.1
      change h (α x • x) < c
      linarith
    -- Derivative norm bound on `Sout`: `‖DT x‖ ≤ 1 + 5 * R / r`.
    have hDT_norm : ∀ x ∈ Sout, ‖DT x‖ ≤ 1 + 5 * R / r := by
      intro x hx
      have hα_ge : 1 / 2 ≤ α x := by
        dsimp [α]; rw [le_sub_iff_add_le, le_div_iff₀ (hc_pos.trans hx.1)]; linarith [hx.2]
      have hα_le1 : α x ≤ 1 := by
        dsimp [α]; rw [sub_le_iff_le_add, div_le_iff₀ (hc_pos.trans hx.1)]; linarith [hx.1]
      have hx_norm : ‖x‖ ≤ 2 * R := hnorm_shell x hx.2.le
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hDTv : DT x v = α x • v + (-(2 * c / h x ^ 2) * fderiv ℝ h x v) • x := by
        simp [DT]
      rw [hDTv]
      have h1 : ‖α x • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg v) hα_le1
      have h2 : ‖(-(2 * c / h x ^ 2) * fderiv ℝ h x v) • x‖ ≤ (5 * R / r) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (div_pos (by positivity) (sq_pos_of_pos (hc_pos.trans hx.1)))]
        have hch : 2 * c / h x ^ 2 ≤ 2 / c := by
          have hsq : c ^ 2 ≤ h x ^ 2 := sq_le_sq' (by linarith [hc_pos, hx.1]) hx.1.le
          calc 2 * c / h x ^ 2 ≤ 2 * c / c ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_pos) hsq
            _ = 2 / c := by field_simp [hc_pos.ne']
        have h2c : 2 / c ≤ 5 / 2 := by rw [div_le_iff₀ hc_pos]; linarith
        have hfv : |fderiv ℝ h x v| ≤ (1 / r) * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh_fderiv_le x) (norm_nonneg v))
        calc 2 * c / h x ^ 2 * |fderiv ℝ h x v| * ‖x‖
            ≤ (5 / 2) * ((1 / r) * ‖v‖) * (2 * R) := by
              refine mul_le_mul (mul_le_mul (hch.trans h2c) hfv (abs_nonneg _) (by norm_num))
                hx_norm (norm_nonneg _) (by positivity)
          _ = 5 * R / r * ‖v‖ := by ring
      calc ‖α x • v + (-(2 * c / h x ^ 2) * fderiv ℝ h x v) • x‖
          ≤ ‖α x • v‖ + ‖(-(2 * c / h x ^ 2) * fderiv ℝ h x v) • x‖ := norm_add_le _ _
        _ ≤ ‖v‖ + 5 * R / r * ‖v‖ := add_le_add h1 h2
        _ = (1 + 5 * R / r) * ‖v‖ := by ring
    -- Rank-1 Jacobian determinant lower bound on `Sout`: `2 ^ (-d) ≤ |(DT x).det|`.
    have hDT_det : ∀ x ∈ Sout, (1 / 2 : ℝ) ^ d ≤ |(DT x).toLinearMap.det| := by
      intro x hx
      have hα_ge : 1 / 2 ≤ α x := by
        dsimp [α]; rw [le_sub_iff_add_le, le_div_iff₀ (hc_pos.trans hx.1)]; linarith [hx.2]
      have hα_pos : 0 < α x := by linarith
      have hdet_eq : (DT x).toLinearMap.det =
          α x ^ (d - 1) * (α x - (2 * c / h x ^ 2) * fderiv ℝ h x x) := by
        have hlm : (DT x).toLinearMap =
            α x • LinearMap.id + (-(2 * c / h x ^ 2) • (fderiv ℝ h x).toLinearMap).smulRight x := by
          ext v; simp [DT]
        rw [hlm, det_smul_id_add_smulRight (α x) hα_pos.ne'
          (-(2 * c / h x ^ 2) • (fderiv ℝ h x).toLinearMap) x (by rw [hfin]; omega), hfin]
        simp only [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe, neg_mul]
        ring
      have hfac_le : α x - (2 * c / h x ^ 2) * fderiv ℝ h x x ≤ -(1 / 2) := by
        have heul := hh_euler x
        have hmul := mul_le_mul_of_nonneg_left heul (div_nonneg (show 0 ≤ 2 * c by positivity) (sq_nonneg (h x)))
        have hsimp : α x - (2 * c / h x ^ 2) * (h x - η / r) = -1 + 2 * c * (η / r) / h x ^ 2 := by
          dsimp [α]; field_simp [(hc_pos.trans hx.1).ne']; ring
        have hsmall : 2 * c * (η / r) / h x ^ 2 ≤ 1 / 2 := by
          have hsq : c ^ 2 ≤ h x ^ 2 := sq_le_sq' (by linarith [hc_pos, hx.1]) hx.1.le
          calc 2 * c * (η / r) / h x ^ 2
              ≤ 2 * c * (1 / 16) / c ^ 2 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hηr (by positivity))
                  (sq_pos_of_pos hc_pos) hsq
            _ = (1 / 8) / c := by field_simp [hc_pos.ne']; ring
            _ ≤ 1 / 2 := by rw [div_le_iff₀ hc_pos]; linarith
        linarith
      rw [hdet_eq, abs_mul, abs_of_pos (pow_pos hα_pos _), abs_of_neg (by linarith)]
      have hpow_ge : (1 / 2 : ℝ) ^ (d - 1) ≤ α x ^ (d - 1) := pow_le_pow_left₀ (by norm_num) hα_ge _
      calc (1 / 2 : ℝ) ^ d
          = (1 / 2 : ℝ) ^ (d - 1) * (1 / 2) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
        _ ≤ α x ^ (d - 1) * -(α x - 2 * c / h x ^ 2 * fderiv ℝ h x x) :=
            mul_le_mul hpow_ge (by linarith) (by norm_num) (pow_nonneg hα_pos.le _)
    -- Global injectivity of `T` on `Sout` via strict ray monotonicity.
    have hT_inj : InjOn T Sout := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hα1 : 0 < α x₁ := by
        dsimp [α]; rw [sub_pos, lt_div_iff₀ (hc_pos.trans hx₁.1)]; linarith [hx₁.2]
      have hα2 : 0 < α x₂ := by
        dsimp [α]; rw [sub_pos, lt_div_iff₀ (hc_pos.trans hx₂.1)]; linarith [hx₂.2]
      let s : ℝ := α x₁ / α x₂
      have hs_pos : 0 < s := div_pos hα1 hα2
      have hx2_eq : x₂ = s • x₁ := by
        have h1 : α x₁ • x₁ = α x₂ • x₂ := heq
        calc x₂ = (α x₂)⁻¹ • (α x₂ • x₂) := by rw [smul_smul, inv_mul_cancel₀ hα2.ne', one_smul]
          _ = (α x₂)⁻¹ • (α x₁ • x₁) := by rw [h1]
          _ = s • x₁ := by rw [smul_smul]; congr 1; dsimp [s]; ring
      suffices hs1 : s = 1 by rw [hx2_eq, hs1, one_smul]
      by_contra hne
      -- WLOG `1 < s` (otherwise swap `x₁, x₂` and use `s⁻¹ > 1`).
      have hstrict : ∀ (y : E) (t₀ : ℝ), y ∈ Sout → 1 < t₀ → t₀ • y ∈ Sout →
          α (t₀ • y) * t₀ < α y := by
        intro y t₀ hy ht₀ _
        let φ : ℝ → ℝ := fun t ↦ (2 * c / h (t • y) - 1) * t
        have hge_c : ∀ t ∈ Icc (1 : ℝ) t₀, c < h (t • y) := by
          intro t ht
          have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
          have hconv := hh_convex.2 (mem_univ (0 : E)) (mem_univ (t • y))
            (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.1)) (inv_pos.mpr ht_pos).le (by ring)
          simp only [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, smul_eq_mul] at hconv
          have hh0_lt : h 0 < c := hh0.trans_lt (by linarith)
          have h1t : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.1)
          have hstrict_conv : (1 - t⁻¹) * h 0 ≤ (1 - t⁻¹) * c := mul_le_mul_of_nonneg_left hh0_lt.le h1t
          have hlt : t⁻¹ * c < t⁻¹ * h (t • y) := by
            have := hy.1
            linarith
          exact (mul_lt_mul_iff_right₀ (inv_pos.mpr ht_pos)).mp hlt
        have hderiv : ∀ t ∈ Icc (1 : ℝ) t₀, ∃ dφ < 0, HasDerivAt φ dφ t := by
          intro t ht
          have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
          have hht : c < h (t • y) := hge_c t ht
          have hht_pos : 0 < h (t • y) := hc_pos.trans hht
          have hq : HasDerivAt (fun r : ℝ ↦ h (r • y)) (fderiv ℝ h (t • y) y) t :=
            hasDerivAt_comp_smul hh_sm y t
          have hαq : HasDerivAt (fun r : ℝ ↦ 2 * c / h (r • y) - 1)
              (-(2 * c / h (t • y) ^ 2) * fderiv ℝ h (t • y) y) t := by
            have hinv := (hq.inv hht_pos.ne').const_mul (2 * c) |>.sub_const 1
            have hfun : (fun r : ℝ ↦ 2 * c / h (r • y) - 1) = fun r ↦ 2 * c * (h (r • y))⁻¹ - 1 := by
              funext r; rw [div_eq_mul_inv]
            rw [hfun]
            convert hinv using 1; ring
          have hφd : HasDerivAt φ
              ((-(2 * c / h (t • y) ^ 2) * fderiv ℝ h (t • y) y) * t + (2 * c / h (t • y) - 1) * 1) t :=
            hαq.mul (hasDerivAt_id t)
          refine ⟨_, ?_, hφd⟩
          have heul := hh_euler (t • y)
          have hlin : fderiv ℝ h (t • y) y * t = fderiv ℝ h (t • y) (t • y) := by
            rw [map_smul, smul_eq_mul, mul_comm]
          have hrew : (-(2 * c / h (t • y) ^ 2) * fderiv ℝ h (t • y) y) * t + (2 * c / h (t • y) - 1) * 1 =
              (2 * c / h (t • y) - 1) - (2 * c / h (t • y) ^ 2) * fderiv ℝ h (t • y) (t • y) := by
            rw [← hlin]; ring
          rw [hrew]
          have hmul := mul_le_mul_of_nonneg_left heul (div_nonneg (show 0 ≤ 2 * c by positivity) (sq_nonneg (h (t • y))))
          have hsimp : (2 * c / h (t • y) - 1) - (2 * c / h (t • y) ^ 2) * (h (t • y) - η / r) =
              -1 + 2 * c * (η / r) / h (t • y) ^ 2 := by
            field_simp [hht_pos.ne']; ring
          have hsq : c ^ 2 ≤ h (t • y) ^ 2 := sq_le_sq' (by linarith) hht.le
          have hsmall : 2 * c * (η / r) / h (t • y) ^ 2 ≤ 1 / 2 := by
            calc 2 * c * (η / r) / h (t • y) ^ 2
                ≤ 2 * c * (1 / 16) / c ^ 2 :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hηr (by positivity))
                    (sq_pos_of_pos hc_pos) hsq
              _ = (1 / 8) / c := by field_simp [hc_pos.ne']; ring
              _ ≤ 1 / 2 := by rw [div_le_iff₀ hc_pos]; linarith
          linarith
        have hcont : ContinuousOn φ (Icc 1 t₀) := fun t ht ↦
          (hderiv t ht).choose_spec.2.continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope φ
          (fun t ↦ if ht : t ∈ Icc (1 : ℝ) t₀ then (hderiv t ht).choose else 0)
          ht₀ hcont (fun t ht ↦ by
            have ht' : t ∈ Icc (1 : ℝ) t₀ := Ioo_subset_Icc_self ht
            rw [dite_eq_left ht']
            exact (hderiv t ht').choose_spec.2)
        have hξ' : ξ ∈ Icc (1 : ℝ) t₀ := Ioo_subset_Icc_self hξ
        have hneg : (φ t₀ - φ 1) / (t₀ - 1) < 0 := by
          rw [← hmv, dite_eq_left hξ']
          exact (hderiv ξ hξ').choose_spec.1
        have hlt : φ t₀ < φ 1 :=
          sub_lt_zero.mp ((div_neg_iff.mp hneg).resolve_left (by intro h; linarith [h.2]) |>.1)
        simpa [φ, α] using hlt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs_inv : 1 < s⁻¹ := one_lt_inv₀ hs_pos |>.mpr hlt
        have hx1_eq : x₁ = s⁻¹ • x₂ := by rw [hx2_eq, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        have hlt_s := hstrict x₂ s⁻¹ hx₂ hs_inv (hx1_eq ▸ hx₁)
        rw [← hx1_eq] at hlt_s
        have heq_s : α x₁ * s⁻¹ = α x₂ := by dsimp [s]; field_simp [hα1.ne', hα2.ne']
        rw [heq_s] at hlt_s
        exact lt_irrefl _ hlt_s
      · have hlt_s := hstrict x₁ s hx₁ hgt (hx2_eq ▸ hx₂)
        rw [← hx2_eq] at hlt_s
        have heq_s : α x₂ * s = α x₁ := by dsimp [s]; field_simp [hα2.ne']
        rw [heq_s] at hlt_s
        exact lt_irrefl _ hlt_s
    exact ⟨hT_fderiv, hT_maps, hDT_norm, hDT_det, hT_inj⟩

private noncomputable def radialCutoffBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 4 / 3, rIn_pos := zero_lt_one, rIn_lt_rOut := by norm_num }

/-- **Pointwise / regularity properties of the radial-reflected extension `uTilde` and its
gradient majorant `H` (`d ≥ 2`).** -/
private theorem compact_centered_eps_extension_props {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} [hK_closed : IsClosed K]
    {r R η : ℝ} (hr : 0 < r) (hR : 0 < R) (hη_pos : 0 < η) (hη_le : η ≤ r / 16)
    {w : K → ℝ} (hw : Integrable w ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    (hw0 : ∀ x, 0 ≤ w x)
    {g : K → EuclideanSpace ℝ (Fin d)}
    (hg : Integrable g ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    (hweak : ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsCompactInteriorPressureTest K ξ →
      -pressurePairing ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)) w ξ =
        ∫ x : K, ⟪g x, ξ x⟫ ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_sm : ContDiff ℝ (⊤ : ℕ∞) h)
    (hh_nn : ∀ x, 0 ≤ h x) (hh0 : h 0 ≤ η / r) (hh_convex : ConvexOn ℝ univ h)
    (hh_fderiv_le : ∀ x, ‖fderiv ℝ h x‖ ≤ 1 / r)
    (hh_euler : ∀ x, h x - η / r ≤ fderiv ℝ h x x)
    (hball_sub_int : ∀ x, h x ≤ 1 - 2 * η / r → closedBall x (η / 2) ⊆ interior K)
    (hnorm_shell : ∀ x, h x ≤ 4 / 3 * (1 - 2 * η / r) → ‖x‖ ≤ 2 * R)
    {Mχ : ℝ} (hMχ : ∀ x : ℝ, ‖deriv radialCutoffBump x‖ ≤ Mχ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hφ_le : φ.rOut ≤ η / 2) :
    let E := EuclideanSpace ℝ (Fin d)
    let c : ℝ := 1 - 2 * η / r
    let α : E → ℝ := fun x ↦ 2 * c / h x - 1
    let T : E → E := fun x ↦ α x • x
    let χc : ℝ → ℝ := fun s ↦ radialCutoffBump (s / c)
    let u : E → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt w
    let Gφ : E → E := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt g
    let u₂ : E → ℝ := fun x ↦ χc (h x) * u (T x)
    let uTilde : E → ℝ := fun x ↦ if h x ≤ c then u x else u₂ x
    let H : E → ℝ := fun x ↦
      if h x ≤ c then ‖Gφ x‖
      else if h x < 4 / 3 * c then (2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖
      else 0
    (∀ x, 0 ≤ uTilde x) ∧ Continuous uTilde ∧ Measurable H ∧
    (∀ x, h x ≤ c → ‖fderiv ℝ u x‖ ≤ ‖Gφ x‖) ∧
    (∀ x, c < h x → HasFDerivAt u₂ (fderiv ℝ u₂ x) x ∧ ‖fderiv ℝ u₂ x‖ ≤ H x) ∧
    (∀ s, 4 / 3 * c ≤ s → χc s = 0 ∧ deriv χc s = 0) := by
      intro E c α T χc u Gφ u₂ uTilde H
      let G : E → E := zeroExt g
      have hG_int : Integrable G volume := integrable_zeroExt hg
      let χ₀ : ContDiffBump (0 : ℝ) := radialCutoffBump
      have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
      have hηr : η / r ≤ 1 / 16 := (div_le_iff₀ hr).mpr (by linarith)
      have hc_ge : 7 / 8 ≤ c := by dsimp [c]; linarith [show 2 * η / r = 2 * (η / r) by ring]
      have hc_pos : 0 < c := by linarith
      obtain ⟨hT_fderiv, hT_maps, hDT_norm, _, _⟩ :=
        compact_centered_reflection_of_gauge hd (finrank_euclideanSpace_fin (𝕜 := ℝ)) hr hR hη_pos hη_le
          hh_sm hh_nn hh0 hh_convex hh_fderiv_le hh_euler hnorm_shell
      let DT : E → (E →L[ℝ] E) := fun x ↦
        α x • ContinuousLinearMap.id ℝ E + (-(2 * c / h x ^ 2) • fderiv ℝ h x).smulRight x
      let Sout : Set E := {x : E | c < h x ∧ h x < 4 / 3 * c}
      have hχc_sm : ContDiff ℝ (⊤ : ℕ∞) χc := χ₀.contDiff.comp (contDiff_id.div_const c)
      have hχc_deriv_le : ∀ s : ℝ, |deriv χc s| ≤ 2 * Mχ := by
        intro s
        have hd_s : HasDerivAt χc (deriv χ₀ (s / c) * c⁻¹) s := by
          have h1 := ((χ₀.contDiff (n := 1)).differentiable one_ne_zero (s / c)).hasDerivAt.comp s
            ((hasDerivAt_id s).div_const c)
          rwa [one_div] at h1
        rw [hd_s.deriv, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
        have hcinv : c⁻¹ ≤ 2 := (inv_le_comm₀ hc_pos zero_lt_two).mpr (by linarith)
        calc |deriv χ₀ (s / c)| * c⁻¹ ≤ Mχ * 2 := mul_le_mul (hMχ _) hcinv (inv_pos.mpr hc_pos).le hMχ_nn
          _ = 2 * Mχ := mul_comm _ _
      have hχc_zero_ge : ∀ s : ℝ, 4 / 3 * c ≤ s → χc s = 0 ∧ deriv χc s = 0 := by
        intro s hs
        have hge : χ₀.rOut ≤ dist (s / c) 0 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by linarith) hc_pos)]
          change 4 / 3 ≤ s / c
          rwa [le_div_iff₀ hc_pos]
        refine ⟨χ₀.zero_of_le_dist hge, ?_⟩
        have hright : ∀ᶠ y in 𝓝[>] s, χc y = 0 := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hge' : χ₀.rOut ≤ dist (y / c) 0 := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by linarith [hy.out]) hc_pos)]
            change 4 / 3 ≤ y / c
            rw [le_div_iff₀ hc_pos]; linarith [hy.out]
          exact χ₀.zero_of_le_dist hge'
        have hd_right : HasDerivWithinAt χc 0 (Ioi s) s :=
          (hasDerivWithinAt_const s (Ioi s) 0).congr_of_eventuallyEq hright (χ₀.zero_of_le_dist hge)
        have hd_all : HasDerivAt χc (deriv χc s) s := (hχc_sm.differentiable (by norm_num) s).hasDerivAt
        exact (hd_all.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)).symm.trans
          (hd_right.derivWithin (uniqueDiffWithinAt_Ioi s))
      obtain ⟨hWφ_sm, hWφ_nn, _, _, hfd⟩ := mollified_weak_gradient_eq hw hw0 hg hweak φ
      have hGφ_cont : Continuous Gφ := continuous_mollify φ hG_int
      have hu_fderiv : ∀ x : E, h x ≤ c → ‖fderiv ℝ u x‖ ≤ ‖Gφ x‖ := by
        intro x hx
        have hball : closedBall x φ.rOut ⊆ interior K :=
          (closedBall_subset_closedBall hφ_le).trans (hball_sub_int x hx)
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        rw [hfd x hball v]
        exact abs_real_inner_le_norm _ v
      have huTilde_nn : ∀ x, 0 ≤ uTilde x := fun x ↦ by
        dsimp [uTilde, u₂]; split_ifs
        · exact hWφ_nn x
        · exact mul_nonneg (χ₀.nonneg' _) (hWφ_nn _)
      have huTilde_cont : Continuous uTilde := by
        have hcl1 : IsClosed {x : E | h x ≤ c} := isClosed_le hh_sm.continuous continuous_const
        have hcl2 : IsClosed {x : E | c ≤ h x} := isClosed_le continuous_const hh_sm.continuous
        have hu₂_cont : ContinuousOn u₂ {x : E | c ≤ h x} := by
          refine ((hχc_sm.continuous.comp hh_sm.continuous).continuousOn).mul ?_
          refine hWφ_sm.continuous.comp_continuousOn ?_
          have hα_cont : ContinuousOn α {x : E | c ≤ h x} :=
            (continuousOn_const.div hh_sm.continuous.continuousOn fun x hx ↦
              (hc_pos.trans_le hx).ne').sub continuousOn_const
          exact hα_cont.smul continuousOn_id
        have heq_on : ∀ x : E, h x = c → u x = u₂ x := by
          intro x hxc
          have hχ1 : χc c = 1 := χ₀.one_of_mem_closedBall (by
            rw [div_self hc_pos.ne', mem_closedBall, dist_zero_right]; norm_num [χ₀, radialCutoffBump])
          have hT1 : T x = x := by
            dsimp [T, α]
            rw [hxc, mul_div_cancel_right₀ (2 : ℝ) hc_pos.ne', show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
          simp [u₂, hxc, hχ1, hT1]
        have huTilde_eq : ∀ x ∈ {x : E | c ≤ h x}, uTilde x = u₂ x := fun x hx ↦ by
          dsimp [uTilde]; split_ifs with hle
          · exact heq_on x (le_antisymm hle hx)
          · rfl
        have huTilde_cont1 : ContinuousOn uTilde {x : E | h x ≤ c} :=
          hWφ_sm.continuous.continuousOn.congr fun x hx ↦ by
            have hx' : h x ≤ c := hx
            simp only [uTilde, hx', ↓reduceIte]; rfl
        have huTilde_cont2 : ContinuousOn uTilde {x : E | c ≤ h x} := hu₂_cont.congr huTilde_eq
        rw [← continuousOn_univ, show (univ : Set E) = {x : E | h x ≤ c} ∪ {x : E | c ≤ h x} by
          ext x; exact ⟨fun _ ↦ le_total (h x) c, fun _ ↦ trivial⟩]
        exact huTilde_cont1.union_of_isClosed huTilde_cont2 hcl1 hcl2
      have hH_meas : Measurable H := by
        have hS1 : MeasurableSet {x : E | h x ≤ c} :=
          (isClosed_le hh_sm.continuous continuous_const).measurableSet
        have hS2 : MeasurableSet {x : E | h x < 4 / 3 * c} :=
          (isOpen_lt hh_sm.continuous continuous_const).measurableSet
        have hT_meas : Measurable T :=
          (((measurable_const.div hh_sm.continuous.measurable).sub measurable_const)).smul measurable_id
        refine Measurable.ite hS1 hGφ_cont.norm.measurable ?_
        refine Measurable.ite hS2 ?_ measurable_const
        exact (measurable_const.mul (hWφ_sm.continuous.measurable.comp hT_meas)).add
          (measurable_const.mul (hGφ_cont.norm.measurable.comp hT_meas))
      -- Bound `‖fderiv ℝ u₂ x‖ ≤ H x` on `{x | c < h x}`.
      have hu₂_fderiv_le : ∀ x : E, c < h x →
          HasFDerivAt u₂ (fderiv ℝ u₂ x) x ∧ ‖fderiv ℝ u₂ x‖ ≤ H x := by
        intro x hx
        have hhx_pos : 0 < h x := hc_pos.trans hx
        have hprod : HasFDerivAt u₂
            (χc (h x) • ((fderiv ℝ u (T x)).comp (DT x)) +
              u (T x) • (deriv χc (h x) • fderiv ℝ h x)) x :=
          hasFDerivAt_radial_extension hχc_sm hh_sm hWφ_sm (hT_fderiv x hhx_pos)
        refine ⟨hprod.fderiv ▸ hprod, ?_⟩
        rw [hprod.fderiv]
        by_cases hlt : h x < 4 / 3 * c
        · have hxSout : x ∈ Sout := ⟨hx, hlt⟩
          have hTx_lt : h (T x) < c := hT_maps x hxSout
          have h1 : ‖χc (h x) • ((fderiv ℝ u (T x)).comp (DT x))‖ ≤ (1 + 5 * R / r) * ‖Gφ (T x)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ₀.nonneg' _)]
            calc χc (h x) * ‖(fderiv ℝ u (T x)).comp (DT x)‖
                ≤ 1 * (‖fderiv ℝ u (T x)‖ * ‖DT x‖) :=
                  mul_le_mul χ₀.le_one (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
              _ ≤ 1 * (‖Gφ (T x)‖ * (1 + 5 * R / r)) := by
                  rw [one_mul, one_mul]
                  exact mul_le_mul (hu_fderiv (T x) hTx_lt.le) (hDT_norm x hxSout) (norm_nonneg _) (norm_nonneg _)
              _ = (1 + 5 * R / r) * ‖Gφ (T x)‖ := by ring
          have h2 : ‖u (T x) • (deriv χc (h x) • fderiv ℝ h x)‖ ≤ (2 * Mχ / r) * u (T x) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hWφ_nn _), Real.norm_eq_abs]
            calc u (T x) * (|deriv χc (h x)| * ‖fderiv ℝ h x‖)
                ≤ u (T x) * ((2 * Mχ) * (1 / r)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hχc_deriv_le _) (hh_fderiv_le x) (norm_nonneg _) (by positivity))
                    (hWφ_nn _)
              _ = 2 * Mχ / r * u (T x) := by ring
          have hH_val : H x = (2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖ := by
            simp [H, not_le.mpr hx, hlt]
          rw [hH_val]
          calc ‖χc (h x) • ((fderiv ℝ u (T x)).comp (DT x)) +
                u (T x) • (deriv χc (h x) • fderiv ℝ h x)‖
              ≤ ‖χc (h x) • ((fderiv ℝ u (T x)).comp (DT x))‖ +
                ‖u (T x) • (deriv χc (h x) • fderiv ℝ h x)‖ := norm_add_le _ _
            _ ≤ (1 + 5 * R / r) * ‖Gφ (T x)‖ + (2 * Mχ / r) * u (T x) := add_le_add h1 h2
            _ = _ := add_comm _ _
        · push Not at hlt
          obtain ⟨hχ0, hχd0⟩ := hχc_zero_ge (h x) hlt
          have hH_val : H x = 0 := by simp [H, not_le.mpr hx, not_lt.mpr hlt]
          rw [hH_val, hχ0, hχd0]
          simp
      exact ⟨huTilde_nn, huTilde_cont, hH_meas, hu_fderiv, hu₂_fderiv_le, hχc_zero_ge⟩

/-- **1D line dominance for `loomis_whitney_euclidean` along every coordinate axis (`d ≥ 2`).** -/
private theorem compact_centered_eps_line_bound {d : ℕ}
    {r R η Mχ : ℝ} (hr : 0 < r) (hR : 0 < R) (hη_le : η ≤ r / 16) (hMχ_nn : 0 ≤ Mχ)
    {h u : EuclideanSpace ℝ (Fin d) → ℝ}
    {Gφ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh_sm : ContDiff ℝ (⊤ : ℕ∞) h) (hh_convex : ConvexOn ℝ univ h)
    (hnorm_shell : ∀ x, h x ≤ 4 / 3 * (1 - 2 * η / r) → ‖x‖ ≤ 2 * R)
    (hWφ_sm : ContDiff ℝ (⊤ : ℕ∞) u) (hGφ_cont : Continuous Gφ)
    (hu_fderiv : ∀ x, h x ≤ 1 - 2 * η / r → ‖fderiv ℝ u x‖ ≤ ‖Gφ x‖) :
    let E := EuclideanSpace ℝ (Fin d)
    let c : ℝ := 1 - 2 * η / r
    let α : E → ℝ := fun x ↦ 2 * c / h x - 1
    let T : E → E := fun x ↦ α x • x
    let χc : ℝ → ℝ := fun s ↦ radialCutoffBump (s / c)
    let u₂ : E → ℝ := fun x ↦ χc (h x) * u (T x)
    let uTilde : E → ℝ := fun x ↦ if h x ≤ c then u x else u₂ x
    let H : E → ℝ := fun x ↦
      if h x ≤ c then ‖Gφ x‖
      else if h x < 4 / 3 * c then (2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖
      else 0
    (∀ x, 0 ≤ uTilde x) → Continuous uTilde →
    (∀ x, c < h x → HasFDerivAt u₂ (fderiv ℝ u₂ x) x ∧ ‖fderiv ℝ u₂ x‖ ≤ H x) →
    (∀ s, 4 / 3 * c ≤ s → χc s = 0 ∧ deriv χc s = 0) →
    ∀ (i : Fin d) (x : E),
      ENNReal.ofReal (uTilde x) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (H (WithLp.toLp 2 (Function.update x.ofLp i t))) ∂volume := by
        intro E c α T χc u₂ uTilde H huTilde_nn huTilde_cont hu₂_fderiv_le hχc_zero_ge i x
        have hηr : η / r ≤ 1 / 16 := (div_le_iff₀ hr).mpr (by linarith)
        have hc_pos : 0 < c := by dsimp [c]; linarith [show 2 * η / r = 2 * (η / r) by ring]
        have hχc_sm : ContDiff ℝ (⊤ : ℕ∞) χc := radialCutoffBump.contDiff.comp (contDiff_id.div_const c)
        let L : ℝ → E := fun t ↦ WithLp.toLp 2 (Function.update x.ofLp i t)
        have hL_cont : Continuous L := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hj]; exact continuous_const
        let q : ℝ → ℝ := fun t ↦ h (L t)
        have hq_cont : Continuous q := hh_sm.continuous.comp hL_cont
        have hq_conv : ConvexOn ℝ univ q := by
          refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
          have hL_aff : L (a * s + b * t) = a • L s + b • L t := by
            ext j
            change Function.update x.ofLp i (a * s + b * t) j =
              a * Function.update x.ofLp i s j + b * Function.update x.ofLp i t j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj, ← add_mul, hab]
          change h (L (a * s + b * t)) ≤ a * h (L s) + b * h (L t)
          rw [hL_aff]
          exact hh_convex.2 (mem_univ _) (mem_univ _) ha hb hab
        have hq_coerc : ∀ t : ℝ, 2 * R < |t| → 4 / 3 * c < q t := by
          intro t ht
          have hnorm : 2 * R < ‖L t‖ := by
            have h1 : |t| ≤ ‖L t‖ := by
              simpa [L, Real.norm_eq_abs] using PiLp.norm_apply_le (L t) i
            exact ht.trans_le h1
          by_contra hle
          push Not at hle
          linarith [hnorm_shell (L t) hle]
        let f : ℝ → ℝ := fun t ↦ uTilde (L t)
        let hfn : ℝ → ℝ := fun t ↦ H (L t)
        let M : ℝ := -(2 * R + ‖x‖ + 1)
        have hMx : M ≤ x.ofLp i := by
          have hcoord : |x.ofLp i| ≤ ‖x‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          linarith [(abs_le.mp hcoord).1]
        have hqM : 4 / 3 * c < q M := by
          apply hq_coerc
          have hMneg : M < 0 := by dsimp [M]; linarith [norm_nonneg x]
          rw [abs_of_neg hMneg]; dsimp [M]; linarith [norm_nonneg x]
        have hfM : f M = 0 := by
          have hnot : ¬ h (L M) ≤ c := by dsimp [q] at hqM; linarith
          simp only [f, uTilde, hnot, ↓reduceIte, u₂]
          rw [(hχc_zero_ge (q M) hqM.le).1, zero_mul]
        have hfx : f (x.ofLp i) = uTilde x := by
          dsimp [f, L]; congr 1; ext j; simp [Function.update_eq_self]
        rw [← abs_of_nonneg (huTilde_nn x), ← hfx]
        -- Helper for outer intervals where `q > c` on `Ioo a b` and `q ≥ c` on `Icc a b`.
        have houter : ∀ (a b : ℝ), a ≤ b → (∀ t ∈ Ioo a b, c < q t) →
            ∃ f' : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) ∧
              IntervalIntegrable f' volume a b ∧ ∀ t ∈ Ioo a b, ‖f' t‖ ≤ hfn t := by
          intro a b hab hgt
          let f' : ℝ → ℝ := fun t ↦ if c < q t then fderiv ℝ u₂ (L t) (EuclideanSpace.single i 1) else 0
          have hf'_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := by
            intro t ht
            have hqt : c < q t := hgt t ht
            have hev : f =ᶠ[𝓝 t] fun s ↦ u₂ (L s) := by
              filter_upwards [(isOpen_lt continuous_const hq_cont).mem_nhds hqt] with s hs
              have hs' : ¬ h (L s) ≤ c := not_le.mpr hs
              simp only [f, uTilde, hs', ↓reduceIte]
            have hd2 := hasDerivAt_update_euclidean (hu₂_fderiv_le (L t) hqt).1
            simpa [f', hqt] using hd2.congr_of_eventuallyEq hev
          have hf'_dom : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ hfn t := by
            intro t ht
            have hqt : c < q t := hgt t ht
            simp only [f', hqt, ↓reduceIte]
            calc ‖fderiv ℝ u₂ (L t) (EuclideanSpace.single i 1)‖
                ≤ ‖fderiv ℝ u₂ (L t)‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ u₂ (L t)‖ := by rw [norm_euclidean_single_one, mul_one]
              _ ≤ hfn t := (hu₂_fderiv_le (L t) hqt).2
          -- `f'` is measurable and bounded on `[a, b]` because `H` is bounded on the compact image `L '' [a, b]`!
          have hf'_int : IntervalIntegrable f' volume a b := by
            have hK_ab : IsCompact (L '' Icc a b) := isCompact_Icc.image hL_cont
            -- Bound `hfn` uniformly on `Icc a b`:
            have hK_T : IsCompact (T '' (L '' Icc a b ∩ {z | c ≤ h z})) := by
              have hcl : IsClosed {z : E | c ≤ h z} := isClosed_le continuous_const hh_sm.continuous
              have hcomp_sub : IsCompact (L '' Icc a b ∩ {z | c ≤ h z}) := hK_ab.inter_right hcl
              have hT_cont : ContinuousOn T {z : E | c ≤ h z} :=
                ((continuousOn_const.div hh_sm.continuous.continuousOn fun z hz ↦
                  (hc_pos.trans_le hz).ne').sub continuousOn_const).smul continuousOn_id
              exact hcomp_sub.image_of_continuousOn (hT_cont.mono inter_subset_right)
            obtain ⟨Bu, hBu⟩ := hK_T.exists_bound_of_continuousOn hWφ_sm.continuous.continuousOn
            obtain ⟨BG, hBG⟩ := hK_T.exists_bound_of_continuousOn hGφ_cont.continuousOn
            let B : ℝ := (2 * Mχ / r) * max Bu 0 + (1 + 5 * R / r) * max BG 0
            have hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioc a b)) := by
              have hcont_gt : ContinuousOn (fun t ↦ fderiv ℝ u₂ (L t) (EuclideanSpace.single i 1))
                  {t : ℝ | c < q t} :=
                continuousOn_radial_extension_deriv hχc_sm hh_sm hWφ_sm hc_pos hL_cont
                  (EuclideanSpace.single i 1)
              have hset_eq : (Ioc a b : Set ℝ) =ᵐ[volume] Ioo a b := by
                rw [ae_eq_set]
                refine ⟨?_, by simp [sdiff_eq_empty.mpr Ioo_subset_Ioc_self]⟩
                have hdiff : Ioc a b \ Ioo a b ⊆ {b} := fun t ht ↦
                  le_antisymm ht.1.2 (not_lt.mp fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩)
                exact measure_mono_null hdiff (by simp)
              rw [Measure.restrict_congr_set hset_eq]
              refine ((hcont_gt.mono fun t ht ↦ hgt t ht).aestronglyMeasurable measurableSet_Ioo).congr ?_
              filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
              simp [f', hgt t ht]
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
            refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' hf'_meas ?_
            have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              have hdiff : {t | ¬(t ∈ Ioc a b → t ∈ Ioo a b)} ⊆ {b} := by
                intro t ht; simp only [mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and, not_lt] at ht
                exact le_antisymm ht.1.2 (ht.2 ht.1.1)
              exact measure_mono_null hdiff (by simp)
            filter_upwards [hIoo_ae] with t ht
            refine (hf'_dom t ht).trans ?_
            have hqt : c < q t := hgt t ht
            have hTmem : T (L t) ∈ T '' (L '' Icc a b ∩ {z | c ≤ h z}) :=
              ⟨L t, ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, hqt.le⟩, rfl⟩
            have hnot : ¬ h (L t) ≤ c := not_le.mpr hqt
            simp only [hfn, H, hnot, ↓reduceIte]
            split_ifs with hlt
            · refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans ((hBu _ hTmem).trans (le_max_left _ _))) (by positivity)
              · exact mul_le_mul_of_nonneg_left
                  ((hBG _ hTmem).trans (le_max_left _ _)) (by positivity)
            · positivity
          exact ⟨f', hf'_deriv, hf'_int, hf'_dom⟩
        -- Now split on whether `B := {t : ℝ | q t ≤ c}` is empty or a compact interval `[t₁, t₂]`.
        let Bset : Set ℝ := {t : ℝ | q t ≤ c}
        by_cases hBemp : Bset.Nonempty
        · have hB_bdd : Bset ⊆ Icc (-(2 * R)) (2 * R) := fun t ht ↦ by
            have hle : |t| ≤ 2 * R := by
              by_contra hgt; push Not at hgt
              have := hq_coerc t hgt
              change q t ≤ c at ht
              linarith
            exact abs_le.mp hle
          have hB_closed : IsClosed Bset := isClosed_le hq_cont continuous_const
          let t₁ : ℝ := sInf Bset
          let t₂ : ℝ := sSup Bset
          have ht1_mem : t₁ ∈ Bset := hB_closed.csInf_mem hBemp ⟨-(2 * R), fun t ht ↦ (hB_bdd ht).1⟩
          have ht2_mem : t₂ ∈ Bset := hB_closed.csSup_mem hBemp ⟨2 * R, fun t ht ↦ (hB_bdd ht).2⟩
          have ht12 : t₁ ≤ t₂ := le_csSup ⟨2 * R, fun t ht ↦ (hB_bdd ht).2⟩ ht1_mem
          have hM1 : M ≤ t₁ := by
            have h1 : -(2 * R) ≤ t₁ := (hB_bdd ht1_mem).1
            dsimp [M]; linarith [norm_nonneg x]
          have hlt1 : ∀ t < t₁, c < q t := fun t ht ↦ by
            by_contra hle; push Not at hle
            exact not_le_of_gt ht (csInf_le ⟨-(2 * R), fun s hs ↦ (hB_bdd hs).1⟩ hle)
          have hgt2 : ∀ t, t₂ < t → c < q t := fun t ht ↦ by
            by_contra hle; push Not at hle
            exact not_le_of_gt ht (le_csSup ⟨2 * R, fun s hs ↦ (hB_bdd hs).2⟩ hle)
          have hmid : ∀ t ∈ Icc t₁ t₂, q t ≤ c := fun t ht ↦ by
            rcases eq_or_lt_of_le ht12 with heq | hlt12
            · have : t = t₁ := le_antisymm (heq ▸ ht.2) ht.1
              rw [this]; exact ht1_mem
            · let a : ℝ := (t₂ - t) / (t₂ - t₁)
              let b : ℝ := (t - t₁) / (t₂ - t₁)
              have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hlt12).le
              have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt12).le
              have hab : a + b = 1 := by dsimp [a, b]; field_simp [(sub_pos.mpr hlt12).ne']; ring
              have ht_eq : a • t₁ + b • t₂ = t := by
                change a * t₁ + b * t₂ = t
                dsimp [a, b]; field_simp [(sub_pos.mpr hlt12).ne']; ring
              have hcv := hq_conv.2 (mem_univ t₁) (mem_univ t₂) ha hb hab
              rw [ht_eq] at hcv
              simp only [smul_eq_mul] at hcv
              have h1 : q t₁ ≤ c := ht1_mem
              have h2 : q t₂ ≤ c := ht2_mem
              calc q t ≤ a * q t₁ + b * q t₂ := hcv
                _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
                _ = c := by rw [← add_mul, hab, one_mul]
          refine piecewise_two_split_line_bound (huTilde_cont.comp hL_cont) ht12
            (fun a b hab hb1 ↦ houter a b hab fun t ht ↦ hlt1 t (lt_of_lt_of_le ht.2 hb1))
            (fun a b ha1 hab hb2 ↦ by
              let f' : ℝ → ℝ := fun t ↦ fderiv ℝ u (L t) (EuclideanSpace.single i 1)
              have hf'_cont : Continuous f' :=
                ((hWφ_sm.continuous_fderiv (by simp)).comp hL_cont).clm_apply continuous_const
              refine ⟨f', fun t ht ↦ ?_, hf'_cont.intervalIntegrable a b, fun t ht ↦ ?_⟩
              · have hsub : Ioo a b ⊆ Icc t₁ t₂ := fun s hs ↦ ⟨ha1.trans hs.1.le, hs.2.le.trans hb2⟩
                have hev : f =ᶠ[𝓝 t] fun s ↦ u (L s) := by
                  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
                  have hs' : h (L s) ≤ c := hmid s (hsub hs)
                  simp only [f, uTilde, hs', ↓reduceIte]
                exact (hasDerivAt_update_euclidean
                  (hWφ_sm.differentiable (by norm_num) _).hasFDerivAt).congr_of_eventuallyEq hev
              · have hqt : q t ≤ c := hmid t ⟨ha1.trans ht.1.le, ht.2.le.trans hb2⟩
                calc ‖f' t‖
                    ≤ ‖fderiv ℝ u (L t)‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ = ‖fderiv ℝ u (L t)‖ := by rw [norm_euclidean_single_one, mul_one]
                  _ ≤ ‖Gφ (L t)‖ := hu_fderiv (L t) hqt
                  _ = hfn t := by
                      have hqt' : h (L t) ≤ c := hqt
                      simp only [hfn, H, hqt', ↓reduceIte])
            (fun a b ha2 hab ↦ houter a b hab fun t ht ↦ hgt2 t (lt_of_le_of_lt ha2 ht.1))
            hMx hM1 hfM
        · -- `Bset = ∅`: `c < q t` for ALL `t : ℝ`!
          have hall_gt : ∀ t : ℝ, c < q t := fun t ↦ by
            by_contra hle; push Not at hle; exact hBemp ⟨t, hle⟩
          obtain ⟨f', hf', hint', hdom'⟩ := houter M (x.ofLp i) hMx fun t _ ↦ hall_gt t
          calc ENNReal.ofReal |f (x.ofLp i)|
              = ENNReal.ofReal |f (x.ofLp i) - f M| := by rw [hfM, sub_zero]
            _ ≤ ∫⁻ t in Ioo M (x.ofLp i), ENNReal.ofReal (hfn t) ∂volume :=
                  abs_sub_le_setLIntegral_Ioo hMx (huTilde_cont.comp hL_cont).continuousOn hf' hint' hdom'
            _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (hfn t) ∂volume := setLIntegral_le_lintegral _ _

/-- **Single-mollifier Loomis–Whitney bound on `{h < c}` via radial reflection `T` (`d ≥ 2`).** -/
private theorem compact_centered_eps_bound {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} [hK_closed : IsClosed K]
    {r R η : ℝ} (hr : 0 < r) (hR : 0 < R) (hη_pos : 0 < η) (hη_le : η ≤ r / 16)
    {w : K → ℝ} (hw : Integrable w ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    (hw0 : ∀ x, 0 ≤ w x)
    {g : K → EuclideanSpace ℝ (Fin d)}
    (hg : Integrable g ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    (hweak : ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsCompactInteriorPressureTest K ξ →
      -pressurePairing ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)) w ξ =
        ∫ x : K, ⟪g x, ξ x⟫ ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_sm : ContDiff ℝ (⊤ : ℕ∞) h)
    (hh_nn : ∀ x, 0 ≤ h x) (hh0 : h 0 ≤ η / r) (hh_convex : ConvexOn ℝ univ h)
    (hh_fderiv_le : ∀ x, ‖fderiv ℝ h x‖ ≤ 1 / r)
    (hh_euler : ∀ x, h x - η / r ≤ fderiv ℝ h x x)
    (hball_sub_int : ∀ x, h x ≤ 1 - 2 * η / r → closedBall x (η / 2) ⊆ interior K)
    (hnorm_shell : ∀ x, h x ≤ 4 / 3 * (1 - 2 * η / r) → ‖x‖ ≤ 2 * R)
    {Mχ : ℝ} (hMχ : ∀ x : ℝ, ‖deriv radialCutoffBump x‖ ≤ Mχ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hφ_le : φ.rOut ≤ η / 2) :
    let E := EuclideanSpace ℝ (Fin d)
    let ref := (volume : Measure E).comap (Subtype.val : K → E)
    let c : ℝ := 1 - 2 * η / r
    let CS : ℝ := max (1 + (2 : ℝ) ^ d * (1 + 5 * R / r)) ((2 : ℝ) ^ (d + 1) * (Mχ + 1))
    (∫⁻ x in {x : E | h x < c},
      ENNReal.ofReal ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt w) x) ^
        ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
    ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) := by
      intro E ref c CS
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
      have hηr : η / r ≤ 1 / 16 := (div_le_iff₀ hr).mpr (by linarith)
      have hc_pos : 0 < c := by dsimp [c]; linarith [show 2 * η / r = 2 * (η / r) by ring]
      obtain ⟨hT_fderiv, _, _, hDT_det, hT_inj⟩ :=
        compact_centered_reflection_of_gauge hd (finrank_euclideanSpace_fin (𝕜 := ℝ)) hr hR hη_pos hη_le
          hh_sm hh_nn hh0 hh_convex hh_fderiv_le hh_euler hnorm_shell
      obtain ⟨hWφ_sm, hWφ_nn, hWφ_L1, hGφ_L1, _⟩ := mollified_weak_gradient_eq hw hw0 hg hweak φ
      have hGφ_cont : Continuous (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt g) :=
        continuous_mollify φ (integrable_zeroExt hg)
      obtain ⟨huTilde_nn, huTilde_cont, hH_meas, hu_fderiv, hu₂_fderiv_le, hχc_zero_ge⟩ :=
        compact_centered_eps_extension_props hd hr hR hη_pos hη_le hw hw0 hg hweak
          hh_sm hh_nn hh0 hh_convex hh_fderiv_le hh_euler hball_sub_int hnorm_shell hMχ φ hφ_le
      let α : E → ℝ := fun x ↦ 2 * c / h x - 1
      let T : E → E := fun x ↦ α x • x
      let DT : E → (E →L[ℝ] E) := fun x ↦
        α x • ContinuousLinearMap.id ℝ E + (-(2 * c / h x ^ 2) • fderiv ℝ h x).smulRight x
      let Sout : Set E := {x : E | c < h x ∧ h x < 4 / 3 * c}
      have hSout_open : IsOpen Sout :=
        (isOpen_lt continuous_const hh_sm.continuous).inter
          (isOpen_lt hh_sm.continuous continuous_const)
      let χc : ℝ → ℝ := fun s ↦ radialCutoffBump (s / c)
      let u : E → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt w
      let Gφ : E → E := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt g
      let u₂ : E → ℝ := fun x ↦ χc (h x) * u (T x)
      let uTilde : E → ℝ := fun x ↦ if h x ≤ c then u x else u₂ x
      let H : E → ℝ := fun x ↦
        if h x ≤ c then ‖Gφ x‖
        else if h x < 4 / 3 * c then (2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖
        else 0
      have hline := compact_centered_eps_line_bound hr hR hη_le hMχ_nn hh_sm hh_convex hnorm_shell
        hWφ_sm hGφ_cont hu_fderiv huTilde_nn huTilde_cont hu₂_fderiv_le hχc_zero_ge
      -- Apply `loomis_whitney_euclidean` and bound `∫⁻ H` via change of variables on `Sout`!
      have hgns := loomis_whitney_euclidean hd (huTilde_cont.measurable.ennreal_ofReal)
        (hH_meas.ennreal_ofReal) hline
      have hLHS_le : (∫⁻ x in {x : E | h x < c}, ENNReal.ofReal (u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^
            (((d : ℝ) - 1) / (d : ℝ)) ≤
          (∫⁻ x, ENNReal.ofReal (uTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
        refine ENNReal.rpow_le_rpow ?_ (div_pos hd1_pos hd_pos).le
        calc ∫⁻ x in {x : E | h x < c}, ENNReal.ofReal (u x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume
            = ∫⁻ x in {x : E | h x < c}, ENNReal.ofReal (uTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume :=
                setLIntegral_congr_fun (isOpen_lt hh_sm.continuous continuous_const).measurableSet fun x hx ↦ by
                  have hx' : h x ≤ c := le_of_lt hx
                  simp only [uTilde, hx', ↓reduceIte]
          _ ≤ ∫⁻ x, ENNReal.ofReal (uTilde x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume :=
                setLIntegral_le_lintegral _ _
      -- Change of variables on `Sout`: for any nonnegative measurable `F`, `∫⁻_{Sout} F(T x) ≤ 2^d ∫⁻ F`.
      have hcov_T : ∀ (F : E → ℝ≥0∞),
          ∫⁻ x in Sout, F (T x) ∂volume ≤ (2 : ℝ≥0∞) ^ d * ∫⁻ y, F y ∂volume := by
        intro F
        have hdet_inv : ∀ x ∈ Sout, (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal |(DT x).toLinearMap.det| := by
          intro x hx
          have h1 := hDT_det x hx
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d * |(DT x).toLinearMap.det| := by
            have := mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two d)
            rwa [← mul_pow, mul_one_div_cancel (two_ne_zero), one_pow] at this
          have h3 := ENNReal.ofReal_le_ofReal h2
          rwa [ENNReal.ofReal_one, ENNReal.ofReal_mul (pow_nonneg zero_le_two d),
            ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at h3
        calc ∫⁻ x in Sout, F (T x) ∂volume
            ≤ ∫⁻ x in Sout, ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal |(DT x).toLinearMap.det|) * F (T x) ∂volume :=
              setLIntegral_mono' hSout_open.measurableSet fun x hx ↦ by
                simpa using mul_le_mul' (hdet_inv x hx) le_rfl
          _ = (2 : ℝ≥0∞) ^ d * ∫⁻ x in Sout, ENNReal.ofReal |(DT x).toLinearMap.det| * F (T x) ∂volume := by
              simp_rw [mul_assoc]
              rw [lintegral_const_mul' _ _ (by finiteness)]
          _ = (2 : ℝ≥0∞) ^ d * ∫⁻ y in T '' Sout, F y ∂volume := by
              rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hSout_open.measurableSet
                (fun x hx ↦ (hT_fderiv x (hc_pos.trans hx.1)).hasFDerivWithinAt) hT_inj F]
          _ ≤ (2 : ℝ≥0∞) ^ d * ∫⁻ y, F y ∂volume :=
              mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      -- Bound `∫⁻ H` across `{h ≤ c}`, `Sout`, and `{h ≥ 4/3 c}`.
      have hH_int_le : ∫⁻ x, ENNReal.ofReal (H x) ∂volume ≤
          ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) := by
        have hS1_meas : MeasurableSet {x : E | h x ≤ c} :=
          (isClosed_le hh_sm.continuous continuous_const).measurableSet
        have hpart : ∫⁻ x, ENNReal.ofReal (H x) ∂volume =
            (∫⁻ x in {x : E | h x ≤ c}, ENNReal.ofReal ‖Gφ x‖ ∂volume) +
            (∫⁻ x in Sout, ENNReal.ofReal ((2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖) ∂volume) := by
          rw [← lintegral_add_compl _ hS1_meas]
          congr 1
          · exact setLIntegral_congr_fun hS1_meas fun x hx ↦ by
              have hx' : h x ≤ c := hx
              simp only [H, hx', ↓reduceIte]
          · rw [← lintegral_indicator hS1_meas.compl, ← lintegral_indicator hSout_open.measurableSet]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx1 : h x ≤ c
            · have hnotS : x ∉ Sout := fun hS ↦ not_lt_of_ge hx1 hS.1
              have hnotC : x ∉ {x : E | h x ≤ c}ᶜ := fun hc' ↦ hc' hx1
              simp [indicator_of_notMem hnotC, indicator_of_notMem hnotS]
            · push Not at hx1
              by_cases hx2 : h x < 4 / 3 * c
              · have hinS : x ∈ Sout := ⟨hx1, hx2⟩
                simp [indicator_of_mem hinS, H, not_le.mpr hx1, hx2]
              · have hnotS : x ∉ Sout := fun hS ↦ hx2 hS.2
                simp [indicator_of_notMem hnotS, H, not_le.mpr hx1, hx2]
        rw [hpart]
        have hSout_split :
            ∫⁻ x in Sout, ENNReal.ofReal ((2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖) ∂volume ≤
              ENNReal.ofReal (2 * Mχ / r) * ((2 : ℝ≥0∞) ^ d * ∫⁻ y, ENNReal.ofReal (u y) ∂volume) +
              ENNReal.ofReal (1 + 5 * R / r) * ((2 : ℝ≥0∞) ^ d * ∫⁻ y, ENNReal.ofReal ‖Gφ y‖ ∂volume) := by
          have hpt : ∀ x, ENNReal.ofReal ((2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖) =
              ENNReal.ofReal (2 * Mχ / r) * ENNReal.ofReal (u (T x)) +
              ENNReal.ofReal (1 + 5 * R / r) * ENNReal.ofReal ‖Gφ (T x)‖ := fun x ↦ by
            rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hWφ_nn _)) (mul_nonneg (by positivity) (norm_nonneg _)),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp_rw [hpt]
          have hT_meas : Measurable T :=
            (((measurable_const.div hh_sm.continuous.measurable).sub measurable_const)).smul measurable_id
          have huT_meas : Measurable (fun x ↦ ENNReal.ofReal (2 * Mχ / r) * ENNReal.ofReal (u (T x))) :=
            (hWφ_sm.continuous.measurable.comp hT_meas).ennreal_ofReal.const_mul _
          rw [lintegral_add_left huT_meas,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact add_le_add (mul_le_mul' le_rfl (hcov_T (fun y ↦ ENNReal.ofReal (u y))))
            (mul_le_mul' le_rfl (hcov_T (fun y ↦ ENNReal.ofReal ‖Gφ y‖)))
        have hG_int_nn : 0 ≤ ∫ x : K, ‖g x‖ ∂ref := integral_nonneg fun _ ↦ norm_nonneg _
        have hW_int_nn : 0 ≤ ∫ x : K, w x ∂ref := integral_nonneg hw0
        calc (∫⁻ x in {x : E | h x ≤ c}, ENNReal.ofReal ‖Gφ x‖ ∂volume) +
              (∫⁻ x in Sout, ENNReal.ofReal ((2 * Mχ / r) * u (T x) + (1 + 5 * R / r) * ‖Gφ (T x)‖) ∂volume)
            ≤ (∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume) +
              (ENNReal.ofReal (2 * Mχ / r) * ((2 : ℝ≥0∞) ^ d * ∫⁻ y, ENNReal.ofReal (u y) ∂volume) +
               ENNReal.ofReal (1 + 5 * R / r) * ((2 : ℝ≥0∞) ^ d * ∫⁻ y, ENNReal.ofReal ‖Gφ y‖ ∂volume)) :=
              add_le_add (setLIntegral_le_lintegral _ _) hSout_split
          _ ≤ ENNReal.ofReal (∫ x : K, ‖g x‖ ∂ref) +
              (ENNReal.ofReal (2 * Mχ / r) * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (∫ x : K, w x ∂ref)) +
               ENNReal.ofReal (1 + 5 * R / r) * ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal (∫ x : K, ‖g x‖ ∂ref))) :=
              add_le_add hGφ_L1 (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWφ_L1))
                (mul_le_mul' le_rfl (mul_le_mul' le_rfl hGφ_L1)))
          _ = ENNReal.ofReal ((1 + (2 : ℝ) ^ d * (1 + 5 * R / r)) * (∫ x : K, ‖g x‖ ∂ref) +
                ((2 : ℝ) ^ (d + 1) * Mχ) * ((1 / r) * ∫ x : K, w x ∂ref)) := by
              rw [show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) by
                rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]]
              rw [← ENNReal.ofReal_mul (pow_nonneg zero_le_two d),
                ← ENNReal.ofReal_mul (pow_nonneg zero_le_two d),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add hG_int_nn (by positivity)]
              congr 1; rw [pow_succ]; ring
          _ ≤ ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hC1 : 1 + (2 : ℝ) ^ d * (1 + 5 * R / r) ≤ CS := le_max_left _ _
              have hC2 : (2 : ℝ) ^ (d + 1) * Mχ ≤ CS := by
                have hlt : (2 : ℝ) ^ (d + 1) * Mχ ≤ (2 : ℝ) ^ (d + 1) * (Mχ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                exact hlt.trans (le_max_right _ _)
              calc (1 + (2 : ℝ) ^ d * (1 + 5 * R / r)) * (∫ x : K, ‖g x‖ ∂ref) +
                    ((2 : ℝ) ^ (d + 1) * Mχ) * ((1 / r) * ∫ x : K, w x ∂ref)
                  ≤ CS * (∫ x : K, ‖g x‖ ∂ref) + CS * ((1 / r) * ∫ x : K, w x ∂ref) :=
                    add_le_add (mul_le_mul_of_nonneg_right hC1 hG_int_nn)
                      (mul_le_mul_of_nonneg_right hC2 (mul_nonneg (by positivity) hW_int_nn))
                _ = CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref) := by ring
      exact hLHS_le.trans (hgns.trans hH_int_le)

/-- **Compact convex bodies in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`, centered at `0 ∈ interior K`):**
unconditional `HasClosedDomainSobolev` proved via smoothed Minkowski gauge `h = ρ_η * gauge ℝ K`
and explicit global `C^∞` radial reflection `T(x) = (2c / h(x) - 1) • x`. -/
private theorem exists_hasClosedDomainSobolev_euclidean_compact_centered {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hc : Convex ℝ K)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball_in : ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ interior K)
    (hball_out : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ CS : ℝ, 0 < CS ∧
      HasClosedDomainSobolev
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap (Subtype.val : K → _)) d CS (1 / r) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsClosed K := hK.isClosed
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hK_nhds : K ∈ 𝓝 (0 : E) :=
    mem_nhds_iff.mpr ⟨ball 0 r, hball_in.trans interior_subset, isOpen_ball, mem_ball_self hr⟩
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  let γ : E → ℝ := gauge K
  have hγ_upper : ∀ x : E, γ x ≤ ‖x‖ / r := fun x ↦
    (gauge_mono (absorbent_ball_zero hr) (hball_in.trans interior_subset) x).trans_eq (gauge_ball hr.le x)
  have hγ_lip : ∀ x y : E, |γ x - γ y| ≤ ‖x - y‖ / r := by
    intro x y
    have h1 : γ x ≤ γ y + γ (x - y) := by
      simpa [sub_add_cancel] using gauge_add_le hc hK_abs y (x - y)
    have h2 : γ y ≤ γ x + γ (y - x) := by
      simpa [sub_add_cancel] using gauge_add_le hc hK_abs x (y - x)
    rw [abs_le]
    exact ⟨by have := hγ_upper (y - x); rw [norm_sub_rev] at this; linarith,
      by have := hγ_upper (x - y); linarith⟩
  have hγ_cont : Continuous γ :=
    (LipschitzWith.of_dist_le_mul (K := (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : ℝ≥0)) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      change |γ x - γ y| ≤ r⁻¹ * ‖x - y‖
      rw [← div_eq_inv_mul]
      exact hγ_lip x y).continuous
  have hγ_lt_int : ∀ x : E, γ x < 1 ↔ x ∈ interior K :=
    fun x ↦ gauge_lt_one_iff_mem_interior hc hK_nhds
  obtain ⟨Mχ, hMχ⟩ := (radialCutoffBump.hasCompactSupport.deriv).exists_bound_of_continuous
    ((radialCutoffBump.contDiff (n := 1)).continuous_deriv le_rfl)
  have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ 0)
  let CS : ℝ := max (1 + (2 : ℝ) ^ d * (1 + 5 * R / r)) ((2 : ℝ) ^ (d + 1) * (Mχ + 1))
  have hCS_pos : 0 < CS := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨CS, hCS_pos, ?_⟩
  intro w hw hw0 g hg hweak
  let ref := (volume : Measure E).comap (Subtype.val : K → E)
  let W : E → ℝ := zeroExt w
  have hW_int : Integrable W volume := integrable_zeroExt hw
  -- Step A: For any `η ∈ (0, r / 16]`, apply `compact_centered_eps_bound` and let `φ n` shrink to 0 via Fatou.
  have hη_bound : ∀ (η : ℝ), 0 < η → η ≤ r / 16 →
      ∫⁻ x in {x : E | γ x < 1 - 3 * η / r},
        ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
      ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) ^
        ((d : ℝ) / ((d : ℝ) - 1)) := by
    intro η hη_pos hη_le
    let c : ℝ := 1 - 2 * η / r
    obtain ⟨h, hh_sm, hh_nn, hh_diff, hh0, hh_convex, hh_fderiv_le, hh_euler, hball_sub_int, hnorm_shell⟩ :=
      compact_centered_smoothed_gauge hc hr hR hball_in hball_out hη_pos hη_le
    have hε_bound := fun (φ : ContDiffBump (0 : E)) (hφ_le : φ.rOut ≤ η / 2) ↦
      compact_centered_eps_bound hd hr hR hη_pos hη_le hw hw0 hg hweak
        hh_sm hh_nn hh0 hh_convex hh_fderiv_le hh_euler hball_sub_int hnorm_shell hMχ φ hφ_le
    -- Step A2: Let `φ n` shrink to 0 via Fatou on `{h < c}`, and use `{γ < 1 - 3η/r} ⊆ {h < c}`.
    let φ (n : ℕ) : ContDiffBump (0 : E) :=
      { rIn := η / (4 * ((n : ℝ) + 1))
        rOut := η / (2 * ((n : ℝ) + 1))
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith }
    have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n : ℕ ↦ (φ n).rOut) = fun n : ℕ ↦ (η / 2) * (1 / ((n : ℝ) + 1)) := by
        funext n; dsimp [φ]; rw [mul_one_div, div_div]
      rw [this]; simpa using (tendsto_const_nhds (x := η / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
      Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; linarith
    have hφ_le : ∀ n : ℕ, (φ n).rOut ≤ η / 2 := fun n ↦ by
      dsimp [φ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) (g := W) (K := 2) hφ_lim hφ_ratio hW_int.locallyIntegrable
    have hsub_set : {x : E | γ x < 1 - 3 * η / r} ⊆ {x : E | h x < c} := fun x hx ↦ by
      have h1 := (abs_le.mp (hh_diff x)).2
      change γ x < 1 - 3 * η / r at hx
      change h x < 1 - 2 * η / r
      linarith [show 3 * η / r = 3 * (η / r) by ring, show 2 * η / r = 2 * (η / r) by ring]
    have hfatou : ∫⁻ x in {x : E | h x < c}, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
        ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) ^
          ((d : ℝ) / ((d : ℝ) - 1)) := by
      have hlim_ae : ∀ᵐ x ∂(volume.restrict {x : E | h x < c}),
          ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
          liminf (fun n : ℕ ↦ ENNReal.ofReal
            (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x) ^
              ((d : ℝ) / ((d : ℝ) - 1))) atTop := by
        filter_upwards [ae_restrict_of_ae hconv_ae] with x hx
        exact ((ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx)).liminf_eq.symm
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le fun n ↦ ?_).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      · exact ((continuous_mollify (φ n) hW_int).measurable.ennreal_ofReal).pow_const _
      · obtain ⟨n, hn⟩ := hb.exists
        have h1 := ENNReal.rpow_le_rpow (hε_bound (φ n) (hφ_le n)) (div_pos hd_pos hd1_pos).le
        rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at h1
        exact hn.trans h1
    exact (lintegral_mono_set hsub_set).trans hfatou
  -- Step B: Let `η_n = r / (20 * (n + 1)) ↓ 0` via monotone convergence to exhaust `interior K`,
  -- and use `volume (K \ interior K) = 0` (`Convex.addHaar_frontier`).
  have hfront : volume (K \ interior K) = 0 := by
    have hsub : K \ interior K ⊆ frontier K := by rw [frontier, hK.isClosed.closure_eq]
    exact measure_mono_null hsub (hc.addHaar_frontier volume)
  have hK_eq_int : ∫⁻ x in K, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume =
      ∫⁻ x in interior K, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume := by
    refine setLIntegral_congr ?_
    rw [ae_eq_set]
    exact ⟨hfront, by simp [sdiff_eq_empty.mpr interior_subset]⟩
  have hW_meas_ae : AEMeasurable (fun x : E ↦ ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1))) volume :=
    hW_int.aemeasurable.ennreal_ofReal.pow_const _
  let fW : E → ℝ≥0∞ := hW_meas_ae.mk _
  have hfW_meas : Measurable fW := hW_meas_ae.measurable_mk
  have hfW_ae : (fun x : E ↦ ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1))) =ᵐ[volume] fW :=
    hW_meas_ae.ae_eq_mk
  have hint_le : ∫⁻ x in interior K, ENNReal.ofReal (W x) ^ ((d : ℝ) / ((d : ℝ) - 1)) ∂volume ≤
      ENNReal.ofReal (CS * ((∫ x : K, ‖g x‖ ∂ref) + (1 / r) * ∫ x : K, w x ∂ref)) ^
        ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [setLIntegral_congr_fun_ae isOpen_interior.measurableSet (hfW_ae.mono fun _ hx _ ↦ hx),
      ← lintegral_indicator isOpen_interior.measurableSet]
    have hsup : (interior K).indicator fW =
        fun x ↦ ⨆ n : ℕ, ({x : E | γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r}).indicator fW x := by
      funext x
      by_cases hx : x ∈ interior K
      · rw [indicator_of_mem hx]
        have hγx : γ x < 1 := (hγ_lt_int x).2 hx
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hγx)
          refine le_iSup_of_le n ?_
          have hmem : x ∈ {x : E | γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r} := by
            change γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r
            have hsimp : 3 * (r / (20 * ((n : ℝ) + 1))) / r = (3 / 20) * (1 / ((n : ℝ) + 1)) := by
              field_simp [hr.ne']
            rw [hsimp]
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          rw [indicator_of_mem hmem]
        · refine iSup_le fun n ↦ ?_
          by_cases hxn : x ∈ {x : E | γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r}
          · rw [indicator_of_mem hxn]
          · rw [indicator_of_notMem hxn]; exact bot_le
      · rw [indicator_of_notMem hx]
        symm
        refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
        have hγx : 1 ≤ γ x := not_lt.mp (fun hlt ↦ hx ((hγ_lt_int x).1 hlt))
        have hnot : x ∉ {x : E | γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r} := fun hlt ↦ by
          have hlt' : γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r := hlt
          have hpos : (0 : ℝ) < 3 * (r / (20 * ((n : ℝ) + 1))) / r := by positivity
          linarith
        rw [indicator_of_notMem hnot]
    rw [hsup, lintegral_iSup]
    · refine iSup_le fun n ↦ ?_
      let ηn : ℝ := r / (20 * ((n : ℝ) + 1))
      have hmeas_n : MeasurableSet {x : E | γ x < 1 - 3 * ηn / r} :=
        (isOpen_lt hγ_cont continuous_const).measurableSet
      rw [lintegral_indicator hmeas_n, ← setLIntegral_congr_fun_ae hmeas_n (hfW_ae.mono fun _ hx _ ↦ hx)]
      refine hη_bound ηn (by dsimp [ηn]; positivity) ?_
      dsimp [ηn]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    · intro n
      exact hfW_meas.indicator (isOpen_lt hγ_cont continuous_const).measurableSet
    · intro m n hmn x
      dsimp only
      by_cases hxm : x ∈ {x : E | γ x < 1 - 3 * (r / (20 * ((m : ℝ) + 1))) / r}
      · have hxn : x ∈ {x : E | γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r} := by
          change γ x < 1 - 3 * (r / (20 * ((n : ℝ) + 1))) / r
          have hxm' : γ x < 1 - 3 * (r / (20 * ((m : ℝ) + 1))) / r := hxm
          have hle : r / (20 * ((n : ℝ) + 1)) ≤ r / (20 * ((m : ℝ) + 1)) :=
            div_le_div_of_nonneg_left hr.le (by positivity) (by
              have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
              linarith)
          have hle' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3)) hr.le
          linarith
        rw [indicator_of_mem hxm, indicator_of_mem hxn]
      · rw [indicator_of_notMem hxm]; exact bot_le
  have hres := ENNReal.rpow_le_rpow (hK_eq_int.le.trans hint_le) (div_pos hd1_pos hd_pos).le
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hres
  exact eLpNorm_sobolev_le_of_lintegral hd hw hw0 hres

/-- **Unconditional domain Sobolev inequality (4.5) on every compact convex Euclidean body `K`
with nonempty interior in every dimension `d ≥ 1` (explicitly including the `d = 1` endpoint).** -/
theorem exists_hasDomainSobolev_compact_convex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    ∃ CS κ : ℝ, 0 < CS ∧ 0 ≤ κ ∧ HasDomainSobolev ref (Module.finrank ℝ V) CS κ := by
  intro _ ref
  let _ : IsClosed K := hK.isClosed
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · have h1 : Module.finrank ℝ V = 1 := hd1.symm
    have hsob := hasClosedDomainSobolev_dim_one_compact m h1 hK hc hi
    rw [h1]
    refine ⟨(Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹, (volume.real K)⁻¹,
      inv_pos.mpr (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)),
      inv_nonneg.mpr ENNReal.toReal_nonneg,
      (hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact hK ref 1 _ _).1 hsob⟩
  · let d := Module.finrank ℝ V
    have hd2' : 2 ≤ d := hd2
    obtain ⟨x₀, hx₀⟩ := hi
    let K₀ : Set V := (fun x : V ↦ x - x₀) '' K
    have hK₀ : IsCompact K₀ := hK.image (continuous_id.sub continuous_const)
    have hc₀ : Convex ℝ K₀ := hc.translate (-x₀) |> fun h ↦ by
      convert h using 1; ext y; simp [K₀, sub_eq_add_neg, add_comm]
    have h0_int : (0 : V) ∈ interior K₀ := by
      have himg : (Homeomorph.subRight x₀) '' interior K = interior K₀ :=
        (Homeomorph.subRight x₀).image_interior K
      rw [← himg]
      exact ⟨x₀, hx₀, sub_self x₀⟩
    let b : OrthonormalBasis (Fin d) ℝ V :=
      (stdOrthonormalBasis ℝ V).reindex (finCongr rfl)
    let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
    let KE : Set (EuclideanSpace ℝ (Fin d)) := e '' K₀
    have hKE : IsCompact KE := hK₀.image e.continuous
    have hcE : Convex ℝ KE := hc₀.linear_image e.toLinearMap
    have h0E_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior KE := by
      change (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (⇑e.toHomeomorph '' K₀)
      rw [← e.toHomeomorph.image_interior K₀]
      exact ⟨0, h0_int, map_zero e⟩
    obtain ⟨r, hr, hball_in⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0E_int
    obtain ⟨R₀, hR₀⟩ := hKE.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hball_out : KE ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨CS₀, hCS₀_pos, hsobE⟩ :=
      exists_hasClosedDomainSobolev_euclidean_compact_centered hd2' hKE hcE hr hR hball_in hball_out
    have : IsClosed K₀ := hK₀.isClosed
    have hsobK₀ : HasClosedDomainSobolev
        ((volume : Measure V).comap (Subtype.val : K₀ → V)) d CS₀ (1 / r) :=
      hasClosedDomainSobolev_of_linearIsometryEquiv e hsobE
    have hsobV : HasClosedDomainSobolev
        ((volume : Measure V).comap (Subtype.val : K → V)) d CS₀ (1 / r) :=
      hasClosedDomainSobolev_of_translation x₀ hsobK₀
    have hsobm := hasClosedDomainSobolev_of_volume m hd hCS₀_pos.le hsobV
    refine ⟨CS₀ * (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (d : ℝ))),
      1 / r,
      mul_pos hCS₀_pos (Real.rpow_pos_of_pos
        (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)) _),
      by positivity,
      (hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact hK ref d _ _).1 hsobm⟩

end EVIPaper.Sec8
