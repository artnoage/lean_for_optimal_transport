module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureVariation
public import EVIPaper.Sec8.Powers
public import EVIPaper.Found.G.DeterminantSecondDerivative
public import EVIPaper.Found.M.CalibratedGraphDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Small interior deformations, the change of variables for an arbitrary density,
and differentiation of its power moments. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2 CalibratedGraph
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

private theorem uniform_open_at_zero {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {U : Set (ℝ × Y)} (ho : IsOpen U) (h : ∀ x, ((0 : ℝ), x) ∈ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (t, x) ∈ U := by
  obtain ⟨A, B, hA, _, h0, hB, hAB⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := Y)) ho (by
      rintro ⟨_, y⟩ ⟨rfl, _⟩
      exact h y)
  filter_upwards [hA.mem_nhds (h0 (mem_singleton _))] with t ht
  exact fun y ↦ hAB ⟨ht, hB (mem_univ y)⟩

/-- The Jacobian determinant of the Euler displacement used in the pressure test. -/
noncomputable def pressureJac (ξ : V → V) (t : ℝ) (x : V) : ℝ :=
  ((1 : V →L[ℝ] V) + t • fderiv ℝ ξ x).det

omit [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_pressureJac {ξ : V → V} (h : ContDiff ℝ ∞ ξ) :
    Continuous (fun z : ℝ × V ↦ pressureJac ξ z.1 z.2) :=
  (contDiff_det_endomorphism V (n := 1)).continuous.comp
    (continuous_const.add (continuous_fst.smul ((h.continuous_fderiv (by norm_num)).comp continuous_snd)))

omit [MeasurableSpace V] [BorelSpace V] in
/-- A small displacement by an interior test stays in the domain, is injective there,
and has a Jacobian bounded away from zero, uniformly up to the boundary. -/
theorem eventually_pressure_deformation (hK : IsCompact K) (hc : Convex ℝ K) {ξ : V → V}
    (hξ : IsInteriorPressureTest K ξ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      MapsTo (fun x ↦ x + t • ξ x) K K ∧ InjOn (fun x ↦ x + t • ξ x) K ∧
        ∀ x ∈ K, 1 / 2 < pressureJac ξ t x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D := tsupport ξ
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset (isClosed_tsupport ξ) (hξ.2.trans interior_subset))
  have hinside := uniform_open_at_zero (Y := D) (U := {z | (z.2 : V) + z.1 • ξ z.2 ∈ interior K})
    (isOpen_interior.preimage ((continuous_subtype_val.comp continuous_snd).add
      (continuous_fst.smul (hξ.1.continuous.comp (continuous_subtype_val.comp continuous_snd)))))
    (fun x ↦ by simpa using hξ.2 x.property)
  have hJ : Continuous (fun z : ℝ × K ↦ pressureJac ξ z.1 (z.2 : V)) :=
    (continuous_pressureJac hξ.1).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hpos := uniform_open_at_zero (U := {z : ℝ × K | 1 / 2 < pressureJac ξ z.1 (z.2 : V)})
    (isOpen_lt continuous_const hJ) (fun x ↦ by
      norm_num [pressureJac, show (1 : V →L[ℝ] V).det = 1 from LinearMap.det_id])
  obtain ⟨B, hB⟩ := (hK.image (hξ.1.continuous_fderiv (by norm_num))).isBounded.exists_norm_le
  have htiny : ∀ᶠ t : ℝ in 𝓝 0, |t| * B < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hinside, hpos, htiny] with t ht hJt hsmall
  refine ⟨fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, fun x hx ↦ hJt ⟨x, hx⟩⟩
  · by_cases hs : x ∈ D
    · exact interior_subset (ht ⟨x, hs⟩)
    · simpa [image_eq_zero_of_notMem_tsupport hs] using hx
  · have heq : y - x = t • (ξ x - ξ y) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using he.symm
    have hb := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hξ.1.differentiable (by norm_num) z)
      (fun z hz ↦ hB _ ⟨z, hz, rfl⟩) hy hx
    rw [norm_sub_rev x y] at hb
    have hn := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs] at hn
    by_contra hne
    have hh := mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    nlinarith only [hn, hh, mul_le_mul_of_nonneg_left hb (abs_nonneg t)]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem hasDerivAt_pressureOp (A : V →L[ℝ] V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 : V →L[ℝ] V) + s • A) A t := by
  simpa only [one_smul, zero_add] using
    (hasDerivAt_const t (1 : V →L[ℝ] V)).fun_add ((hasDerivAt_id' t).smul_const A)

set_option maxHeartbeats 650000 in
/-- Differentiation under the integral for an arbitrary integrable weight. A uniform
bound on the Jacobian derivative on a compact time-space cylinder supplies domination. -/
theorem hasDerivAt_integral_pressureJac [CompactSpace K] {m : Measure K} (q : ℝ)
    {f : K → ℝ} (hf : Integrable f m) {ξ : V → V} (hξ : ContDiff ℝ ∞ ξ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : K, f x * pressureJac ξ t x ^ q ∂m)
      (∫ x : K, f x * (q * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap) ∂m) 0 := by
  let A (x : K) := fderiv ℝ ξ (x : V)
  let T (z : ℝ × K) := (1 : V →L[ℝ] V) + z.1 • A z.2
  let J (z : ℝ × K) := (T z).det
  let D (z : ℝ × K) := fderiv ℝ (fun M : V →L[ℝ] V ↦ M.det) (T z) (A z.2)
  have hA : Continuous A := (hξ.continuous_fderiv (by norm_num)).comp continuous_subtype_val
  have hT : Continuous T := continuous_const.add (continuous_fst.smul (hA.comp continuous_snd))
  have hdet := contDiff_det_endomorphism V (n := 1)
  have hJ : Continuous J := hdet.continuous.comp hT
  have hD : Continuous D := ((hdet.continuous_fderiv (by norm_num)).comp hT).clm_apply
    (hA.comp continuous_snd)
  let B (z : ℝ × K) := D z * (q * max (J z) (1 / 2) ^ (q - 1))
  have hB : Continuous B := hD.mul (continuous_const.mul
    ((hJ.max continuous_const).rpow_const (fun z ↦ Or.inl (by positivity))))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_univ (X := K))).image
    hB |>.isBounded.exists_norm_le
  have hpos := uniform_open_at_zero (U := {z : ℝ × K | 1 / 2 < J z})
    (isOpen_lt continuous_const hJ) (fun x ↦ by
      norm_num [J, T, show (1 : V →L[ℝ] V).det = 1 from LinearMap.det_id])
  let s := {t : ℝ | (∀ x : K, 1 / 2 < J (t, x)) ∧ t ∈ Icc (-1) 1}
  have hs : s ∈ 𝓝 0 := inter_mem hpos (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpartial (x : K) (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r : ℝ ↦ f x * pressureJac ξ r x ^ q) (f x * B (t, x)) t := by
    have hj := (hdet.differentiable (by norm_num) (T (t, x))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pressureOp (A x) t)
    change HasDerivAt (fun r : ℝ ↦ J (r, x)) (D (t, x)) t at hj
    dsimp only [B]
    rw [max_eq_left (ht.1 x).le]
    change HasDerivAt (fun r : ℝ ↦ f x * J (r, x) ^ q) _ t
    rw [← mul_assoc (D _) q]
    exact (hj.rpow_const (p := q) (Or.inl ((by norm_num : (0 : ℝ) < 1 / 2).trans (ht.1 x)).ne')).const_mul (f x)
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun x : K ↦ f x * pressureJac ξ t x ^ q) m :=
    hf.aestronglyMeasurable.mul (((hJ.comp (continuous_const.prodMk continuous_id)).measurable.pow_const q).aestronglyMeasurable)
  have h1 : (1 : V →L[ℝ] V).det = 1 := LinearMap.det_id
  have hi : Integrable (fun x : K ↦ f x * pressureJac ξ 0 x ^ q) m := by simpa [pressureJac, h1] using hf
  have hdm : AEStronglyMeasurable (fun x : K ↦ f x * B (0, x)) m :=
    hf.aestronglyMeasurable.mul (hB.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hb (x : K) (t : ℝ) (ht : t ∈ s) : ‖f x * B (t, x)‖ ≤ ‖f x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨(t, x), ⟨ht.2, mem_univ _⟩, rfl⟩) (norm_nonneg _)
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hmeas) hi
    hdm (ae_of_all _ hb) (hf.norm.mul_const C) (ae_of_all _ hpartial)).2
  have atZero (x : K) : B (0, x) = q * LinearMap.trace ℝ V (A x).toLinearMap := by
    dsimp only [B, D, J, T]
    rw [zero_smul, add_zero, h1, max_eq_left (by norm_num), Real.one_rpow, mul_one,
      fderiv_det_endomorphism_one_apply, mul_comm]
  simp only [atZero] at he
  exact he

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem measurable_image_density_of_measurable (hK : IsCompact K) {T : V → V}
    {r : V → ℝ} (hT : ContinuousOn T K) (hinj : InjOn T K)
    (hr : Measurable (K.domRestrict r)) : Measurable (imageDensity K T r) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ T '' K := Equiv.ofBijective (K.imageFactorization T)
    ⟨hinj.imageFactorization_injective, imageFactorization_surjective⟩
  have he : Continuous e := hT.domRestrict.subtype_mk _
  let H := he.homeoOfEquivCompactToT2
  apply measurable_of_restrict_of_restrict_compl (hK.image_of_continuousOn hT).measurableSet
  · have eq : (T '' K).domRestrict (imageDensity K T r) = (K.domRestrict r) ∘ H.symm := by
      funext y
      obtain ⟨x, rfl⟩ := H.surjective y
      rw [Function.comp_apply, H.symm_apply_apply]
      exact imageDensity_apply hinj x.property
    rw [eq]
    exact hr.comp H.symm.continuous.measurable
  · have eq : (T '' K)ᶜ.domRestrict (imageDensity K T r) = fun _ ↦ 0 :=
      funext fun y ↦ imageDensity_of_notMem y.property
    rw [eq]
    exact measurable_const

/-- The exact change of variables for all finite positive power moments of a measurable
density. The Jacobian-weighted source moment suffices for integrability on the image. -/
theorem pressure_pushforward_moments (m : Measure V) [m.IsAddHaarMeasure] (hK : IsCompact K)
    {T : V → V} {A : V → V →L[ℝ] V} (hder : ∀ x ∈ K, HasFDerivWithinAt T (A x) K x)
    (hinj : InjOn T K) (hmaps : MapsTo T K K) (hdet : ∀ x ∈ K, 0 < (A x).det)
    (hJ : ContinuousOn (fun x ↦ (A x).det) K) {r : K → ℝ} (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) :
    let F := hmaps.restrict T K K
    let ref := m.comap (Subtype.val : K → V)
    ∃ w : K → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x) ∧
      (ref.withDensity (fun x ↦ ENNReal.ofReal (r x))).map F =
        ref.withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
      ∀ p : ℝ, 0 < p → Integrable (fun x : K ↦ r x ^ p * (A x).det ^ (1 - p)) ref →
        Integrable (fun x ↦ w x ^ p) ref ∧
        (∫ x, w x ^ p ∂ref) = ∫ x : K, r x ^ p * (A x).det ^ (1 - p) ∂ref := by
  classical
  intro F ref
  let u (x : V) := if hx : x ∈ K then r ⟨x, hx⟩ else 0
  have hu (x : K) : u x = r x := dite_eq_left x.property
  let g (x : V) := u x / (A x).det
  let w := imageDensity K T g
  have hT : ContinuousOn T K := fun x hx ↦ (hder x hx).continuousWithinAt
  have hg : Measurable (K.domRestrict g) := by
    change Measurable (fun x : K ↦ u x / (A x).det)
    simp only [hu]
    exact hr.div hJ.domRestrict.measurable
  have hw : Measurable w := measurable_image_density_of_measurable hK hT hinj hg
  have hz (y : V) (hy : y ∉ T '' K) : w y = 0 := imageDensity_of_notMem hy
  have hpos (x : K) : 0 ≤ w x := by
    by_cases hy : (x : V) ∈ T '' K
    · obtain ⟨z, hzk, he⟩ := hy
      rw [← he]
      change 0 ≤ imageDensity K T g (T z)
      rw [imageDensity_apply hinj hzk]
      exact div_nonneg (by simpa only [u, dite_eq_left hzk] using hr0 ⟨z, hzk⟩) (hdet z hzk).le
    · rw [hz _ hy]
  refine ⟨fun x ↦ w x, hw.comp measurable_subtype_coe, hpos, ?_, ?_⟩
  · have hF : Measurable F := (hT.domRestrict.subtype_mk _).measurable
    have hs := weightedImage_comap_eq_subtype_map (w := u) m hK.measurableSet hK.measurableSet
      (Subset.rfl : K ⊆ K) (hT.aemeasurable hK.measurableSet) F hF (fun _ _ ↦ rfl)
    have hpre : (Subtype.val : K → V) ⁻¹' K = univ := Subtype.coe_preimage_self K
    simp only [hpre, Measure.restrict_univ, hu] at hs
    rw [← hs, weightedImage_eq_withDensity m hK hder hinj hdet]
    ext1 S hS
    rw [comap_subtype_coe_apply hK.measurableSet, withDensity_apply _ (hK.measurableSet.subtype_image hS),
      withDensity_apply _ hS]
    exact (setLIntegral_subtype hK.measurableSet S (fun y ↦ ENNReal.ofReal (w y))).symm
  · intro p hp hfinite
    let v (x : V) := u x ^ p * (A x).det ^ (1 - p)
    have hv : IntegrableOn v K m := (integrableOn_iff_comap_subtypeVal hK.measurableSet).mpr
      (by simpa only [Function.comp_def, v, hu] using hfinite)
    have heq (x : V) (hx : x ∈ K) : |(A x).det| • (w (T x) ^ p) = v x := by
      change |(A x).det| • (imageDensity K T g (T x) ^ p) = v x
      rw [imageDensity_apply hinj hx, abs_of_pos (hdet x hx)]
      have hu0 : 0 ≤ u x := by simpa only [u, dite_eq_left hx] using hr0 ⟨x, hx⟩
      dsimp [g, v]
      rw [Real.div_rpow hu0 (hdet x hx).le, Real.rpow_sub (hdet x hx), Real.rpow_one]
      ring
    have hvi : IntegrableOn (fun y ↦ w y ^ p) (T '' K) m :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul m hK.measurableSet hder hinj _).mpr
        (hv.congr ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ (heq x hx).symm))
    have hoff (y : V) (hy : y ∉ T '' K) : w y ^ p = 0 := by rw [hz y hy, Real.zero_rpow hp.ne']
    have hfull := hvi.integrable_of_forall_notMem_eq_zero hoff
    refine ⟨(integrableOn_iff_comap_subtypeVal hK.measurableSet).mp hfull.integrableOn, ?_⟩
    have hIK : T '' K ⊆ K := hmaps.image_subset
    calc
      _ = ∫ x in K, w x ^ p ∂m := integral_subtype_comap hK.measurableSet _
      _ = ∫ x in T '' K, w x ^ p ∂m := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hoff x (mt (@hIK x) hx)
      _ = ∫ x in K, v x ∂m := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul m hK.measurableSet hder hinj]
        exact setIntegral_congr_fun hK.measurableSet heq
      _ = ∫ x : K, r x ^ p * (A x).det ^ (1 - p) ∂ref := by
        rw [← integral_subtype_comap hK.measurableSet v]
        simp only [v, hu, ref]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A bounded continuous factor preserves integrability on the compact domain. -/
private theorem integrable_mul_continuous_compact [CompactSpace K] {m : Measure K}
    {f g : K → ℝ} (hf : Integrable f m) (hg : Continuous g) :
    Integrable (fun x ↦ f x * g x) m := by
  obtain ⟨B, hB⟩ := (isCompact_range hg).isBounded.exists_norm_le
  exact hf.mul_bdd hg.aestronglyMeasurable (ae_of_all _ fun x ↦ hB _ ⟨x, rfl⟩)

/-- The pressure of a finite sum of powers, with weights `αᵢ (pᵢ - 1)`. -/
noncomputable def powerPressure {ι : Type*} [Fintype ι] (α p : ι → ℝ) : ℝ → ℝ :=
  powerE (fun i ↦ α i * (p i - 1)) p

/-- The finite sum used in the divergence test is exactly the pressure
`c E'(c) - E(c)`, including at vacuum. -/
theorem powerPressure_eq {ι : Type*} [Fintype ι] (α p : ι → ℝ) (hp : ∀ i, 1 < p i)
    {c : ℝ} (hc : 0 ≤ c) : powerPressure α p c = c * powerE' α p c - powerE α p c := by
  unfold powerPressure powerE powerE'
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : c ^ (p i - 1) * c = c ^ p i := by
    rw [← Real.rpow_add_one' hc (by linarith [hp i] : p i - 1 + 1 ≠ 0), sub_add_cancel]
  linear_combination -(α i * p i) * he

/-- The negative first derivative of the Jacobian pullback of the sum of moments is
the integral of the pressure times the divergence of the test field. -/
theorem power_pressure_jacobian_derivative [CompactSpace K] {m : Measure K}
    {ι : Type*} [Fintype ι] (α p : ι → ℝ) {r : K → ℝ}
    (hi : ∀ i, Integrable (fun x ↦ r x ^ p i) m) {ξ : V → V} (hξ : ContDiff ℝ ∞ ξ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i, α i * ∫ x : K, r x ^ p i * pressureJac ξ t x ^ (1 - p i) ∂m)
      (-pressurePairing m (fun x ↦ powerPressure α p (r x)) ξ) 0 := by
  let D (x : K) := LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
  have hD : Continuous D := by
    simp only [D, ← fderiv_det_endomorphism_one_apply]
    exact (fderiv ℝ (fun M : V →L[ℝ] V ↦ M.det) 1).continuous.comp
      ((hξ.continuous_fderiv (by norm_num)).comp continuous_subtype_val)
  let v (i : ι) (x : K) := r x ^ p i * ((1 - p i) * D x)
  have hv (i : ι) : Integrable (v i) m :=
    integrable_mul_continuous_compact (hi i) (continuous_const.mul hD)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    (hasDerivAt_integral_pressureJac (1 - p i) (hi i) hξ).const_mul (α i))
  have heq : (∑ i, α i * ∫ x, v i x ∂m) = -pressurePairing m (fun x ↦ powerPressure α p (r x)) ξ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ (hv i).const_mul (α i)), pressurePairing, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    change (∑ i, α i * (r x ^ p i * ((1 - p i) * D x))) =
      -((∑ i, α i * (p i - 1) * r x ^ p i) * D x)
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← heq]
  exact hsum

/-- Integrability of a transformed moment, with arbitrary finite input moment and no
positive lower density. Positivity of the Jacobian is needed only on the domain. -/
theorem integrable_mul_pressureJac [CompactSpace K] {m : Measure K} {f : K → ℝ}
    (hf : Integrable f m) {ξ : V → V} (hξ : ContDiff ℝ ∞ ξ) {t : ℝ}
    (hpos : ∀ x ∈ K, 0 < pressureJac ξ t x) (q : ℝ) :
    Integrable (fun x : K ↦ f x * pressureJac ξ t x ^ q) m := by
  apply integrable_mul_continuous_compact hf
  exact ((continuous_pressureJac hξ).comp (continuous_const.prodMk continuous_subtype_val)).rpow_const
    (fun x ↦ Or.inl (hpos x x.property).ne')

end EVIPaper.Sec8
