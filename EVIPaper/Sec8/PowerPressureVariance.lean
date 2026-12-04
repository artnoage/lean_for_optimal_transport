module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.ConvexBodyPoincare
public import EVIPaper.Sec8.InteriorSobolevLimit
public import EVIPaper.Sec8.PowerPressureMollification
import Mathlib.Tactic

/-! The simultaneous variance estimate for powers of a density with weak pressure
gradient. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.PowerPressureVariance

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace
open InteriorMollification PowerPressureInverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι] [Nonempty ι] {α p : ι → ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem smooth_chain (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {w : V → ℝ} (hw : ContDiff ℝ 1 w) (hpos : ∀ x, 0 < w x) :
    (∀ i, ContDiff ℝ 1 (fun x ↦ inversePower hα hp i (w x))) ∧
    ∀ x (Q : ℝ), 0 ≤ Q → ‖fderiv ℝ w x‖^2 ≤ (pressureIso hα hp).symm (w x)*Q →
      (∑ i, weight α p i^2*‖fderiv ℝ (fun z ↦ inversePower hα hp i (w z)) x‖^2) ≤ Q := by
  refine ⟨fun i ↦ contDiff_iff_contDiffAt.mpr fun x ↦ (inversePower_contDiffAt hα hp i (hpos x)).comp x hw.contDiffAt, ?_⟩
  intro x Q hQ H
  let c := (pressureIso hα hp).symm (w x)
  have hc : 0 < c := inverse_pos hα hp (hpos x)
  have hf i : fderiv ℝ (fun z ↦ inversePower hα hp i (w z)) x =
      coefficient α p i c • fderiv ℝ w x :=
    ((inversePower_hasDerivAt hα hp i (hpos x)).comp_hasFDerivAt x (hw.differentiable one_ne_zero x).hasFDerivAt).fderiv
  calc _ = (∑ i, (weight α p i*coefficient α p i c)^2)*‖fderiv ℝ w x‖^2 := by
         rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
         rw [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (coefficient_pos hα hp i hc).le]; ring
       _ ≤ (∑ i, (weight α p i*coefficient α p i c)^2)*(c*Q) :=
         mul_le_mul_of_nonneg_left H (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
       _ ≤ Q := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (sum_weighted_derivatives hα hp hc) hQ).trans_eq (one_mul _)

omit [Nonempty ι] in
/-- The line-segment estimate summed over any finite set of smooth scalar fields. -/
theorem weighted_pairwise {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    (b : ι → ℝ) (u : ι → V → ℝ) (hu : ∀ i, ContDiff ℝ 1 (u i)) :
    (∫ x in K, ∫ y in K, ∑ i, b i^2*(u i x-u i y)^2) ≤
      diam K^2*(volume.real K*(2^Module.finrank ℝ V*
        ∫ z in K, ∑ i, b i^2*‖fderiv ℝ (u i) z‖^2)) := by
  let P i (z : V × V) := (u i z.1-u i z.2)^2
  let D i (z : V) := ‖fderiv ℝ (u i) z‖^2
  have hP i : Continuous (P i) := (((hu i).continuous.comp continuous_fst).sub ((hu i).continuous.comp continuous_snd)).pow 2
  have hD i : Continuous (D i) := ((hu i).continuous_fderiv one_ne_zero).norm.pow 2
  have hs : Continuous (fun z : V × V ↦ ∑ i, b i^2*P i z) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hP i)
  have hsum : (∫ x in K, ∫ y in K, ∑ i, b i^2*(u i x-u i y)^2) =
      ∑ i, b i^2*(∫ x in K, ∫ y in K, (u i x-u i y)^2) := by
    change (∫ x in K, ∫ y in K, ∑ i, b i^2*P i (x,y)) = _
    rw [← setIntegral_prod (fun z ↦ ∑ i, b i^2*P i z) (hs.continuousOn.integrableOn_compact (hK.prod hK)),
      integral_finsetSum Finset.univ (μ := (volume.prod volume).restrict (K ×ˢ K)) (f := fun i z ↦ b i^2*P i z) (fun i _ ↦ (((continuous_const (y := b i^2)).mul (hP i)).continuousOn.integrableOn_compact (hK.prod hK)))]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_const_mul, setIntegral_prod (P i) ((hP i).continuousOn.integrableOn_compact (hK.prod hK))]
  rw [hsum, integral_finsetSum Finset.univ (μ := volume.restrict K) (f := fun i z ↦ b i^2*D i z) (fun i _ ↦ (((continuous_const (y := b i^2)).mul (hD i)).continuousOn.integrableOn_compact hK))]
  simp_rw [integral_const_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  exact (mul_le_mul_of_nonneg_left (ConvexPoincare.smooth_pairwise volume hK hc (hu i)) (sq_nonneg (b i))).trans_eq (by ring)

/-- One finite pairwise second moment supplies an anchor value and hence an $L^2$ bound. -/
theorem memLp_two_of_pairwise {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hpair : Integrable (fun z : X × X ↦ (f z.1-f z.2)^2) (μ.prod μ)) :
    MemLp f 2 μ := by
  obtain ⟨y, hy⟩ := hpair.prod_left_ae.exists
  have hsub : MemLp (fun x ↦ f x-f y) 2 μ :=
    (memLp_two_iff_integrable_sq (hf.sub aestronglyMeasurable_const)).mpr hy
  simpa only [Pi.add_def, sub_add_cancel] using hsub.add (memLp_const (f y))

open PowerPressureMollification

/-- Smooth density powers evaluated at a mollified pressure plus a positive shift.
The simultaneous gradient bound uses the kinetic energy of the original density. -/
theorem mollified_dirichlet (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {K : Set V} (hK : IsCompact K)
    {r : V → ℝ} {v : V → V} (hr : ∀ x, 0 ≤ r x) (hi : Integrable r volume)
    (hw : Integrable (fun z ↦ powerPressure α p (r z)) volume)
    (hm : Integrable (fun z ↦ r z • v z) volume)
    (hq : Integrable (fun z ↦ r z*‖v z‖^2) volume)
    (φ : ContDiffBump (0 : V)) {δ : ℝ} (hδ : 0 < δ)
    (hgrad : ∀ x ∈ inset K φ.rOut, ‖fderiv ℝ (mollify φ (fun z ↦ powerPressure α p (r z))) x‖ ≤
      ‖mollify φ (fun z ↦ r z • v z) x‖) :
    let w x := mollify φ (fun z ↦ powerPressure α p (r z)) x + δ
    let u i x := inversePower hα hp i (w x)
    let S := inset K φ.rOut
    (∀ i, ContDiff ℝ 1 (u i)) ∧
    (∫ z in S, ∑ i, weight α p i^2*‖fderiv ℝ (u i) z‖^2) ≤ ∫ z, r z*‖v z‖^2 := by
  intro w u S
  let W z := powerPressure α p (r z)
  let Q z := r z*‖v z‖^2
  have hpW z : 0 ≤ W z := powerPressure_nonneg (fun i ↦ (hα i).le) hp (hr z)
  have hcW : ContDiff ℝ 1 (mollify φ W) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hw.locallyIntegrable
  have hpos x : 0 < w x := add_pos_of_nonneg_of_pos (mollify_nonneg φ hpW x) hδ
  obtain ⟨hu, hchain⟩ := smooth_chain hα hp (hcW.add contDiff_const) hpos
  have hcS := isCompact_inset hK φ.rOut_pos.le
  have hqφ : Integrable (mollify φ Q) volume := φ.integrable_normed.integrable_convolution _ hq
  have hQn z : 0 ≤ Q z := mul_nonneg (hr z) (sq_nonneg _)
  have hsum : (∫ z in S, ∑ i, weight α p i^2*‖fderiv ℝ (u i) z‖^2) ≤ ∫ z, Q z := by
    have H (x : V) (hx : x ∈ S) : (∑ i, weight α p i^2*‖fderiv ℝ (u i) x‖^2) ≤ mollify φ Q x := by
      apply hchain x _ (mollify_nonneg φ hQn x)
      have hR : mollify φ r x ≤ (pressureIso hα hp).symm (w x) := by
        apply (pressureIso hα hp).le_iff_le.mp
        rw [pressureIso_apply hα hp (mollify_nonneg φ hr x), OrderIso.apply_symm_apply]
        exact (jensen (fun i ↦ (hα i).le) hp φ hr hi hw x).trans (le_add_of_nonneg_right hδ.le)
      change ‖fderiv ℝ (fun z ↦ mollify φ W z+δ) x‖^2 ≤ _
      rw [fderiv_add_const]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hgrad x hx) 2).trans
        (kinetic φ hr hi hm hq x (inverse_pos hα hp (hpos x)) hR)
    have hcont : Continuous fun z ↦ ∑ i, weight α p i^2*‖fderiv ℝ (u i) z‖^2 :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (((hu i).continuous_fderiv one_ne_zero).norm.pow 2)
    apply (setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hcS) hqφ.integrableOn hcS.measurableSet H).trans
    apply (setIntegral_le_integral (s := S) hqφ (ae_of_all _ (mollify_nonneg φ hQn))).trans_eq
    rw [mollify, integral_convolution _ φ.integrable_normed hq, φ.integral_normed, ContinuousLinearMap.lsmul_apply, one_smul]
  exact ⟨hu, hsum⟩

/-- Weighted pairwise second moments of the smooth density powers on an interior inset. -/
theorem mollified_pairwise (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    {r : V → ℝ} {v : V → V} (hr : ∀ x, 0 ≤ r x) (hi : Integrable r volume)
    (hw : Integrable (fun z ↦ powerPressure α p (r z)) volume)
    (hm : Integrable (fun z ↦ r z • v z) volume)
    (hq : Integrable (fun z ↦ r z*‖v z‖^2) volume)
    (φ : ContDiffBump (0 : V)) {δ : ℝ} (hδ : 0 < δ)
    (hgrad : ∀ x ∈ inset K φ.rOut, ‖fderiv ℝ (mollify φ (fun z ↦ powerPressure α p (r z))) x‖ ≤
      ‖mollify φ (fun z ↦ r z • v z) x‖) :
    let w x := mollify φ (fun z ↦ powerPressure α p (r z)) x + δ
    let u i x := inversePower hα hp i (w x)
    let S := inset K φ.rOut
    (∫ x in S, ∫ y in S, ∑ i, weight α p i^2*(u i x-u i y)^2) ≤
      diam K^2*(volume.real K*(2^Module.finrank ℝ V * ∫ z, r z*‖v z‖^2)) := by
  intro w u S
  obtain ⟨hu, hsum⟩ := mollified_dirichlet hα hp hK hr hi hw hm hq φ hδ hgrad
  have hcS := isCompact_inset hK φ.rOut_pos.le
  have hs : S ⊆ K := inset_subset φ.rOut_pos.le
  apply (weighted_pairwise hcS (convex_inset hc _) (weight α p) u hu).trans
  have hv : volume.real S ≤ volume.real K := ENNReal.toReal_mono hK.measure_ne_top (measure_mono hs)
  have hd := pow_le_pow_left₀ (diam_nonneg (s := S)) (diam_mono hs hK.isBounded) 2
  gcongr

omit [Nonempty ι] in
private theorem moments_of_pairs {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (hμ : 0 < μ.real univ) (b : ι → ℝ) (hb : ∀ i, 0 < b i) (f : ι → X → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfull : Integrable (fun z : X × X ↦ ∑ i, b i^2*(f i z.1-f i z.2)^2) (μ.prod μ)) :
    (∀ i, MemLp (f i) 2 μ) ∧
    (∫ x, ∫ y, ∑ i, b i^2*(f i x-f i y)^2 ∂μ ∂μ) =
      2*μ.real univ * ∑ i, b i^2 * ∫ z, (f i z-(∫ x, f i x ∂μ)/μ.real univ)^2 ∂μ := by
  let P i (z : X × X) := (f i z.1-f i z.2)^2
  have hm i : AEStronglyMeasurable (P i) (μ.prod μ) :=
    (((hf i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      ((hf i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).pow 2
  have hnn i z : 0 ≤ b i^2*P i z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc i : Integrable (fun z ↦ b i^2*P i z) (μ.prod μ) := by
    apply hfull.mono' (aestronglyMeasurable_const.mul (hm i))
    filter_upwards with z
    change ‖b i^2*P i z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i z)]
    exact Finset.single_le_sum (fun j _ ↦ hnn j z) (Finset.mem_univ _)
  have hi i : Integrable (P i) (μ.prod μ) := by
    have H := (hc i).const_mul ((b i^2)⁻¹)
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hb i).ne'), one_mul] using H
  have hLp i := memLp_two_of_pairwise μ (hf i) (hi i)
  refine ⟨hLp, ?_⟩
  rw [← integral_prod _ hfull, integral_finsetSum Finset.univ (f := fun i z ↦ b i^2*P i z) (fun i _ ↦ hc i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_prod (P i) (hi i)]
  change b i^2*(∫ x, ∫ y, (f i x-f i y)^2 ∂μ ∂μ) = _
  rw [ConvexPoincare.variance_identity μ ((hLp i).integrable (by norm_num)) (hLp i).integrable_sq hμ]
  ring

/-- Simultaneous variance bound for the actual density powers. Finite second moments
and weak gradients follow from the same mollified pressure bounds. -/
theorem spatial_with_weak_gradient {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ V) (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {ρ : K → ℝ} {v : K → V} (hρ : ∀ x, 0 ≤ ρ x) :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    let w x := powerPressure α p (ρ x)
    Integrable ρ ref → Integrable w ref → Integrable (fun x ↦ ρ x • v x) ref →
    Integrable (fun x ↦ ρ x*‖v x‖^2) ref →
    (∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref w ξ = ∫ x : K, ⟪ρ x • v x, ξ x⟫_ℝ ∂ref) →
    let f i x := ρ x^(p i-1/2)
    ((∀ i, MemLp (f i) 2 ref) ∧
    (∑ i, weight α p i^2 * ∫ z : K, (f i z-(∫ x : K, f i x ∂ref)/volume.real K)^2 ∂ref) ≤
      2^(Module.finrank ℝ V-1)*diam K^2*(∫ z : K, ρ z*‖v z‖^2 ∂ref)) ∧
    ∀ i, ∃ g : Lp V 2 ref, ∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref (f i) ξ = ∫ x : K, ⟪g x, ξ x⟫_ℝ ∂ref := by
  classical
  intro ref w hρi hwi hmi hqi hweak f
  let _ : IsClosed K := hK.isClosed
  let μ : Measure V := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hμ : μ.real univ = volume.real K := by simp [μ, Measure.real]
  let _ : NeZero μ := ⟨fun h ↦ by
    have hh : 0 < μ.real univ := hμ ▸ hvol
    rw [h] at hh
    simp [Measure.real] at hh⟩
  let R := DomainSobolev.zeroExt ρ
  let Y := DomainSobolev.zeroExt v
  let W z := powerPressure α p (R z)
  let M z := R z • Y z
  let Q z := R z * ‖Y z‖^2
  have hR z : 0 ≤ R z := by
    by_cases hz : z ∈ K <;> simp [R, DomainSobolev.zeroExt, hz, hρ]
  have hWe : W = DomainSobolev.zeroExt w := by
    funext z; by_cases hz : z ∈ K <;> simp [W, R, w, DomainSobolev.zeroExt, hz, powerPressure, powerE_zero (fun i ↦ (hp i).le)]
  have hMe : M = DomainSobolev.zeroExt (fun x ↦ ρ x • v x) := by
    funext z; by_cases hz : z ∈ K <;> simp [M, R, Y, DomainSobolev.zeroExt, hz]
  have hQe : Q = DomainSobolev.zeroExt (fun x ↦ ρ x*‖v x‖^2) := by
    funext z; by_cases hz : z ∈ K <;> simp [Q, R, Y, DomainSobolev.zeroExt, hz]
  have ri : Integrable R volume := DomainSobolev.integrable_zeroExt hρi
  have wi : Integrable W volume := hWe ▸ DomainSobolev.integrable_zeroExt hwi
  have mi : Integrable M volume := hMe ▸ DomainSobolev.integrable_zeroExt hmi
  have qi : Integrable Q volume := hQe ▸ DomainSobolev.integrable_zeroExt hqi
  let φ := kernel V
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hδ n : 0 < δ n := by dsimp [δ]; positivity
  let U i n x := inversePower hα hp i (mollify (φ n) W x + δ n)
  let F i x := R x^(p i-1/2)
  let b := weight α p
  let H (z : V × V) := ∑ i, b i^2*(F i z.1-F i z.2)^2
  let Hₙ n (z : V × V) := ∑ i, b i^2*(U i n z.1-U i n z.2)^2
  have hcontI i : Continuous (inversePower hα hp i) :=
    (Real.continuous_rpow_const (by linarith [hp i] : 0 ≤ p i-1/2)).comp (pressureIso hα hp).symm.continuous
  have hU i n : Continuous (U i n) := (hcontI i).comp
    (((φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed wi.locallyIntegrable).add continuous_const)
  have hHₙ n : Continuous (Hₙ n) := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((((hU i n).comp continuous_fst).sub ((hU i n).comp continuous_snd)).pow 2)
  have hF i : AEStronglyMeasurable (F i) μ := (Real.continuous_rpow_const
    (by linarith [hp i] : 0 ≤ p i-1/2)).comp_aestronglyMeasurable ri.integrableOn.aestronglyMeasurable
  have hH : AEStronglyMeasurable H (μ.prod μ) := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    aestronglyMeasurable_const.mul ((((hF i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      ((hF i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).pow 2)
  have hconv : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n ↦ U i n x) atTop (𝓝 (F i x)) := by
    filter_upwards [ae_restrict_of_ae (ae_mollify_tendsto wi)] with x hx
    intro i
    have h := (hcontI i).continuousAt.tendsto.comp (hx.add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [Function.comp_def, U, φ, δ, F, add_zero, W, inversePower_at_pressure hα hp i (hR x)] using h
  have hlim : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n ↦ Hₙ n z) atTop (𝓝 (H z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconv,
      Measure.quasiMeasurePreserving_snd.ae hconv] with z hx hy
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul (((hx i).sub (hy i)).pow 2)
  have hgrad (n : ℕ) (x : V) (hx : x ∈ inset K (φ n).rOut) :
      ‖fderiv ℝ (mollify (φ n) W) x‖ ≤ ‖mollify (φ n) M x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [hWe, hMe, DomainSobolev.fderiv_mollified_of_weak_gradient hwi hmi hweak (φ n) x
      (closedBall_subset_interior (φ n).rOut_pos hx) z]
    exact abs_real_inner_le_norm _ _
  let B := diam K^2*(volume.real K*(2^Module.finrank ℝ V * ∫ z, Q z))
  have hB : 0 ≤ B := by
    have hq : 0 ≤ ∫ z, Q z := integral_nonneg fun z ↦ mul_nonneg (hR z) (sq_nonneg _)
    dsimp only [B]; positivity
  obtain ⟨hInt, hest⟩ := ConvexPoincare.integrable_pair_exhaustion hK hc (fun n ↦ (φ n).rOut_pos.le)
    radius_tendsto hHₙ (fun n z ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    hH hlim hB (fun n ↦ mollified_pairwise hα hp hK hc hR ri wi mi qi (φ n) (hδ n) (hgrad n))
  obtain ⟨hLp,hpair⟩ := moments_of_pairs μ (hμ ▸ hvol) b (weight_pos hα hp) F hF hInt
  have hmap : ref.map (Subtype.val : K → V) = μ := map_comap_subtype_coe hK.measurableSet volume
  have hon (i : ι) (x : K) : F i x = f i x := by simp [F, f, R, DomainSobolev.zeroExt]
  have hLpK (i : ι) : MemLp (f i) 2 ref := by
    have HH := hLp i
    rw [← hmap, (MeasurableEmbedding.subtype_coe hK.measurableSet).memLp_map_measure_iff] at HH
    simpa only [Function.comp_def, hon] using HH
  refine ⟨⟨hLpK, ?_⟩, ?_⟩
  · change (∫ x, ∫ y, ∑ i, b i^2*(F i x-F i y)^2 ∂μ ∂μ) ≤ B at hest
    rw [hpair, hμ] at hest
    have hmean i : ∫ z, F i z ∂μ = ∫ z : K, f i z ∂ref := by
      rw [← integral_subtype_comap hK.measurableSet]; simp only [hon, ref]
    have hvar i (a : ℝ) : ∫ z, (F i z-a)^2 ∂μ = ∫ z : K, (f i z-a)^2 ∂ref := by
      rw [← integral_subtype_comap hK.measurableSet]; simp only [hon, ref]
    simp_rw [hmean, hvar] at hest
    have hpow : (2:ℝ)^Module.finrank ℝ V = 2^(Module.finrank ℝ V-1)*2 := by
      nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ]
    dsimp only [B] at hest
    rw [hQe, DomainSobolev.integral_zeroExt, hpow] at hest
    apply le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ)<2) hvol)
    exact hest.trans_eq (by ring)
  · intro i
    have hu n := mollified_dirichlet hα hp hK hR ri wi mi qi (φ n) (hδ n) (hgrad n)
    let E := ∫ z, Q z
    have hbi : 0 < b i^2 := sq_pos_of_pos (weight_pos hα hp i)
    have henergy n : (∫ z in inset K (φ n).rOut, ‖fderiv ℝ (U i n) z‖^2) ≤ E/(b i^2) := by
      let S := inset K (φ n).rOut
      have hS : IsCompact S := isCompact_inset hK (φ n).rOut_pos.le
      have hint j : IntegrableOn (fun z ↦ b j^2*‖fderiv ℝ (U j n) z‖^2) S volume :=
        (continuous_const.mul ((((hu n).1 j).continuous_fderiv one_ne_zero).norm.pow 2)).continuousOn.integrableOn_compact hS
      apply (le_div_iff₀ hbi).mpr
      rw [mul_comm, ← integral_const_mul]
      apply (setIntegral_mono_on (hint i) (integrable_finsetSum _ (fun j _ ↦ hint j)) hS.measurableSet
        (fun z _ ↦ Finset.single_le_sum (fun j _ ↦ mul_nonneg (sq_nonneg (b j)) (sq_nonneg ‖fderiv ℝ (U j n) z‖))
          (Finset.mem_univ i))).trans (hu n).2
    have hconvK := ae_of_ae_map (μ := ref) measurable_subtype_coe.aemeasurable (hmap.symm ▸ hconv)
    obtain ⟨g, _, hg⟩ := InteriorSobolevLimit.of_interior_dirichlet_bounds hK (U i)
      (fun n ↦ (hu n).1 i) henergy (hLpK i)
      (hconvK.mono fun x hx ↦ by simpa only [hon] using hx i)
    exact ⟨g, hg⟩

/-- Simultaneous variance bound for the actual density powers. Finite second moments
follow from the estimate. The pressure and its momentum need only be integrable. -/
theorem spatial {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ V) (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {ρ : K → ℝ} {v : K → V} (hρ : ∀ x, 0 ≤ ρ x) :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    let w x := powerPressure α p (ρ x)
    Integrable ρ ref → Integrable w ref → Integrable (fun x ↦ ρ x • v x) ref →
    Integrable (fun x ↦ ρ x*‖v x‖^2) ref →
    (∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref w ξ = ∫ x : K, ⟪ρ x • v x, ξ x⟫_ℝ ∂ref) →
    let f i x := ρ x^(p i-1/2)
    (∀ i, MemLp (f i) 2 ref) ∧
    (∑ i, weight α p i^2 * ∫ z : K, (f i z-(∫ x : K, f i x ∂ref)/volume.real K)^2 ∂ref) ≤
      2^(Module.finrank ℝ V-1)*diam K^2*(∫ z : K, ρ z*‖v z‖^2 ∂ref) := by
  intro ref w hρi hwi hmi hqi hweak
  exact (spatial_with_weak_gradient hK hc hvol hd hα hp hρ hρi hwi hmi hqi hweak).1

end EVIPaper.Sec8.PowerPressureVariance
