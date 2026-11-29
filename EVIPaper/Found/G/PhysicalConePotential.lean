module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.ConeHessianPotential
public import EVIPaper.Found.G.PhysicalChordGeodesic
public import EVIPaper.Found.G.PhysicalChordPolarCalculus
public import EVIPaper.Found.G.PhysicalConeRadialLaw
import Mathlib.Tactic

/-!
# Convexity of additive potentials along physical cone geodesics

E6, Lemma 3.1(2). This includes geodesics through the apex and endpoints at angular distance π.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open Set Filter Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone
open scoped RealInnerProductSpace Topology

private theorem baseWithDefault_eq_of_dist_eq_sub {X : Type*} [MetricSpace X] (o : X)
    {p q : PhysicalCone X} (hp : 0 < radius p) (hq : 0 < radius q)
    (hd : dist p q = |radius p - radius q|) :
    baseWithDefault o p = baseWithDefault o q := by
  have hsq := dist_sq_baseWithDefault o p q
  rw [hd, sq_abs] at hsq
  have hcos : Real.cos (min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi) = 1 := by
    have hmul : 2 * radius p * radius q *
        Real.cos (min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi) =
        2 * radius p * radius q := by linarith
    exact mul_left_cancel₀ (by positivity : 2 * radius p * radius q ≠ 0) (by linarith)
  have hmem : min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi ∈ Icc 0 Real.pi :=
    ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
  have hmin0 : min (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi = 0 :=
    Real.injOn_cos hmem ⟨le_rfl, Real.pi_pos.le⟩ (hcos.trans Real.cos_zero.symm)
  have hdist0 : dist (baseWithDefault o p) (baseWithDefault o q) = 0 := by
    rcases le_total (dist (baseWithDefault o p) (baseWithDefault o q)) Real.pi with hle | hge
    · rwa [min_eq_left hle] at hmin0
    · rw [min_eq_right hge] at hmin0
      exact (Real.pi_pos.ne' hmin0).elim
  exact dist_eq_zero.mp hdist0

private theorem physicalCone_potential_geodesic_convex_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] (o : E)
    {S U : Set E} (hS : Convex ℝ S) (hU : IsOpen U) (hSU : S ⊆ U)
    {W : E → ℝ} (hW : ContDiffOn ℝ 2 W U) (hH : ConeHessianLowerBound S W 0)
    {γ : ℝ → PhysicalCone E} (hγ : IsGeodesic γ)
    (h0S : 0 < radius (γ 0) → baseWithDefault o (γ 0) ∈ S)
    (h1S : 0 < radius (γ 1) → baseWithDefault o (γ 1) ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radius (γ t) ^ 2 * W (baseWithDefault o (γ t)) ≤
      (1 - t) * (radius (γ 0) ^ 2 * W (baseWithDefault o (γ 0))) +
        t * (radius (γ 1) ^ 2 * W (baseWithDefault o (γ 1))) := by
  have hW_nn : ∀ x ∈ S, 0 ≤ W x := fun x hx ↦ by
    have := hH.two_mul_ge hx
    linarith
  let r0 : ℝ := radius (γ 0)
  let r1 : ℝ := radius (γ 1)
  let rt : ℝ := radius (γ t)
  let x0 : E := baseWithDefault o (γ 0)
  let x1 : E := baseWithDefault o (γ 1)
  let xt : E := baseWithDefault o (γ t)
  have hr0_nn : 0 ≤ r0 := radius_nonneg _
  have hr1_nn : 0 ≤ r1 := radius_nonneg _
  have hrt_nn : 0 ≤ rt := radius_nonneg _
  have hr0W0_nn : 0 ≤ r0 ^ 2 * W x0 := by
    rcases hr0_nn.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_nonneg (sq_nonneg _) (hW_nn x0 (h0S h0))
  have hr1W1_nn : 0 ≤ r1 ^ 2 * W x1 := by
    rcases hr1_nn.eq_or_lt with h1 | h1
    · simp [← h1]
    · exact mul_nonneg (sq_nonneg _) (hW_nn x1 (h1S h1))
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  -- Case 1: `r0 = 0` (start at apex)
  rcases hr0_nn.eq_or_lt with hr0_eq | hr0_pos
  · have hr0_z : r0 = 0 := hr0_eq.symm
    have hd01 : dist (γ 0) (γ 1) = r1 := by
      apply eq_of_sq_eq_sq dist_nonneg hr1_nn
      have hsq := dist_sq_baseWithDefault o (γ 0) (γ 1)
      change dist (γ 0) (γ 1) ^ 2 = r0 ^ 2 + r1 ^ 2 - 2 * r0 * r1 * _ at hsq
      rw [hr0_z] at hsq
      linarith
    have hrt_sq : rt ^ 2 = (t * r1) ^ 2 := by
      have h := radius_sq_on_segment hγ ht
      change rt ^ 2 = (1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 at h
      rw [hr0_z, hd01] at h
      linarith
    have hrt_eq : rt = t * r1 := eq_of_sq_eq_sq hrt_nn (mul_nonneg ht.1 hr1_nn) hrt_sq
    rcases hr1_nn.eq_or_lt with hr1_eq | hr1_pos
    · have hr1_z : r1 = 0 := hr1_eq.symm
      change rt ^ 2 * W xt ≤ (1 - t) * (r0 ^ 2 * W x0) + t * (r1 ^ 2 * W x1)
      rw [hrt_eq, hr0_z, hr1_z]
      simp
    · have hrt_pos : 0 < rt := by rw [hrt_eq]; exact mul_pos ht0 hr1_pos
      have hdt1 : dist (γ t) (γ 1) = |rt - r1| := by
        rw [hγ.dist_one_right ht, hd01, hrt_eq,
          show t * r1 - r1 = -((1 - t) * r1) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr1_pos.le)]
      have hxt : xt = x1 := baseWithDefault_eq_of_dist_eq_sub o hrt_pos hr1_pos hdt1
      change rt ^ 2 * W xt ≤ (1 - t) * (r0 ^ 2 * W x0) + t * (r1 ^ 2 * W x1)
      rw [hxt, hrt_eq, hr0_z]
      have hW1 : 0 ≤ W x1 := hW_nn x1 (h1S hr1_pos)
      have ht_sq : t ^ 2 ≤ t := by nlinarith
      nlinarith [sq_nonneg r1]
  -- Case 2: `r1 = 0` (end at apex)
  rcases hr1_nn.eq_or_lt with hr1_eq | hr1_pos
  · have hr1_z : r1 = 0 := hr1_eq.symm
    have hd01 : dist (γ 0) (γ 1) = r0 := by
      apply eq_of_sq_eq_sq dist_nonneg hr0_pos.le
      have hsq := dist_sq_baseWithDefault o (γ 0) (γ 1)
      change dist (γ 0) (γ 1) ^ 2 = r0 ^ 2 + r1 ^ 2 - 2 * r0 * r1 * _ at hsq
      rw [hr1_z] at hsq
      linarith
    have hrt_sq : rt ^ 2 = ((1 - t) * r0) ^ 2 := by
      have h := radius_sq_on_segment hγ ht
      change rt ^ 2 = (1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 at h
      rw [hr1_z, hd01] at h
      linarith
    have hrt_eq : rt = (1 - t) * r0 :=
      eq_of_sq_eq_sq hrt_nn (mul_nonneg (sub_nonneg.mpr ht.2) hr0_pos.le) hrt_sq
    have hrt_pos : 0 < rt := by rw [hrt_eq]; exact mul_pos (sub_pos.mpr ht1) hr0_pos
    have hd0t : dist (γ 0) (γ t) = |r0 - rt| := by
      rw [hγ.dist_zero_left ht, hd01, hrt_eq,
        show r0 - (1 - t) * r0 = t * r0 by ring, abs_of_nonneg (mul_nonneg ht.1 hr0_pos.le)]
    have hxt : xt = x0 := (baseWithDefault_eq_of_dist_eq_sub o hr0_pos hrt_pos hd0t).symm
    change rt ^ 2 * W xt ≤ (1 - t) * (r0 ^ 2 * W x0) + t * (r1 ^ 2 * W x1)
    rw [hxt, hrt_eq, hr1_z]
    have hW0 : 0 ≤ W x0 := hW_nn x0 (h0S hr0_pos)
    have ht_sq : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
    nlinarith [sq_nonneg r0]
  -- Case 3: `π ≤ dist x0 x1` (geodesic passes through the apex)
  by_cases hθπ : Real.pi ≤ dist x0 x1
  · have hd01 : dist (γ 0) (γ 1) = r0 + r1 := by
      apply eq_of_sq_eq_sq dist_nonneg (add_nonneg hr0_pos.le hr1_pos.le)
      have hsq := dist_sq_baseWithDefault o (γ 0) (γ 1)
      change dist (γ 0) (γ 1) ^ 2 =
        r0 ^ 2 + r1 ^ 2 - 2 * r0 * r1 * Real.cos (min (dist x0 x1) Real.pi) at hsq
      rw [min_eq_right hθπ, Real.cos_pi] at hsq
      linarith
    have hrt_sq : rt ^ 2 = ((1 - t) * r0 - t * r1) ^ 2 := by
      have h := radius_sq_on_segment hγ ht
      change rt ^ 2 = (1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 at h
      rw [hd01] at h
      linarith
    change rt ^ 2 * W xt ≤ (1 - t) * (r0 ^ 2 * W x0) + t * (r1 ^ 2 * W x1)
    rcases lt_trichotomy ((1 - t) * r0) (t * r1) with hlt | heq | hgt
    · have hrt_eq : rt = t * r1 - (1 - t) * r0 := by
        apply eq_of_sq_eq_sq hrt_nn (by linarith)
        rw [hrt_sq]
        ring
      have hrt_pos : 0 < rt := by linarith
      have hdt1 : dist (γ t) (γ 1) = |rt - r1| := by
        rw [hγ.dist_one_right ht, hd01, hrt_eq,
          show t * r1 - (1 - t) * r0 - r1 = -((1 - t) * (r0 + r1)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hr0_pos.le hr1_pos.le))]
      have hxt : xt = x1 := baseWithDefault_eq_of_dist_eq_sub o hrt_pos hr1_pos hdt1
      rw [hxt]
      have hW1 : 0 ≤ W x1 := hW_nn x1 (h1S hr1_pos)
      have hrt_le : rt ^ 2 ≤ t * r1 ^ 2 := by
        have h1 : rt ≤ t * r1 := by linarith [mul_pos (sub_pos.mpr ht1) hr0_pos]
        have h2 : rt ^ 2 ≤ (t * r1) ^ 2 := (sq_le_sq₀ hrt_nn (by positivity)).mpr h1
        have h3 : t ^ 2 ≤ t := by nlinarith
        nlinarith [sq_nonneg r1]
      have h0_nn : 0 ≤ (1 - t) * (r0 ^ 2 * W x0) :=
        mul_nonneg (sub_nonneg.mpr ht.2) hr0W0_nn
      nlinarith
    · have hrt0 : rt ^ 2 = 0 := by rw [hrt_sq, heq, sub_self, sq, mul_zero]
      rw [hrt0, zero_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr0W0_nn) (mul_nonneg ht.1 hr1W1_nn)
    · have hrt_eq : rt = (1 - t) * r0 - t * r1 :=
        eq_of_sq_eq_sq hrt_nn (by linarith) hrt_sq
      have hrt_pos : 0 < rt := by linarith
      have hd0t : dist (γ 0) (γ t) = |r0 - rt| := by
        rw [hγ.dist_zero_left ht, hd01, hrt_eq,
          show r0 - ((1 - t) * r0 - t * r1) = t * (r0 + r1) by ring,
          abs_of_nonneg (mul_nonneg ht.1 (add_nonneg hr0_pos.le hr1_pos.le))]
      have hxt : xt = x0 := (baseWithDefault_eq_of_dist_eq_sub o hr0_pos hrt_pos hd0t).symm
      rw [hxt]
      have hW0 : 0 ≤ W x0 := hW_nn x0 (h0S hr0_pos)
      have hrt_le : rt ^ 2 ≤ (1 - t) * r0 ^ 2 := by
        have h1 : rt ≤ (1 - t) * r0 := by linarith [mul_pos ht0 hr1_pos]
        have h2 : rt ^ 2 ≤ ((1 - t) * r0) ^ 2 := (sq_le_sq₀ hrt_nn (by positivity)).mpr h1
        have h3 : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
        nlinarith [sq_nonneg r0]
      have h1_nn : 0 ≤ t * (r1 ^ 2 * W x1) := mul_nonneg ht.1 hr1W1_nn
      nlinarith
  -- Case 4: `0 < r0`, `0 < r1`, `dist x0 x1 < π` (smooth centered polar chord)
  push Not at hθπ
  let θ : ℝ := dist x0 x1
  let e : E := θ⁻¹ • (x1 - x0)
  let z0 : ℂ := polar (-(θ / 2)) r0
  let z1 : ℂ := polar (θ / 2) r1
  let c : ℝ := z1.re - z0.re
  let d : ℝ := z1.im - z0.im
  let R : ℝ → ℝ := PhysicalChord.radius z0.re z0.im c d
  let A : ℝ → ℝ := PhysicalChord.angle z0.re z0.im c d
  let R' : ℝ → ℝ := PhysicalChord.radialVelocity z0.re z0.im c d
  let A' : ℝ → ℝ := PhysicalChord.angularVelocity z0.re z0.im c d
  let X : ℝ → E := fun u ↦ x0 + (A u + θ / 2) • e
  let g : ℝ → ℝ := fun u ↦ R u ^ 2 * W (X u)
  let g1 : ℝ → ℝ := fun u ↦ 2 * R u * R' u * W (X u) + R u ^ 2 * (A' u * fderiv ℝ W (X u) e)
  let g2 : ℝ → ℝ := fun u ↦
    2 * (R' u ^ 2 + R u ^ 2 * A' u ^ 2) * W (X u) +
      2 * R u * R' u * (A' u * fderiv ℝ W (X u) e) +
      R u ^ 2 * (A' u ^ 2 * fderiv ℝ (fderiv ℝ W) (X u) e e)
  have hre_eq : ∀ u : ℝ, (centeredChord r0 r1 θ u).re = z0.re + u * c := by
    intro u
    simp only [centeredChord, seg, Complex.add_re, Complex.smul_re, smul_eq_mul, z0, z1, c]
    ring
  have him_eq : ∀ u : ℝ, (centeredChord r0 r1 θ u).im = z0.im + u * d := by
    intro u
    simp only [centeredChord, seg, Complex.add_im, Complex.smul_im, smul_eq_mul, z0, z1, d]
    ring
  have hre_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < z0.re + u * c := by
    intro u hu
    rw [← hre_eq u]
    exact centeredChord_re_pos hr0_pos hr1_pos dist_nonneg hθπ hu
  have hR_eq : ∀ u ∈ Icc (0 : ℝ) 1, R u = radius (γ u) := by
    intro u hu
    obtain ⟨_, hr_u, _⟩ := geodesic_centeredChord_coordinates o hγ hr0_pos hr1_pos hθπ hu
    rw [hr_u]
    dsimp only [R, PhysicalChord.radius]
    rw [Complex.norm_def, Complex.normSq_apply, hre_eq u, him_eq u]
    simp only [sq]
  have hA_eq : ∀ u ∈ Icc (0 : ℝ) 1, A u = (centeredChord r0 r1 θ u).arg := by
    intro u hu
    have hp : 0 < (centeredChord r0 r1 θ u).re := by rw [hre_eq u]; exact hre_pos u hu
    dsimp only [A, PhysicalChord.angle]
    rw [← hre_eq u, ← him_eq u, ← Complex.tan_arg]
    exact Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hp))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl hp))
  have hX_eq : ∀ u ∈ Icc (0 : ℝ) 1, X u = baseWithDefault o (γ u) := by
    intro u hu
    obtain ⟨_, _, hx_u⟩ := geodesic_centeredChord_coordinates o hγ hr0_pos hr1_pos hθπ hu
    dsimp only [X, e, θ, x0, x1]
    rw [hA_eq u hu, hx_u]
  have hX_mem_S : ∀ u ∈ Icc (0 : ℝ) 1, X u ∈ S := by
    intro u hu
    rw [hX_eq u hu]
    exact hS.segment_subset (h0S hr0_pos) (h1S hr1_pos)
      (geodesic_centeredChord_base_mem_segment o hγ hr0_pos hr1_pos hθπ hu)
  have hW_c2 : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 W (X u) := fun u hu ↦
    hW.contDiffAt (hU.mem_nhds (hSU (hX_mem_S u hu)))
  have hX_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt X (A' u • e) u := by
    intro u hu
    have hA' := PhysicalChord.hasDerivAt_angle z0.re z0.im c d u (hre_pos u hu)
    simpa only [X] using ((hA'.add_const (θ / 2)).smul_const e).const_add x0
  have hWX_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ W (X s)) (A' u * fderiv ℝ W (X u) e) u := by
    intro u hu
    have hdiff : DifferentiableAt ℝ W (X u) := (hW_c2 u hu).differentiableAt (by norm_num)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt u (hX_deriv u hu)
    change HasDerivAt (fun s ↦ W (X s)) (fderiv ℝ W (X u) (A' u • e)) u at hcomp
    exact hcomp.congr_deriv (by rw [map_smul, smul_eq_mul])
  have hg_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 u) u := by
    intro u hu
    have hR' := PhysicalChord.hasDerivAt_radius z0.re z0.im c d u (hre_pos u hu)
    have hR2 : HasDerivAt (fun s ↦ R s ^ 2) (2 * R u * R' u) u :=
      (hR'.pow 2).congr_deriv (by ring)
    exact hR2.mul (hWX_deriv u hu)
  have hg1_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 u) u := by
    intro u hu
    have hpos := hre_pos u hu
    have hR_pos : 0 < R u := PhysicalChord.radius_pos z0.re z0.im c d u hpos
    have hR' := PhysicalChord.hasDerivAt_radius z0.re z0.im c d u hpos
    have hR'' := PhysicalChord.hasDerivAt_radialVelocity z0.re z0.im c d u hpos
    have hA'' := PhysicalChord.hasDerivAt_angularVelocity z0.re z0.im c d u hpos
    have hR2 : HasDerivAt (fun s ↦ R s ^ 2) (2 * R u * R' u) u :=
      (hR'.pow 2).congr_deriv (by ring)
    have hRR' : HasDerivAt (fun s ↦ 2 * R s * R' s) (2 * (R' u ^ 2 + R u ^ 2 * A' u ^ 2)) u := by
      have h1 : HasDerivAt (fun s ↦ 2 * R s) (2 * R' u) u := hR'.const_mul 2
      exact (h1.mul hR'').congr_deriv (by ring)
    have hterm1 :
        HasDerivAt (fun s ↦ 2 * R s * R' s * W (X s))
          (2 * (R' u ^ 2 + R u ^ 2 * A' u ^ 2) * W (X u) +
            2 * R u * R' u * (A' u * fderiv ℝ W (X u) e)) u :=
      hRR'.mul (hWX_deriv u hu)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ W) (X u) :=
      ((hW_c2 u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd_apply :
        HasDerivAt (fun s ↦ fderiv ℝ W (X s) e) (A' u * fderiv ℝ (fderiv ℝ W) (X u) e e) u := by
      have hcomp := hfd_diff.hasFDerivAt.comp_hasDerivAt u (hX_deriv u hu)
      have heval := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt u hcomp
      change HasDerivAt (fun s ↦ fderiv ℝ W (X s) e)
        ((fderiv ℝ (fderiv ℝ W) (X u) (A' u • e)) e) u at heval
      exact heval.congr_deriv (by
        rw [(fderiv ℝ (fderiv ℝ W) (X u)).map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul])
    have hprod2 :
        HasDerivAt (fun s ↦ A' s * fderiv ℝ W (X s) e)
          ((-2 * R' u * A' u / R u) * fderiv ℝ W (X u) e +
            A' u * (A' u * fderiv ℝ (fderiv ℝ W) (X u) e e)) u :=
      hA''.mul hfd_apply
    have hterm2 := hR2.mul hprod2
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp only [g2]
    field_simp [hR_pos.ne']
    ring
  have hg2_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g2 u := by
    intro u hu
    have hR_pos : 0 < R u := PhysicalChord.radius_pos z0.re z0.im c d u (hre_pos u hu)
    let v : E := A' u • e
    let a : ℝ := R' u / R u
    have hv_sq : ‖v‖ ^ 2 = A' u ^ 2 := by
      by_cases hθ0 : θ = 0
      · have hA0 : A' u = 0 := by
          dsimp only [A', PhysicalChord.angularVelocity, d, z0, z1]
          rw [hθ0]
          simp [polar_im]
        simp [v, hA0]
      · have hθpos : 0 < θ := lt_of_le_of_ne dist_nonneg (Ne.symm hθ0)
        have he_norm : ‖e‖ = 1 := by
          dsimp only [e, θ]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθpos),
            ← dist_eq_norm, dist_comm, inv_mul_cancel₀ hθpos.ne']
        simp [v, norm_smul, he_norm, sq_abs]
    have hH_u := hH (X u) (hX_mem_S u hu) v a
    simp only [zero_mul, coneHessianForm, v, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hH_u
    rw [hv_sq] at hH_u
    have hg2_eq :
        g2 u = R u ^ 2 *
          (A' u * (A' u * fderiv ℝ (fderiv ℝ W) (X u) e e) +
            2 * W (X u) * A' u ^ 2 +
            2 * a * (A' u * fderiv ℝ W (X u) e) +
            2 * W (X u) * a ^ 2) := by
      dsimp only [g2, a]
      field_simp [hR_pos.ne']
      ring
    rw [hg2_eq]
    exact mul_nonneg (sq_nonneg _) hH_u
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := g1) (f'' := g2) (convex_Icc 0 1)
      (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ (hg1_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ hg2_nn u (interior_subset hu))
  have hineq := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
  have hcomb : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
  rw [hcomb] at hineq
  simp only [smul_eq_mul, g] at hineq
  rw [hR_eq t ht, hX_eq t ht, hR_eq 0 (left_mem_Icc.mpr zero_le_one),
    hX_eq 0 (left_mem_Icc.mpr zero_le_one), hR_eq 1 (right_mem_Icc.mpr zero_le_one),
    hX_eq 1 (right_mem_Icc.mpr zero_le_one)] at hineq
  exact hineq

/-- `[cone-geodesic]` **Pointwise `λ`-convexity of `r² V(x)` along every canonical `PhysicalCone E` geodesic.**
Let `E` be a strictly convex real normed space (in particular, any real inner product space),
`S ⊆ U` with `S` convex and `U` open, `V : E → ℝ` `C²` on `U`, and `ConeHessianLowerBound S V lam`.
Then along every canonical geodesic `γ : ℝ → PhysicalCone E` whose positive-radius endpoints have
base points in `S` (allowing arbitrary base distances `< π` or `≥ π`, and apex endpoints),
`r(t)² V(x(t)) ≤ (1 - t) r(0)² V(x(0)) + t r(1)² V(x(1)) - (lam / 2) t (1 - t) dist(γ 0, γ 1)²`
for every `t ∈ [0, 1]`. -/
theorem physicalCone_potential_geodesic_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] (o : E)
    {S U : Set E} (hS : Convex ℝ S) (hU : IsOpen U) (hSU : S ⊆ U)
    {V : E → ℝ} {lam : ℝ} (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound S V lam)
    {γ : ℝ → PhysicalCone E} (hγ : IsGeodesic γ)
    (h0S : 0 < radius (γ 0) → baseWithDefault o (γ 0) ∈ S)
    (h1S : 0 < radius (γ 1) → baseWithDefault o (γ 1) ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radius (γ t) ^ 2 * V (baseWithDefault o (γ t)) ≤
      (1 - t) * (radius (γ 0) ^ 2 * V (baseWithDefault o (γ 0))) +
        t * (radius (γ 1) ^ 2 * V (baseWithDefault o (γ 1))) -
        lam / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  let W : E → ℝ := fun x ↦ V x + -(lam / 2)
  have hW_c2 : ContDiffOn ℝ 2 W U := hV.add contDiffOn_const
  have hW_H : ConeHessianLowerBound S W 0 := by
    have h := hH.add_const (-(lam / 2))
    rwa [show lam + 2 * -(lam / 2) = 0 by ring] at h
  have hW_conv := physicalCone_potential_geodesic_convex_zero o hS hU hSU hW_c2 hW_H hγ h0S h1S ht
  have hrad := radius_sq_on_segment hγ ht
  dsimp only [W] at hW_conv
  linear_combination hW_conv + (lam / 2) * hrad

end EVIPaper.E6
