module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geometry
public import EVIPaper.Found.G.PhysicalChordGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-! codex. The joint tangent product for the physical cone over a real inner product space.
An exact trigonometric factorization cancels both time variables separately. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Filter Real Set Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sin_eq_mul_sinc (x : ℝ) : sin x = x * sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx]
    field_simp

/-- Polarization of the cosine kernel. The sinc factors remain continuous when
the two displacements have equal norms or either displacement vanishes. -/
theorem cosine_polarization_sinc (u v : E) :
    cos ‖u - v‖ - cos ‖u‖ * cos ‖v‖ =
      (⟪u, v⟫_ℝ - ‖u‖ * ‖v‖) *
        sinc ((‖u-v‖ + (‖u‖-‖v‖)) / 2) * sinc ((‖u-v‖ - (‖u‖-‖v‖)) / 2) +
      ‖u‖ * ‖v‖ * sinc ‖u‖ * sinc ‖v‖ := by
  let A := (‖u-v‖ + (‖u‖-‖v‖)) / 2
  let B := (‖u-v‖ - (‖u‖-‖v‖)) / 2
  have hprod : -2 * A * B = ⟪u, v⟫_ℝ - ‖u‖ * ‖v‖ := by
    dsimp only [A, B]
    nlinarith only [norm_sub_sq_real u v]
  change _ = _ * sinc A * sinc B + _
  calc
    _ = (cos ‖u-v‖ - cos (‖u‖-‖v‖)) + sin ‖u‖ * sin ‖v‖ := by rw [cos_sub]; ring
    _ = -2 * sin A * sin B + sin ‖u‖ * sin ‖v‖ := by rw [cos_sub_cos]
    _ = _ := by
      rw [sin_eq_mul_sinc A, sin_eq_mul_sinc B, sin_eq_mul_sinc ‖u‖, sin_eq_mul_sinc ‖v‖]
      linear_combination sinc A * sinc B * hprod

private noncomputable def tangentKernel (s t : ℝ) (u v : E) : ℝ :=
  let d := ‖s • u - t • v‖
  let a := s * ‖u‖
  let b := t * ‖v‖
  (⟪u, v⟫_ℝ - ‖u‖ * ‖v‖) * sinc ((d + (a-b)) / 2) * sinc ((d - (a-b)) / 2) +
    ‖u‖ * ‖v‖ * sinc a * sinc b

private theorem scaled_polarization {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u v : E) :
    cos ‖s • u - t • v‖ - cos (s * ‖u‖) * cos (t * ‖v‖) =
      s * t * tangentKernel s t u v := by
  have h := cosine_polarization_sinc (s • u) (t • v)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
    real_inner_smul_left, real_inner_smul_right] at h
  rw [h]
  unfold tangentKernel
  ring

private noncomputable def radialCosineSlope (s : ℝ) (u : E) : ℝ :=
  -(s * ‖u‖ ^ 2 / 2) * sinc (s * ‖u‖ / 2) ^ 2

omit [InnerProductSpace ℝ E] in
private theorem cos_sub_one_scaled (s : ℝ) (u : E) :
    cos (s * ‖u‖) - 1 = s * radialCosineSlope s u := by
  have h := cos_two_mul_eq_one_sub (s * ‖u‖ / 2)
  rw [show 2 * (s * ‖u‖ / 2) = s * ‖u‖ by ring, sin_eq_mul_sinc] at h
  rw [h]
  unfold radialCosineSlope
  ring

private noncomputable def tangentQuotient (R s t p q : ℝ) (u v : E) : ℝ :=
  let r₁ := R + s * p
  let r₂ := R + t * q
  (p + r₁ * radialCosineSlope s u) * (q + r₂ * radialCosineSlope t v) +
    r₁ * r₂ * tangentKernel s t u v

private theorem tangentQuotient_zero (R p q : ℝ) (u v : E) :
    tangentQuotient R 0 0 p q u v = p * q + R ^ 2 * ⟪u, v⟫_ℝ := by
  simp [tangentQuotient, radialCosineSlope, tangentKernel, sq]

/-- Continuous extension of the mixed quotient in the two time variables and
the four secant velocities. -/
private theorem tendsto_tangentQuotient {ι : Type*} {l : Filter ι}
    (R : ℝ) {s t p q : ι → ℝ} {u v : ι → E} {p₀ q₀ : ℝ} {u₀ v₀ : E}
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (hp : Tendsto p l (𝓝 p₀)) (hq : Tendsto q l (𝓝 q₀))
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ tangentQuotient R (s i) (t i) (p i) (q i) (u i) (v i)) l
      (𝓝 (p₀ * q₀ + R ^ 2 * ⟪u₀, v₀⟫_ℝ)) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ × ℝ × E × E ↦
      tangentQuotient R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
    dsimp only [tangentQuotient, radialCosineSlope, tangentKernel]
    fun_prop
  rw [← tangentQuotient_zero]
  exact hc.continuousAt.tendsto.comp
    (hs.prodMk_nhds (ht.prodMk_nhds (hp.prodMk_nhds (hq.prodMk_nhds (hu.prodMk_nhds hv)))))

private theorem quotient_formula (R p q : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (u v : E) :
    let r₁ := R + s * p
    let r₂ := R + t * q
    ((R^2 + r₁^2 - 2*R*r₁*cos (s*‖u‖)) + (R^2 + r₂^2 - 2*R*r₂*cos (t*‖v‖)) -
      (r₁^2 + r₂^2 - 2*r₁*r₂*cos ‖s • u - t • v‖)) / (2*s*t) =
        tangentQuotient R s t p q u v := by
  intro r₁ r₂
  have ha : r₁*cos (s*‖u‖) - R = s*(p + r₁*radialCosineSlope s u) := by
    dsimp only [r₁]
    linear_combination (R+s*p) * cos_sub_one_scaled s u
  have hb : r₂*cos (t*‖v‖) - R = t*(q + r₂*radialCosineSlope t v) := by
    dsimp only [r₂]
    linear_combination (R+t*q) * cos_sub_one_scaled t v
  apply (div_eq_iff (by positivity : 2*s*t ≠ 0)).mpr
  calc
    _ = 2*((r₁*cos (s*‖u‖)-R)*(r₂*cos (t*‖v‖)-R) +
        r₁*r₂*(cos ‖s • u - t • v‖ - cos (s*‖u‖)*cos (t*‖v‖))) := by ring
    _ = _ := by
      rw [ha, hb, scaled_polarization hs.le ht.le]
      change _ = ((p + r₁*_) * (q + r₂*_) + r₁*r₂*_) * _
      ring

private theorem cone_quotient_eq (o : E) (z z₁ z₂ : PhysicalCone E)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p q : ℝ) (u v : E)
    (hr₁ : radius z₁ = radius z + s*p) (hr₂ : radius z₂ = radius z + t*q)
    (hx₁ : baseWithDefault o z₁ = baseWithDefault o z + s • u)
    (hx₂ : baseWithDefault o z₂ = baseWithDefault o z + t • v)
    (hA : ‖s • u‖ < π) (hB : ‖t • v‖ < π) (hC : ‖s • u - t • v‖ < π) :
    (dist z z₁ ^ 2 + dist z z₂ ^ 2 - dist z₁ z₂ ^ 2) / (2*s*t) =
      tangentQuotient (radius z) s t p q u v := by
  let x := baseWithDefault o z
  have ha : dist x (x + s • u) = ‖s • u‖ := by
    rw [dist_eq_norm, show x - (x + s • u) = -(s • u) by abel, norm_neg]
  have hb : dist x (x + t • v) = ‖t • v‖ := by
    rw [dist_eq_norm, show x - (x + t • v) = -(t • v) by abel, norm_neg]
  have hc : dist (x + s • u) (x + t • v) = ‖s • u - t • v‖ := by
    rw [dist_eq_norm, show x + s • u - (x + t • v) = s • u - t • v by abel]
  rw [dist_sq_baseWithDefault o z z₁, dist_sq_baseWithDefault o z z₂,
    dist_sq_baseWithDefault o z₁ z₂, hx₁, hx₂, ha, hb, hc,
    min_eq_left hA.le, min_eq_left hB.le, min_eq_left hC.le,
    norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, hr₁, hr₂]
  exact quotient_formula (radius z) p q hs ht u v

private theorem right_secant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {v : F} (hg : HasDerivWithinAt g v (Ioi 0) 0) :
    Tendsto (fun s : ℝ ↦ s⁻¹ • (g s - g 0)) (𝓝[>] 0) (𝓝 v) := by
  have h : Tendsto (fun s : ℝ ↦ slope g 0 s) (𝓝[>] 0) (𝓝 v) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).mp hg
  simpa only [slope_def_module, sub_zero] using h

/-- At a common cone point, right derivatives of the radii and of the selected
base coordinates give the genuine joint limit of the project's mixed quotient.
In particular the theorem applies to paths meeting at any positive radius R,
with tangent inner product p q + R² ⟪u,v⟫. No ratio condition on s and t is imposed. -/
theorem tendsto_Theta_of_right_coordinate_derivatives (o : E) (γ η : ℝ → PhysicalCone E)
    (h₀ : γ 0 = η 0) {p q : ℝ} {u v : E}
    (hγr : HasDerivWithinAt (fun s ↦ radius (γ s)) p (Ioi 0) 0)
    (hηr : HasDerivWithinAt (fun t ↦ radius (η t)) q (Ioi 0) 0)
    (hγx : HasDerivWithinAt (fun s ↦ baseWithDefault o (γ s)) u (Ioi 0) 0)
    (hηx : HasDerivWithinAt (fun t ↦ baseWithDefault o (η t)) v (Ioi 0) 0) :
    Tendsto (fun st : ℝ × ℝ ↦ Sec5.Theta γ η st.1 st.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (p * q + radius (γ 0) ^ 2 * ⟪u, v⟫_ℝ)) := by
  let R := radius (γ 0)
  let x := baseWithDefault o (γ 0)
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)
  let P := fun s : ℝ ↦ s⁻¹ * (radius (γ s) - R)
  let Q := fun t : ℝ ↦ t⁻¹ * (radius (η t) - R)
  let U := fun s : ℝ ↦ s⁻¹ • (baseWithDefault o (γ s) - x)
  let V := fun t : ℝ ↦ t⁻¹ • (baseWithDefault o (η t) - x)
  have hp : Tendsto P (𝓝[>] 0) (𝓝 p) := by simpa [P, R, smul_eq_mul] using right_secant hγr
  have hq : Tendsto Q (𝓝[>] 0) (𝓝 q) := by simpa [Q, R, h₀, smul_eq_mul] using right_secant hηr
  have hu : Tendsto U (𝓝[>] 0) (𝓝 u) := by simpa [U, x] using right_secant hγx
  have hv : Tendsto V (𝓝[>] 0) (𝓝 v) := by simpa [V, x, h₀] using right_secant hηx
  have hs : Tendsto Prod.fst l (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht : Tendsto Prod.snd l (𝓝 (0 : ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hu' : Tendsto (fun z : ℝ × ℝ ↦ z.1 • U z.1) l (𝓝 0) := by
    simpa using hs.smul (hu.comp tendsto_fst)
  have hv' : Tendsto (fun z : ℝ × ℝ ↦ z.2 • V z.2) l (𝓝 0) := by
    simpa using ht.smul (hv.comp tendsto_snd)
  have hd : Tendsto (fun z : ℝ × ℝ ↦ ‖z.1 • U z.1 - z.2 • V z.2‖) l (𝓝 0) := by
    simpa using (hu'.sub hv').norm
  have ha : Tendsto (fun z : ℝ × ℝ ↦ ‖z.1 • U z.1‖) l (𝓝 0) := by simpa using hu'.norm
  have hb : Tendsto (fun z : ℝ × ℝ ↦ ‖z.2 • V z.2‖) l (𝓝 0) := by simpa using hv'.norm
  apply (tendsto_tangentQuotient R hs ht (hp.comp tendsto_fst) (hq.comp tendsto_snd)
    (hu.comp tendsto_fst) (hv.comp tendsto_snd)).congr'
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hst : ∀ᶠ z : ℝ × ℝ in l, 0 < z.1 ∧ 0 < z.2 := hpos.prod_mk hpos
  filter_upwards [hst, ha.eventually_lt_const pi_pos, hb.eventually_lt_const pi_pos,
    hd.eventually_lt_const pi_pos] with z hz hA hB hC
  unfold Sec5.Theta
  rw [← h₀]
  symm
  apply cone_quotient_eq o (γ 0) (γ z.1) (η z.2) hz.1 hz.2 (P z.1) (Q z.2)
    (U z.1) (V z.2) _ _ _ _ hA hB hC
  · dsimp only [P, R]
    field_simp [hz.1.ne']
    ring
  · dsimp only [Q, R]
    field_simp [hz.2.ne']
    ring
  · simp only [U, x, smul_smul, mul_inv_cancel₀ hz.1.ne', one_smul]
    abel
  · simp only [V, x, smul_smul, mul_inv_cancel₀ hz.2.ne', one_smul]
    abel

/-- At unit radius the radial and base tangents have their ordinary Euclidean weights. -/
theorem tendsto_Theta_at_unitLift (x : E) (γ η : ℝ → PhysicalCone E)
    (hγ₀ : γ 0 = unitLift x) (hη₀ : η 0 = unitLift x) {p q : ℝ} {u v : E}
    (hγr : HasDerivWithinAt (fun s ↦ radius (γ s)) p (Ioi 0) 0)
    (hηr : HasDerivWithinAt (fun t ↦ radius (η t)) q (Ioi 0) 0)
    (hγx : HasDerivWithinAt (fun s ↦ baseWithDefault x (γ s)) u (Ioi 0) 0)
    (hηx : HasDerivWithinAt (fun t ↦ baseWithDefault x (η t)) v (Ioi 0) 0) :
    Tendsto (fun st : ℝ × ℝ ↦ Sec5.Theta γ η st.1 st.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (p * q + ⟪u, v⟫_ℝ)) := by
  simpa only [hγ₀, radius_unitLift, one_pow, one_mul] using
    tendsto_Theta_of_right_coordinate_derivatives x γ η (hγ₀.trans hη₀.symm) hγr hηr hγx hηx


end EVIPaper.PhysicalCone
