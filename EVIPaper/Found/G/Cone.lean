module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic

/-!
# Section 2.2 (abstract part): metric cones

Paper: `sec-prelim.tex`, Proposition `prelim:cone`, identities `prelim:eq-HKSHK`,
`prelim:eq-mass`, and the normalization identity `prelim:eq-normalise` after `prelim:cone`.

## The interface `MetricCone P C`

`P` is the base ("sphere") and `C` the cone, both (pseudo)metric spaces.  The data is a
scaling map `scale : ℝ → P → C`.

**Convention (used by all later sections).**  `scale r ν` is the point of the cone at
*radius* `r ≥ 0` over `ν`.  For measures this is the measure `r² ν`, whose mass is `r²`:
the paper's map `(r, ν) ↦ r² ν`.  With this convention the cone identity
`prelim:eq-HKSHK` reads

`dist (scale r₀ ν₀) (scale r₁ ν₁)² = r₀² + r₁² - 2 r₀ r₁ cos (dist ν₀ ν₁)`

and rays `r ↦ scale r ν` are unit-speed.  `scale r ν` is only meaningful for `r ≥ 0`; all
fields and lemmas carry the hypotheses `0 ≤ r`.

The fields are

* `dist_le_pi` : the base has diameter `≤ π` (needed for the formula to be a cone distance;
  for `SHK` the paper has the stronger bound `π/2`, recorded separately as
  `BaseDiamLeHalfPi`),
* `dist_sq` : the cone identity,
* `exists_rep` : every point of `C` is `scale r ν` for some `r ≥ 0`, `ν`.

A `MetricCone` is a structure (data + hypotheses), not an axiom: nothing is asserted to
exist.

## Proved from the interface

* `MetricCone.dist_scale_same` : `dist (scale r ν) (scale s ν) = |r - s|`
* `MetricCone.isGeodesic_ray` : segments of rays are geodesics
* `MetricCone.apex`, `MetricCone.radius`, `MetricCone.radius_scale`
* `MetricCone.dist_unit_eq_two_sin`, `MetricCone.dist_eq_arccos`,
  `MetricCone.dist_eq_two_arcsin`
  (`SHK = arccos (1 - HK²/2) = 2 arcsin (HK/2)`, `prelim:eq-SHK`)
* `MetricCone.dist_unit_le`, `MetricCone.dist_le_mul_dist_unit`
  (`HK ≤ SHK ≤ π/(2√2) HK`, first half of `prelim:eq-HKSHK`)
* `MetricCone.prelim_normalise_cone` : the cosine formula `prelim:eq-normalise`
* `MetricCone.radius_sq_of_isGeodesic` : along **every** geodesic of the cone,
  `radius² (γ t) = (1-t) radius² (γ 0) + t radius² (γ 1) - t (1-t) dist² (γ 0) (γ 1)`.
  This is the mass identity `prelim:eq-mass`; it is *derived* here from the cone identity and
  the triangle inequality of the base, it is not an interface field.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Real

/-! ### Real-variable lemmas -/

/-- Two nonnegative reals with equal squares are equal. -/
theorem eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
  (sq_eq_sq₀ ha hb).1 h

/-- Projection of the planar vector `u e^{i0} + v e^{iδ}` on the direction `e^{iψ}` is at
most its length. -/
theorem planar_projection_sq_le (u v δ ψ : ℝ) :
    (u * cos ψ + v * cos (δ - ψ)) ^ 2 ≤ u ^ 2 + v ^ 2 + 2 * u * v * cos δ := by
  have hc : cos δ = cos ψ * cos (δ - ψ) - sin ψ * sin (δ - ψ) := by
    rw [← Real.cos_add]
    congr 1
    ring
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq (δ - ψ)
  have hid : (u * cos ψ + v * cos (δ - ψ)) ^ 2 + (u * sin ψ - v * sin (δ - ψ)) ^ 2
      = u ^ 2 + v ^ 2 + 2 * u * v * (cos ψ * cos (δ - ψ) - sin ψ * sin (δ - ψ)) := by
    linear_combination u ^ 2 * h1 + v ^ 2 * h2
  rw [hc]
  nlinarith [sq_nonneg (u * sin ψ - v * sin (δ - ψ))]

/-- If the angles `a, b` satisfy the triangle inequality `δ ≤ a + b`, then
`u cos a + v cos b` is bounded by a number whose square is at most
`|u e^{i0} + v e^{iδ}|²`. -/
theorem exists_planar_majorant {u v a b δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (haπ : a ≤ π) (hbπ : b ≤ π) (hδ0 : 0 ≤ δ) (htri : δ ≤ a + b) :
    ∃ T : ℝ, u * cos a + v * cos b ≤ T ∧ T ^ 2 ≤ u ^ 2 + v ^ 2 + 2 * u * v * cos δ := by
  by_cases hle : a ≤ δ
  · refine ⟨u * cos a + v * cos (δ - a), ?_, planar_projection_sq_le u v δ a⟩
    have hcos : cos b ≤ cos (δ - a) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 hle) hbπ (by linarith)
    have := mul_le_mul_of_nonneg_left hcos hv
    linarith
  · have hlt : δ < a := lt_of_not_ge hle
    refine ⟨u * cos δ + v * cos (δ - δ), ?_, planar_projection_sq_le u v δ δ⟩
    have hcos : cos a ≤ cos δ := Real.cos_le_cos_of_nonneg_of_le_pi hδ0 haπ hlt.le
    have h1 := mul_le_mul_of_nonneg_left hcos hu
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one b) hv
    rw [sub_self, Real.cos_zero]
    linarith

/-- **Planar radius law.**  Three points of a cone at radii `r0, r, r1`, the middle one at
distances `t D` and `(1-t) D` from the outer ones which are at distance `D`; the angles
`a, b, δ` between them satisfy `δ ≤ a + b`.  Then the middle radius is the one of the point
dividing the planar segment in the ratio `t : (1-t)`. -/
theorem planar_radius_law {r0 r1 r t a b δ D : ℝ} (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr : 0 ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (haπ : a ≤ π) (hbπ : b ≤ π) (hδ0 : 0 ≤ δ)
    (htri : δ ≤ a + b)
    (h1 : (t * D) ^ 2 = r0 ^ 2 + r ^ 2 - 2 * r0 * r * cos a)
    (h2 : ((1 - t) * D) ^ 2 = r ^ 2 + r1 ^ 2 - 2 * r * r1 * cos b)
    (h3 : D ^ 2 = r0 ^ 2 + r1 ^ 2 - 2 * r0 * r1 * cos δ) :
    r ^ 2 = (1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * D ^ 2 := by
  have hu : 0 ≤ (1 - t) * r0 := mul_nonneg (sub_nonneg.2 ht1) hr0
  have hv : 0 ≤ t * r1 := mul_nonneg ht0 hr1
  obtain ⟨T, hST, hTQ⟩ := exists_planar_majorant hu hv haπ hbπ hδ0 htri
  have hQ : ((1 - t) * r0) ^ 2 + (t * r1) ^ 2 + 2 * ((1 - t) * r0) * (t * r1) * cos δ
      = (1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * D ^ 2 := by
    linear_combination (t * (1 - t)) * h3
  have hD : r ^ 2 + ((1 - t) * r0 ^ 2 + t * r1 ^ 2 - t * (1 - t) * D ^ 2)
      = 2 * r * ((1 - t) * r0 * cos a + t * r1 * cos b) := by
    linear_combination (-(1 - t)) * h1 + (-t) * h2
  rw [hQ] at hTQ
  have hrS : 2 * r * ((1 - t) * r0 * cos a + t * r1 * cos b) ≤ 2 * r * T :=
    mul_le_mul_of_nonneg_left hST (by positivity)
  have h0 : (r - T) ^ 2 ≤ 0 := by nlinarith
  have hrT : r - T = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h0 (sq_nonneg (r - T)))
  have hT : T = r := by linarith
  subst hT
  nlinarith

/-- Concavity of the sine on `[0, π/4]`: `d ≤ π/(2√2) · 2 sin (d/2)` for `0 ≤ d ≤ π/2`. -/
theorem le_pi_div_mul_two_sin {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ π / 2) :
    d ≤ π / (2 * √2) * (2 * sin (d / 2)) := by
  have hπ := Real.pi_pos
  have hb0 : 0 ≤ 2 * d / π := by positivity
  have hb1 : 2 * d / π ≤ 1 := by
    rw [div_le_one hπ]
    linarith
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_rfl, hπ.le⟩
  have hmem1 : π / 4 ∈ Icc (0 : ℝ) π := ⟨by positivity, by linarith⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 hmem0 hmem1 (sub_nonneg.2 hb1) hb0
    (by ring : 1 - 2 * d / π + 2 * d / π = 1)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_four] at hconc
  have e : 2 * d / π * (π / 4) = d / 2 := by
    field_simp
    ring
  have e' : 2 * d / π * (√2 / 2) = d * √2 / π := by ring
  rw [e, e', div_le_iff₀ hπ] at hconc
  have h2 : (0 : ℝ) < 2 * √2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

/-! ### The interface -/

/-- **Metric cone over a base** (Proposition `prelim:cone`, abstract form).
`scale r ν` is the point at radius `r ≥ 0` over `ν` (for measures: `r² ν`). -/
structure MetricCone (P : Type*) (C : Type*) [PseudoMetricSpace P] [PseudoMetricSpace C] where
  /-- The point of the cone at radius `r` over `ν` (for measures: `r² ν`). -/
  scale : ℝ → P → C
  /-- The base has diameter at most `π`. -/
  dist_le_pi : ∀ ν₀ ν₁ : P, dist ν₀ ν₁ ≤ π
  /-- The cone identity `prelim:eq-HKSHK`. -/
  dist_sq : ∀ (r₀ r₁ : ℝ) (ν₀ ν₁ : P), 0 ≤ r₀ → 0 ≤ r₁ →
    dist (scale r₀ ν₀) (scale r₁ ν₁) ^ 2
      = r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * cos (dist ν₀ ν₁)
  /-- Every point of the cone lies on a ray. -/
  exists_rep : ∀ z : C, ∃ r : ℝ, ∃ ν : P, 0 ≤ r ∧ scale r ν = z

/-- The base has diameter at most `π/2` (the bound `SHK ≤ π/2` of Proposition
`prelim:cone`).  Kept separate from `MetricCone` because the general statements need only
`π`. -/
def BaseDiamLeHalfPi (P : Type*) [PseudoMetricSpace P] : Prop :=
  ∀ ν₀ ν₁ : P, dist ν₀ ν₁ ≤ π / 2

namespace MetricCone

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C] (K : MetricCone P C)

/-- On a ray the cone distance is the difference of the radii:
`HK (r² ν, s² ν) = |r - s|`. -/
theorem dist_scale_same (ν : P) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (K.scale r ν) (K.scale s ν) = |r - s| := by
  have h := K.dist_sq r s ν ν hr hs
  rw [dist_self ν, Real.cos_zero] at h
  refine eq_of_sq_eq_sq dist_nonneg (abs_nonneg _) ?_
  rw [h, sq_abs]
  ring

/-- **Rays are geodesics.**  The segment of the ray over `ν` between radii `a` and `b`,
parametrised affinely on `[0,1]`, is a geodesic. -/
theorem isGeodesic_ray (ν : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGeodesic (fun t : ℝ => K.scale (a + t * (b - a)) ν) := by
  refine ⟨fun s hs t ht => ?_⟩
  show dist (K.scale (a + s * (b - a)) ν) (K.scale (a + t * (b - a)) ν)
      = |t - s| * dist (K.scale (a + 0 * (b - a)) ν) (K.scale (a + 1 * (b - a)) ν)
  rw [K.dist_scale_same ν (affine_nonneg ha hb hs) (affine_nonneg ha hb ht),
    K.dist_scale_same ν (affine_nonneg ha hb zero_mem_unit) (affine_nonneg ha hb one_mem_unit),
    ← abs_mul]
  congr 1
  ring

/-- The ray segment joins `scale a ν` and `scale b ν`. -/
theorem isGeodesicBetween_ray (ν : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGeodesicBetween (fun t : ℝ => K.scale (a + t * (b - a)) ν) (K.scale a ν)
      (K.scale b ν) := by
  refine ⟨K.isGeodesic_ray ν ha hb, ?_, ?_⟩
  · show K.scale (a + 0 * (b - a)) ν = K.scale a ν
    congr 1
    ring
  · show K.scale (a + 1 * (b - a)) ν = K.scale b ν
    congr 1
    ring

/-- Distance to a point of radius zero. -/
theorem dist_scale_zero (ν ν' : P) {r : ℝ} (hr : 0 ≤ r) :
    dist (K.scale r ν) (K.scale 0 ν') = r := by
  have h := K.dist_sq r 0 ν ν' hr le_rfl
  refine eq_of_sq_eq_sq dist_nonneg hr ?_
  rw [h]
  ring

/-- All points of radius zero are at distance zero from each other (the apex). -/
theorem dist_scale_zero_zero (ν ν' : P) : dist (K.scale 0 ν) (K.scale 0 ν') = 0 :=
  K.dist_scale_zero ν ν' le_rfl

section Radius

variable [Nonempty P]

/-- The apex of the cone (for measures: the zero measure). -/
noncomputable def apex : C := K.scale 0 (Classical.arbitrary P)

/-- The radius of a point of the cone, i.e. its distance from the apex (for measures: the
square root of the mass). -/
noncomputable def radius (z : C) : ℝ := dist z K.apex

theorem radius_nonneg (z : C) : 0 ≤ K.radius z := dist_nonneg

theorem radius_scale (ν : P) {r : ℝ} (hr : 0 ≤ r) : K.radius (K.scale r ν) = r :=
  K.dist_scale_zero ν _ hr

theorem radius_apex : K.radius K.apex = 0 := dist_self _

end Radius

/-- Chord length on the unit sphere of the cone. -/
theorem dist_unit_sq (ν₀ ν₁ : P) :
    dist (K.scale 1 ν₀) (K.scale 1 ν₁) ^ 2 = 2 - 2 * cos (dist ν₀ ν₁) := by
  rw [K.dist_sq 1 1 ν₀ ν₁ zero_le_one zero_le_one]
  ring

/-- `SHK = arccos (1 - HK²/2)` (`prelim:eq-SHK`): the base distance is recovered from the
cone distance of the unit points. -/
theorem dist_eq_arccos (ν₀ ν₁ : P) :
    dist ν₀ ν₁ = arccos (1 - dist (K.scale 1 ν₀) (K.scale 1 ν₁) ^ 2 / 2) := by
  rw [K.dist_unit_sq]
  have e : 1 - (2 - 2 * cos (dist ν₀ ν₁)) / 2 = cos (dist ν₀ ν₁) := by ring
  rw [e, Real.arccos_cos dist_nonneg (K.dist_le_pi ν₀ ν₁)]

/-- `HK = 2 sin (SHK/2)` (`prelim:eq-SHK`, second form). -/
theorem dist_unit_eq_two_sin (ν₀ ν₁ : P) :
    dist (K.scale 1 ν₀) (K.scale 1 ν₁) = 2 * sin (dist ν₀ ν₁ / 2) := by
  have hπ := Real.pi_pos
  have hs : 0 ≤ sin (dist ν₀ ν₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [K.dist_le_pi ν₀ ν₁])
  refine eq_of_sq_eq_sq dist_nonneg (mul_nonneg zero_le_two hs) ?_
  rw [K.dist_unit_sq]
  have hc : cos (dist ν₀ ν₁) = 1 - 2 * sin (dist ν₀ ν₁ / 2) ^ 2 := by
    have h := Real.cos_two_mul (dist ν₀ ν₁ / 2)
    have e : 2 * (dist ν₀ ν₁ / 2) = dist ν₀ ν₁ := by ring
    rw [e] at h
    rw [h, Real.cos_sq']
    ring
  rw [hc]
  ring

/-- `SHK = 2 arcsin (HK/2)` (`prelim:eq-SHK`, second form). -/
theorem dist_eq_two_arcsin (ν₀ ν₁ : P) :
    dist ν₀ ν₁ = 2 * arcsin (dist (K.scale 1 ν₀) (K.scale 1 ν₁) / 2) := by
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) ≤ dist ν₀ ν₁ := dist_nonneg
  have hle := K.dist_le_pi ν₀ ν₁
  have e : 2 * sin (dist ν₀ ν₁ / 2) / 2 = sin (dist ν₀ ν₁ / 2) := by ring
  rw [K.dist_unit_eq_two_sin, e, Real.arcsin_sin (by linarith) (by linarith)]
  ring

/-- `HK ≤ SHK` (`prelim:eq-HKSHK`, lower bound). -/
theorem dist_unit_le (ν₀ ν₁ : P) : dist (K.scale 1 ν₀) (K.scale 1 ν₁) ≤ dist ν₀ ν₁ := by
  rw [K.dist_unit_eq_two_sin]
  have h : sin (dist ν₀ ν₁ / 2) ≤ dist ν₀ ν₁ / 2 := Real.sin_le (by positivity)
  linarith

/-- `SHK ≤ π/(2√2) · HK` when the base distance is at most `π/2`
(`prelim:eq-HKSHK`, upper bound). -/
theorem dist_le_mul_dist_unit (ν₀ ν₁ : P) (h : dist ν₀ ν₁ ≤ π / 2) :
    dist ν₀ ν₁ ≤ π / (2 * √2) * dist (K.scale 1 ν₀) (K.scale 1 ν₁) := by
  rw [K.dist_unit_eq_two_sin]
  exact le_pi_div_mul_two_sin dist_nonneg h

/-- **Normalization identity `prelim:eq-normalise` after Proposition `prelim:cone`.**
For a unit point `ν₀` and a point at radius `r > 0` over `ν`
(for measures: `μ = r² ν`, `M = r²`, `ν = μ/M`):
`cos SHK(ν₀, ν) = (1 + r² - HK²(ν₀, μ)) / (2 r)`. -/
theorem prelim_normalise_cone (ν₀ ν : P) {r : ℝ} (hr : 0 < r) :
    cos (dist ν₀ ν) = (1 + r ^ 2 - dist (K.scale 1 ν₀) (K.scale r ν) ^ 2) / (2 * r) := by
  rw [K.dist_sq 1 r ν₀ ν zero_le_one hr.le, eq_div_iff (by positivity)]
  ring

/-- **The mass identity `prelim:eq-mass` in an abstract cone.**  Along every geodesic `γ`
of the cone, for `t ∈ [0,1]`,
`radius² (γ t) = (1-t) radius² (γ 0) + t radius² (γ 1) - t (1-t) dist² (γ 0) (γ 1)`.
Derived from the cone identity and the triangle inequality in the base. -/
theorem radius_sq_of_isGeodesic [Nonempty P] {γ : ℝ → C} (hγ : IsGeodesic γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    K.radius (γ t) ^ 2 = (1 - t) * K.radius (γ 0) ^ 2 + t * K.radius (γ 1) ^ 2
      - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  obtain ⟨r0, ν0, hr0, e0⟩ := K.exists_rep (γ 0)
  obtain ⟨r1, ν1, hr1, e1⟩ := K.exists_rep (γ 1)
  obtain ⟨r, ν, hr, e⟩ := K.exists_rep (γ t)
  have R0 : K.radius (γ 0) = r0 := by rw [← e0]; exact K.radius_scale ν0 hr0
  have R1 : K.radius (γ 1) = r1 := by rw [← e1]; exact K.radius_scale ν1 hr1
  have R : K.radius (γ t) = r := by rw [← e]; exact K.radius_scale ν hr
  have h1 : (t * dist (γ 0) (γ 1)) ^ 2 = r0 ^ 2 + r ^ 2 - 2 * r0 * r * cos (dist ν0 ν) := by
    rw [← K.dist_sq r0 r ν0 ν hr0 hr, e0, e, hγ.dist_zero_left ht]
  have h2 : ((1 - t) * dist (γ 0) (γ 1)) ^ 2
      = r ^ 2 + r1 ^ 2 - 2 * r * r1 * cos (dist ν ν1) := by
    rw [← K.dist_sq r r1 ν ν1 hr hr1, e, e1, hγ.dist_one_right ht]
  have h3 : dist (γ 0) (γ 1) ^ 2 = r0 ^ 2 + r1 ^ 2 - 2 * r0 * r1 * cos (dist ν0 ν1) := by
    rw [← K.dist_sq r0 r1 ν0 ν1 hr0 hr1, e0, e1]
  rw [R0, R1, R]
  exact planar_radius_law hr0 hr1 hr ht.1 ht.2 (K.dist_le_pi _ _) (K.dist_le_pi _ _)
    dist_nonneg (dist_triangle _ _ _) h1 h2 h3

end MetricCone

end EVIPaper.Sec2
