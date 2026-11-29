module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.G.Cone

/-!
# Section 2.2: the interface `HKSpace`

Paper: `sec-prelim.tex`, Propositions `prelim:HKfacts` (= `prelim:scaling`) and `prelim:cone`.

Mathlib has neither the Hellinger–Kantorovich distance nor the entropy–transport problem.
This file records, as a `structure`, exactly which quoted facts about `(M(Ω), HK)` the
later sections rely on.  Nothing is asserted to exist: theorems take an `HKSpace` as a
hypothesis.

## `HKSpace M`

`M` is a `MetricSpace` (its distance plays the role of `HK`; that `HK` is a metric on
`M(Ω)` is \cite{LMS18}).  Data: `mass : M → ℝ` (`μ ↦ μ(Ω)`), `zero : M` (the zero measure),
`scale : ℝ → M → M` with `scale r μ = r² μ` (same radius convention as `MetricCone`).
Fields:

| field | paper | citation |
|---|---|---|
| `scale_one` | `1² μ = μ` | trivial for measures |
| `dist_sq_zero` | `HK²(μ,0) = μ(Ω)`, in `prelim:eq-massbound` | \cite{LMS18} |
| `dist_sq_le_mass_add` | `HK²(μ₀,μ₁) ≤ m₀ + m₁`, in `prelim:eq-massbound` | \cite{LMS18} |
| `scaling` | scaling identity `prelim:eq-scaling` | \cite[Thm. 3.3]{LaM19} |

Everything else is **derived**: `mass_nonneg`, `mass_zero`, `scale_zero`, `mass_scale`
(`(r² μ)(Ω) = r² μ(Ω)`), `scale_scale`, the lower mass bound
`(√m₀ - √m₁)² ≤ HK²` of `prelim:eq-massbound`, and the normalisation `μ ↦ μ/μ(Ω)`.

Not in the interface: subadditivity `prelim:eq-subadd` (needs the additive structure of
measures; to be added by the section that uses it), existence of optimal plans, the
topological statements (completeness, separability, narrow convergence).  Completeness and
geodesicity are available to later sections as the type-class hypotheses
`[CompleteSpace M]` and `[GeodesicSpace M]`.

## `HKSpace.Sphere H P` and the cone

`P` is a `MetricSpace` playing the role of `(P(Ω), SHK)`, with an embedding `toM : P → M`
onto the elements of mass one such that `dist ν₀ ν₁ = arccos (1 - HK²(ν₀,ν₁)/2)`
(`prelim:eq-SHK`).  That `P` is a `MetricSpace` is the statement "SHK is a metric" of
\cite[Thm. 2.7]{LaM19}.

**Finding.**  The triangle inequality of `SHK` does *not* have to be assumed: it follows
from the scaling identity, the upper mass bound and the triangle inequality of `HK`
(`HKSpace.shkAngle_triangle`).  Accordingly `HKSpace.unitSphere` constructs a canonical
`Sphere` on the subtype of mass-one elements from an `HKSpace` alone.

`HKSpace.Sphere.toMetricCone` shows that a sphere over an `HKSpace` is a `MetricCone`
(the cone identity `prelim:eq-HKSHK` is derived from the scaling identity) with base
diameter `≤ π/2`.  Consequences: the formula `prelim:eq-normalise`
(`HKSpace.Sphere.prelim_normalise`) and the mass identity `prelim:eq-mass` along every
geodesic of `M` (`HKSpace.Sphere.prelim_eq_mass`), which therefore is not an interface
field either.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Real

/-- The `SHK` angle `arccos (1 - d²/2)` between two points of a metric space
(`prelim:eq-SHK`). -/
noncomputable def shkAngle {M : Type*} [MetricSpace M] (μ₀ μ₁ : M) : ℝ :=
  arccos (1 - dist μ₀ μ₁ ^ 2 / 2)

/-- Real-variable core of the triangle inequality for `SHK`: three points on rays with
cosines `ca, cb, cδ` between them, placed at radii `wa = 1/ca`, `1`, `wb = 1/cb`, so that
the middle one is the foot of the perpendicular from the apex. -/
theorem cos_add_le_of_triangle {ca cb cδ wa wb x y z : ℝ} (hca : 0 < ca) (hcb : 0 < cb)
    (hwa : wa * ca = 1) (hwb : wb * cb = 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ^ 2 = wa ^ 2 - 1) (hy : y ^ 2 = wb ^ 2 - 1)
    (hz : z ^ 2 = wa ^ 2 + wb ^ 2 - 2 * wa * wb * cδ) (hzxy : z ≤ x + y) :
    ca * cb - √(1 - ca ^ 2) * √(1 - cb ^ 2) ≤ cδ := by
  have hax : (ca * x) ^ 2 = 1 - ca ^ 2 := by
    linear_combination ca ^ 2 * hx + (wa * ca + 1) * hwa
  have hby : (cb * y) ^ 2 = 1 - cb ^ 2 := by
    linear_combination cb ^ 2 * hy + (wb * cb + 1) * hwb
  have hsa : √(1 - ca ^ 2) = ca * x := by
    rw [← hax, Real.sqrt_sq (mul_nonneg hca.le hx0)]
  have hsb : √(1 - cb ^ 2) = cb * y := by
    rw [← hby, Real.sqrt_sq (mul_nonneg hcb.le hy0)]
  have hz2 : z ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hz0 hzxy 2
  have hxy : 1 - wa * wb * cδ ≤ x * y := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hxy (mul_pos hca hcb).le
  have e : ca * cb * (1 - wa * wb * cδ) = ca * cb - cδ := by
    linear_combination (-cδ * (wb * cb)) * hwa + (-cδ) * hwb
  rw [hsa, hsb]
  nlinarith

/-- **The interface for `(M(Ω), HK)`**: a metric space with a mass functional, a zero
element and the scaling `scale r μ = r² μ`, satisfying the quoted identities of
Proposition `prelim:HKfacts`. -/
structure HKSpace (M : Type*) [MetricSpace M] where
  /-- Total mass `μ ↦ μ(Ω)`. -/
  mass : M → ℝ
  /-- The zero measure. -/
  zero : M
  /-- `scale r μ = r² μ`. -/
  scale : ℝ → M → M
  /-- `1² μ = μ`. -/
  scale_one : ∀ μ : M, scale 1 μ = μ
  /-- `HK²(μ, 0) = μ(Ω)` (`prelim:eq-massbound`). -/
  dist_sq_zero : ∀ μ : M, dist μ zero ^ 2 = mass μ
  /-- `HK²(μ₀, μ₁) ≤ μ₀(Ω) + μ₁(Ω)` (`prelim:eq-massbound`). -/
  dist_sq_le_mass_add : ∀ μ₀ μ₁ : M, dist μ₀ μ₁ ^ 2 ≤ mass μ₀ + mass μ₁
  /-- The scaling identity `prelim:eq-scaling`. -/
  scaling : ∀ (r₀ r₁ : ℝ) (μ₀ μ₁ : M), 0 ≤ r₀ → 0 ≤ r₁ →
    dist (scale r₀ μ₀) (scale r₁ μ₁) ^ 2
      = r₀ * r₁ * dist μ₀ μ₁ ^ 2 + (r₀ ^ 2 - r₀ * r₁) * mass μ₀
        + (r₁ ^ 2 - r₀ * r₁) * mass μ₁

namespace HKSpace

variable {M : Type*} [MetricSpace M] (H : HKSpace M)

theorem mass_nonneg (μ : M) : 0 ≤ H.mass μ := by
  rw [← H.dist_sq_zero μ]
  exact sq_nonneg _

theorem mass_zero : H.mass H.zero = 0 := by
  have h := H.dist_sq_zero H.zero
  rw [dist_self] at h
  simpa using h.symm

/-- `HK(μ, 0) = √μ(Ω)`. -/
theorem dist_zero_eq_sqrt (μ : M) : dist μ H.zero = √(H.mass μ) := by
  rw [← H.dist_sq_zero μ, Real.sqrt_sq dist_nonneg]

theorem eq_zero_of_mass_eq_zero {μ : M} (h : H.mass μ = 0) : μ = H.zero := by
  have h' := H.dist_sq_zero μ
  rw [h] at h'
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h')

/-- `0² μ = 0`. -/
theorem scale_zero (μ : M) : H.scale 0 μ = H.zero := by
  have h := H.scaling 0 1 μ H.zero le_rfl zero_le_one
  rw [H.scale_one, H.mass_zero] at h
  have h' : dist (H.scale 0 μ) H.zero ^ 2 = 0 := by
    rw [h]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h')

/-- `(r² μ)(Ω) = r² μ(Ω)`. -/
theorem mass_scale (μ : M) {r : ℝ} (hr : 0 ≤ r) : H.mass (H.scale r μ) = r ^ 2 * H.mass μ := by
  rw [← H.dist_sq_zero (H.scale r μ), ← H.scale_zero μ, H.scaling r 0 μ μ hr le_rfl]
  ring

/-- On a ray, `HK²(r² μ, s² μ) = (r - s)² μ(Ω)`. -/
theorem dist_sq_scale_same (μ : M) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (H.scale r μ) (H.scale s μ) ^ 2 = (r - s) ^ 2 * H.mass μ := by
  rw [H.scaling r s μ μ hr hs, dist_self]
  ring

/-- `r² (s² μ) = (r s)² μ`, derived from the scaling identity. -/
theorem scale_scale (μ : M) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    H.scale r (H.scale s μ) = H.scale (r * s) μ := by
  have h1 : dist (H.scale s μ) μ ^ 2 = (s - 1) ^ 2 * H.mass μ := by
    have h := H.dist_sq_scale_same μ hs zero_le_one
    rwa [H.scale_one] at h
  have h := H.scaling r (r * s) (H.scale s μ) μ hr (mul_nonneg hr hs)
  rw [h1, H.mass_scale μ hs] at h
  have h' : dist (H.scale r (H.scale s μ)) (H.scale (r * s) μ) ^ 2 = 0 := by
    rw [h]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h')

/-- **Lower mass bound of `prelim:eq-massbound`**, derived from `HK²(μ,0) = μ(Ω)` and the
triangle inequality: `(√m₀ - √m₁)² ≤ HK²(μ₀, μ₁)`. -/
theorem sqrt_mass_sub_sq_le (μ₀ μ₁ : M) :
    (√(H.mass μ₀) - √(H.mass μ₁)) ^ 2 ≤ dist μ₀ μ₁ ^ 2 := by
  rw [← H.dist_zero_eq_sqrt μ₀, ← H.dist_zero_eq_sqrt μ₁]
  exact sq_le_sq.2 ((abs_dist_sub_le μ₀ μ₁ H.zero).trans (le_abs_self _))

/-- **`prelim:eq-massbound`** in full: lower bound, upper bound, distance to zero. -/
theorem prelim_eq_massbound (μ₀ μ₁ : M) :
    (√(H.mass μ₀) - √(H.mass μ₁)) ^ 2 ≤ dist μ₀ μ₁ ^ 2 ∧
      dist μ₀ μ₁ ^ 2 ≤ H.mass μ₀ + H.mass μ₁ ∧ dist μ₀ H.zero ^ 2 = H.mass μ₀ :=
  ⟨H.sqrt_mass_sub_sq_le μ₀ μ₁, H.dist_sq_le_mass_add μ₀ μ₁, H.dist_sq_zero μ₀⟩

/-- The normalisation `μ ↦ μ / μ(Ω)`. -/
noncomputable def normalise (μ : M) : M := H.scale (1 / √(H.mass μ)) μ

theorem mass_normalise {μ : M} (h : 0 < H.mass μ) : H.mass (H.normalise μ) = 1 := by
  unfold normalise
  rw [H.mass_scale μ (by positivity), div_pow, one_pow, Real.sq_sqrt h.le]
  exact one_div_mul_cancel h.ne'

/-- `μ = μ(Ω) · (μ / μ(Ω))`. -/
theorem scale_sqrt_normalise {μ : M} (h : 0 < H.mass μ) :
    H.scale (√(H.mass μ)) (H.normalise μ) = μ := by
  unfold normalise
  rw [H.scale_scale μ (Real.sqrt_nonneg _) (by positivity),
    mul_one_div_cancel (Real.sqrt_pos.2 h).ne', H.scale_one]

/-- For two elements of mass one, `0 ≤ 1 - HK²/2 ≤ 1`. -/
theorem cosAngle_mem {μ₀ μ₁ : M} (h₀ : H.mass μ₀ = 1) (h₁ : H.mass μ₁ = 1) :
    0 ≤ 1 - dist μ₀ μ₁ ^ 2 / 2 ∧ 1 - dist μ₀ μ₁ ^ 2 / 2 ≤ 1 := by
  have h := H.dist_sq_le_mass_add μ₀ μ₁
  rw [h₀, h₁] at h
  have h' := sq_nonneg (dist μ₀ μ₁)
  constructor <;> linarith

/-- **The cone identity `prelim:eq-HKSHK` for elements of mass one**, in the form with the
cosine `1 - HK²/2`, derived from the scaling identity. -/
theorem dist_sq_scale_of_mass_one {μ₀ μ₁ : M} (h₀ : H.mass μ₀ = 1) (h₁ : H.mass μ₁ = 1)
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    dist (H.scale r₀ μ₀) (H.scale r₁ μ₁) ^ 2
      = r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * (1 - dist μ₀ μ₁ ^ 2 / 2) := by
  rw [H.scaling r₀ r₁ μ₀ μ₁ hr₀ hr₁, h₀, h₁]
  ring

/-- `SHK ≤ π/2` on elements of mass one. -/
theorem shkAngle_le_pi_div_two {μ₀ μ₁ : M} (h₀ : H.mass μ₀ = 1) (h₁ : H.mass μ₁ = 1) :
    shkAngle μ₀ μ₁ ≤ π / 2 :=
  Real.arccos_le_pi_div_two.2 (H.cosAngle_mem h₀ h₁).1

/-- Addition formula behind the triangle inequality: for three elements of mass one with
positive cosines, `cos (SHK₀₁ + SHK₁₂) ≤ cos SHK₀₂`. -/
theorem cos_shkAngle_add_le {μ₀ μ₁ μ₂ : M} (h₀ : H.mass μ₀ = 1) (h₁ : H.mass μ₁ = 1)
    (h₂ : H.mass μ₂ = 1) {ca cb cδ : ℝ} (hca : ca = 1 - dist μ₀ μ₁ ^ 2 / 2)
    (hcb : cb = 1 - dist μ₁ μ₂ ^ 2 / 2) (hcδ : cδ = 1 - dist μ₀ μ₂ ^ 2 / 2)
    (hapos : 0 < ca) (hbpos : 0 < cb) :
    ca * cb - √(1 - ca ^ 2) * √(1 - cb ^ 2) ≤ cδ := by
  have hwa : 1 / ca * ca = 1 := one_div_mul_cancel hapos.ne'
  have hwb : 1 / cb * cb = 1 := one_div_mul_cancel hbpos.ne'
  have hA := H.dist_sq_scale_of_mass_one h₀ h₁ (r₀ := 1 / ca) (r₁ := 1) (by positivity)
    zero_le_one
  rw [H.scale_one, ← hca] at hA
  have hB := H.dist_sq_scale_of_mass_one h₁ h₂ (r₀ := 1) (r₁ := 1 / cb) zero_le_one
    (by positivity)
  rw [H.scale_one, ← hcb] at hB
  have hC := H.dist_sq_scale_of_mass_one h₀ h₂ (r₀ := 1 / ca) (r₁ := 1 / cb) (by positivity)
    (by positivity)
  rw [← hcδ] at hC
  refine cos_add_le_of_triangle hapos hbpos hwa hwb
    (x := dist (H.scale (1 / ca) μ₀) μ₁) (y := dist μ₁ (H.scale (1 / cb) μ₂))
    (z := dist (H.scale (1 / ca) μ₀) (H.scale (1 / cb) μ₂))
    dist_nonneg dist_nonneg dist_nonneg ?_ ?_ hC (dist_triangle _ _ _)
  · rw [hA]
    linear_combination (-2 : ℝ) * hwa
  · rw [hB]
    linear_combination (-2 : ℝ) * hwb

/-- **Finding: the triangle inequality of `SHK` is a consequence of the `HKSpace`
interface** (scaling identity, upper mass bound, triangle inequality of `HK`). -/
theorem shkAngle_triangle {μ₀ μ₁ μ₂ : M} (h₀ : H.mass μ₀ = 1) (h₁ : H.mass μ₁ = 1)
    (h₂ : H.mass μ₂ = 1) : shkAngle μ₀ μ₂ ≤ shkAngle μ₀ μ₁ + shkAngle μ₁ μ₂ := by
  have ha := H.cosAngle_mem h₀ h₁
  have hb := H.cosAngle_mem h₁ h₂
  have hd := H.cosAngle_mem h₀ h₂
  have hle : shkAngle μ₀ μ₂ ≤ π / 2 := H.shkAngle_le_pi_div_two h₀ h₂
  have hna : 0 ≤ shkAngle μ₀ μ₁ := Real.arccos_nonneg _
  have hnb : 0 ≤ shkAngle μ₁ μ₂ := Real.arccos_nonneg _
  rcases ha.1.eq_or_lt with ha0 | ha0
  · have : shkAngle μ₀ μ₁ = π / 2 := Real.arccos_eq_pi_div_two.2 ha0.symm
    linarith
  rcases hb.1.eq_or_lt with hb0 | hb0
  · have : shkAngle μ₁ μ₂ = π / 2 := Real.arccos_eq_pi_div_two.2 hb0.symm
    linarith
  have key := H.cos_shkAngle_add_le h₀ h₁ h₂ rfl rfl rfl ha0 hb0
  have hcos : cos (shkAngle μ₀ μ₁ + shkAngle μ₁ μ₂) ≤ 1 - dist μ₀ μ₂ ^ 2 / 2 := by
    unfold shkAngle
    rw [Real.cos_add, Real.cos_arccos (by linarith [ha.1]) ha.2,
      Real.cos_arccos (by linarith [hb.1]) hb.2, Real.sin_arccos, Real.sin_arccos]
    exact key
  have hsum : shkAngle μ₀ μ₁ + shkAngle μ₁ μ₂ ≤ π := by
    have := H.shkAngle_le_pi_div_two h₀ h₁
    have := H.shkAngle_le_pi_div_two h₁ h₂
    linarith
  calc shkAngle μ₀ μ₂ ≤ arccos (cos (shkAngle μ₀ μ₁ + shkAngle μ₁ μ₂)) :=
        Real.arccos_le_arccos hcos
    _ = shkAngle μ₀ μ₁ + shkAngle μ₁ μ₂ := Real.arccos_cos (add_nonneg hna hnb) hsum

/-! ### The sphere over an `HKSpace` -/

/-- **The interface for `(P(Ω), SHK)` over an `HKSpace`** (Proposition `prelim:cone`):
a metric space `P` embedded onto the elements of mass one, whose distance is
`arccos (1 - HK²/2)`.  The `MetricSpace P` instance is the quoted statement that `SHK` is a
metric; by `HKSpace.shkAngle_triangle` it is in fact a consequence of the `HKSpace`
interface, see `HKSpace.unitSphere`. -/
structure Sphere (H : HKSpace M) (P : Type*) [MetricSpace P] where
  /-- The inclusion of probabilities into measures. -/
  toM : P → M
  /-- Probabilities have mass one. -/
  mass_toM : ∀ ν : P, H.mass (toM ν) = 1
  /-- Every element of mass one is a probability. -/
  surj : ∀ μ : M, H.mass μ = 1 → ∃ ν : P, toM ν = μ
  /-- `SHK = arccos (1 - HK²/2)` (`prelim:eq-SHK`). -/
  dist_eq : ∀ ν₀ ν₁ : P, dist ν₀ ν₁ = arccos (1 - dist (toM ν₀) (toM ν₁) ^ 2 / 2)

namespace Sphere

variable {H} {P : Type*} [MetricSpace P] (S : H.Sphere P)

/-- `cos SHK = 1 - HK²/2`. -/
theorem cos_dist (ν₀ ν₁ : P) :
    cos (dist ν₀ ν₁) = 1 - dist (S.toM ν₀) (S.toM ν₁) ^ 2 / 2 := by
  have h := H.cosAngle_mem (S.mass_toM ν₀) (S.mass_toM ν₁)
  rw [S.dist_eq]
  exact Real.cos_arccos (by linarith [h.1]) h.2

include S in
/-- `SHK ≤ π/2` (Proposition `prelim:cone`). -/
theorem dist_le_pi_div_two (ν₀ ν₁ : P) : dist ν₀ ν₁ ≤ π / 2 := by
  rw [S.dist_eq]
  exact Real.arccos_le_pi_div_two.2 (H.cosAngle_mem (S.mass_toM ν₀) (S.mass_toM ν₁)).1

include S in
/-- The base of the cone has diameter at most `π/2`. -/
theorem baseDiamLeHalfPi : BaseDiamLeHalfPi P := S.dist_le_pi_div_two

/-- **Proposition `prelim:cone`, cone identity.**  A sphere over an `HKSpace` is a metric
cone: `HK²(r₀² ν₀, r₁² ν₁) = r₀² + r₁² - 2 r₀ r₁ cos SHK(ν₀, ν₁)`, derived from the scaling
identity. -/
noncomputable def toMetricCone [Nonempty P] : MetricCone P M where
  scale r ν := H.scale r (S.toM ν)
  dist_le_pi ν₀ ν₁ := (S.dist_le_pi_div_two ν₀ ν₁).trans (by linarith [Real.pi_pos])
  dist_sq r₀ r₁ ν₀ ν₁ hr₀ hr₁ := by
    rw [S.cos_dist, H.dist_sq_scale_of_mass_one (S.mass_toM ν₀) (S.mass_toM ν₁) hr₀ hr₁]
  exists_rep μ := by
    rcases (H.mass_nonneg μ).eq_or_lt with h | h
    · obtain ⟨ν⟩ := ‹Nonempty P›
      exact ⟨0, ν, le_rfl, by rw [H.scale_zero]; exact (H.eq_zero_of_mass_eq_zero h.symm).symm⟩
    · obtain ⟨ν, hν⟩ := S.surj _ (H.mass_normalise h)
      exact ⟨√(H.mass μ), ν, Real.sqrt_nonneg _, by rw [hν]; exact H.scale_sqrt_normalise h⟩

@[simp] theorem toMetricCone_scale [Nonempty P] (r : ℝ) (ν : P) :
    S.toMetricCone.scale r ν = H.scale r (S.toM ν) := rfl

/-- The radius of the cone is the square root of the mass: `radius² = mass`. -/
theorem radius_sq [Nonempty P] (μ : M) : S.toMetricCone.radius μ ^ 2 = H.mass μ := by
  show dist μ (H.scale 0 (S.toM _)) ^ 2 = H.mass μ
  rw [H.scale_zero, H.dist_sq_zero]

/-- **Normalization identity `prelim:eq-normalise` after Proposition `prelim:cone`.**
For a probability `ν₀` and a measure `μ` of mass `M > 0` with normalisation `ν = μ/M`,
`cos SHK(ν₀, μ/M) = (1 + M - HK²(ν₀, μ)) / (2 √M)`. -/
theorem prelim_normalise (ν₀ ν : P) {μ : M} (hμ : 0 < H.mass μ)
    (hν : S.toM ν = H.normalise μ) :
    cos (dist ν₀ ν)
      = (1 + H.mass μ - dist (S.toM ν₀) μ ^ 2) / (2 * √(H.mass μ)) := by
  have h := H.dist_sq_scale_of_mass_one (S.mass_toM ν₀) (S.mass_toM ν) (r₀ := 1)
    (r₁ := √(H.mass μ)) zero_le_one (Real.sqrt_nonneg _)
  rw [← S.cos_dist ν₀ ν, H.scale_one, hν, H.scale_sqrt_normalise hμ, Real.sq_sqrt hμ.le] at h
  rw [h, eq_div_iff (mul_pos two_pos (Real.sqrt_pos.2 hμ)).ne']
  ring

include S in
/-- **The mass identity `prelim:eq-mass`**: along every geodesic `γ` of `(M, HK)`,
`μ_t(Ω) = (1-t) m₀ + t m₁ - t (1-t) HK²(μ₀, μ₁)`.  Derived (via
`MetricCone.radius_sq_of_isGeodesic`), not assumed. -/
theorem prelim_eq_mass [Nonempty P] {γ : ℝ → M} (hγ : IsGeodesic γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    H.mass (γ t) = (1 - t) * H.mass (γ 0) + t * H.mass (γ 1)
      - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  have h := S.toMetricCone.radius_sq_of_isGeodesic hγ ht
  rw [S.radius_sq, S.radius_sq, S.radius_sq] at h
  exact h

/-- `HK ≤ SHK` on probabilities (`prelim:eq-HKSHK`, lower bound). -/
theorem dist_toM_le (ν₀ ν₁ : P) : dist (S.toM ν₀) (S.toM ν₁) ≤ dist ν₀ ν₁ := by
  have : Nonempty P := ⟨ν₀⟩
  have h := S.toMetricCone.dist_unit_le ν₀ ν₁
  rwa [toMetricCone_scale, toMetricCone_scale, H.scale_one, H.scale_one] at h

/-- `SHK ≤ π/(2√2) · HK` on probabilities (`prelim:eq-HKSHK`, upper bound). -/
theorem dist_le_mul_dist_toM (ν₀ ν₁ : P) :
    dist ν₀ ν₁ ≤ π / (2 * √2) * dist (S.toM ν₀) (S.toM ν₁) := by
  have : Nonempty P := ⟨ν₀⟩
  have h := S.toMetricCone.dist_le_mul_dist_unit ν₀ ν₁ (S.dist_le_pi_div_two ν₀ ν₁)
  rwa [toMetricCone_scale, toMetricCone_scale, H.scale_one, H.scale_one] at h

/-- `SHK = 2 arcsin (HK/2)` on probabilities (`prelim:eq-SHK`, second form). -/
theorem dist_eq_two_arcsin (ν₀ ν₁ : P) :
    dist ν₀ ν₁ = 2 * arcsin (dist (S.toM ν₀) (S.toM ν₁) / 2) := by
  have : Nonempty P := ⟨ν₀⟩
  have h := S.toMetricCone.dist_eq_two_arcsin ν₀ ν₁
  rwa [toMetricCone_scale, toMetricCone_scale, H.scale_one, H.scale_one] at h

include S in
/-- The mass is exactly quadratic along `HK` geodesics (constant `2`): for
`s, t, θ ∈ [0,1]`,
`m((1-θ)s + θt) = (1-θ) m(s) + θ m(t) - θ (1-θ) (t-s)² HK²(μ₀, μ₁)`. -/
theorem mass_convexComb [Nonempty P] {γ : ℝ → M} (hγ : IsGeodesic γ) {s t θ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    H.mass (γ ((1 - θ) * s + θ * t)) = (1 - θ) * H.mass (γ s) + θ * H.mass (γ t)
      - θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 := by
  rw [S.prelim_eq_mass hγ (convexComb_mem_unit hs ht hθ), S.prelim_eq_mass hγ hs,
    S.prelim_eq_mass hγ ht]
  ring

include S in
/-- **Remark `prelim:normalisation`, first sentence, in an `HKSpace`.**  By the mass
identity, `φ + c · mass` is strongly geodesically `(λ + 2c)`-convex iff `φ` is strongly
geodesically `λ`-convex.  With `c = -λ/2`: `φ` is `λ`-convex exactly when
`φ - λ μ(Ω)/2` is convex; and adding `c μ(Ω)` changes the `HK` constant by `2c`. -/
theorem prelim_normalisation_mass [Nonempty P] {φ : M → EReal} (hbot : NeverBot φ)
    (lam c : ℝ) :
    StronglyGeodesicallyConvex (fun μ => φ μ + ((c * H.mass μ : ℝ) : EReal)) (lam + 2 * c) ↔
      StronglyGeodesicallyConvex φ lam := by
  refine stronglyGeodesicallyConvex_add_coe_iff hbot ?_
  intro γ hγ s hs t ht θ hθ
  rw [S.mass_convexComb hγ hs ht hθ]
  ring

/-- **Lemma `prelim:trunc`, estimate `prelim:eq-truncSHK`, cone part.**  Let `ν₀` be a
probability and `μ` a measure of mass `1 - ε`, `ε < 1`, with `HK²(ν₀, μ) ≤ ε` (so `ε ≥ 0`; for the
truncation `μ = P_R ν₀` this is `prelim:eq-truncHK`, a measure-level fact that is a
hypothesis here).  Then the normalisation `ν = μ/(1-ε)` satisfies
`SHK(ν₀, ν) ≤ arcsin √ε ≤ (π/2) √ε`. -/
theorem prelim_eq_truncSHK (ν₀ ν : P) {μ : M} {ε : ℝ} (hε1 : ε < 1)
    (hmass : H.mass μ = 1 - ε) (hdist : dist (S.toM ν₀) μ ^ 2 ≤ ε)
    (hν : S.toM ν = H.normalise μ) :
    dist ν₀ ν ≤ arcsin (√ε) ∧ arcsin (√ε) ≤ π / 2 * √ε := by
  have hπ := Real.pi_pos
  have hpos : 0 < 1 - ε := by linarith
  have hμ : 0 < H.mass μ := by rw [hmass]; exact hpos
  have hsq := Real.mul_self_sqrt hpos.le
  have hcos : √(1 - ε) ≤ cos (dist ν₀ ν) := by
    rw [S.prelim_normalise ν₀ ν hμ hν, hmass,
      le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hpos))]
    linarith
  have h1 : dist ν₀ ν ≤ arccos (√(1 - ε)) := by
    have h := Real.arccos_le_arccos hcos
    rwa [Real.arccos_cos dist_nonneg
      ((S.dist_le_pi_div_two ν₀ ν).trans (by linarith))] at h
  have h2 : arccos (√(1 - ε)) = arcsin (√ε) := by
    rw [Real.arccos_eq_arcsin (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le, sub_sub_cancel]
  refine ⟨h1.trans_eq h2, ?_⟩
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have hs1 : √ε ≤ 1 := (Real.sqrt_le_sqrt hε1.le).trans_eq Real.sqrt_one
  have hy0 : 0 ≤ arcsin (√ε) := Real.arcsin_nonneg.2 hs0
  have hj := Real.mul_le_sin hy0 (Real.arcsin_le_pi_div_two _)
  rw [Real.sin_arcsin (by linarith) hs1] at hj
  have hm := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ π / 2)
  have e : π / 2 * (2 / π * arcsin (√ε)) = arcsin (√ε) := by
    field_simp
  linarith

end Sphere

/-- **Lemma `prelim:split`, far-cut estimate `prelim:eq-farcut`, scalar step.**
With `D = HK²(μ₀,μ)`, `D' = HK²(μ₀',μ')`, `D'' = HK²(μ₀'',μ'')`, `Dcut = HK²(μ₀,μ')`,
`a = μ''(Ω)`, `b = μ₀''(Ω) ≤ ε`. -/
theorem prelim_eq_farcut_scalar {D D' D'' Dcut a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbε : b ≤ ε) (hsplit : D = D' + D'') (hlow : (√a - √b) ^ 2 ≤ D'')
    (hup : Dcut ≤ D' + b) : Dcut ≤ D - a + 2 * √(a * ε) := by
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha
  have h2 : √b ^ 2 = b := Real.sq_sqrt hb
  have h3 : √a * √b ≤ √(a * ε) := by
    rw [← Real.sqrt_mul ha]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbε ha)
  nlinarith

/-- **Lemma `prelim:split`, far-cut estimate `prelim:eq-farcut`, in an `HKSpace`.**
Given the splitting identity `prelim:eq-split` and the instance
`HK²(μ₀, μ') ≤ HK²(μ₀', μ') + μ₀''(Ω)` of subadditivity (both measure-level facts,
hypotheses here), and `μ₀''(Ω) ≤ ε`:
`HK²(μ₀, μ') ≤ HK²(μ₀, μ) - a + 2 √(a ε)` with `a = μ''(Ω)`.  The lower bound
`HK²(μ₀'', μ'') ≥ (√a - √b)²` used in the paper's proof is `sqrt_mass_sub_sq_le`. -/
theorem prelim_eq_farcut {μ₀ μ μ₀' μ' μ₀'' μ'' : M} {ε : ℝ} (hbε : H.mass μ₀'' ≤ ε)
    (hsplit : dist μ₀ μ ^ 2 = dist μ₀' μ' ^ 2 + dist μ₀'' μ'' ^ 2)
    (hsub : dist μ₀ μ' ^ 2 ≤ dist μ₀' μ' ^ 2 + H.mass μ₀'') :
    dist μ₀ μ' ^ 2 ≤ dist μ₀ μ ^ 2 - H.mass μ'' + 2 * √(H.mass μ'' * ε) := by
  have hlow := H.sqrt_mass_sub_sq_le μ'' μ₀''
  rw [dist_comm μ'' μ₀''] at hlow
  exact prelim_eq_farcut_scalar (H.mass_nonneg μ'') (H.mass_nonneg μ₀'') hbε hsplit hlow hsub

/-! ### The canonical sphere: `SHK` is a metric -/

/-- The elements of mass one, as a type. -/
def UnitSphere (H : HKSpace M) : Type _ := {μ : M // H.mass μ = 1}

/-- **`SHK` is a metric on the elements of mass one** — proved from the `HKSpace`
interface, not assumed. -/
noncomputable instance instMetricSpaceUnitSphere : MetricSpace H.UnitSphere where
  dist ν₀ ν₁ := shkAngle ν₀.1 ν₁.1
  dist_self ν := by
    show arccos (1 - dist ν.1 ν.1 ^ 2 / 2) = 0
    rw [dist_self]
    simp
  dist_comm ν₀ ν₁ := by
    show arccos (1 - dist ν₀.1 ν₁.1 ^ 2 / 2) = arccos (1 - dist ν₁.1 ν₀.1 ^ 2 / 2)
    rw [dist_comm]
  dist_triangle ν₀ ν₁ ν₂ := H.shkAngle_triangle ν₀.2 ν₁.2 ν₂.2
  eq_of_dist_eq_zero := by
    intro ν₀ ν₁ h
    have h' : arccos (1 - dist ν₀.1 ν₁.1 ^ 2 / 2) = 0 := h
    rw [Real.arccos_eq_zero] at h'
    have hsq : dist ν₀.1 ν₁.1 ^ 2 ≤ 0 := by linarith
    have hz : dist ν₀.1 ν₁.1 = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hsq (sq_nonneg _))
    exact Subtype.ext (dist_eq_zero.1 hz)

/-- The canonical sphere over an `HKSpace`: the elements of mass one with the distance
`arccos (1 - HK²/2)`. -/
noncomputable def unitSphere : H.Sphere H.UnitSphere where
  toM := Subtype.val
  mass_toM ν := ν.2
  surj μ h := ⟨⟨μ, h⟩, rfl⟩
  dist_eq _ _ := rfl

end HKSpace

end EVIPaper.Sec2
