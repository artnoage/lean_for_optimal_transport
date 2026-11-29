module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib

/-!
# Section 2.1 (first half): constant-speed geodesics on `[0,1]`

Paper: `sec-prelim.tex`, Section `prelim:ss-convexity`, first paragraph.

A *geodesic* from `x₀` to `x₁` in a metric space is a curve `γ : [0,1] → X` with
`γ 0 = x₀`, `γ 1 = x₁` and `d (γ s) (γ t) = |t - s| d (x₀, x₁)`.

## Representation (design decision, used by all later sections)

A curve is a **total function `γ : ℝ → X`**; only its values on `Set.Icc 0 1` matter.
`IsGeodesic γ` is a predicate (a `Prop`-valued structure with the single field `dist_eq`).
This choice makes reparametrisations (`fun u => γ (a + u * (b - a))`) plain function
compositions with no subtype coercions.  Two total functions that agree on `[0,1]` are the
"same" geodesic; statements about uniqueness of geodesics should therefore be phrased as
`Set.EqOn γ γ' (Set.Icc 0 1)`.

The ambient space is a `PseudoMetricSpace`; every `MetricSpace` is one.

## Contents

* `IsGeodesic`, `IsGeodesicBetween`, `GeodesicSpace`
* `IsGeodesic.reparam`: the affine reparametrisation `u ↦ γ (a + u (b - a))`, `a b ∈ [0,1]`,
  is a geodesic.  This covers restriction to a subinterval (`a ≤ b`) and reversal
  (`a = 1`, `b = 0`) at once.
* `IsGeodesic.reverse`, `IsGeodesicBetween.reverse`, `IsGeodesicBetween.restrict`
* `IsGeodesic.lipschitzOnWith`, `IsGeodesic.continuousOn`
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set

/-- `0 ∈ [0,1]`. -/
theorem zero_mem_unit : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- `1 ∈ [0,1]`. -/
theorem one_mem_unit : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- `1 - t ∈ [0,1]` for `t ∈ [0,1]`. -/
theorem one_sub_mem_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The affine interpolation `a + u (b - a)` between two nonnegative numbers is nonnegative. -/
theorem affine_nonneg {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ a + u * (b - a) := by
  have h1 : 0 ≤ (1 - u) * a := mul_nonneg (sub_nonneg.2 hu.2) ha
  have h2 : 0 ≤ u * b := mul_nonneg hu.1 hb
  nlinarith

/-- The affine interpolation `a + u (b - a)` between two points of `[0,1]` stays in `[0,1]`. -/
theorem affine_mem_unit {a b u : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : a + u * (b - a) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨affine_nonneg ha.1 hb.1 hu, ?_⟩
  have h1 : 0 ≤ (1 - u) * (1 - a) := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ha.2)
  have h2 : 0 ≤ u * (1 - b) := mul_nonneg hu.1 (sub_nonneg.2 hb.2)
  nlinarith

/-- The convex combination `(1 - θ) s + θ t` of two points of `[0,1]` stays in `[0,1]`. -/
theorem convexComb_mem_unit {s t θ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : (1 - θ) * s + θ * t ∈ Icc (0 : ℝ) 1 := by
  have h := affine_mem_unit hs ht hθ
  have e : (1 - θ) * s + θ * t = s + θ * (t - s) := by ring
  rw [e]
  exact h

variable {X : Type*} [PseudoMetricSpace X]

/-- A constant-speed geodesic on `[0,1]`: `d (γ s) (γ t) = |t - s| d (γ 0) (γ 1)` for
`s, t ∈ [0,1]`.  The curve is a total function `ℝ → X`; values outside `[0,1]` are irrelevant. -/
structure IsGeodesic (γ : ℝ → X) : Prop where
  /-- Constant speed. -/
  dist_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |t - s| * dist (γ 0) (γ 1)

/-- `γ` is a geodesic from `x` to `y`. -/
def IsGeodesicBetween (γ : ℝ → X) (x y : X) : Prop :=
  IsGeodesic γ ∧ γ 0 = x ∧ γ 1 = y

/-- A geodesic space: any two points are joined by a geodesic. -/
class GeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Any two points are joined by a constant-speed geodesic. -/
  exists_geodesic : ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicBetween γ x y

/-- A constant curve is a geodesic. -/
theorem isGeodesic_const (x : X) : IsGeodesic (fun _ : ℝ => x) :=
  ⟨fun s _ t _ => by simp⟩

namespace IsGeodesic

variable {γ : ℝ → X}

/-- Squared form of the constant-speed identity. -/
theorem dist_sq (hγ : IsGeodesic γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ s) (γ t) ^ 2 = (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 := by
  rw [hγ.dist_eq s hs t ht, mul_pow, sq_abs]

/-- Distance from the initial point. -/
theorem dist_zero_left (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ 0) (γ t) = t * dist (γ 0) (γ 1) := by
  rw [hγ.dist_eq 0 zero_mem_unit t ht, sub_zero, abs_of_nonneg ht.1]

/-- Distance to the final point. -/
theorem dist_one_right (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) (γ 1) = (1 - t) * dist (γ 0) (γ 1) := by
  rw [hγ.dist_eq t ht 1 one_mem_unit, abs_of_nonneg (sub_nonneg.2 ht.2)]

/-- **Restriction and reparametrisation.**  For `a, b ∈ [0,1]` the curve
`u ↦ γ (a + u (b - a))` is a geodesic (from `γ a` to `γ b`).  For `a ≤ b` this is the
restriction of `γ` to `[a,b]`; for `a = 1`, `b = 0` it is the reversed geodesic. -/
theorem reparam (hγ : IsGeodesic γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IsGeodesic (fun u : ℝ => γ (a + u * (b - a))) := by
  refine ⟨fun s hs t ht => ?_⟩
  have e0 : a + 0 * (b - a) = a := by ring
  have e1 : a + 1 * (b - a) = b := by ring
  show dist (γ (a + s * (b - a))) (γ (a + t * (b - a)))
      = |t - s| * dist (γ (a + 0 * (b - a))) (γ (a + 1 * (b - a)))
  rw [e0, e1, hγ.dist_eq _ (affine_mem_unit ha hb hs) _ (affine_mem_unit ha hb ht),
    hγ.dist_eq a ha b hb]
  have e : a + t * (b - a) - (a + s * (b - a)) = (t - s) * (b - a) := by ring
  rw [e, abs_mul]
  ring

/-- **Reversal.**  The reversed curve `t ↦ γ (1 - t)` is a geodesic. -/
theorem reverse (hγ : IsGeodesic γ) : IsGeodesic (fun t : ℝ => γ (1 - t)) := by
  have h := hγ.reparam one_mem_unit zero_mem_unit
  have e : (fun t : ℝ => γ (1 - t)) = fun u : ℝ => γ (1 + u * (0 - 1)) := by
    funext t
    congr 1
    ring
  rw [e]
  exact h

/-- A geodesic is Lipschitz on `[0,1]` with constant `d (γ 0) (γ 1)`. -/
theorem lipschitzOnWith (hγ : IsGeodesic γ) :
    LipschitzOnWith (⟨dist (γ 0) (γ 1), dist_nonneg⟩ : NNReal) γ (Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro s hs t ht
  have h : dist (γ s) (γ t) = dist (γ 0) (γ 1) * dist s t := by
    rw [hγ.dist_eq s hs t ht, Real.dist_eq, abs_sub_comm t s, mul_comm]
  exact h.le

/-- A geodesic is continuous on `[0,1]`. -/
theorem continuousOn (hγ : IsGeodesic γ) : ContinuousOn γ (Icc (0 : ℝ) 1) :=
  hγ.lipschitzOnWith.continuousOn

end IsGeodesic

namespace IsGeodesicBetween

variable {γ : ℝ → X} {x y : X}

/-- The underlying geodesic. -/
theorem isGeodesic (h : IsGeodesicBetween γ x y) : IsGeodesic γ := h.1

/-- Any geodesic joins its own endpoints. -/
theorem of_isGeodesic (hγ : IsGeodesic γ) : IsGeodesicBetween γ (γ 0) (γ 1) :=
  ⟨hγ, rfl, rfl⟩

/-- The reversed geodesic joins the endpoints in the opposite order. -/
theorem reverse (h : IsGeodesicBetween γ x y) :
    IsGeodesicBetween (fun t : ℝ => γ (1 - t)) y x := by
  refine ⟨h.1.reverse, ?_, ?_⟩
  · show γ (1 - 0) = y
    rw [sub_zero]
    exact h.2.2
  · show γ (1 - 1) = x
    rw [sub_self]
    exact h.2.1

/-- The restriction of a geodesic to `[a,b] ⊆ [0,1]` (affinely reparametrised to `[0,1]`)
joins `γ a` and `γ b`. -/
theorem restrict (h : IsGeodesicBetween γ x y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    IsGeodesicBetween (fun u : ℝ => γ (a + u * (b - a))) (γ a) (γ b) := by
  refine ⟨h.1.reparam ha hb, ?_, ?_⟩
  · show γ (a + 0 * (b - a)) = γ a
    congr 1
    ring
  · show γ (a + 1 * (b - a)) = γ b
    congr 1
    ring

/-- The distance between the endpoints. -/
theorem dist_endpoints (h : IsGeodesicBetween γ x y) : dist (γ 0) (γ 1) = dist x y := by
  rw [h.2.1, h.2.2]

end IsGeodesicBetween

end EVIPaper.Sec2
