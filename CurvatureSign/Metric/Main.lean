module

/- Part of the formalisation of the CurvatureSign project: locality and the two-sided node
   comparison theorem.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.Patch
public import MetricFlows.Local

/-!
# Locality and the two-sided node comparison theorem

Paper: Proposition `p:local` and Theorem `t:main`.

Let `X` be complete and geodesic, and `φ` lower semicontinuous and `λ`-convex in the sense of
`MSConvex` (the endpoint inequality along one geodesic between any two points of `dom φ`).
Suppose every point of `dom φ` lies in the interior of a closed, bounded, strongly convex set `K`
on which (S)+(M) hold and on which `φ|_K` has small-step solvability. Then `φ` generates an
`EVI_λ` flow on `closure (dom φ)`, and every `EVI_λ` solution from a point of `closure (dom φ)`
agrees with its trajectory at all times `t > 0`.

`φ|_K` is `restrictTop φ K`. A set is *strongly convex* if it contains every geodesic between
its points (`StronglyConvexSet`). The proof applies Theorem `t:patch` (`t_patch`) on each `K`
and then Proposition `p:local` (`p_local`).

* `p_local`: Proposition `p:local`, the locality theorem `MetricFlows.evi_flow_of_local`.
* `StronglyConvexSet K`: every geodesic with endpoints in `K` stays in `K`.
* `msConvex_restrictTop`: `MSConvex` passes to `φ|_K` when `K` is strongly convex.
* `t_main`: Theorem `t:main`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open MetricFlows

variable {X : Type*} [MetricSpace X]

/-- **Proposition `p:local`** (locality). Let `X` be a complete geodesic space and
`φ : X → (-∞, +∞]` lower semicontinuous with nonempty domain and `λ`-convex in the sense of
`MSConvex`. If every point of `dom φ` is in the interior of a closed set `K` such that `φ|_K` has
`EVI_λ` solutions on `K` from every point of `dom φ ∩ K`, then `φ` has an `EVI_λ` flow `S` on
`closure (dom φ)`, and every `EVI_λ` solution starting at a point `x` of `closure (dom φ)` is
`t ↦ S t x`. -/
theorem p_local [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hloc : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧
      ∀ y ∈ dom φ ∩ K, ∃ u : ℝ → X, IsEVISolution (restrictTop φ K) lam u ∧ StartsAt u y) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x :=
  evi_flow_of_local hbot hlsc hdom hw hloc

/-- `K` contains every geodesic between two of its points. -/
def StronglyConvexSet (K : Set X) : Prop :=
  ∀ γ : ℝ → X, IsGeodesic γ → γ 0 ∈ K → γ 1 ∈ K → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K

/-- On a strongly convex set, `λ`-convexity in the sense of `MSConvex` passes to `φ|_K`. -/
theorem msConvex_restrictTop {φ : X → EReal} {lam : ℝ} (hw : MSConvex φ lam) {K : Set X}
    (hK : StronglyConvexSet K) : MSConvex (restrictTop φ K) lam := by
  intro x hx y hy
  rw [dom_restrictTop] at hx hy
  obtain ⟨γ, hγ, hc⟩ := hw x hx.1 y hy.1
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K := hK γ hγ.1 (by rw [hγ.2.1]; exact hx.2)
    (by rw [hγ.2.2]; exact hy.2)
  refine ⟨γ, hγ, ?_⟩
  intro h0 h1 t ht
  rw [dom_restrictTop] at h0 h1
  rw [restrictTop_of_mem (hin t ht), restrictTop_of_mem (hin 0 zero_mem_unit),
    restrictTop_of_mem (hin 1 one_mem_unit)]
  exact hc h0.1 h1.1 t ht

/-- **Theorem `t:main`** (two-sided node comparison). Let `φ` be `λ`-convex in the sense of
`MSConvex`. If every point of `dom φ` lies in the interior of a closed, bounded, strongly convex
set `K` on which (S)+(M) hold for some split and `φ|_K` has small-step solvability, then `φ`
generates an `EVI_λ` flow on `closure (dom φ)`, and every `EVI_λ` solution starting in
`closure (dom φ)` is a trajectory of it. -/
theorem t_main [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hpatch : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧ StronglyConvexSet K ∧
      (∃ D : ℝ, ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ D) ∧
      (∃ (A : X → X → X → ℝ) (r₀ C Λ : ℝ) (ω : ℝ → ℝ), SplitComparison K A r₀ C Λ ω) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom (restrictTop φ K),
        ∃ z : X, IsMMStep (restrictTop φ K) τ y z) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  apply p_local hbot hlsc hdom hw
  intro x hx
  obtain ⟨K, hKc, hxK, hKs, ⟨D, hD⟩, ⟨A, r₀, C, Λ, ω, hs⟩, hsolv⟩ := hpatch x hx
  refine ⟨K, hKc, hxK, ?_⟩
  have hdomK : dom (restrictTop φ K) ⊆ K := by
    rw [dom_restrictTop]; exact inter_subset_right
  obtain ⟨S, hS, -⟩ := t_patch (neverBot_restrictTop hbot K)
    (lowerSemicontinuous_restrictTop hlsc hKc) (msConvex_restrictTop hw hKs) hdomK hD hs hsolv
  intro y hy
  have hy' : y ∈ closure (dom (restrictTop φ K)) := by
    rw [dom_restrictTop]; exact subset_closure hy
  exact ⟨fun t => S t y, hS.solution y hy', hS.startsAt y hy'⟩

end CurvatureSign
