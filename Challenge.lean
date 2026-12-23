module

public import Mathlib

@[expose] public section

/-!
# Splitting the squared distance

One strong notion of gradient flow of a `λ`-convex energy `φ` on a metric space is given by an evolution variational inequality (`EVI_λ`).
The implicit Euler scheme is known to converge to such a flow if the squared distance has a suitable curvature bound from one side. The theorems
below reach spaces whose curvature has no sign. The idea is to write the half squared distance to an observer `w` as a sum
`A_w + G_w`, where `A_w` is semiconvex and `G_w` is semiconcave along the edges of the scheme, with constants that do not depend on `w`.

* `spatial_split`: on a complete geodesic space, such a split with `A_w` and `G_w` Lipschitz, together with one inequality for angles, gives
  the flow and the convergence of the scheme.
* `graph_cone`: this applies to the cone over every finite connected metric graph. If the girth is larger than `π` and the initial slope is
  finite, the error of the exact scheme is of first order.
* `complex_flow`, `complex_transport_flow`: it applies to finite connected Euclidean complexes of dimension at most two, and to the
  quadratic Wasserstein space over them.
* `hellinger_kantorovich`: it applies to the Hellinger-Kantorovich space over a nonempty compact convex set of diameter less than `π/2`.
* `hyperbolic_transport`: finite continuous weakly displacement `λ`-convex energies over the hyperbolic plane are `λ`-convex along the
  interpolation of every coupling, with the cost of the coupling in the quadratic term, and have a flow.
* `affine_energy`: in a plane with a strictly convex norm that is differentiable away from zero and not Euclidean, every nonzero linear
  energy has a convergent scheme and no absolutely continuous `EVI` trajectory.

The paper is arXiv:2612.09936v2. Each theorem names its counterpart there.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal UpperHalfPlane

/-! ## Finite measures, the cone and the Hellinger-Kantorovich distance -/

namespace EVIPaper

/-- Finite measures on `X`. -/
structure HKMeasure (X : Type*) [MeasurableSpace X] where
  toFiniteMeasure : FiniteMeasure X

/-- The cone over `X`: the apex, or a point of `X` with a positive radius. -/
structure PhysicalCone (X : Type*) where
  raw : PUnit ⊕ (X × Set.Ioi (0 : ℝ))

namespace PhysicalCone

variable {X : Type*}

/-- The points of positive radius. -/
def positive (p : X × Set.Ioi (0 : ℝ)) : PhysicalCone X := ⟨Sum.inr p⟩

/-- The radius. It is zero at the apex. -/
def radius (p : PhysicalCone X) : ℝ := p.raw.elim (fun _ ↦ 0) (fun q ↦ q.2.1)

instance [MeasurableSpace X] : MeasurableSpace (PhysicalCone X) :=
  MeasurableSpace.comap raw inferInstance

/-- The squared cone distance `r² + s² - 2 r s cos (min (d x y) π)`. -/
noncomputable def costSq [Dist X] (p q : PhysicalCone X) : ℝ :=
  p.raw.elim (fun _ ↦ radius q ^ 2) (fun u ↦
    q.raw.elim (fun _ ↦ (u.2.1 : ℝ) ^ 2) (fun v ↦
      (u.2.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 -
        2 * u.2.1 * v.2.1 * Real.cos (min (dist u.1 v.1) Real.pi)))

/-- The squared cone distance as an extended nonnegative number. -/
noncomputable def cost [Dist X] (p q : PhysicalCone X) : ℝ≥0∞ :=
  ENNReal.ofReal (costSq p q)

/-- The cone distance. -/
noncomputable def coneDist [Dist X] (p q : PhysicalCone X) : ℝ := Real.sqrt (costSq p q)

end PhysicalCone

variable {X : Type*} [MeasurableSpace X]

/-- The homogeneous marginal: weight a measure on the cone by the squared radius and project it to `X`. -/
noncomputable def homogeneousMarginal (α : Measure (PhysicalCone X)) : Measure X :=
  ((α.comap PhysicalCone.positive).withDensity
    (fun p : X × Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (p.2.1 ^ 2))).map Prod.fst

/-- The two homogeneous marginals of a plan on pairs of cone points. -/
noncomputable def homogeneousMarginalAt (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Measure X :=
  homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map
    (fun p ↦ if i = 0 then p.1 else p.2))

/-- A plan between `μ` and `ν`: its homogeneous marginals are `μ` and `ν`. -/
def AdmissiblePlan (μ ν : HKMeasure X)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Prop :=
  homogeneousMarginalAt 0 α = (μ.toFiniteMeasure : Measure X) ∧
    homogeneousMarginalAt 1 α = (ν.toFiniteMeasure : Measure X)

/-- The cost of a plan. -/
noncomputable def conePlanCost [Dist X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : ℝ≥0∞ :=
  ∫⁻ p, PhysicalCone.cost p.1 p.2 ∂(α : Measure (PhysicalCone X × PhysicalCone X))

/-- The least cost of a plan between `μ` and `ν`. -/
noncomputable def hkCostInf [Dist X] (μ ν : HKMeasure X) : ℝ≥0∞ :=
  ⨅ α : {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α},
    conePlanCost α.1

/-- The Hellinger-Kantorovich distance. -/
noncomputable def hkDistance [Dist X] (μ ν : HKMeasure X) : ℝ :=
  Real.sqrt (hkCostInf μ ν).toReal

end EVIPaper

/-! ## Finite Euclidean complexes -/

namespace CurvatureSign

namespace EuclideanFace

variable {V : Type*} [Fintype V]

/-- The barycentric coordinates of the points of the face `s`. -/
def weights (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i ∉ s, x i = 0}

end EuclideanFace

/-- A finite connected simplicial complex of dimension at most two. Each face is a nondegenerate simplex in the Euclidean plane,
and two faces agree on the lengths of the edges that they share. -/
structure FiniteEuclideanComplex (V : Type*) [Fintype V] where
  complex : AbstractSimplicialComplex V
  card_le : ∀ s ∈ complex.faces, s.card ≤ 3
  connected : ∀ v w : V, Relation.ReflTransGen
    (fun i j ↦ ∃ s ∈ complex.faces, i ∈ s ∧ j ∈ s) v w
  position : {s : Finset V // s ∈ complex.faces} → V → EuclideanSpace ℝ (Fin 2)
  independent : ∀ s, AffineIndependent ℝ (fun i : s.val ↦ position s i)
  shared_lengths : ∀ s t, ∀ i ∈ s.val, i ∈ t.val → ∀ j ∈ s.val, j ∈ t.val →
    dist (position s i) (position s j) = dist (position t i) (position t j)

namespace FiniteEuclideanComplex

open EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- The faces. -/
abbrev Face := {s : Finset V // s ∈ K.complex.faces}

/-- The points of the complex, in barycentric coordinates. -/
structure Point where
  coord : V → ℝ
  supported : ∃ s : K.Face, coord ∈ weights s.val

end FiniteEuclideanComplex

end CurvatureSign

namespace SquaredDistance

open EVIPaper CurvatureSign

/-- The fact `2 ≤ 2`, which Mathlib needs to read the numeral `2`. It has no mathematical role: giving it a name makes Lean store the
definitions below in the same form in `Challenge.lean` and `Solution.lean`. -/
local instance (priority := high) two_atLeastTwo : Nat.AtLeastTwo 2 := ⟨le_rfl⟩

/-! ## The intrinsic distance of a finite Euclidean complex -/

section Complexes

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- The Euclidean distance of the points `x` and `y` of the face `s`. The point `x` lies at `∑ i, x i • p i` in the plane, where `p i`
is the position of the vertex `i` for this face. -/
noncomputable def faceDist (s : K.Face) (x y : K.Point) : ℝ :=
  dist (∑ i, x.coord i • K.position s i) (∑ i, y.coord i • K.position s i)

/-- There is a polygonal path of length `l` from `x` to `y`, with each segment in one face. -/
inductive PolygonalPath : K.Point → K.Point → ℝ → Prop where
  | nil (x : K.Point) : PolygonalPath x x 0
  | cons {x y z : K.Point} {l : ℝ} (s : K.Face) (hx : x.coord ∈ EuclideanFace.weights s.val)
      (hy : y.coord ∈ EuclideanFace.weights s.val) (tail : PolygonalPath y z l) :
      PolygonalPath x z (faceDist K s x y + l)

/-- The intrinsic distance: the infimum of the lengths of the polygonal paths. -/
noncomputable def pathDist (x y : K.Point) : ℝ := sInf {l | PolygonalPath K x y l}

end Complexes

/-! ## Convex energies, flows and schemes, for a distance `D` on a type `M` -/

section Flows

variable {M : Type*} (D : M → M → ℝ)

/-- `γ` is a geodesic of constant speed from `x` to `y`, parametrized by `[0,1]`. -/
def Geodesic (γ : ℝ → M) (x y : M) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D (γ s) (γ t) = |t - s| * D x y

/-- `γ` is an admissible geodesic from `x` to `y`: the energy satisfies the `λ`-convexity inequality (1.1) along it. It is used for
points `x`, `y` of finite energy. -/
def Admissible (φ : M → EReal) (lam : ℝ) (γ : ℝ → M) (x y : M) : Prop :=
  Geodesic D γ x y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    φ (γ t) ≤ (((1 - t) * (φ x).toReal + t * (φ y).toReal - lam / 2 * t * (1 - t) * D x y ^ 2 : ℝ) : EReal)

/-- The energies of the paper: `φ` has values in `(-∞,∞]`, is not identically `∞`, is lower semicontinuous, and is weakly geodesically
`λ`-convex, that is, any two points of finite energy are joined by an admissible geodesic. -/
structure IsConvexEnergy (φ : M → EReal) (lam : ℝ) : Prop where
  neverBot : ∀ x, φ x ≠ ⊥
  proper : ∃ x, φ x < ⊤
  lsc : ∀ x, ∀ c < φ x, ∃ r : ℝ, 0 < r ∧ ∀ y, D x y < r → c < φ y
  convex : ∀ x y, φ x < ⊤ → φ y < ⊤ → ∃ γ : ℝ → M, Admissible D φ lam γ x y

/-- The closure of the set of points of finite energy. -/
def domainClosure (φ : M → EReal) : Set M := {x | ∀ r : ℝ, 0 < r → ∃ y, φ y < ⊤ ∧ D x y < r}

/-- `u` is an `EVI_λ` solution that starts at `x`: at positive times it is continuous, has finite and locally integrable energy and
satisfies the integrated evolution variational inequality for every observer `w` of finite energy, and it converges to `x` as `t ↓ 0`. -/
structure IsSolution (φ : M → EReal) (lam : ℝ) (u : ℝ → M) (x : M) : Prop where
  finite : ∀ t : ℝ, 0 < t → φ (u t) < ⊤
  continuous : ∀ t : ℝ, 0 < t → Tendsto (fun s ↦ D (u s) (u t)) (𝓝[Ioi 0] t) (𝓝 0)
  integrable : ∀ s t : ℝ, 0 < s → s ≤ t → IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal) volume s t
  evi : ∀ w : M, φ w < ⊤ → ∀ s t : ℝ, 0 < s → s < t →
    1 / 2 * D (u t) w ^ 2 - 1 / 2 * D (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * D (u r) w ^ 2) ≤ (t - s) * (φ w).toReal
  start : Tendsto (fun t ↦ D (u t) x) (𝓝[>] 0) (𝓝 0)

/-- `S` is the `EVI_λ` flow of `φ` on the closure of its domain: a semigroup of solutions, each of them at positive times the only
solution with its initial point, and `S t` is Lipschitz with the constant `e^(-λt)`. -/
structure IsFlow (φ : M → EReal) (lam : ℝ) (S : ℝ → M → M) : Prop where
  mapsTo : ∀ t : ℝ, 0 ≤ t → MapsTo (S t) (domainClosure D φ) (domainClosure D φ)
  zero : ∀ x ∈ domainClosure D φ, S 0 x = x
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ domainClosure D φ, S (s + t) x = S s (S t x)
  solution : ∀ x ∈ domainClosure D φ, IsSolution D φ lam (fun t ↦ S t x) x
  unique : ∀ x ∈ domainClosure D φ, ∀ u, IsSolution D φ lam u x → ∀ t : ℝ, 0 < t → u t = S t x
  contraction : ∀ x ∈ domainClosure D φ, ∀ y ∈ domainClosure D φ, ∀ t : ℝ, 0 ≤ t →
    D (S t x) (S t y) ≤ Real.exp (-lam * t) * D x y

/-- `x` is a step of the implicit Euler scheme from `a`, with step size `τ` and relaxation `ρ`. For `ρ = 0` the step is exact: `x`
minimizes `z ↦ φ z + D(a,z)² / (2τ)`. For `ρ > 0` it is a minimizer up to the error `(ρ/2) D(a,x) D(x,z)`, and in addition
`φ x + D(a,x)² / (2τ) ≤ φ a`. For `ρ = 0` this second condition holds automatically. -/
structure IsStep (φ : M → EReal) (τ ρ : ℝ) (a x : M) : Prop where
  minimal : ∀ z, φ x + ((D a x ^ 2 / (2 * τ) : ℝ) : EReal) ≤
    φ z + ((D a z ^ 2 / (2 * τ) : ℝ) : EReal) + ((ρ / 2 * D a x * D x z : ℝ) : EReal)
  descent : φ x + ((D a x ^ 2 / (2 * τ) : ℝ) : EReal) ≤ φ a

/-- From every point of finite energy there is an infinite scheme of exact steps of size `τ`. -/
def HasExactSchemes (φ : M → EReal) (τ : ℝ) : Prop :=
  ∀ x, φ x < ⊤ → ∃ U : ℕ → M, U 0 = x ∧ ∀ n, IsStep D φ τ 0 (U n) (U (n + 1))

/-- The descending slope of `φ` at `x` is at most `L`. It is used at points of finite energy. -/
def SlopeAtMost (φ : M → EReal) (x : M) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y, D x y < r → φ x ≤ φ y + (((L + ε) * D x y : ℝ) : EReal)

/-- The scheme converges to the flow `S`. The initial point `x` has finite energy, and `N` steps of the scheme are given.
* `existence`: for small step sizes there are infinite schemes with any positive relaxation.
* `convergence`: as the step size tends to zero, all schemes with relaxation at most `ρ` converge uniformly on `[0,T]`.
* `rate`: if the slope at `x` is finite, the error is at most a constant times the square root of the step size. -/
structure SchemesConverge (φ : M → EReal) (S : ℝ → M → M) : Prop where
  existence : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ ρ : ℝ, 0 < ρ → ∀ x, φ x < ⊤ →
    ∃ U : ℕ → M, U 0 = x ∧ ∀ n, IsStep D φ τ ρ (U n) (U (n + 1))
  convergence : ∀ x, φ x < ⊤ → ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (U : ℕ → M) (N : ℕ), U 0 = x →
      (∀ n < N, IsStep D φ τ ρ (U n) (U (n + 1))) →
      ∀ t ∈ Icc (0 : ℝ) T, ⌈t / τ⌉₊ ≤ N → D (U ⌈t / τ⌉₊) (S t x) < ε
  rate : ∀ x, φ x < ⊤ → (∃ L, SlopeAtMost D φ x L) → ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (U : ℕ → M) (N : ℕ), U 0 = x →
      (∀ n < N, IsStep D φ τ ρ (U n) (U (n + 1))) →
      ∀ t ∈ Icc (0 : ℝ) T, ⌈t / τ⌉₊ ≤ N → D (U ⌈t / τ⌉₊) (S t x) ≤ C * Real.sqrt τ

/-! ## The spatial split -/

/-- The upper-angle pairing `P(ξ,η)` of two curves with the same initial point. For geodesics in a Euclidean space it is the inner
product of the initial velocities. -/
noncomputable def pairing (ξ η : ℝ → M) : ℝ :=
  liminf (fun p : ℝ × ℝ ↦ (D (ξ 0) (ξ p.1) ^ 2 + D (η 0) (η p.2) ^ 2 - D (ξ p.1) (η p.2) ^ 2) / (2 * p.1 * p.2))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))

/-- The turn `Δ(ξ,ζ)`. For geodesics in a Euclidean space it is the length of the sum of the initial velocities. It is zero if `ξ` and `ζ` point in
opposite directions and have the same length. -/
noncomputable def turn (ξ ζ : ℝ → M) : ℝ :=
  Real.sqrt (D (ξ 0) (ξ 1) ^ 2 + D (ζ 0) (ζ 1) ^ 2 + 2 * pairing D ξ ζ)

/-- The right derivative of `A` along the curve `γ` at its initial point. It exists for the functions and curves of `SplitAlong`. -/
noncomputable def startDeriv (A : M → ℝ) (γ : ℝ → M) : ℝ := derivWithin (fun t ↦ A (γ t)) (Ioi 0) 0

/-- Along `γ` the half squared distance to `w` is `A + G`. Both functions are Lipschitz with the constant `L`, `A` is
`KA`-semiconvex, and `G` is `KG`-semiconcave. -/
structure SplitAlong (w : M) (A G : M → ℝ) (L KA KG : ℝ) (γ : ℝ → M) : Prop where
  sum : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 * D (γ t) w ^ 2 = A (γ t) + G (γ t)
  lipschitz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |A (γ s) - A (γ t)| ≤ L * D (γ s) (γ t) ∧ |G (γ s) - G (γ t)| ≤ L * D (γ s) (γ t)
  semiconvex : ConvexOn ℝ (Icc 0 1) (fun t ↦ A (γ t) + KA / 2 * D (γ 0) (γ 1) ^ 2 * t ^ 2)
  semiconcave : ConcaveOn ℝ (Icc 0 1) (fun t ↦ G (γ t) - KG / 2 * D (γ 0) (γ 1) ^ 2 * t ^ 2)

/-- The hypotheses (H) and (*) of Theorem 2.1 on a set `s`. For each observer `w` there are functions `A w` and `G w` that split the half
squared distance to `w`, with constants that do not depend on `w`. The edges have length at most `r`. `back x a` is the one geodesic chosen
from `x` back to `a`. The forward arm `ζ` and the observer arm `η` are arbitrary admissible geodesics. The field `angle` is the angle inequality
`P(back,η) + P(ζ,η) + A_w'(back) + A_w'(ζ) ≥ -C Δ(back,ζ)`, with the initial derivatives of `A w` along the two arms. -/
structure SpatialSplit (φ : M → EReal) (lam : ℝ) (s : Set M) (back : M → M → ℝ → M) (A G : M → M → ℝ)
    (r L KA KG C : ℝ) : Prop where
  constants : 0 < r ∧ 0 ≤ L ∧ 0 ≤ KA ∧ 0 ≤ KG ∧ 0 ≤ C
  back_geodesic : ∀ x ∈ s, ∀ a ∈ s, D x a ≤ r → Geodesic D (back x a) x a
  sum : ∀ w ∈ s, ∀ x ∈ s, 1 / 2 * D x w ^ 2 = A w x + G w x
  lipschitz : ∀ w ∈ s, ∀ x ∈ s, ∀ y ∈ s, |A w y - A w x| ≤ L * D x y ∧ |G w y - G w x| ≤ L * D x y
  along : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, D x y ≤ r → ∀ γ : ℝ → M, Geodesic D γ x y →
    (γ = back x y ∨ Admissible D φ lam γ x y) → SplitAlong D w (A w) (G w) L KA KG γ
  angle : ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, ∀ w ∈ s, D x a ≤ r → D x b ≤ r → ∀ ζ η : ℝ → M,
    Admissible D φ lam ζ x b → Admissible D φ lam η x w →
      -(C * turn D (back x a) ζ) ≤
        pairing D (back x a) η + pairing D ζ η + startDeriv (A w) (back x a) + startDeriv (A w) ζ

end Flows

/-! ## Metric graphs -/

/-- A finite connected metric graph: finitely many vertices, and finitely many edges of positive length, parametrized by arclength. An
edge may be a loop, and two vertices may be joined by several edges. The distance is the length of a shortest path. -/
structure MetricGraph (Γ : Type*) [MetricSpace Γ] where
  Edge : Type
  finite : Finite Edge
  vertices : Set Γ
  vertices_finite : vertices.Finite
  length : Edge → ℝ
  length_pos : ∀ i, 0 < length i
  arc : Edge → ℝ → Γ
  injective : ∀ i, InjOn (arc i) (Ioo 0 (length i))
  arclength : ∀ i, ∀ x ∈ Icc 0 (length i), ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    ∀ s ∈ Icc 0 (length i) ∩ U, ∀ t ∈ Icc 0 (length i) ∩ U, dist (arc i s) (arc i t) = |s - t|
  ends : ∀ i, arc i 0 ∈ vertices ∧ arc i (length i) ∈ vertices
  cover : ∀ z, z ∈ vertices ∨ ∃ i, z ∈ arc i '' Ioo 0 (length i)
  no_vertex : ∀ i, Disjoint vertices (arc i '' Ioo 0 (length i))
  disjoint : ∀ i j, i ≠ j → Disjoint (arc i '' Ioo 0 (length i)) (arc j '' Ioo 0 (length j))
  geodesic : ∀ x y : Γ, ∃ γ : ℝ → Γ, Geodesic dist γ x y

/-- The girth: the infimum of the lengths of the simple closed curves, parametrized by `[0,2]`. It is `∞` for a tree. -/
noncomputable def girth (Γ : Type*) [MetricSpace Γ] : ℝ≥0∞ :=
  ⨅ c : {p : ℝ → Γ // ContinuousOn p (Icc 0 2) ∧ p 0 = p 2 ∧ InjOn p (Ico 0 2)}, eVariationOn c.1 (Icc 0 2)

/-- The constant of Theorem 5.1 for `λ = -ℓ < 0`. It depends only on `ℓ` and on the final time `T`. -/
noncomputable def firstOrderConstant (ell T : ℝ) : ℝ :=
  Real.exp (2 * ell * (T + 2)) * max (80000 * ell * (T + 1))
    (1651 * ∑ q ∈ Finset.range ⌈T / (1 / (20000 * ell))⌉₊, (384 : ℝ) ^ q)

/-! ## The quadratic Wasserstein space -/

section Transport

variable {M : Type*}

/-- The Borel sets for the distance `D`. -/
@[reducible] def borelOf (D : M → M → ℝ) : MeasurableSpace M :=
  MeasurableSpace.generateFrom {s | ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ y, D y x < r → y ∈ s}

variable [MeasurableSpace M]

/-- The probability measures with finite second moment for the distance `D`. -/
structure P2 (D : M → M → ℝ) where
  law : ProbabilityMeasure M
  moment : ∃ o : M, ∫⁻ x, ENNReal.ofReal (D x o ^ 2) ∂(law : Measure M) < ∞

/-- `π` is a coupling of `μ` and `ν`. -/
def IsCoupling (π : ProbabilityMeasure (M × M)) (μ ν : ProbabilityMeasure M) : Prop :=
  (π : Measure (M × M)).map Prod.fst = μ ∧ (π : Measure (M × M)).map Prod.snd = ν

/-- The quadratic Wasserstein distance. -/
noncomputable def w2 (D : M → M → ℝ) (μ ν : P2 D) : ℝ :=
  Real.sqrt (⨅ π : {π : ProbabilityMeasure (M × M) // IsCoupling π μ.law ν.law},
    ∫⁻ p, ENNReal.ofReal (D p.1 p.2 ^ 2) ∂(π.1 : Measure (M × M))).toReal

end Transport

/-- The Borel sets of a finite Euclidean complex. -/
noncomputable instance pointMeasurableSpace {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) : MeasurableSpace K.Point :=
  borelOf (pathDist K)

/-- The upper right derivative `D⁺f(t)`, which may be infinite. -/
noncomputable def upperRightDeriv (f : ℝ → ℝ) (t : ℝ) : EReal :=
  limsup (fun h : ℝ ↦ (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[>] 0)

/-! ## The theorems -/

/-- **Theorem 2.1 (spatial split).** Let `X` be a complete geodesic space, and let `φ` be proper, lower semicontinuous and weakly
geodesically `λ`-convex. Suppose that each point of finite energy is interior to a bounded closed set `K` such that the points of finite
energy in `K` have a spatial split. Then `φ` has an `EVI_λ` flow on the closure of its domain, and the implicit Euler scheme converges to it. -/
theorem spatial_split {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : ∀ x y : X, ∃ γ : ℝ → X, Geodesic dist γ x y)
    {φ : X → EReal} {lam : ℝ} (hφ : IsConvexEnergy dist φ lam)
    (hsplit : ∀ p, φ p < ⊤ → ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧
      ∃ back A G r L KA KG C, SpatialSplit dist φ lam ({x | φ x < ⊤} ∩ K) back A G r L KA KG C) :
    ∃ S : ℝ → X → X, IsFlow dist φ lam S ∧ SchemesConverge dist φ S := by
  sorry

/-- **Theorem 5.1, and the flow given by the split of Theorem 4.1.** On the cone over a finite connected metric graph every energy of the
paper has a flow, and the scheme converges to it. If the girth is larger than `π` and the slope of `φ` at the initial point is at most
`L < ∞`, the exact schemes exist for the step sizes `h` below and have an error of first order: at most `317 L h` for all times if `λ ≥ 0`,
and at most `C(-λ,T) L h` on `[0,T]` if `λ < 0` and `h ≤ min (1/2) (1/(-4λ))`. The constants do not depend on the graph or on the choice of
the minimizers. -/
theorem graph_cone {Γ : Type*} [MetricSpace Γ] (G : MetricGraph Γ) {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy PhysicalCone.coneDist φ lam) :
    ∃ S : ℝ → PhysicalCone Γ → PhysicalCone Γ,
      IsFlow PhysicalCone.coneDist φ lam S ∧ SchemesConverge PhysicalCone.coneDist φ S ∧
      (ENNReal.ofReal Real.pi < girth Γ → ∀ x, φ x < ⊤ → ∀ L, SlopeAtMost PhysicalCone.coneDist φ x L →
        ∀ h : ℝ, 0 < h → (0 ≤ lam ∨ h ≤ min (1 / 2) (1 / (4 * -lam))) →
          (∃ U : ℕ → PhysicalCone Γ, U 0 = x ∧ ∀ n, IsStep PhysicalCone.coneDist φ h 0 (U n) (U (n + 1))) ∧
          ∀ U : ℕ → PhysicalCone Γ, U 0 = x → (∀ n, IsStep PhysicalCone.coneDist φ h 0 (U n) (U (n + 1))) →
            (0 ≤ lam → ∀ t : ℝ, 0 ≤ t → PhysicalCone.coneDist (U ⌈t / h⌉₊) (S t x) ≤ 317 * L * h) ∧
            (lam < 0 → ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T,
              PhysicalCone.coneDist (U ⌈t / h⌉₊) (S t x) ≤ firstOrderConstant (-lam) T * L * h)) := by
  sorry

/-- **Theorem 6.3 on the complex.** On a finite connected Euclidean complex of dimension at most two every energy of the paper has a
flow, the scheme converges to it, and exact schemes exist for every step size. -/
theorem complex_flow {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) {φ : K.Point → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy (pathDist K) φ lam) :
    (∃ S : ℝ → K.Point → K.Point, IsFlow (pathDist K) φ lam S ∧ SchemesConverge (pathDist K) φ S) ∧
      ∀ τ : ℝ, 0 < τ → HasExactSchemes (pathDist K) φ τ := by
  sorry

/-- **Theorem 6.3 on the Wasserstein space.** The same holds on the quadratic Wasserstein space over the complex. -/
theorem complex_transport_flow {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) {φ : P2 (pathDist K) → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy (w2 (pathDist K)) φ lam) :
    (∃ S : ℝ → P2 (pathDist K) → P2 (pathDist K),
      IsFlow (w2 (pathDist K)) φ lam S ∧ SchemesConverge (w2 (pathDist K)) φ S) ∧
      ∀ τ : ℝ, 0 < τ → HasExactSchemes (w2 (pathDist K)) φ τ := by
  sorry

/-- **Proposition 6.2, flow and schemes.** Let `Ω ⊆ ℝ^d` be compact, convex and nonempty, of diameter less than `π/2`. On the finite measures over `Ω`
with the Hellinger-Kantorovich distance, including the zero measure, every energy of the paper has a flow, the scheme converges to
it, and exact schemes exist for all small step sizes. -/
theorem hellinger_kantorovich {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hΩ : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hdiam : Metric.diam Ω < Real.pi / 2) {φ : HKMeasure Ω → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy hkDistance φ lam) :
    (∃ S : ℝ → HKMeasure Ω → HKMeasure Ω, IsFlow hkDistance φ lam S ∧ SchemesConverge hkDistance φ S) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → HasExactSchemes hkDistance φ τ := by
  sorry

/-- **Theorem 8.5.** Let `φ` be a finite, continuous and weakly displacement `λ`-convex energy on the quadratic Wasserstein space over the
hyperbolic plane `ℍ` of curvature `-1`. Then
* `φ` satisfies the `λ`-convexity inequality along the interpolation of every coupling `π`, optimal or not, with the cost `∫ d(p.1,p.2)² dπ`
  of the coupling in place of `W₂(μ,ν)²`. Here `I p` is the point at the
  fraction `t` of the segment from `p.1` to `p.2`, and `κ` is the image of `π` under `I`;
* `φ` has an `EVI_λ` flow from every initial measure, the scheme converges to it, and exact schemes exist if `1 + λτ > 0`. -/
theorem hyperbolic_transport {φ : P2 (dist : ℍ → ℍ → ℝ) → ℝ} {lam : ℝ}
    (hcont : ∀ μ, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ ν, w2 dist μ ν < r → |φ ν - φ μ| < ε)
    (hconv : ∀ μ ν, ∃ γ : ℝ → P2 (dist : ℍ → ℍ → ℝ), Admissible (w2 dist) (fun μ ↦ (φ μ : EReal)) lam γ μ ν) :
    (∀ (μ ν κ : P2 (dist : ℍ → ℍ → ℝ)) (π : ProbabilityMeasure (ℍ × ℍ)), IsCoupling π μ.law ν.law → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ I : ℍ × ℍ → ℍ, (∀ p, dist p.1 (I p) = t * dist p.1 p.2 ∧ dist (I p) p.2 = (1 - t) * dist p.1 p.2) →
        (κ.law : Measure ℍ) = (π : Measure (ℍ × ℍ)).map I →
          φ κ ≤ (1 - t) * φ μ + t * φ ν - lam / 2 * t * (1 - t) * ∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (ℍ × ℍ))) ∧
      (∃ S : ℝ → P2 (dist : ℍ → ℍ → ℝ) → P2 (dist : ℍ → ℍ → ℝ),
        IsFlow (w2 dist) (fun μ ↦ (φ μ : EReal)) lam S ∧ SchemesConverge (w2 dist) (fun μ ↦ (φ μ : EReal)) S) ∧
      ∀ τ : ℝ, 0 < τ → 0 < 1 + lam * τ → HasExactSchemes (w2 dist) (fun μ ↦ (φ μ : EReal)) τ := by
  sorry

/-- **Proposition 8.9 (a single affine energy).** Let `V` be a real plane with a strictly convex norm that is differentiable away from zero, let
`l ≠ 0` be a covector, and let `φ = -l`. Let `v` be the unique minimizer of `‖y‖²/2 - l y`. Then
* the exact step of size `τ` from `a` is `a + τ v`, so the scheme converges to the translations `x ↦ x + t v`;
* on some time interval there is an absolutely continuous curve that satisfies the pointwise `EVI_λ` for some `λ`, if and only if the norm
  is Euclidean;
* if the norm is Euclidean, the translations satisfy the `EVI_0` with equality;
* if it is not Euclidean, there is no spatial split, angle inequality included, with `λ ≤ 0` on any ball. -/
theorem affine_energy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) (hsmooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0) :
    let φ : V → EReal := fun x ↦ ((-l x : ℝ) : EReal)
    ∃ v : V, (∀ y, y ≠ v → 1 / 2 * ‖v‖ ^ 2 - l v < 1 / 2 * ‖y‖ ^ 2 - l y) ∧
      (∀ τ : ℝ, 0 < τ → ∀ a x, IsStep dist φ τ 0 a x ↔ x = a + τ • v) ∧
      ((∃ (a b lam : ℝ) (u : ℝ → V), a < b ∧ AbsolutelyContinuousOnInterval u a b ∧ ∀ t ∈ Ioo a b, ∀ w : V,
        upperRightDeriv (fun s ↦ 1 / 2 * dist (u s) w ^ 2) t + ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) ≤
          ((l (u t) - l w : ℝ) : EReal)) ↔ InnerProductSpaceable V) ∧
      (InnerProductSpaceable V → ∀ (x w : V) (t : ℝ),
        upperRightDeriv (fun s ↦ 1 / 2 * dist (x + s • v) w ^ 2) t = ((l (x + t • v) - l w : ℝ) : EReal)) ∧
      (¬ InnerProductSpaceable V → ∀ (x₀ : V) (R : ℝ), 0 < R → ∀ lam : ℝ, lam ≤ 0 → ∀ back A G r L KA KG C,
        ¬ SpatialSplit dist φ lam (Metric.ball x₀ R) back A G r L KA KG C) := by
  sorry

end SquaredDistance
