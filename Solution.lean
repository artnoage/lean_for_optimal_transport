module

public import CurvatureSign.Metric.GenerationConclusions
public import CurvatureSign.GraphCones.ArclengthSplit
public import CurvatureSign.Rates.GirthFirstOrder
public import CurvatureSign.Complexes.SimplicialGeneration
public import CurvatureSign.HK.ShortBaseGeneration
public import CurvatureSign.Normed.AffineEVI
public import CurvatureSign.Normed.NoSpatialSplit
public import CurvatureSign.Transport.HyperbolicWasserstein

@[expose] public section

/-!
# The theorems of `Challenge.lean`, proved from the library `CurvatureSign`

The definitions of the cone, of the Hellinger-Kantorovich distance and of a Euclidean complex are those of the library.
`Challenge.lean` repeats them.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal UpperHalfPlane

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

/-! ## From the statement file to the library -/

section Bridge

open EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {M X : Type*} [MetricSpace X] {D : M → M → ℝ} (e : M ≃ X) (hD : ∀ a b, D a b = dist (e a) (e b))
  {φ : M → EReal} {lam : ℝ}

include hD

theorem geodesic_iff {γ : ℝ → M} {x y : M} : Geodesic D γ x y ↔ IsGeodesicBetween (e ∘ γ) (e x) (e y) := by
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨fun s hs t ht ↦ ?_⟩, congrArg e h0, congrArg e h1⟩
    simp only [Function.comp_apply, ← hD]
    rw [h s hs t ht, h0, h1]
  · rintro ⟨h, h0, h1⟩
    have h0' : γ 0 = x := e.injective h0
    have h1' : γ 1 = y := e.injective h1
    refine ⟨h0', h1', fun s hs t ht ↦ ?_⟩
    have := h.dist_eq s hs t ht
    simp only [Function.comp_apply, ← hD] at this
    rw [this, h0', h1']

theorem admissible_iff {γ : ℝ → M} {x y : M} (hx : φ x < ⊤) (hy : φ y < ⊤) :
    Admissible D φ lam γ x y ↔
      IsGeodesicBetween (e ∘ γ) (e x) (e y) ∧ EndpointInequality (φ ∘ e.symm) lam (e ∘ γ) := by
  unfold Admissible
  rw [geodesic_iff e hD]
  refine and_congr_right fun h ↦ ?_
  have h0 : γ 0 = x := e.injective h.2.1
  have h1 : γ 1 = y := e.injective h.2.2
  simp only [EndpointInequality, mem_dom, Function.comp_apply, Equiv.symm_apply_apply, ← hD, h0, h1, hx, hy, forall_const]

theorem lib_energy (h : IsConvexEnergy D φ lam) : NeverBot (φ ∘ e.symm) ∧ (dom (φ ∘ e.symm)).Nonempty ∧
    LowerSemicontinuous (φ ∘ e.symm) ∧ MSConvex (φ ∘ e.symm) lam := by
  refine ⟨fun x ↦ h.neverBot _, ?_, fun x c hc ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h.proper
    exact ⟨e x, by simpa [mem_dom] using hx⟩
  · obtain ⟨r, hr, H⟩ := h.lsc (e.symm x) c hc
    refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy ↦ H _ ?_⟩
    rw [hD, e.apply_symm_apply, e.apply_symm_apply, dist_comm]
    exact hy
  · obtain ⟨γ, hγ⟩ := h.convex (e.symm x) (e.symm y) hx hy
    have := (admissible_iff e hD hx hy).1 hγ
    rw [e.apply_symm_apply, e.apply_symm_apply] at this
    exact ⟨e ∘ γ, this⟩

theorem mem_closure {x : M} : x ∈ domainClosure D φ ↔ e x ∈ closure (dom (φ ∘ e.symm)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hd⟩ := h r hr
    exact ⟨e y, by simpa [mem_dom] using hy, by rwa [← hD]⟩
  · intro h r hr
    obtain ⟨y, hy, hd⟩ := h r hr
    exact ⟨e.symm y, hy, by rwa [hD, e.apply_symm_apply]⟩

theorem isSolution_iff {u : ℝ → M} {x : M} :
    IsSolution D φ lam u x ↔ IsEVISolution (φ ∘ e.symm) lam (e ∘ u) ∧ StartsAt (e ∘ u) (e x) := by
  have hφ (r : ℝ) : (φ ∘ e.symm) ((e ∘ u) r) = φ (u r) := by simp
  have hc (t : ℝ) (I : Set ℝ) : Tendsto (fun s ↦ D (u s) (u t)) (𝓝[I] t) (𝓝 0) ↔ ContinuousWithinAt (e ∘ u) I t := by
    simp only [hD]
    exact tendsto_iff_dist_tendsto_zero.symm
  have hs : Tendsto (fun t ↦ D (u t) x) (𝓝[>] 0) (𝓝 0) ↔ StartsAt (e ∘ u) (e x) := by
    simp only [hD]
    exact tendsto_iff_dist_tendsto_zero.symm
  constructor
  · intro h
    refine ⟨⟨fun t ht ↦ ?_, fun t ht ↦ (hc t _).1 (h.continuous t ht), fun s t h0 hst ↦ ?_, fun w hw s t h0 hst ↦ ?_,
      subset_rfl⟩, hs.1 h.start⟩
    · rw [mem_dom, hφ]
      exact h.finite t ht
    · simp only [hφ]
      exact h.integrable s t h0 hst
    · have := h.evi (e.symm w) hw s t h0 hst
      simp only [hD, e.apply_symm_apply] at this
      simpa only [EVIInequality, Function.comp_apply, e.symm_apply_apply] using this
  · rintro ⟨h, h'⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ (hc t _).2 (h.continuousOn t ht), fun s t h0 hst ↦ ?_, fun w hw s t h0 hst ↦ ?_,
      hs.2 h'⟩
    · have := h.mem_dom t ht
      rwa [mem_dom, hφ] at this
    · have := h.intervalIntegrable s t h0 hst
      simpa only [hφ] using this
    · have := h.evi (e w) (by simpa [mem_dom] using hw) s t h0 hst
      simpa only [EVIInequality, hφ, Function.comp_apply, e.symm_apply_apply, ← hD] using this

theorem isStep_iff {τ ρ : ℝ} {a x : M} :
    IsStep D φ τ ρ a x ↔ CurvatureSign.IsRelaxedMMStep (φ ∘ e.symm) τ ρ (e a) (e x) := by
  constructor
  · intro h
    refine ⟨fun z ↦ ?_, ?_⟩
    · have := h.minimal (e.symm z)
      simpa only [mmFunctional, Function.comp_apply, e.symm_apply_apply, hD, e.apply_symm_apply] using this
    · have := h.descent
      simpa only [mmFunctional, Function.comp_apply, e.symm_apply_apply, hD] using this
  · intro h
    refine ⟨fun z ↦ ?_, ?_⟩
    · have := h.minimal (e z)
      simpa only [mmFunctional, Function.comp_apply, e.symm_apply_apply, ← hD] using this
    · have := h.descent
      simpa only [mmFunctional, Function.comp_apply, e.symm_apply_apply, ← hD] using this

theorem isStep_zero_iff {τ : ℝ} {a x : M} : IsStep D φ τ 0 a x ↔ IsMMStep (φ ∘ e.symm) τ (e a) (e x) :=
  (isStep_iff e hD).trans CurvatureSign.isRelaxedMMStep_zero_iff

theorem slope_le {x : M} (hx : φ x < ⊤) {L : ℝ} (h : SlopeAtMost D φ x L) :
    metricSlope (φ ∘ e.symm) (e x) ≤ (L : EReal) := by
  have hmem : e x ∈ dom (φ ∘ e.symm) := by simpa [mem_dom] using hx
  rw [metricSlope, ite_eq_left hmem]
  refine max_le (EReal.coe_nonneg.2 h.1) (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_)
  have hε : 0 < c - L := sub_pos.2 (EReal.coe_lt_coe_iff.1 hc)
  obtain ⟨r, hr, H⟩ := h.2 _ hε
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy hne ↦ ?_⟩)
  have hpos : 0 < dist (e x) y := dist_pos.2 (Ne.symm hne)
  have key := H (e.symm y) (by rwa [hD, e.apply_symm_apply, dist_comm])
  rw [hD, e.apply_symm_apply, add_sub_cancel] at key
  have hc0 : 0 ≤ c := h.1.trans (sub_pos.1 hε).le
  rw [slopeQuotient, ite_eq_right hpos.ne']
  refine (EReal.div_le_iff_le_mul (EReal.coe_pos.2 hpos) (EReal.coe_ne_top _)).2 (max_le ?_ ?_)
  · rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply, ← EReal.coe_mul, mul_comm (dist (e x) y)]
    exact EReal.sub_le_of_le_add' key
  · rw [← EReal.coe_mul]
    exact EReal.coe_nonneg.2 (mul_nonneg hpos.le hc0)

theorem hasExactSchemes {τ : ℝ} (h : ∀ x ∈ dom (φ ∘ e.symm), ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme (φ ∘ e.symm) τ U) :
    HasExactSchemes D φ τ := by
  intro x hx
  obtain ⟨U, h0, hU⟩ := h (e x) (by simpa [mem_dom] using hx)
  refine ⟨fun n ↦ e.symm (U n), by simp [h0], fun n ↦ (isStep_zero_iff e hD).2 ?_⟩
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact hU.step n

omit hD in
theorem exists_step_bound {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), p τ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → p τ := by
  obtain ⟨u, hu, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨u, hu, fun τ h0 h1 ↦ H ⟨h0, h1⟩⟩

theorem conclusions {S : ℝ → X → X} (h : CurvatureSign.MovementConclusions (φ ∘ e.symm) lam S) :
    IsFlow D φ lam (fun t x ↦ e.symm (S t (e x))) ∧ SchemesConverge D φ (fun t x ↦ e.symm (S t (e x))) := by
  obtain ⟨⟨hS, hu, hc, -⟩, hex, hconv, hrate⟩ := h
  have hdom {x : M} (hx : φ x < ⊤) : e x ∈ dom (φ ∘ e.symm) := by simpa [mem_dom] using hx
  have hcomp (x : M) : (e ∘ fun t ↦ e.symm (S t (e x))) = fun t ↦ S t (e x) := by ext; simp
  refine ⟨⟨fun t ht x hx ↦ ?_, fun x hx ↦ ?_, fun s t hs ht x hx ↦ ?_, fun x hx ↦ ?_, fun x hx u hux t ht ↦ ?_,
    fun x hx y hy t ht ↦ ?_⟩, ⟨?_, fun x hx ρ hρ T hT ε hε ↦ ?_, fun x hx hL ρ hρ T hT ↦ ?_⟩⟩
  · rw [mem_closure e hD] at hx ⊢
    rw [e.apply_symm_apply]
    exact hS.mapsTo t ht hx
  · rw [hS.map_zero _ ((mem_closure e hD).1 hx), e.symm_apply_apply]
  · rw [e.apply_symm_apply, hS.semigroup s t hs ht _ ((mem_closure e hD).1 hx)]
  · rw [isSolution_iff e hD, hcomp]
    exact ⟨hS.solution _ ((mem_closure e hD).1 hx), hS.startsAt _ ((mem_closure e hD).1 hx)⟩
  · have := (isSolution_iff e hD).1 hux
    rw [← hu _ ((mem_closure e hD).1 hx) _ this.1 this.2 t ht, Function.comp_apply, e.symm_apply_apply]
  · rw [hD, hD, e.apply_symm_apply, e.apply_symm_apply]
    exact hc _ ((mem_closure e hD).1 hx) _ ((mem_closure e hD).1 hy) t ht
  · obtain ⟨τ₀, h0, H⟩ := hex
    refine ⟨τ₀, h0, fun τ hτ hle ρ hρ x hx ↦ ?_⟩
    obtain ⟨U, hU0, hU⟩ := H τ hτ hle ρ hρ (e x) (hdom hx)
    refine ⟨fun n ↦ e.symm (U n), by simp [hU0], fun n ↦ (isStep_iff e hD).2 ?_⟩
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hU.step n
  · obtain ⟨τ₀, h0, H⟩ := exists_step_bound (hconv (e x) (hdom hx) ρ hρ T hT ε hε)
    refine ⟨τ₀, h0, fun τ hτ hle U N hU0 hU t ht hN ↦ ?_⟩
    rw [hD, e.apply_symm_apply]
    exact H τ hτ hle (e ∘ U) N (congrArg e hU0) (fun n hn ↦ (isStep_iff e hD).1 (hU n hn)) t ht hN
  · obtain ⟨L, hL⟩ := hL
    obtain ⟨C, hC, h1⟩ := hrate (e x) (hdom hx) ((slope_le e hD hx hL).trans_lt (EReal.coe_lt_top L)) ρ hρ T hT
    obtain ⟨τ₀, h0, H⟩ := exists_step_bound h1
    refine ⟨C, hC, τ₀, h0, fun τ hτ hle U N hU0 hU t ht hN ↦ ?_⟩
    rw [hD, e.apply_symm_apply]
    exact H τ hτ hle (e ∘ U) N (congrArg e hU0) (fun n hn ↦ (isStep_iff e hD).1 (hU n hn)) t ht hN

end Bridge

section SplitBridge

open EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

theorem splitOn {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {s : Set X} (hs : ∀ x ∈ s, φ x < ⊤)
    {back : X → X → ℝ → X} {A G : X → X → ℝ} {r L KA KG C : ℝ} (h : SpatialSplit dist φ lam s back A G r L KA KG C) :
    SpatialSplitOn s φ lam back A G r L KA KG C := by
  have hgeo {γ : ℝ → X} {x y : X} : Geodesic dist γ x y ↔ IsGeodesicBetween γ x y :=
    geodesic_iff (Equiv.refl X) fun _ _ ↦ rfl
  have hadm {γ : ℝ → X} {x y : X} (hx : x ∈ s) (hy : y ∈ s) (h1 : IsGeodesicBetween γ x y)
      (h2 : EndpointInequality φ lam γ) : Admissible dist φ lam γ x y :=
    (admissible_iff (Equiv.refl X) (fun _ _ ↦ rfl) (hs x hx) (hs y hy)).2 ⟨h1, h2⟩
  obtain ⟨hr, hL, hKA, hKG, hC⟩ := h.constants
  refine ⟨⟨hr, hL, hKA, hKG, h.sum, h.lipschitz, fun x hx a ha hd ↦ hgeo.1 (h.back_geodesic x hx a ha hd),
    fun x hx y hy w hw hd γ hγ hor ↦ ?_⟩, hC, fun a ha x hx b hb w hw hxa hxb ζ η hζ hζ' hη hη' ↦ ?_⟩
  · have := h.along x hx y hy w hw hd γ (hgeo.2 hγ) (hor.imp_right fun h2 ↦ hadm hx hy hγ h2)
    exact ⟨this.sum, this.lipschitz, this.semiconvex, this.semiconcave⟩
  · exact h.angle a ha x hx b hb w hw hxa hxb ζ η (hadm hx hb hζ hζ') (hadm hx hw hη hη')

end SplitBridge

section TransportBridge

open GradientFlows

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem borelOf_eq {X : Type*} [MetricSpace X] : borelOf (dist : X → X → ℝ) = borel X := by
  unfold borelOf borel
  congr 1
  ext s
  exact Metric.isOpen_iff.symm

theorem moment_iff (μ : Measure X) :
    (∃ o : X, ∫⁻ x, ENNReal.ofReal (dist x o ^ 2) ∂μ < ∞) ↔ HasFiniteMoment 2 μ := by
  simp only [HasFiniteMoment, Real.rpow_two]

/-- The two descriptions of the quadratic Wasserstein space. -/
def p2Equiv : P2 (dist : X → X → ℝ) ≃ Wasserstein X 2 where
  toFun μ := ⟨μ.law, (moment_iff _).1 μ.moment⟩
  invFun μ := ⟨μ.toProbabilityMeasure, (moment_iff _).2 μ.hasFiniteMoment⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem w2_eq [BorelSpace X] [TopologicalSpace.SeparableSpace X] [Fact (GradientFlows.RadonSpace X)] (μ ν : P2 (dist : X → X → ℝ)) :
    w2 dist μ ν = dist (p2Equiv μ) (p2Equiv ν) := by
  rw [Wasserstein.dist_eq, wasserstein, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, w2]
  congr 2
  rw [wassersteinPow, kantorovichCost, iInf_subtype]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ lintegral_congr fun p ↦ ?_
  rw [distPowCost, ENNReal.rpow_two, edist_dist, ENNReal.ofReal_pow dist_nonneg]

end TransportBridge

/-- The metric graphs of the statement file are those of the library. -/
def MetricGraph.toLibrary {Γ : Type*} [MetricSpace Γ] (G : MetricGraph Γ) : GraphCone.ArclengthGraph Γ where
  Edge := G.Edge
  finite := G.finite
  edge i := ⟨G.length i, G.length_pos i, G.arc i, G.injective i, G.arclength i⟩
  vertices := G.vertices
  vertices_finite := G.vertices_finite
  ends := G.ends
  cover := G.cover
  no_vertex := G.no_vertex
  disjoint := G.disjoint
  geodesic := ⟨fun x y ↦ (G.geodesic x y).imp fun _ hγ ↦ (geodesic_iff (Equiv.refl Γ) fun _ _ ↦ rfl).1 hγ⟩

/-- The intrinsic distance is the one of the library. -/
theorem pathDist_eq {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) : pathDist K = K.intrinsicDist := by
  funext x y
  have h (l : ℝ) : PolygonalPath K x y l ↔ K.FaceString x y l := by
    constructor
    · intro h
      induction h with
      | nil x => exact .nil x
      | cons s hx hy _ ih => exact .cons s hx hy ih
    · intro h
      induction h with
      | nil x => exact .nil x
      | cons s hx hy _ ih => exact .cons s hx hy ih
  simp only [pathDist, FiniteEuclideanComplex.intrinsicDist, h]

attribute [-instance] pointMeasurableSpace in
/-- Theorem 6.3 on the Wasserstein space, for the Borel sets in the form of the library. -/
theorem complex_transport_library {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) {φ : P2 K.intrinsicDist → EReal}
    {lam : ℝ} (hφ : IsConvexEnergy (w2 K.intrinsicDist) φ lam) :
    (∃ S : ℝ → P2 K.intrinsicDist → P2 K.intrinsicDist,
      IsFlow (w2 K.intrinsicDist) φ lam S ∧ SchemesConverge (w2 K.intrinsicDist) φ S) ∧
      ∀ τ : ℝ, 0 < τ → HasExactSchemes (w2 K.intrinsicDist) φ τ := by
  have hD (μ ν : P2 K.intrinsicDist) : w2 K.intrinsicDist μ ν = dist (p2Equiv μ) (p2Equiv ν) := w2_eq μ ν
  obtain ⟨h1, h2, h3, h4⟩ := lib_energy p2Equiv hD hφ
  obtain ⟨⟨S, hS⟩, hex⟩ := K.intrinsic_wasserstein_generation h1 h2 h3 h4
  exact ⟨⟨_, conclusions p2Equiv hD hS⟩, fun τ hτ ↦ hasExactSchemes p2Equiv hD fun x hx ↦ hex x hx τ hτ⟩

/-! ## The theorems -/

/-- **Theorem 2.1 (spatial split).** Let `X` be a complete geodesic space, and let `φ` be proper, lower semicontinuous and weakly
geodesically `λ`-convex. Suppose that each point of finite energy is interior to a bounded closed set `K` such that the points of finite
energy in `K` have a spatial split. Then `φ` has an `EVI_λ` flow on the closure of its domain, and the implicit Euler scheme converges to it. -/
theorem spatial_split {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : ∀ x y : X, ∃ γ : ℝ → X, Geodesic dist γ x y)
    {φ : X → EReal} {lam : ℝ} (hφ : IsConvexEnergy dist φ lam)
    (hsplit : ∀ p, φ p < ⊤ → ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧
      ∃ back A G r L KA KG C, SpatialSplit dist φ lam ({x | φ x < ⊤} ∩ K) back A G r L KA KG C) :
    ∃ S : ℝ → X → X, IsFlow dist φ lam S ∧ SchemesConverge dist φ S := by
  have hD : ∀ a b : X, dist a b = dist (Equiv.refl X a) (Equiv.refl X b) := fun _ _ ↦ rfl
  obtain ⟨h1, h2, h3, h4⟩ := lib_energy (Equiv.refl X) hD hφ
  have hgeo : Sec2.GeodesicSpace X := ⟨fun x y ↦ (hX x y).imp fun γ hγ ↦ (geodesic_iff (Equiv.refl X) hD).1 hγ⟩
  obtain ⟨S, hS⟩ := spatial_generation (φ := φ) (lam := lam) ⟨inferInstance, hgeo, h1, h2, h3, h4⟩ fun p hp ↦ by
    obtain ⟨K, hc, hb, hi, back, A, G, r, L, KA, KG, C, h⟩ := hsplit p hp
    exact ⟨K, hc, hb, hi, back, A, G, r, L, KA, KG, C, splitOn (fun x hx ↦ hx.1) h⟩
  exact ⟨_, conclusions (Equiv.refl X) hD hS⟩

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
  have hD : ∀ a b : PhysicalCone Γ, PhysicalCone.coneDist a b = dist (Equiv.refl _ a) (Equiv.refl _ b) := fun _ _ ↦ rfl
  obtain ⟨h1, h2, h3, h4⟩ := lib_energy (Equiv.refl _) hD hφ
  obtain ⟨S, hS⟩ := G.toLibrary.generation (φ := φ) h1 h2 h3 h4
  refine ⟨S, (conclusions (Equiv.refl _) hD hS).1, (conclusions (Equiv.refl _) hD hS).2, ?_⟩
  intro hg x hx L hL h hh hle
  obtain ⟨S', hS', hrate⟩ := G.toLibrary.t_firstorder (φ := φ) hg h1 h2 h3 h4
  have hmem : x ∈ closure (Sec2.dom φ) := subset_closure hx
  have heq (t : ℝ) (ht : 0 ≤ t) : S t x = S' t x := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hS.flow.1.map_zero x hmem, hS'.1.map_zero x hmem]
    · exact hS'.2.1 x hmem _ (hS.flow.1.solution x hmem) (hS.flow.1.startsAt x hmem) t ht
  have hsl : Sec2.metricSlope φ x ≤ (L : EReal) := slope_le (Equiv.refl _) hD hx hL
  have hfin : Sec2.metricSlope φ x < ⊤ := hsl.trans_lt (EReal.coe_lt_top L)
  have hslR : Sec5.slopeR φ x ≤ L := by
    rw [← EReal.coe_le_coe_iff, Sec5.coe_slopeR hfin]
    exact hsl
  have hstep {a b : PhysicalCone Γ} : IsStep PhysicalCone.coneDist φ h 0 a b ↔ Sec2.IsMMStep φ h a b :=
    isStep_zero_iff (Equiv.refl _) hD
  obtain ⟨⟨U, hU0, hU⟩, hall⟩ := hrate x hx hfin h hh hle
  refine ⟨⟨U, hU0, fun n ↦ hstep.2 (hU.step n)⟩, fun U hU0 hU ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hall U hU0 ⟨hU0.symm ▸ hx, fun n ↦ hstep.1 (hU n)⟩
  constructor
  · intro hl t ht
    rw [heq t ht]
    exact (ha hl t ht).trans (by gcongr)
  · intro hl T hT t ht
    rw [heq t ht.1]
    have hc : 0 ≤ firstOrderConstant (-lam) T := by
      have : 0 < -lam := neg_pos.2 hl
      unfold firstOrderConstant
      positivity
    exact (hb hl T hT t ht).trans (by change firstOrderConstant (-lam) T * _ * h ≤ _; gcongr)

/-- **Theorem 6.3 on the complex.** On a finite connected Euclidean complex of dimension at most two every energy of the paper has a
flow, the scheme converges to it, and exact schemes exist for every step size. -/
theorem complex_flow {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) {φ : K.Point → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy (pathDist K) φ lam) :
    (∃ S : ℝ → K.Point → K.Point, IsFlow (pathDist K) φ lam S ∧ SchemesConverge (pathDist K) φ S) ∧
      ∀ τ : ℝ, 0 < τ → HasExactSchemes (pathDist K) φ τ := by
  rw [pathDist_eq] at hφ ⊢
  have hD : ∀ a b : K.Point, K.intrinsicDist a b = dist (Equiv.refl _ a) (Equiv.refl _ b) := fun _ _ ↦ rfl
  obtain ⟨h1, h2, h3, h4⟩ := lib_energy (Equiv.refl _) hD hφ
  obtain ⟨⟨S, hS⟩, hex⟩ := K.intrinsic_generation (φ := φ) h1 h2 h3 h4
  exact ⟨⟨S, conclusions (Equiv.refl _) hD hS⟩, fun τ hτ ↦ hasExactSchemes (Equiv.refl _) hD fun x hx ↦ hex x hx τ hτ⟩

/-- **Theorem 6.3 on the Wasserstein space.** The same holds on the quadratic Wasserstein space over the complex. -/
theorem complex_transport_flow {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V) {φ : P2 (pathDist K) → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy (w2 (pathDist K)) φ lam) :
    (∃ S : ℝ → P2 (pathDist K) → P2 (pathDist K),
      IsFlow (w2 (pathDist K)) φ lam S ∧ SchemesConverge (w2 (pathDist K)) φ S) ∧
      ∀ τ : ℝ, 0 < τ → HasExactSchemes (w2 (pathDist K)) φ τ := by
  have key : ∀ (D : K.Point → K.Point → ℝ) (m : MeasurableSpace K.Point), D = K.intrinsicDist →
      m = FiniteEuclideanComplex.measurableRealization K →
      ∀ {φ : P2 D → EReal}, IsConvexEnergy (w2 D) φ lam →
      (∃ S : ℝ → P2 D → P2 D, IsFlow (w2 D) φ lam S ∧ SchemesConverge (w2 D) φ S) ∧
        ∀ τ : ℝ, 0 < τ → HasExactSchemes (w2 D) φ τ := by
    rintro D m rfl rfl φ hφ
    exact complex_transport_library K hφ
  exact key _ _ (pathDist_eq K) ((congrArg borelOf (pathDist_eq K)).trans borelOf_eq) hφ

/-- **Proposition 6.2, flow and schemes.** Let `Ω ⊆ ℝ^d` be compact, convex and nonempty, of diameter less than `π/2`. On the finite measures over `Ω`
with the Hellinger-Kantorovich distance, including the zero measure, every energy of the paper has a flow, the scheme converges to
it, and exact schemes exist for all small step sizes. -/
theorem hellinger_kantorovich {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hne : Ω.Nonempty) (hΩ : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hdiam : Metric.diam Ω < Real.pi / 2) {φ : HKMeasure Ω → EReal} {lam : ℝ}
    (hφ : IsConvexEnergy hkDistance φ lam) :
    (∃ S : ℝ → HKMeasure Ω → HKMeasure Ω, IsFlow hkDistance φ lam S ∧ SchemesConverge hkDistance φ S) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → HasExactSchemes hkDistance φ τ := by
  have := hΩ.isClosed
  have := hΩ.isClosed.completeSpace_coe
  have hD : ∀ a b : HKMeasure Ω, hkDistance a b = dist (Equiv.refl _ a) (Equiv.refl _ b) := fun _ _ ↦ rfl
  obtain ⟨h1, h2, h3, h4⟩ := lib_energy (Equiv.refl _) hD hφ
  obtain ⟨⟨S, hS⟩, τ₀, h0, hex⟩ := HK.short_base_generation (φ := φ) hne hΩ hconv hdiam h1 h2 h3 h4
  exact ⟨⟨S, conclusions (Equiv.refl _) hD hS⟩, τ₀, h0, fun τ hτ hle ↦
    hasExactSchemes (Equiv.refl _) hD fun x hx ↦ hex τ hτ hle x hx⟩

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
  have hD (μ ν : P2 (dist : ℍ → ℍ → ℝ)) : w2 dist μ ν = dist (p2Equiv μ) (p2Equiv ν) := w2_eq μ ν
  let ψ : GradientFlows.Wasserstein ℍ 2 → ℝ := fun μ ↦ φ (p2Equiv.symm μ)
  have hψ : Continuous ψ := by
    refine Metric.continuous_iff.2 fun μ ε hε ↦ ?_
    obtain ⟨r, hr, H⟩ := hcont (p2Equiv.symm μ) ε hε
    refine ⟨r, hr, fun ν hν ↦ H _ ?_⟩
    rw [hD, Equiv.apply_symm_apply, Equiv.apply_symm_apply, dist_comm]
    exact hν
  have hms : Sec5.MSConvex (fun μ ↦ (ψ μ : EReal)) lam := by
    intro μ _ ν _
    obtain ⟨γ, hγ⟩ := hconv (p2Equiv.symm μ) (p2Equiv.symm ν)
    have := (admissible_iff p2Equiv hD (EReal.coe_lt_top _) (EReal.coe_lt_top _)).1 hγ
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact ⟨p2Equiv ∘ γ, this⟩
  obtain ⟨hpair, -, hex, S, hS, hMM, -⟩ := Transport.hyperbolic_wasserstein hψ hms
  have hfull : closure (Sec2.dom fun μ ↦ (ψ μ : EReal)) = univ := by
    rw [show (Sec2.dom fun μ ↦ (ψ μ : EReal)) = univ from eq_univ_of_forall fun μ ↦ EReal.coe_lt_top _, closure_univ]
  have hbot : Sec2.NeverBot fun μ ↦ (ψ μ : EReal) := fun μ ↦ EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous fun μ ↦ (ψ μ : EReal) := (continuous_coe_real_ereal.comp hψ).lowerSemicontinuous
  have hstand : GenerationStanding (fun μ ↦ (ψ μ : EReal)) lam := by
    refine ⟨inferInstance, ⟨fun μ ν ↦ ?_⟩, hbot, ?_, hlsc, hms⟩
    · obtain ⟨γ, hγ, -⟩ := hms μ (EReal.coe_lt_top _) ν (EReal.coe_lt_top _)
      exact ⟨γ, hγ⟩
    · exact ⟨p2Equiv ⟨⟨Measure.dirac UpperHalfPlane.I, inferInstance⟩, UpperHalfPlane.I, by simp⟩, EReal.coe_lt_top _⟩
  have hgen : GeneratesEVI (fun μ ↦ (ψ μ : EReal)) lam S := by
    refine ⟨hfull.symm ▸ hS, fun x _ u hu hx t ht ↦ (hMM x).2 u hu hx ht, fun x _ y _ t ht ↦
      Sec2.evi_flow_contraction hS (mem_univ x) (mem_univ y) ht, fun x _ a b ha hab ↦
      evi_regular_positive hbot hlsc (hS.solution x (mem_univ x)) ha hab⟩
  refine ⟨fun μ ν κ π hπ t ht I hI hκ ↦ ?_, ⟨_, conclusions p2Equiv hD (movementConclusions_of_flow hstand hgen)⟩,
    fun τ hτ hlam ↦ hasExactSchemes p2Equiv hD fun μ _ ↦ ?_⟩
  · have hchord : p2Equiv κ = Transport.couplingChord (μ := p2Equiv μ) (ν := p2Equiv ν) Transport.hyperbolic_cat0 hπ ⟨t, ht⟩ := by
      apply GradientFlows.Wasserstein.ext'
      apply Subtype.ext
      change (κ.law : Measure ℍ) = (π : Measure (ℍ × ℍ)).map (Transport.couplingPoint ⟨t, ht⟩)
      rw [hκ]
      congr 1
      funext p
      have h := Transport.cat0_anchor_sq Transport.hyperbolic_cat0 (I p) (Transport.baseChord_between p.1 p.2) ht
      rw [dist_comm (I p) p.1, (hI p).1, (hI p).2] at h
      have h0 : dist (I p) (Transport.baseChord p.1 p.2 t) ^ 2 ≤ 0 := h.trans_eq (by ring)
      exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _)))
    have := hpair (p2Equiv μ) (p2Equiv ν) π hπ ⟨t, ht⟩
    rw [← hchord] at this
    exact this
  · obtain ⟨U, hU0, hU⟩ := hex μ (GradientFlows.Partition.uniform τ hτ) fun _ ↦ hlam
    exact ⟨U, hU0, EReal.coe_lt_top _, (GradientFlows.isDiscreteSolution_uniform_two hτ).1 hU⟩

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
  intro φ
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hhalf (y w : V) : 1 / 2 * dist y w ^ 2 = Normed.halfNormSq (y - w) := by
    rw [dist_eq_norm, Normed.halfNormSq]; ring
  have hobj (y : V) : 1 / 2 * ‖y‖ ^ 2 - l y = Normed.velocityObjective l y := by
    rw [Normed.velocityObjective]; ring
  have hD : ∀ a b : V, dist a b = dist (Equiv.refl V a) (Equiv.refl V b) := fun _ _ ↦ rfl
  refine ⟨Normed.affineVelocity l, fun y hy ↦ ?_, fun τ hτ a x ↦ ?_, ?_, fun h x w t ↦ ?_,
    fun hne x₀ R hR lam hlam back A G r L KA KG C h ↦ ?_⟩
  · rw [hobj, hobj]
    refine (Normed.affineVelocity_minimal l y).lt_of_ne fun heq ↦ hy ?_
    exact (Normed.existsUnique_affine_velocity l).unique (fun b ↦ heq ▸ Normed.affineVelocity_minimal l b)
      (Normed.affineVelocity_minimal l)
  · exact (isStep_zero_iff (Equiv.refl V) hD).trans (Normed.affine_resolvent l hτ a x)
  · rw [← Normed.affine_local_evi_iff_euclidean hdim l hl hsmooth]
    refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun lam ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall_congr' fun w ↦ ?_
    rw [show lam / 2 * dist (u t) w ^ 2 = lam * (1 / 2 * dist (u t) w ^ 2) by ring]
    simp only [hhalf]
    rfl
  · simp only [hhalf]
    exact Normed.affine_translation_evi_eq h l x w t
  · exact (Normed.affine_no_spatial_or_nearlyStraight_split hdim l hl hne hsmooth x₀ hR hlam back A G r L KA KG C).1
      (splitOn (fun _ _ ↦ EReal.coe_lt_top _) h)

end SquaredDistance
