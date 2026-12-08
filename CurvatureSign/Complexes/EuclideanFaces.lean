module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Barycentric faces of a finite piecewise Euclidean two-complex

The vertex labels are global. Each simplex has its own Euclidean realization.
Only the lengths of shared edges have to agree.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set
open scoped NNReal

namespace EuclideanFace

variable {V : Type*} [Fintype V]

/-- Points supported on a simplex, expressed in the global barycentric coordinates. -/
def weights (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i ∉ s, x i = 0}

theorem isCompact_weights (s : Finset V) : IsCompact (weights s) := by
  classical
  have closed : IsClosed (weights s) := by
    change IsClosed ({x : V → ℝ | ∀ i, 0 ≤ x i} ∩
      ({x : V → ℝ | ∑ i, x i = 1} ∩ {x : V → ℝ | ∀ i ∉ s, x i = 0}))
    simp only [ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i) continuous_const))
  apply (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).of_isClosed_subset closed
  intro x hx
  exact ⟨hx.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2.1⟩

theorem convex_weights (s : Finset V) : Convex ℝ (weights s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro i hi
    simp [hx.2.2 i hi,hy.2.2 i hi]

theorem weights_inter [DecidableEq V] (s t : Finset V) : weights (s ∩ t) = weights s ∩ weights t := by
  ext x
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1,fun i hi ↦ h.2.2 i (fun hh ↦ hi (Finset.mem_inter.mp hh).1)⟩,
      ⟨h.1,h.2.1,fun i hi ↦ h.2.2 i (fun hh ↦ hi (Finset.mem_inter.mp hh).2)⟩⟩
  · rintro ⟨hs,ht⟩
    refine ⟨hs.1,hs.2.1,fun i hi ↦ ?_⟩
    by_cases h : i ∈ s
    · exact ht.2.2 i (fun h' ↦ hi (Finset.mem_inter.mpr ⟨h,h'⟩))
    · exact hs.2.2 i h

open Classical in
noncomputable def vertexWeights (i : V) : V → ℝ := Pi.single i 1

theorem vertexWeights_mem {s : Finset V} {i : V} (hi : i ∈ s) : vertexWeights i ∈ weights s := by
  classical
  refine ⟨fun j ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · by_cases h : j = i <;> simp [vertexWeights,h]
  · simp [vertexWeights]
  · simp [vertexWeights, Pi.single_eq_of_ne (show j ≠ i from fun h ↦ hj (h ▸ hi))]

/-- Each face may use a different placement of its vertices in the Euclidean plane. -/
noncomputable def evaluate (p : V → EuclideanSpace ℝ (Fin 2)) :
    (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := ∑ i, x i • p i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

private theorem sum_on_face {s : Finset V} {w : V → ℝ} (h : ∀ i ∉ s, w i = 0) :
    ∑ i ∈ s, w i = ∑ i, w i :=
  Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ h i hi)

private theorem sum_smul_on_face {s : Finset V} {w : V → ℝ} (h : ∀ i ∉ s, w i = 0)
    (p : V → EuclideanSpace ℝ (Fin 2)) : ∑ i ∈ s, w i • p i = evaluate p w :=
  Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by rw [h i hi,zero_smul])

@[simp] theorem evaluate_vertexWeights (p : V → EuclideanSpace ℝ (Fin 2)) (i : V) :
    evaluate p (vertexWeights i) = p i := by
  classical
  change (∑ j, vertexWeights i j • p j) = p i
  rw [Finset.sum_eq_single i]
  · simp [vertexWeights]
  · intro j _ hji
    simp [vertexWeights,Pi.single_eq_of_ne hji]
  · simp

/-- Evaluating the weights gives exactly the planar simplex spanned by the vertices. -/
theorem evaluate_image_weights (p : V → EuclideanSpace ℝ (Fin 2)) (s : Finset V) :
    evaluate p '' weights s = convexHull ℝ (p '' (s : Set V)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← sum_smul_on_face hx.2.2 p]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hx.1 i) ((sum_on_face hx.2.2).trans hx.2.1)
      (fun i hi ↦ subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
  · apply convexHull_min _ ((convex_weights s).linear_image (evaluate p))
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨vertexWeights i,vertexWeights_mem hi,evaluate_vertexWeights p i⟩

/-- Tangent vectors to the affine span of the simplex. -/
def directions (s : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {u | ∑ i, u i = 0 ∧ ∀ i ∉ s, u i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨?_,fun i hi ↦ by simp [hx.2 i hi,hy.2 i hi]⟩
    simp [Finset.sum_add_distrib,hx.1,hy.1]
  smul_mem' := by
    intro a x hx
    refine ⟨?_,fun i hi ↦ by simp [hx.2 i hi]⟩
    simp [← Finset.mul_sum,hx.1]

/-- Differences of points of a face lie in the vector space of its affine span. -/
theorem sub_mem_directions {s : Finset V} {x y : V → ℝ}
    (hx : x ∈ weights s) (hy : y ∈ weights s) : x-y ∈ directions s := by
  refine ⟨?_,fun i hi ↦ by simp [hx.2.2 i hi,hy.2.2 i hi]⟩
  simp [Finset.sum_sub_distrib,hx.2.1,hy.2.1]

private theorem direction_injective {s : Finset V} (p : V → EuclideanSpace ℝ (Fin 2))
    (hind : AffineIndependent ℝ (fun i : s ↦ p i)) :
    Function.Injective ((evaluate p).comp (directions s).subtype) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have hs : ∑ i ∈ s, u.val i = 0 := (sum_on_face u.property.2).trans u.property.1
  have hp : ∑ i ∈ s, u.val i • p i = 0 := (sum_smul_on_face u.property.2 p).trans hu
  have hs' : ∑ i : s, u.val i = 0 := by simpa only [Finset.univ_eq_attach,Finset.sum_attach] using! hs
  have hp' : ∑ i : s, u.val i • p i = 0 :=
    (Finset.sum_attach s (fun i ↦ u.val i • p i)).trans hp
  have H := hind.eq_zero_of_sum_eq_zero (s := Finset.univ) hs' hp'
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s
  · exact H ⟨i,hi⟩ (Finset.mem_univ _)
  · exact u.property.2 i hi

/-- The inverse of the Euclidean placement bounds every barycentric direction
in the affine span of the simplex. -/
theorem direction_norm_bound (s : Finset V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hind : AffineIndependent ℝ (fun i : s ↦ p i)) :
    ∃ C : ℝ≥0, ∀ u ∈ directions s, ‖u‖ ≤ (C:ℝ)*‖evaluate p u‖ := by
  let A := (evaluate p).comp (directions s).subtype
  obtain ⟨C,_,hC⟩ := A.injective_iff_antilipschitz.mp (direction_injective p hind)
  exact ⟨C, fun u hu ↦ ZeroHomClass.bound_of_antilipschitz A hC (⟨u,hu⟩ : directions s)⟩

/-- Nondegeneracy of the actual Euclidean simplex gives a lower bound for
its distances in terms of barycentric distances. -/
theorem coordinate_bound (s : Finset V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hind : AffineIndependent ℝ (fun i : s ↦ p i)) :
    ∃ C : ℝ≥0, ∀ x ∈ weights s, ∀ y ∈ weights s,
      dist x y ≤ (C:ℝ)*dist (evaluate p x) (evaluate p y) := by
  obtain ⟨C,hC⟩ := direction_norm_bound s p hind
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  simpa only [map_sub,dist_eq_norm] using hC (x-y) (sub_mem_directions hx hy)

theorem evaluate_injOn_weights (s : Finset V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hind : AffineIndependent ℝ (fun i : s ↦ p i)) : InjOn (evaluate p) (weights s) := by
  obtain ⟨C,hC⟩ := coordinate_bound s p hind
  intro x hx y hy he
  apply dist_le_zero.mp
  simpa only [he,dist_self,mul_zero] using hC x hx y hy

/-- Shared edge lengths determine distances of all shared barycentric points.
The statement also covers shared vertices and zero-length displacements. -/
theorem distance_compatible {s : Finset V} (p q : V → EuclideanSpace ℝ (Fin 2))
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) = dist (q i) (q j))
    {x y : V → ℝ} (hx : x ∈ weights s) (hy : y ∈ weights s) :
    dist (evaluate p x) (evaluate p y) = dist (evaluate q x) (evaluate q y) := by
  have sumX := (sum_on_face hx.2.2).trans hx.2.1
  have sumY := (sum_on_face hy.2.2).trans hy.2.1
  have formula (v : V → EuclideanSpace ℝ (Fin 2)) :=
    EuclideanGeometry.dist_affineCombination v sumX sumY
  have left := formula p
  have right := formula q
  have coords (v : V → EuclideanSpace ℝ (Fin 2)) {w : V → ℝ} (hw : w ∈ weights s) :
      s.affineCombination ℝ v w = evaluate v w := by
    rw [s.affineCombination_eq_linear_combination v w ((sum_on_face hw.2.2).trans hw.2.1)]
    exact sum_smul_on_face hw.2.2 v
  rw [coords p hx,coords p hy] at left
  rw [coords q hx,coords q hy] at right
  have eqsum : (∑ i ∈ s, ∑ j ∈ s, (x-y) i*(x-y) j*(dist (p i) (p j)*dist (p i) (p j))) =
      ∑ i ∈ s, ∑ j ∈ s, (x-y) i*(x-y) j*(dist (q i) (q j)*dist (q i) (q j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_congr rfl (fun j hj ↦ by rw [h i hi j hj])
  rw [eqsum] at left
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa only [sq] using left.trans right.symm)

end EuclideanFace

/-- A finite connected simplicial complex of dimension at most two with
nondegenerate planar simplices and compatible edge lengths. -/
structure FiniteEuclideanComplex (V : Type*) [Fintype V] where
  complex : AbstractSimplicialComplex V
  card_le : ∀ s ∈ complex.faces, s.card ≤ 3
  connected : ∀ v w : V, Relation.ReflTransGen
    (fun i j ↦ ∃ s ∈ complex.faces, i ∈ s ∧ j ∈ s) v w
  position : {s : Finset V // s ∈ complex.faces} → V → EuclideanSpace ℝ (Fin 2)
  independent : ∀ s, AffineIndependent ℝ (fun i : s.val ↦ position s i)
  shared_lengths : ∀ s t, ∀ i ∈ s.val, i ∈ t.val → ∀ j ∈ s.val, j ∈ t.val →
    dist (position s i) (position s j) = dist (position t i) (position t j)

end CurvatureSign
