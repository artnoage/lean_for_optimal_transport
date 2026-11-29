module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

/-! codex. Symmetry of a cyclically monotone linear map on a real inner product
space, by summing around finer and finer rectangles. -/

@[expose] public section

namespace EVIPaper

open InnerProductSpace
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of the linear field against successive increments of a closed polygon is nonpositive. -/
def CyclicallyMonotoneLinear (A : E →L[ℝ] E) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), p n = p 0 →
    ∑ i ∈ Finset.range n, ⟪A (p i), p (i + 1) - p i⟫_ℝ ≤ 0

section Vertices

omit [InnerProductSpace ℝ E]

private def vertex (x : E) : List E → ℕ → E
  | [], _ => x
  | _ :: _, 0 => x
  | d :: ds, n + 1 => vertex (x + d) ds n

private theorem vertex_zero (x : E) (ds : List E) : vertex x ds 0 = x := by
  cases ds <;> rfl

private theorem vertex_last (x : E) (ds : List E) : vertex x ds ds.length = x + ds.sum := by
  induction ds generalizing x with
  | nil => simp [vertex]
  | cons d ds ih => simp [vertex, ih, add_assoc]

end Vertices

private noncomputable def polygonSum (A : E →L[ℝ] E) (x : E) : List E → ℝ
  | [] => 0
  | d :: ds => ⟪A x, d⟫_ℝ + polygonSum A (x + d) ds

private theorem sum_vertices (A : E →L[ℝ] E) (x : E) (ds : List E) :
    (∑ i ∈ Finset.range ds.length, ⟪A (vertex x ds i), vertex x ds (i + 1) - vertex x ds i⟫_ℝ) =
      polygonSum A x ds := by
  induction ds generalizing x with
  | nil => simp [polygonSum]
  | cons d ds ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [vertex, vertex_zero, add_sub_cancel_left, polygonSum]
    exact (congrArg (· + ⟪A x, d⟫_ℝ) (ih (x + d))).trans (add_comm _ _)

private theorem polygonSum_nonpos {A : E →L[ℝ] E} (hA : CyclicallyMonotoneLinear A)
    (ds : List E) (hclose : ds.sum = 0) : polygonSum A 0 ds ≤ 0 := by
  rw [← sum_vertices]
  apply hA
  simp [vertex_last, vertex_zero, hclose]

private theorem polygonSum_append (A : E →L[ℝ] E) (x : E) (ds es : List E) :
    polygonSum A x (ds ++ es) = polygonSum A x ds + polygonSum A (x + ds.sum) es := by
  induction ds generalizing x with
  | nil => simp [polygonSum]
  | cons d ds ih => simp [polygonSum, ih, add_assoc]

private theorem polygonSum_side (A : E →L[ℝ] E) (x u : E) (n : ℕ) :
    polygonSum A x (List.replicate n u) =
      (n : ℝ) * ⟪A x, u⟫_ℝ + n * (n - 1 : ℝ) / 2 * ⟪A u, u⟫_ℝ := by
  induction n generalizing x with
  | zero => simp [polygonSum]
  | succ n ih =>
    rw [List.replicate_succ, polygonSum, ih, map_add, inner_add_left, Nat.cast_succ]
    ring

private theorem rectangle_inequality {A : E →L[ℝ] E} (hA : CyclicallyMonotoneLinear A)
    (u v : E) (n : ℕ) :
    (n : ℝ) ^ 2 * (⟪A u, v⟫_ℝ - ⟪A v, u⟫_ℝ) -
      n * (⟪A u, u⟫_ℝ + ⟪A v, v⟫_ℝ) ≤ 0 := by
  -- Using a rectangle of side vectors n • u and n • v clears the two powers of n.
  let side (w : E) := List.replicate n w
  have hside (w : E) : (side w).sum = (n : ℝ) • w :=
    (List.sum_replicate n w).trans (Nat.cast_smul_eq_nsmul ℝ n w).symm
  have hclosed : (side u ++ side v ++ side (-u) ++ side (-v)).sum = 0 := by
    simp only [List.sum_append, hside, smul_neg]
    abel
  have h := polygonSum_nonpos hA _ hclosed
  simp only [polygonSum_append, List.sum_append, hside, side, polygonSum_side, zero_add,
    map_zero, inner_zero_left, map_add, map_smul, map_neg, inner_add_left, real_inner_smul_left,
    inner_neg_right, inner_neg_left, smul_neg] at h
  linarith only [h]

private theorem inner_le_transpose {A : E →L[ℝ] E} (hA : CyclicallyMonotoneLinear A) (u v : E) :
    ⟪A u, v⟫_ℝ ≤ ⟪A v, u⟫_ℝ := by
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  let d := ⟪A u, v⟫_ℝ - ⟪A v, u⟫_ℝ
  let b := ⟪A u, u⟫_ℝ + ⟪A v, v⟫_ℝ
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (b / d))
  have hnpos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hgt : b < n * d := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  have hrect := rectangle_inequality hA u v n
  change (n : ℝ) ^ 2 * d - n * b ≤ 0 at hrect
  nlinarith only [hrect, mul_lt_mul_of_pos_left hgt hnpos]

/-- A cyclically monotone continuous linear map is symmetric. A rectangle with
n subdivisions on each side bounds the antisymmetric part by a term of order 1/n. -/
theorem CyclicallyMonotoneLinear.isSymmetric {A : E →L[ℝ] E} (hA : CyclicallyMonotoneLinear A) :
    A.toLinearMap.IsSymmetric := by
  intro u v
  change ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ
  exact (le_antisymm (inner_le_transpose hA u v) (inner_le_transpose hA v u)).trans
    (real_inner_comm u (A v))

end EVIPaper
