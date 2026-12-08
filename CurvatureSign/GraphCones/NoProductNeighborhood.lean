module

public import CurvatureSign.GraphCones.ThetaTaylor
public import Mathlib.Topology.Connected.Basic

/-!
# No metric product neighborhood of the tetrahedral cone apex

Formalizes the proposition in Section `s:tetra`:
no neighborhood of the apex of the tetrahedral cone `PhysicalCone (tetrahedralGraph l hl).Point`
(for any edge length `l > π / 2`, including Taylor's soap-film cone `l = arccos (-1/3)`) splits
as a nontrivial Euclidean (`ℓ²`) metric product.

The proof is completely elementary and intrinsic:
1. Any `ℓ²` product rectangle `(u₀, v₀), (u, v₀), (u₀, v), (u, v)` mapped isometrically into
   a metric cone with `(u₀, v₀) ↦ apex` forces `dist α β = π / 2` for every factor direction pair
   and `dist θ α + dist θ β = π / 2` for every diagonal direction `θ`.
2. On the equilateral `K₄` link of edge length `l > π / 2`, for every pair `(α₀, β₀)` at
   distance `π / 2`, one of the six edge midpoints `θ` satisfies `dist θ α₀ + dist θ β₀ > 3π/2`.
3. By the triangle inequality against `(α₀, β₀)`, such a direction `θ` cannot lie in any
   product rectangle around the apex, contradicting surjectivity onto an apex ball.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Topology EVIPaper EVIPaper.PhysicalCone EquilateralGraph

/-! ### Euclidean (`ℓ²`) metric product -/

/-- The Euclidean (`ℓ²`) metric product of two metric spaces, with
`dist (u₁, v₁) (u₂, v₂) = √(dist u₁ u₂ ^ 2 + dist v₁ v₂ ^ 2)`. -/
@[ext]
structure MetricProduct (U V : Type*) where
  fst : U
  snd : V

namespace MetricProduct

section Basic

variable {U V : Type*} [MetricSpace U] [MetricSpace V]

private theorem sqrt_sq_add_sq_triangle (a b c d : ℝ) :
    √((a + c) ^ 2 + (b + d) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hcs : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    have : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
    nlinarith
  have hprod : a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hrhs : 0 ≤ √(a ^ 2 + b ^ 2) + √(c ^ 2 + d ^ 2) := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨hrhs, ?_⟩
  calc (a + c) ^ 2 + (b + d) ^ 2
      = (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) + 2 * (a * c + b * d) := by ring
    _ ≤ (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2) + 2 * (√(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2)) := by
        linarith only [hprod]
    _ = (√(a ^ 2 + b ^ 2) + √(c ^ 2 + d ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring

noncomputable instance : MetricSpace (MetricProduct U V) where
  dist p q := √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2)
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm p.fst q.fst, dist_comm p.snd q.snd]
  dist_triangle p q r := by
    have h1 : dist p.fst r.fst ≤ dist p.fst q.fst + dist q.fst r.fst := dist_triangle _ _ _
    have h2 : dist p.snd r.snd ≤ dist p.snd q.snd + dist q.snd r.snd := dist_triangle _ _ _
    have hsq : dist p.fst r.fst ^ 2 + dist p.snd r.snd ^ 2 ≤
        (dist p.fst q.fst + dist q.fst r.fst) ^ 2 + (dist p.snd q.snd + dist q.snd r.snd) ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ dist_nonneg h1 2)
        (pow_le_pow_left₀ dist_nonneg h2 2)
    exact (Real.sqrt_le_sqrt hsq).trans
      (sqrt_sq_add_sq_triangle _ _ _ _)
  eq_of_dist_eq_zero {p q} h := by
    have hsq : dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 = 0 := by
      have h0 : 0 ≤ dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by positivity
      simpa only [Real.sqrt_eq_zero h0] using h
    have hf : dist p.fst q.fst = 0 := by nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    have hs : dist p.snd q.snd = 0 := by nlinarith [sq_nonneg (dist p.fst q.fst), sq_nonneg (dist p.snd q.snd)]
    exact MetricProduct.ext (dist_eq_zero.mp hf) (dist_eq_zero.mp hs)

theorem dist_sq (p q : MetricProduct U V) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dist_fst_le (p q : MetricProduct U V) : dist p.fst q.fst ≤ dist p q := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq]
  linarith only [sq_nonneg (dist p.snd q.snd)]

theorem dist_snd_le (p q : MetricProduct U V) : dist p.snd q.snd ≤ dist p q := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq]
  linarith only [sq_nonneg (dist p.fst q.fst)]

theorem dist_le_add (p q : MetricProduct U V) :
    dist p q ≤ dist p.fst q.fst + dist p.snd q.snd := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [dist_sq, add_sq]
  nlinarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]

theorem continuous_fst : Continuous (MetricProduct.fst : MetricProduct U V → U) :=
  LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simpa only [NNReal.coe_one, one_mul] using dist_fst_le p q)

theorem continuous_snd : Continuous (MetricProduct.snd : MetricProduct U V → V) :=
  LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simpa only [NNReal.coe_one, one_mul] using dist_snd_le p q)

theorem ball_box_subset {u₀ : U} {v₀ : V} {r : ℝ} {p : MetricProduct U V}
    (hu : dist p.fst u₀ < r / 2) (hv : dist p.snd v₀ < r / 2) :
    p ∈ Metric.ball (⟨u₀, v₀⟩ : MetricProduct U V) r := by
  rw [Metric.mem_ball]
  have h := dist_le_add p ⟨u₀, v₀⟩
  linarith only [h, hu, hv]

end Basic

end MetricProduct

/-! ### Cone Pythagoras and angle identities -/

section ConeAngles

variable {Γ : Type*} [MetricSpace Γ]

/-- If two positive-radius cone points satisfy `d² = r₁² + r₂²`, their link distance is `π / 2`. -/
theorem cone_orthog_dist_eq_half_pi {α β : Γ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : dist (rayPoint α a) (rayPoint β b) ^ 2 = a ^ 2 + b ^ 2) :
    dist α β = π / 2 := by
  rw [dist_sq_rayPoint α β ha.le hb.le] at h
  have hab : 0 < 2 * a * b := by positivity
  have hcos : cos (min π (dist α β)) = 0 := by nlinarith
  have hmem : min π (dist α β) ∈ Icc 0 π := ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
  have hhalf : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith only [pi_pos]⟩
  have heq : min π (dist α β) = π / 2 :=
    strictAntiOn_cos.injOn hmem hhalf (hcos.trans cos_pi_div_two.symm)
  by_contra hne
  have hge : π ≤ dist α β := by
    by_contra hlt
    rw [min_eq_right (le_of_not_ge hlt)] at heq
    exact hne heq
  rw [min_eq_left hge] at heq
  linarith only [heq, pi_pos]

/-- In a metric cone, a rectangle `(o, (a, α), (b, β), (√(a²+b²), θ))` forces
`dist θ α + dist θ β = π / 2`. -/
theorem cone_rect_angle_sum {α β θ : Γ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : dist (rayPoint θ √(a ^ 2 + b ^ 2)) (rayPoint α a) ^ 2 = b ^ 2)
    (hβ : dist (rayPoint θ √(a ^ 2 + b ^ 2)) (rayPoint β b) ^ 2 = a ^ 2) :
    dist θ α + dist θ β = π / 2 := by
  let c := √(a ^ 2 + b ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  rw [dist_sq_rayPoint θ α hc_pos.le ha.le] at hα
  rw [dist_sq_rayPoint θ β hc_pos.le hb.le] at hβ
  have hcosα : cos (min π (dist θ α)) = a / c := by
    field_simp [hc_pos.ne']
    nlinarith [hc_sq, hα]
  have hcosβ : cos (min π (dist θ β)) = b / c := by
    field_simp [hc_pos.ne']
    nlinarith [hc_sq, hβ]
  have hac_pos : 0 < a / c := div_pos ha hc_pos
  have hbc_pos : 0 < b / c := div_pos hb hc_pos
  have hac_lt : a / c < 1 := by
    rw [div_lt_one hc_pos]
    nlinarith [hc_sq, sq_pos_of_pos hb]
  have hbc_lt : b / c < 1 := by
    rw [div_lt_one hc_pos]
    nlinarith [hc_sq, sq_pos_of_pos ha]
  have hφ_eq : min π (dist θ α) = arccos (a / c) := by
    rw [← hcosα, arccos_cos (le_min pi_pos.le dist_nonneg) (min_le_left _ _)]
  have hψ_eq : min π (dist θ β) = arccos (b / c) := by
    rw [← hcosβ, arccos_cos (le_min pi_pos.le dist_nonneg) (min_le_left _ _)]
  have hφ_lt : arccos (a / c) < π / 2 := by
    rw [← arccos_zero]
    exact arccos_lt_arccos (by norm_num) hac_pos hac_lt.le
  have hψ_lt : arccos (b / c) < π / 2 := by
    rw [← arccos_zero]
    exact arccos_lt_arccos (by norm_num) hbc_pos hbc_lt.le
  have hdistα : dist θ α = arccos (a / c) := by
    by_contra hne
    have hge : π ≤ dist θ α := by
      by_contra hlt
      rw [min_eq_right (le_of_not_ge hlt)] at hφ_eq
      exact hne hφ_eq
    rw [min_eq_left hge] at hφ_eq
    linarith only [hφ_eq, hφ_lt, pi_pos]
  have hdistβ : dist θ β = arccos (b / c) := by
    by_contra hne
    have hge : π ≤ dist θ β := by
      by_contra hlt
      rw [min_eq_right (le_of_not_ge hlt)] at hψ_eq
      exact hne hψ_eq
    rw [min_eq_left hge] at hψ_eq
    linarith only [hψ_eq, hψ_lt, pi_pos]
  have hsin : sin (arccos (a / c)) = b / c := by
    rw [sin_arccos]
    have h1 : 1 - (a / c) ^ 2 = (b / c) ^ 2 := by
      field_simp [hc_pos.ne']
      linarith only [hc_sq]
    rw [h1, Real.sqrt_sq hbc_pos.le]
  have hcomp : arccos (b / c) = π / 2 - arccos (a / c) := by
    rw [← hsin, ← cos_pi_div_two_sub, arccos_cos (by linarith only [hφ_lt])
      (by linarith only [arccos_nonneg (a / c), pi_pos])]
  rw [hdistα, hdistβ, hcomp]
  ring

end ConeAngles

/-! ### Opposite-midpoint distance sum on the tetrahedral link `K₄(l)` -/

section TetrahedralLinkBound

private def edgeOf (u v : Fin 4) (h : u ≠ v) : TetrahedralEdge :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private theorem edgeOf_ends (u v : Fin 4) (h : u ≠ v) :
    ((edgeOf u v h).val.1 = u ∧ (edgeOf u v h).val.2 = v) ∨
      ((edgeOf u v h).val.1 = v ∧ (edgeOf u v h).val.2 = u) := by
  unfold edgeOf
  split_ifs with hlt
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem exists_disjoint_pair (u v : Fin 4) (h : u ≠ v) :
    ∃ r s : Fin 4, r ≠ s ∧ r ≠ u ∧ r ≠ v ∧ s ≠ u ∧ s ≠ v := by
  fin_cases u <;> fin_cases v
  all_goals first | exact absurd rfl h | decide

private theorem exists_fourth_vertex (w x y : Fin 4) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    ∃ z : Fin 4, z ≠ w ∧ z ≠ x ∧ z ≠ y := by
  fin_cases w <;> fin_cases x <;> fin_cases y
  all_goals first | exact absurd rfl hwx | exact absurd rfl hwy | exact absurd rfl hxy | decide

private theorem exists_other_vertex (v : Fin 4) : ∃ u : Fin 4, u ≠ v := by
  fin_cases v <;> decide

private theorem tetrahedral_exists_site {l : ℝ} (hl : 0 < l)
    (p : (tetrahedralGraph l hl).Point) :
    ∃ (e : TetrahedralEdge) (t : ℝ), t ∈ Icc 0 l ∧ p = (tetrahedralGraph l hl).site e t := by
  cases p with
  | vertex v =>
    obtain ⟨u, huv⟩ := exists_other_vertex v
    let e : (tetrahedralGraph l hl).Edge := edgeOf v u huv.symm
    rcases edgeOf_ends v u huv.symm with ⟨h1, _⟩ | ⟨_, h2⟩
    · refine ⟨e, 0, ⟨le_rfl, hl.le⟩, ?_⟩
      rw [(tetrahedralGraph l hl).site_zero e]
      exact congrArg Point.vertex h1.symm
    · refine ⟨e, l, ⟨hl.le, le_rfl⟩, ?_⟩
      have hend := (tetrahedralGraph l hl).site_end e
      change (tetrahedralGraph l hl).site e l = Point.vertex e.val.2 at hend
      rw [hend]
      exact congrArg Point.vertex h2.symm
  | inside e t =>
    exact ⟨e, t.1, Ioo_subset_Icc_self t.2, ((tetrahedralGraph l hl).site_inside e t).symm⟩

private theorem dist_midOf_of_ne {l : ℝ} (hl : 0 < l) (e : TetrahedralEdge) {s : ℝ}
    (hs : s ∈ Icc 0 l) {u v : Fin 4} (huv : u ≠ v) (hne : edgeOf u v huv ≠ e) :
    dist ((tetrahedralGraph l hl).site e s)
        ((tetrahedralGraph l hl).site (edgeOf u v huv) (l / 2)) =
      l / 2 + min ((tetrahedralGraph l hl).toVertex u ((tetrahedralGraph l hl).site e s))
        ((tetrahedralGraph l hl).toVertex v ((tetrahedralGraph l hl).site e s)) := by
  let G := tetrahedralGraph l hl
  have hm : l / 2 ∈ Icc 0 l := ⟨(half_pos hl).le, (half_lt_self hl).le⟩
  rw [G.dist_different_edges hne hs hm]
  unfold viaEnds
  change min (l / 2 + G.toVertex (edgeOf u v huv).val.1 (G.site e s))
    (l - l / 2 + G.toVertex (edgeOf u v huv).val.2 (G.site e s)) = _
  rw [show l - l / 2 = l / 2 by ring, ← add_min]
  rcases edgeOf_ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, min_comm]

private theorem toVertex_of_ends {l : ℝ} (hl : 0 < l) (e : TetrahedralEdge) {s : ℝ}
    (hs : s ∈ Icc 0 l) {w x : Fin 4}
    (he : (e.val.1 = w ∧ e.val.2 = x) ∨ (e.val.1 = x ∧ e.val.2 = w)) :
    (tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e s) ∈ Icc 0 l ∧
    (tetrahedralGraph l hl).toVertex x ((tetrahedralGraph l hl).site e s) =
      l - (tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e s) ∧
    ∀ z : Fin 4, z ≠ w → z ≠ x →
      (tetrahedralGraph l hl).toVertex z ((tetrahedralGraph l hl).site e s) =
        l + min ((tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e s))
          (l - (tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e s)) := by
  let G := tetrahedralGraph l hl
  have hl_eq : G.toVertex e.val.1 (G.site e s) = s := G.toVertex_site_left e hs
  have hr_eq : G.toVertex e.val.2 (G.site e s) = l - s := G.toVertex_site_right e hs
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hw : G.toVertex w (G.site e s) = s := h1 ▸ hl_eq
    have hx : G.toVertex x (G.site e s) = l - s := h2 ▸ hr_eq
    refine ⟨by change G.toVertex w (G.site e s) ∈ Icc 0 l; rw [hw]; exact hs,
      by change G.toVertex x (G.site e s) = l - G.toVertex w (G.site e s); rw [hw, hx],
      fun z hzw hzx ↦ ?_⟩
    change G.toVertex z (G.site e s) = l + min (G.toVertex w (G.site e s)) (l - G.toVertex w (G.site e s))
    rw [hw]
    exact G.toVertex_other_edge z e (by change z ≠ e.val.1; rwa [h1])
      (by change z ≠ e.val.2; rwa [h2]) hs
  · have hw : G.toVertex w (G.site e s) = l - s := h2 ▸ hr_eq
    have hx : G.toVertex x (G.site e s) = s := h1 ▸ hl_eq
    refine ⟨by change G.toVertex w (G.site e s) ∈ Icc 0 l; rw [hw]; exact ⟨by linarith only [hs.2], by linarith only [hs.1]⟩,
      by change G.toVertex x (G.site e s) = l - G.toVertex w (G.site e s); rw [hw, hx]; ring,
      fun z hzw hzx ↦ ?_⟩
    change G.toVertex z (G.site e s) = l + min (G.toVertex w (G.site e s)) (l - G.toVertex w (G.site e s))
    rw [hw, show l - (l - s) = s by ring, min_comm (l - s) s]
    exact G.toVertex_other_edge z e (by change z ≠ e.val.1; rwa [h1])
      (by change z ≠ e.val.2; rwa [h2]) hs

private theorem dist_adjacent_edges_eq {l : ℝ} (hl : 0 < l) (e₁ e₂ : TetrahedralEdge)
    (hne : e₂ ≠ e₁) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 l) (hs₂ : s₂ ∈ Icc 0 l)
    {w x y : Fin 4}
    (_he₁ : (e₁.val.1 = w ∧ e₁.val.2 = x) ∨ (e₁.val.1 = x ∧ e₁.val.2 = w))
    (he₂ : (e₂.val.1 = w ∧ e₂.val.2 = y) ∨ (e₂.val.1 = y ∧ e₂.val.2 = w)) :
    dist ((tetrahedralGraph l hl).site e₁ s₁) ((tetrahedralGraph l hl).site e₂ s₂) =
      min ((tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e₂ s₂) +
            (tetrahedralGraph l hl).toVertex w ((tetrahedralGraph l hl).site e₁ s₁))
          ((tetrahedralGraph l hl).toVertex y ((tetrahedralGraph l hl).site e₂ s₂) +
            (tetrahedralGraph l hl).toVertex y ((tetrahedralGraph l hl).site e₁ s₁)) := by
  let G := tetrahedralGraph l hl
  have hl_eq : G.toVertex e₂.val.1 (G.site e₂ s₂) = s₂ := G.toVertex_site_left e₂ hs₂
  have hr_eq : G.toVertex e₂.val.2 (G.site e₂ s₂) = l - s₂ := G.toVertex_site_right e₂ hs₂
  rw [G.dist_different_edges hne hs₁ hs₂]
  unfold viaEnds
  rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hw : G.toVertex w (G.site e₂ s₂) = s₂ := h1 ▸ hl_eq
    have hy : G.toVertex y (G.site e₂ s₂) = l - s₂ := h2 ▸ hr_eq
    change min (s₂ + G.toVertex e₂.val.1 (G.site e₁ s₁))
      (l - s₂ + G.toVertex e₂.val.2 (G.site e₁ s₁)) = _
    rw [h1, h2, hw, hy]
  · have hw : G.toVertex w (G.site e₂ s₂) = l - s₂ := h2 ▸ hr_eq
    have hy : G.toVertex y (G.site e₂ s₂) = s₂ := h1 ▸ hl_eq
    change min (s₂ + G.toVertex e₂.val.1 (G.site e₁ s₁))
      (l - s₂ + G.toVertex e₂.val.2 (G.site e₁ s₁)) = _
    rw [h1, h2, hw, hy, min_comm]

private theorem edgeOf_ne_of_not_mem {e : TetrahedralEdge} {u v : Fin 4} (huv : u ≠ v)
    (h : (u ≠ e.val.1 ∧ u ≠ e.val.2) ∨ (v ≠ e.val.1 ∧ v ≠ e.val.2)) :
    edgeOf u v huv ≠ e := by
  intro heq
  rcases edgeOf_ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [heq] at h1 h2
    rcases h with ⟨hu1, hu2⟩ | ⟨hv1, hv2⟩
    · first | exact hu1 h1.symm | exact hu2 h2.symm
    · first | exact hv1 h1.symm | exact hv2 h2.symm

/-- **Opposite-midpoint distance-sum lemma on equilateral `K₄(l)` (`l > π / 2`).**
For every pair of points `a, b` at distance `π / 2`, some point `θ` (an edge midpoint)
satisfies `dist θ a + dist θ b > 3π/2`. -/
theorem tetrahedral_exists_midpoint_sum_gt {l : ℝ} (hl : π / 2 < l)
    {a b : (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point}
    (hab : dist a b = π / 2) :
    ∃ θ : (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point,
      3 * π / 2 < dist θ a + dist θ b := by
  have hl0 : 0 < l := (half_pos pi_pos).trans hl
  let G := tetrahedralGraph l hl0
  obtain ⟨e₁, s₁, hs₁, rfl⟩ := tetrahedral_exists_site hl0 a
  obtain ⟨e₂, s₂, hs₂, rfl⟩ := tetrahedral_exists_site hl0 b
  -- Case 1: same edge
  by_cases heq : e₁ = e₂
  · subst heq
    obtain ⟨r, s, hrs, hru, hrv, hsu, hsv⟩ := exists_disjoint_pair e₁.val.1 e₁.val.2 e₁.property.ne
    let f := edgeOf r s hrs
    have hne : f ≠ e₁ := edgeOf_ne_of_not_mem hrs (Or.inl ⟨hru, hrv⟩)
    refine ⟨G.site f (l / 2), ?_⟩
    rw [dist_comm (G.site f _), dist_comm (G.site f _),
      dist_midOf_of_ne hl0 e₁ hs₁ hrs hne, dist_midOf_of_ne hl0 e₁ hs₂ hrs hne]
    rw [G.toVertex_other_edge r e₁ hru hrv hs₁, G.toVertex_other_edge s e₁ hsu hsv hs₁,
      G.toVertex_other_edge r e₁ hru hrv hs₂, G.toVertex_other_edge s e₁ hsu hsv hs₂,
      min_self, min_self]
    have hm1 : 0 ≤ min s₁ (l - s₁) := le_min hs₁.1 (sub_nonneg.mpr hs₁.2)
    have hm2 : 0 ≤ min s₂ (l - s₂) := le_min hs₂.1 (sub_nonneg.mpr hs₂.2)
    change 3 * π / 2 < l / 2 + (l + min s₁ (l - s₁)) + (l / 2 + (l + min s₂ (l - s₂)))
    linarith only [hl, hm1, hm2]
  -- Case 2: opposite edges (impossible since dist ≥ l > π / 2)
  by_cases hopp : e₂.val.1 ≠ e₁.val.1 ∧ e₂.val.1 ≠ e₁.val.2 ∧
      e₂.val.2 ≠ e₁.val.1 ∧ e₂.val.2 ≠ e₁.val.2
  · have hd := tetrahedral_opposite_dist hl0 e₁ e₂ hopp.1 hopp.2.1 hopp.2.2.1 hopp.2.2.2 hs₁ hs₂
    have hm1 : 0 ≤ min s₁ (l - s₁) := le_min hs₁.1 (sub_nonneg.mpr hs₁.2)
    have hm2 : 0 ≤ min s₂ (l - s₂) := le_min hs₂.1 (sub_nonneg.mpr hs₂.2)
    linarith only [hab, hd, hl, hm1, hm2]
  -- Case 3: distinct edges sharing a unique vertex `w`
  have hshared : ∃ w x y : Fin 4, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
      ((e₁.val.1 = w ∧ e₁.val.2 = x) ∨ (e₁.val.1 = x ∧ e₁.val.2 = w)) ∧
      ((e₂.val.1 = w ∧ e₂.val.2 = y) ∨ (e₂.val.1 = y ∧ e₂.val.2 = w)) := by
    have hlt1 := e₁.property
    have hlt2 := e₂.property
    by_cases h1 : e₂.val.1 = e₁.val.1
    · refine ⟨e₁.val.1, e₁.val.2, e₂.val.2, hlt1.ne, h1 ▸ hlt2.ne, ?_,
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h1, rfl⟩⟩
      intro hxy
      exact heq (Subtype.ext (Prod.ext h1.symm hxy))
    · by_cases h2 : e₂.val.1 = e₁.val.2
      · refine ⟨e₁.val.2, e₁.val.1, e₂.val.2, hlt1.ne', h2 ▸ hlt2.ne, ?_,
          Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h2, rfl⟩⟩
        intro hxy
        have : e₁.val.1 < e₂.val.2 := hlt1.trans (h2 ▸ hlt2)
        exact this.ne hxy
      · by_cases h3 : e₂.val.2 = e₁.val.1
        · refine ⟨e₁.val.1, e₁.val.2, e₂.val.1, hlt1.ne, h3 ▸ hlt2.ne', ?_,
            Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, h3⟩⟩
          intro hxy
          have : e₂.val.1 < e₁.val.2 := (h3 ▸ hlt2).trans hlt1
          exact this.ne' hxy
        · have h4 : e₂.val.2 = e₁.val.2 := by tauto
          refine ⟨e₁.val.2, e₁.val.1, e₂.val.1, hlt1.ne', h4 ▸ hlt2.ne', ?_,
            Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, h4⟩⟩
          intro hxy
          exact heq (Subtype.ext (Prod.ext hxy h4.symm))
  obtain ⟨w, x, y, hwx, hwy, hxy, he₁, he₂⟩ := hshared
  obtain ⟨z, hzw, hzx, hzy⟩ := exists_fourth_vertex w x y hwx hwy hxy
  have ha_v := toVertex_of_ends hl0 e₁ hs₁ he₁
  have hb_v := toVertex_of_ends hl0 e₂ hs₂ he₂
  set t := G.toVertex w (G.site e₁ s₁)
  set s := G.toVertex w (G.site e₂ s₂)
  have ht_mem : t ∈ Icc 0 l := ha_v.1
  have hs_mem : s ∈ Icc 0 l := hb_v.1
  have hsum : t + s = π / 2 := by
    have hd := dist_adjacent_edges_eq hl0 e₁ e₂ (Ne.symm heq) hs₁ hs₂ he₁ he₂
    rw [hab] at hd
    have hya : G.toVertex y (G.site e₁ s₁) = l + min t (l - t) := ha_v.2.2 y hwy.symm hxy.symm
    have hyb : G.toVertex y (G.site e₂ s₂) = l - s := hb_v.2.1
    have hge : l ≤ (l - s) + (l + min t (l - t)) := by
      have hm : 0 ≤ min t (l - t) := le_min ht_mem.1 (sub_nonneg.mpr ht_mem.2)
      linarith only [hs_mem.2, hm]
    rw [hya, hyb] at hd
    rcases le_total (s + t) ((l - s) + (l + min t (l - t))) with hle | hle
    · rw [min_eq_left hle] at hd; linarith only [hd]
    · rw [min_eq_right hle] at hd; linarith only [hd, hge, hl]
  rcases le_total t s with hts | hst
  · -- Pick midpoint of edge `x–z`
    let f := edgeOf x z hzx.symm
    have hne1 : f ≠ e₁ := edgeOf_ne_of_not_mem hzx.symm (Or.inr <| by
      rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩)
    have hne2 : f ≠ e₂ := edgeOf_ne_of_not_mem hzx.symm (Or.inr <| by
      rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩)
    refine ⟨G.site f (l / 2), ?_⟩
    rw [dist_comm (G.site f _), dist_comm (G.site f _),
      dist_midOf_of_ne hl0 e₁ hs₁ hzx.symm hne1, dist_midOf_of_ne hl0 e₂ hs₂ hzx.symm hne2]
    rw [ha_v.2.1, ha_v.2.2 z hzw hzx, hb_v.2.2 x hwx.symm hxy, hb_v.2.2 z hzw hzy, min_self]
    have hmin1 : min (l - t) (l + min t (l - t)) = l - t := by
      apply min_eq_left
      have : 0 ≤ min t (l - t) := le_min ht_mem.1 (sub_nonneg.mpr ht_mem.2)
      linarith only [ht_mem.1, this]
    rw [hmin1]
    rcases le_total s (l - s) with hsm | hsm
    · rw [min_eq_left hsm]; linarith only [hl, hts]
    · rw [min_eq_right hsm]; linarith only [hl, hsum]
  · -- Symmetrically pick midpoint of edge `y–z`
    let f := edgeOf y z hzy.symm
    have hne1 : f ≠ e₁ := edgeOf_ne_of_not_mem hzy.symm (Or.inr <| by
      rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩)
    have hne2 : f ≠ e₂ := edgeOf_ne_of_not_mem hzy.symm (Or.inr <| by
      rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩)
    refine ⟨G.site f (l / 2), ?_⟩
    rw [dist_comm (G.site f _), dist_comm (G.site f _),
      dist_midOf_of_ne hl0 e₁ hs₁ hzy.symm hne1, dist_midOf_of_ne hl0 e₂ hs₂ hzy.symm hne2]
    rw [ha_v.2.2 y hwy.symm hxy.symm, ha_v.2.2 z hzw hzx, hb_v.2.1, hb_v.2.2 z hzw hzy, min_self]
    have hmin2 : min (l - s) (l + min s (l - s)) = l - s := by
      apply min_eq_left
      have : 0 ≤ min s (l - s) := le_min hs_mem.1 (sub_nonneg.mpr hs_mem.2)
      linarith only [hs_mem.1, this]
    rw [hmin2]
    rcases le_total t (l - t) with htm | htm
    · rw [min_eq_left htm]; linarith only [hl, hst]
    · rw [min_eq_right htm]; linarith only [hl, hsum]

end TetrahedralLinkBound

/-! ### No nontrivial metric product neighborhood of the tetrahedral apex -/

section NoProduct

private theorem rayPoint_eq_of_radius_pos {Γ : Type*} [MetricSpace Γ] (o : Γ)
    {p : PhysicalCone Γ} :
    p = rayPoint (baseWithDefault o p) (radius p) :=
  (rayPoint_coords o p).symm

/-- Core obstruction: no box `B_δ(u₀) × B_δ(v₀)` of a Euclidean metric product with nontrivial
points in both factors maps isometrically onto a set containing an apex ball `B_ε(apex)` in
the tetrahedral cone `PhysicalCone (tetrahedralGraph l hl0).Point` (`l > π / 2`). -/
theorem tetrahedralCone_no_product_embedding {l : ℝ} (hl : π / 2 < l)
    {U V : Type*} [MetricSpace U] [MetricSpace V]
    {u₀ : U} {v₀ : V} {δ ε : ℝ} (hε : 0 < ε)
    {f : MetricProduct U V → PhysicalCone (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point}
    (hf0 : f ⟨u₀, v₀⟩ = apex)
    (hiso : ∀ p q : MetricProduct U V,
      dist p.fst u₀ < δ → dist p.snd v₀ < δ →
      dist q.fst u₀ < δ → dist q.snd v₀ < δ →
      dist (f p) (f q) = dist p q)
    (hsurj : Metric.ball (apex : PhysicalCone (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point) ε ⊆
      f '' {p : MetricProduct U V | dist p.fst u₀ < δ ∧ dist p.snd v₀ < δ})
    {u₁ : U} (hu₁_pos : 0 < dist u₁ u₀) (hu₁_lt : dist u₁ u₀ < δ)
    {v₁ : V} (hv₁_pos : 0 < dist v₁ v₀) (hv₁_lt : dist v₁ v₀ < δ) :
    False := by
  have hl0 : 0 < l := (half_pos pi_pos).trans hl
  let G := tetrahedralGraph l hl0
  let o : G.Point := .vertex (0 : Fin 4)
  have hδ : 0 < δ := hu₁_pos.trans hu₁_lt
  have hbox0 : dist u₀ u₀ < δ ∧ dist v₀ v₀ < δ := by simp [hδ]
  -- Helper: direction of `f ⟨u, v₀⟩` and `f ⟨u₀, v⟩`
  let dir (p : PhysicalCone G.Point) : G.Point := baseWithDefault o p
  have hrad_u {u : U} (hu : dist u u₀ < δ) : radius (f ⟨u, v₀⟩) = dist u u₀ := by
    have h1 := hiso ⟨u, v₀⟩ ⟨u₀, v₀⟩ hu hbox0.2 hbox0.1 hbox0.2
    rw [hf0, dist_apex_right] at h1
    rw [h1]
    change √(dist u u₀ ^ 2 + dist v₀ v₀ ^ 2) = dist u u₀
    simp [Real.sqrt_sq dist_nonneg]
  have hrad_v {v : V} (hv : dist v v₀ < δ) : radius (f ⟨u₀, v⟩) = dist v v₀ := by
    have h1 := hiso ⟨u₀, v⟩ ⟨u₀, v₀⟩ hbox0.1 hv hbox0.1 hbox0.2
    rw [hf0, dist_apex_right] at h1
    rw [h1]
    change √(dist u₀ u₀ ^ 2 + dist v v₀ ^ 2) = dist v v₀
    simp [Real.sqrt_sq dist_nonneg]
  have horthog {u : U} {v : V} (hu_pos : 0 < dist u u₀) (hu_lt : dist u u₀ < δ)
      (hv_pos : 0 < dist v v₀) (hv_lt : dist v v₀ < δ) :
      dist (dir (f ⟨u, v₀⟩)) (dir (f ⟨u₀, v⟩)) = π / 2 := by
    have hd := hiso ⟨u, v₀⟩ ⟨u₀, v⟩ hu_lt hbox0.2 hbox0.1 hv_lt
    have hsq : dist (f ⟨u, v₀⟩) (f ⟨u₀, v⟩) ^ 2 = dist u u₀ ^ 2 + dist v v₀ ^ 2 := by
      rw [hd, MetricProduct.dist_sq]
      simp [dist_comm v₀ v]
    rw [rayPoint_eq_of_radius_pos o (p := f ⟨u, v₀⟩), hrad_u hu_lt,
      rayPoint_eq_of_radius_pos o (p := f ⟨u₀, v⟩), hrad_v hv_lt] at hsq
    exact cone_orthog_dist_eq_half_pi hu_pos hv_pos hsq
  let α₀ := dir (f ⟨u₁, v₀⟩)
  let β₀ := dir (f ⟨u₀, v₁⟩)
  have hα₀β₀ : dist α₀ β₀ = π / 2 := horthog hu₁_pos hu₁_lt hv₁_pos hv₁_lt
  obtain ⟨θ, hθ⟩ := tetrahedral_exists_midpoint_sum_gt hl hα₀β₀
  -- Map `rayPoint θ (ε / 2)` inside `B_ε(apex)` back to the product box
  let x : PhysicalCone G.Point := rayPoint θ (ε / 2)
  have hx_rad : radius x = ε / 2 := by
    simpa only [x, rayPoint, radius_unitLift, mul_one] using radius_scale (half_pos hε).le (unitLift θ)
  have hx_mem : x ∈ Metric.ball (apex : PhysicalCone G.Point) ε := by
    rw [Metric.mem_ball, dist_apex_right, hx_rad]
    linarith only [hε]
  obtain ⟨⟨u, v⟩, ⟨hu_lt, hv_lt⟩, hfx⟩ := hsurj hx_mem
  have hθ_eq : baseWithDefault o (f ⟨u, v⟩) = θ := by
    rw [hfx]
    change baseWithDefault o (scale (ε / 2) (unitLift θ)) = θ
    rw [unitLift, scale_positive (half_pos hε)]
    rfl
  have hrad_uv : radius (f ⟨u, v⟩) = √(dist u u₀ ^ 2 + dist v v₀ ^ 2) := by
    have h1 := hiso ⟨u, v⟩ ⟨u₀, v₀⟩ hu_lt hv_lt hbox0.1 hbox0.2
    rw [hf0, dist_apex_right] at h1
    exact h1
  have huv_ne : u ≠ u₀ ∨ v ≠ v₀ := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    rw [hf0] at hfx
    have : radius (apex : PhysicalCone G.Point) = ε / 2 := hfx.symm ▸ hx_rad
    simp at this
    linarith only [hε, this]
  by_cases hu : u = u₀
  · subst hu
    have hv_pos : 0 < dist v v₀ := dist_pos.mpr (huv_ne.resolve_left (not_not.mpr rfl))
    have h1 : dist α₀ θ = π / 2 := hθ_eq ▸ horthog hu₁_pos hu₁_lt hv_pos hv_lt
    have h2 : dist θ β₀ ≤ dist θ α₀ + dist α₀ β₀ := dist_triangle _ _ _
    rw [dist_comm α₀ θ] at h1
    linarith only [hθ, h1, h2, hα₀β₀]
  · by_cases hv : v = v₀
    · subst hv
      have hu_pos : 0 < dist u u₀ := dist_pos.mpr hu
      have h1 : dist θ β₀ = π / 2 := hθ_eq ▸ horthog hu_pos hu_lt hv₁_pos hv₁_lt
      have h2 : dist θ α₀ ≤ dist θ β₀ + dist β₀ α₀ := dist_triangle _ _ _
      rw [dist_comm β₀ α₀] at h2
      linarith only [hθ, h1, h2, hα₀β₀]
    · have hu_pos : 0 < dist u u₀ := dist_pos.mpr hu
      have hv_pos : 0 < dist v v₀ := dist_pos.mpr hv
      let α := dir (f ⟨u, v₀⟩)
      let β := dir (f ⟨u₀, v⟩)
      have hαβ₀ : dist α β₀ = π / 2 := horthog hu_pos hu_lt hv₁_pos hv₁_lt
      have hα₀β : dist α₀ β = π / 2 := horthog hu₁_pos hu₁_lt hv_pos hv_lt
      have hsqα : dist (f ⟨u, v⟩) (f ⟨u, v₀⟩) ^ 2 = dist v v₀ ^ 2 := by
        rw [hiso ⟨u, v⟩ ⟨u, v₀⟩ hu_lt hv_lt hu_lt hbox0.2, MetricProduct.dist_sq]
        simp
      have hsqβ : dist (f ⟨u, v⟩) (f ⟨u₀, v⟩) ^ 2 = dist u u₀ ^ 2 := by
        rw [hiso ⟨u, v⟩ ⟨u₀, v⟩ hu_lt hv_lt hbox0.1 hv_lt, MetricProduct.dist_sq]
        simp
      rw [rayPoint_eq_of_radius_pos o (p := f ⟨u, v⟩), hrad_uv, hθ_eq,
        rayPoint_eq_of_radius_pos o (p := f ⟨u, v₀⟩), hrad_u hu_lt] at hsqα
      rw [rayPoint_eq_of_radius_pos o (p := f ⟨u, v⟩), hrad_uv, hθ_eq,
        rayPoint_eq_of_radius_pos o (p := f ⟨u₀, v⟩), hrad_v hv_lt] at hsqβ
      have hsum : dist θ α + dist θ β = π / 2 := cone_rect_angle_sum hu_pos hv_pos hsqα hsqβ
      have htri1 : dist θ α₀ ≤ dist θ β + dist β α₀ := dist_triangle _ _ _
      have htri2 : dist θ β₀ ≤ dist θ α + dist α β₀ := dist_triangle _ _ _
      rw [dist_comm β α₀] at htri1
      linarith only [hθ, hsum, htri1, htri2, hαβ₀, hα₀β]

/-- **Open-subset form:** No neighborhood `W` of the apex of the tetrahedral cone (`l > π / 2`)
is isometric to an open subset `Ω` of a Euclidean metric product `MetricProduct U V` whose
basepoint coordinates `(u₀, v₀) = e apex` are non-isolated in `U` and `V`. -/
theorem tetrahedralCone_no_open_product_neighborhood {l : ℝ} (hl : π / 2 < l)
    {U V : Type*} [MetricSpace U] [MetricSpace V]
    {W : Set (PhysicalCone (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point)}
    (hW : W ∈ 𝓝 apex)
    {Ω : Set (MetricProduct U V)} (hΩ : IsOpen Ω)
    (e : W ≃ᵢ Ω)
    (hu_acc : ∀ r > 0, ∃ u : U, 0 < dist u (e ⟨apex, mem_of_mem_nhds hW⟩).val.fst ∧
      dist u (e ⟨apex, mem_of_mem_nhds hW⟩).val.fst < r)
    (hv_acc : ∀ r > 0, ∃ v : V, 0 < dist v (e ⟨apex, mem_of_mem_nhds hW⟩).val.snd ∧
      dist v (e ⟨apex, mem_of_mem_nhds hW⟩).val.snd < r) :
    False := by
  have hl0 : 0 < l := (half_pos pi_pos).trans hl
  let G := tetrahedralGraph l hl0
  let p₀ : MetricProduct U V := (e ⟨apex, mem_of_mem_nhds hW⟩).val
  have hp₀ : p₀ ∈ Ω := (e ⟨apex, mem_of_mem_nhds hW⟩).property
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hW
  let δ := R / 2
  have hδ_pos : 0 < δ := half_pos hR_pos
  have hbox_sub : ∀ p : MetricProduct U V, dist p.fst p₀.fst < δ → dist p.snd p₀.snd < δ →
      p ∈ Ω := fun p hu hv ↦ hR_sub (MetricProduct.ball_box_subset hu hv)
  let ε := min r₀ δ
  have hε_pos : 0 < ε := lt_min hr₀_pos hδ_pos
  classical
  let f : MetricProduct U V → PhysicalCone G.Point := fun p ↦
    if hp : p ∈ Ω then (e.symm ⟨p, hp⟩).val else apex
  have hf0 : f p₀ = apex := by
    simp only [f, dite_eq_left hp₀]
    have : e.symm ⟨p₀, hp₀⟩ = ⟨apex, mem_of_mem_nhds hW⟩ := e.symm_apply_apply _
    exact congrArg Subtype.val this
  have hiso : ∀ p q : MetricProduct U V,
      dist p.fst p₀.fst < δ → dist p.snd p₀.snd < δ →
      dist q.fst p₀.fst < δ → dist q.snd p₀.snd < δ →
      dist (f p) (f q) = dist p q := by
    intro p q hp1 hp2 hq1 hq2
    have hp : p ∈ Ω := hbox_sub p hp1 hp2
    have hq : q ∈ Ω := hbox_sub q hq1 hq2
    simp only [f, dite_eq_left hp, dite_eq_left hq]
    exact e.symm.dist_eq ⟨p, hp⟩ ⟨q, hq⟩
  have hsurj : Metric.ball (apex : PhysicalCone G.Point) ε ⊆
      f '' {p : MetricProduct U V | dist p.fst p₀.fst < δ ∧ dist p.snd p₀.snd < δ} := by
    intro x hx
    have hxW : x ∈ W := hr₀_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))
    let q := e ⟨x, hxW⟩
    have hdist : dist q.val p₀ < δ := by
      have heq : dist q.val p₀ = dist x apex :=
        e.dist_eq ⟨x, hxW⟩ ⟨apex, mem_of_mem_nhds hW⟩
      rw [heq]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
    refine ⟨q.val, ⟨lt_of_le_of_lt (MetricProduct.dist_fst_le q.val p₀) hdist,
      lt_of_le_of_lt (MetricProduct.dist_snd_le q.val p₀) hdist⟩, ?_⟩
    simp only [f, dite_eq_left q.property, q]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxW⟩)
  obtain ⟨u₁, hu₁_pos, hu₁_lt⟩ := hu_acc δ hδ_pos
  obtain ⟨v₁, hv₁_pos, hv₁_lt⟩ := hv_acc δ hδ_pos
  exact tetrahedralCone_no_product_embedding hl hε_pos hf0 hiso hsurj hu₁_pos hu₁_lt hv₁_pos hv₁_lt

private theorem connected_nontrivial_no_isolated {X : Type*} [MetricSpace X]
    [ConnectedSpace X] [Nontrivial X] (x₀ : X) :
    ∀ r > 0, ∃ x : X, 0 < dist x x₀ ∧ dist x x₀ < r := by
  intro r hr
  by_contra h
  push Not at h
  have hball : Metric.ball x₀ r = {x₀} := by
    ext x
    simp only [Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hlt
      by_contra hne
      have hpos : 0 < dist x x₀ := dist_pos.mpr hne
      linarith only [h x hpos, hlt]
    · rintro rfl
      simpa only [dist_self] using hr
  have hclopen : IsClopen ({x₀} : Set X) :=
    ⟨isClosed_singleton, hball ▸ Metric.isOpen_ball⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact (singleton_nonempty x₀).ne_empty hemp
  · obtain ⟨y, hy⟩ := exists_ne x₀
    have : y ∈ ({x₀} : Set X) := huniv.symm ▸ mem_univ y
    exact hy this

/-- **Connected neighborhood form:** No connected neighborhood `W` of the apex of the
tetrahedral cone (`l > π / 2`) is isometric to a nontrivial Euclidean metric product
`MetricProduct U V`. -/
theorem tetrahedralCone_no_connected_product_neighborhood {l : ℝ} (hl : π / 2 < l)
    {U V : Type*} [MetricSpace U] [MetricSpace V] [Nontrivial U] [Nontrivial V]
    {W : Set (PhysicalCone (tetrahedralGraph l ((half_pos pi_pos).trans hl)).Point)}
    (hW : W ∈ 𝓝 apex) (hconn : IsConnected W)
    (e : W ≃ᵢ MetricProduct U V) :
    False := by
  have : ConnectedSpace W := isConnected_iff_connectedSpace.mp hconn
  have : ConnectedSpace (MetricProduct U V) :=
    e.toHomeomorph.surjective.connectedSpace e.toHomeomorph.continuous
  have : ConnectedSpace U :=
    (show Function.Surjective (MetricProduct.fst : MetricProduct U V → U) from
      fun u ↦ ⟨⟨u, Classical.arbitrary V⟩, rfl⟩).connectedSpace MetricProduct.continuous_fst
  have : ConnectedSpace V :=
    (show Function.Surjective (MetricProduct.snd : MetricProduct U V → V) from
      fun v ↦ ⟨⟨Classical.arbitrary U, v⟩, rfl⟩).connectedSpace MetricProduct.continuous_snd
  let e' : W ≃ᵢ (univ : Set (MetricProduct U V)) :=
    e.trans (IsometryEquiv.refl (MetricProduct U V) |>.trans
      { toFun := fun p ↦ ⟨p, mem_univ p⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := fun _ _ ↦ rfl })
  exact tetrahedralCone_no_open_product_neighborhood hl hW isOpen_univ e'
    (connected_nontrivial_no_isolated _) (connected_nontrivial_no_isolated _)

/-- Every open apex ball in a metric cone is connected (star-shaped via radial contraction). -/
theorem isConnected_cone_ball {Γ : Type*} [MetricSpace Γ] {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (apex : PhysicalCone Γ) r) := by
  have hseg (p : PhysicalCone Γ) (hp : p ∈ Metric.ball (apex : PhysicalCone Γ) r) :
      IsPreconnected ((fun t ↦ scale t p) '' Icc 0 1) ∧
      (fun t ↦ scale t p) '' Icc 0 1 ⊆ Metric.ball (apex : PhysicalCone Γ) r ∧
      apex ∈ (fun t ↦ scale t p) '' Icc 0 1 ∧ p ∈ (fun t ↦ scale t p) '' Icc 0 1 := by
    have hp_lt : radius p < r := by simpa only [Metric.mem_ball, dist_apex_right] using hp
    have hcont : ContinuousOn (fun t ↦ scale t p) (Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      refine ⟨ε / (radius p + 1), div_pos hε (by linarith only [radius_nonneg p]), fun s hs hst ↦ ?_⟩
      rw [dist_scale_same_point hs.1 ht.1 p]
      have h1 : |s - t| < ε / (radius p + 1) := by simpa only [Real.dist_eq] using hst
      have h2 : |s - t| * radius p ≤ |s - t| * (radius p + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h3 : |s - t| * (radius p + 1) < ε :=
        (lt_div_iff₀ (by linarith only [radius_nonneg p])).mp h1
      linarith only [h2, h3]
    refine ⟨isPreconnected_Icc.image _ hcont, ?_,
      ⟨0, ⟨le_rfl, zero_le_one⟩, scale_zero p⟩,
      ⟨1, ⟨zero_le_one, le_rfl⟩, scale_one p⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_apex_right, radius_scale ht.1 p]
    have : t * radius p ≤ 1 * radius p := mul_le_mul_of_nonneg_right ht.2 (radius_nonneg p)
    linarith only [this, hp_lt]
  refine ⟨⟨apex, Metric.mem_ball_self hr⟩, fun u v hu hv hsub ⟨x, hxB, hxu⟩ ⟨y, hyB, hyv⟩ ↦ ?_⟩
  rcases hsub (Metric.mem_ball_self hr) with hap_u | hap_v
  · obtain ⟨hconn, hγB, h0, h1⟩ := hseg y hyB
    obtain ⟨z, hzγ, hzu, hzv⟩ := hconn u v hu hv (hγB.trans hsub) ⟨apex, h0, hap_u⟩ ⟨y, h1, hyv⟩
    exact ⟨z, hγB hzγ, hzu, hzv⟩
  · obtain ⟨hconn, hγB, h0, h1⟩ := hseg x hxB
    obtain ⟨z, hzγ, hzu, hzv⟩ := hconn u v hu hv (hγB.trans hsub) ⟨x, h1, hxu⟩ ⟨apex, h0, hap_v⟩
    exact ⟨z, hγB hzγ, hzu, hzv⟩

/-- **Proposition (Section `s:tetra`) for Taylor's cone:**
No neighborhood of the apex of Taylor's tetrahedral soap-film cone `PhysicalCone taylorGraph.Point`
splits as a nontrivial Euclidean metric product — stated in three forms:
1. No open-subset product isometry with non-isolated basepoint factors;
2. No connected neighborhood isometric to `MetricProduct U V` with `Nontrivial U, V`;
3. No open apex ball `Metric.ball apex r` (`r > 0`) isometric to `MetricProduct U V` with
   `Nontrivial U, V`. -/
theorem taylorCone_no_product_neighborhood :
    (∀ {U V : Type*} [MetricSpace U] [MetricSpace V]
      {W : Set (PhysicalCone taylorGraph.Point)} (hW : W ∈ 𝓝 apex)
      {Ω : Set (MetricProduct U V)} (_hΩ : IsOpen Ω) (e : W ≃ᵢ Ω),
      (∀ r > 0, ∃ u : U, 0 < dist u (e ⟨apex, mem_of_mem_nhds hW⟩).val.fst ∧
        dist u (e ⟨apex, mem_of_mem_nhds hW⟩).val.fst < r) →
      (∀ r > 0, ∃ v : V, 0 < dist v (e ⟨apex, mem_of_mem_nhds hW⟩).val.snd ∧
        dist v (e ⟨apex, mem_of_mem_nhds hW⟩).val.snd < r) →
      False) ∧
    (∀ {U V : Type*} [MetricSpace U] [MetricSpace V] [Nontrivial U] [Nontrivial V]
      {W : Set (PhysicalCone taylorGraph.Point)},
      W ∈ 𝓝 apex → IsConnected W → (W ≃ᵢ MetricProduct U V) → False) ∧
    (∀ {U V : Type*} [MetricSpace U] [MetricSpace V] [Nontrivial U] [Nontrivial V]
      {r : ℝ}, 0 < r → (Metric.ball (apex : PhysicalCone taylorGraph.Point) r ≃ᵢ MetricProduct U V) →
      False) := by
  refine ⟨fun {_ _ _ _ _} hW {_} hΩ e hu hv ↦
      tetrahedralCone_no_open_product_neighborhood taylorAngle_bounds.1 hW hΩ e hu hv,
    fun hW hconn e ↦
      tetrahedralCone_no_connected_product_neighborhood taylorAngle_bounds.1 hW hconn e,
    fun hr e ↦
      tetrahedralCone_no_connected_product_neighborhood taylorAngle_bounds.1
        (Metric.ball_mem_nhds apex hr) (isConnected_cone_ball hr) e⟩

end NoProduct

end CurvatureSign.GraphCone
