module

public import CurvatureSign.GraphCones.ThetaTaylor
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The triangular cycle in the tetrahedral link

The cycle follows 0, 1, 2, 0. Its midpoint opposite p = 2 lies on the
edge from 0 to 1. A retraction sends the fourth vertex to p.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TetrahedralCycle

open Set EquilateralGraph

abbrev e01 : TetrahedralEdge := ⟨(0,1), by decide⟩
abbrev e12 : TetrahedralEdge := ⟨(1,2), by decide⟩
abbrev e02 : TetrahedralEdge := ⟨(0,2), by decide⟩

variable {l : ℝ} (hl : 0 < l)

abbrev G := tetrahedralGraph l hl
abbrev vertex (v : Fin 4) : (G hl).Point := .vertex v
noncomputable abbrev midpoint := (G hl).site e01 (l/2)

/-- The two routes from the midpoint to p go through different vertices, each
with a first leg of length l/2 and a second leg of length l. Both attain the distance. -/
theorem midpoint_routes :
    dist (midpoint hl) (vertex hl 2) = 3*l/2 ∧
      ∀ v : Fin 4, v = 0 ∨ v = 1 →
        dist (midpoint hl) (vertex hl v) = l/2 ∧ dist (vertex hl v) (vertex hl 2) = l ∧
        dist (midpoint hl) (vertex hl 2) = dist (midpoint hl) (vertex hl v) + dist (vertex hl v) (vertex hl 2) := by
  have hs : l/2 ∈ Icc 0 l := ⟨(half_pos hl).le, (half_lt_self hl).le⟩
  have hmid : dist (midpoint hl) (vertex hl 2) = 3*l/2 := by
    rw [show dist (midpoint hl) (vertex hl 2) = _ from (G hl).dist_to_vertex (midpoint hl) (2 : Fin 4),
      (G hl).toVertex_other_edge (2 : Fin 4) e01 (by change (2 : Fin 4) ≠ 0; decide)
        (by change (2 : Fin 4) ≠ 1; decide) hs]
    change l + min (l/2) (l-l/2) = 3*l/2
    rw [show l - l/2 = l/2 by ring, min_self]
    ring
  refine ⟨hmid, fun v hv ↦ ?_⟩
  have hlegs : dist (midpoint hl) (vertex hl v) = l/2 := by
    rcases hv with rfl | rfl
    · exact ((G hl).dist_to_vertex _ _).trans ((G hl).toVertex_site_left e01 hs)
    · exact ((G hl).dist_to_vertex _ _).trans (((G hl).toVertex_site_right e01 hs).trans (by change l-l/2=l/2; ring))
  have hvp : v ≠ 2 := by rcases hv with rfl | rfl <;> decide
  have hfinal := tetrahedral_vertex_dist hl hvp
  exact ⟨hlegs, hfinal, by rw [hmid,hlegs,hfinal]; ring⟩

theorem fourth_vertex_detour {u v : Fin 4} (hu : u ≠ 3) (hv : v ≠ 3) (huv : u ≠ v) :
    dist (vertex hl u) (vertex hl 3) + dist (vertex hl 3) (vertex hl v) = 2*l ∧
    dist (vertex hl u) (vertex hl v) = l ∧
    dist (vertex hl u) (vertex hl v) < dist (vertex hl u) (vertex hl 3) + dist (vertex hl 3) (vertex hl v) := by
  rw [tetrahedral_vertex_dist hl hu, tetrahedral_vertex_dist hl hv.symm, tetrahedral_vertex_dist hl huv]
  exact ⟨by ring, rfl, by linarith⟩

def vertexPhase (l : ℝ) (v : Fin 4) : ℝ :=
  if v = 0 then 0 else if v = 1 then l else 2*l

def edgePhase (l : ℝ) (e : TetrahedralEdge) (s : ℝ) : ℝ :=
  if e.val.1 = 0 then (if e.val.2 = 1 then s else -s)
  else if e.val.1 = 1 then l+s else 2*l

/-- Arclength on the cycle, extended over the other edges by collapsing (2,3)
and mapping (0,3) and (1,3) onto the corresponding cycle edges. -/
noncomputable def phase : (G hl).Point → AddCircle (3*l)
  | .vertex v => ↑(vertexPhase l v)
  | .inside e s => ↑(edgePhase l e s)

private theorem phase_ends (e : TetrahedralEdge) :
    ((edgePhase l e 0 : ℝ) : AddCircle (3*l)) = ↑(vertexPhase l e.val.1) ∧
    ((edgePhase l e l : ℝ) : AddCircle (3*l)) = ↑(vertexPhase l e.val.2) := by
  have h : ((-l : ℝ) : AddCircle (3*l)) = ↑(2*l) := by
    rw [show 2*l = -l + 3*l by ring, AddCircle.coe_add_period]
  rcases e with ⟨⟨u,v⟩, huv⟩
  have h' : ((-l : ℝ) : AddCircle (3*l)) = ↑(l+l) := by simpa only [two_mul] using h
  fin_cases u <;> fin_cases v <;> simp_all [edgePhase, vertexPhase, two_mul]
  all_goals exact absurd huv (by decide)

theorem phase_site (e : TetrahedralEdge) {s : ℝ} (hs : s ∈ Icc 0 l) :
    phase hl ((G hl).site e s) = ↑(edgePhase l e s) := by
  rcases hs.1.eq_or_lt with rfl | h₀
  · exact (congrArg (phase hl) ((G hl).site_zero e)).trans (phase_ends e).1.symm
  rcases hs.2.eq_or_lt with rfl | h₁
  · exact (congrArg (phase hl) ((G hl).site_end e)).trans (phase_ends e).2.symm
  · exact congrArg (phase hl) ((G hl).site_inside e ⟨s,h₀,h₁⟩)

private theorem circle_coe_dist_le (p a b : ℝ) : dist (a : AddCircle p) (b : AddCircle p) ≤ |a-b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem phase_nonexpansive (u v : (G hl).Point) : dist (phase hl u) (phase hl v) ≤ dist u v := by
  have bound {x y : (G hl).Point} {a : ℝ} (w : (G hl).Walk x y a) : dist (phase hl x) (phase hl y) ≤ a := by
    induction w with
    | refl => simp
    | edge i hs ht =>
      rw [phase_site hl i hs, phase_site hl i ht]
      apply (circle_coe_dist_le _ _ _).trans
      unfold edgePhase
      split
      · split
        · exact le_rfl
        · rw [neg_sub_neg, abs_sub_comm]
      · split <;> simp [abs_nonneg]
    | append _ _ ih₁ ih₂ => exact (dist_triangle _ _ _).trans (add_le_add ih₁ ih₂)
  exact bound ((G hl).exists_shortest_walk u v)

/-- One circuit in the order 0 → 1 → 2 → 0, parametrized by arclength. -/
noncomputable def trace (s : ℝ) : (G hl).Point :=
  if s ≤ l then (G hl).site e01 s
  else if s ≤ 2*l then (G hl).site e12 (s-l)
  else (G hl).site e02 (3*l-s)

theorem trace_first {s : ℝ} (h : s ≤ l) : trace hl s = (G hl).site e01 s := by simp [trace,h]

theorem trace_second {s : ℝ} (h₀ : l ≤ s) (h₁ : s ≤ 2*l) : trace hl s = (G hl).site e12 (s-l) := by
  rcases h₀.eq_or_lt with rfl | hs
  · rw [trace_first hl le_rfl, sub_self]
    exact ((G hl).site_end e01).trans ((G hl).site_zero e12).symm
  · simp [trace, hs.not_ge, h₁]

theorem trace_third {s : ℝ} (h : 2*l ≤ s) : trace hl s = (G hl).site e02 (3*l-s) := by
  rcases h.eq_or_lt with rfl | hs
  · rw [trace_second hl (by linarith) le_rfl, show 2*l-l=l by ring, show 3*l-2*l=l by ring]
    exact ((G hl).site_end e12).trans ((G hl).site_end e02).symm
  · simp [trace, (show ¬s ≤ l by linarith), hs.not_ge]

private theorem trace_period : trace hl 0 = trace hl (3*l) := by
  rw [trace_first hl hl.le, trace_third hl (by linarith), sub_self,
    (G hl).site_zero e01, (G hl).site_zero e02]
  rfl

theorem phase_trace {s : ℝ} (hs : s ∈ Icc 0 (3*l)) : phase hl (trace hl s) = (s : AddCircle (3*l)) := by
  rcases le_or_gt s l with h₁ | h₁
  · rw [trace_first hl h₁, phase_site hl e01 ⟨hs.1,h₁⟩]
    simp [edgePhase]
  rcases le_or_gt s (2*l) with h₂ | h₂
  · rw [trace_second hl h₁.le h₂, phase_site hl e12 ⟨by linarith, by linarith⟩]
    simp [edgePhase]
  · rw [trace_third hl h₂.le, phase_site hl e02 ⟨by linarith only [hs.2], by linarith⟩]
    change ((-(3*l-s) : ℝ) : AddCircle (3*l)) = ↑s
    rw [neg_sub, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

private def forwardBound {X : Type*} [MetricSpace X] (f : ℝ → X) (a b : ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → dist (f x) (f y) ≤ y-x

private theorem join_bound {X : Type*} [MetricSpace X] {f : ℝ → X} {a b c : ℝ}
    (h₀ : forwardBound f a b) (h₁ : forwardBound f b c) : forwardBound f a c := by
  intro x y hx hxy hy
  rcases le_or_gt y b with h | h
  · exact h₀ x y hx hxy h
  rcases le_or_gt b x with k | k
  · exact h₁ x y k hxy hy
  linarith only [dist_triangle (f x) (f b) (f y), h₀ x b hx k.le le_rfl, h₁ b y le_rfl h.le hy]

private theorem trace_bound : forwardBound (trace hl) 0 (3*l) := by
  apply join_bound (b := 2*l)
  · apply join_bound (b := l)
    · intro x y hx hxy hy
      rw [trace_first hl (hxy.trans hy), trace_first hl hy,
        (G hl).dist_site e01 ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩,
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    · intro x y hx hxy hy
      rw [trace_second hl hx (hxy.trans hy), trace_second hl (hx.trans hxy) hy,
        (G hl).dist_site e12 ⟨by linarith, by change x-l ≤ l; linarith⟩ ⟨by linarith, by change y-l ≤ l; linarith⟩, sub_sub_sub_cancel_right,
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  · intro x y hx hxy hy
    rw [trace_third hl hx, trace_third hl (hx.trans hxy),
      (G hl).dist_site e02 ⟨by linarith, by change 3*l-x ≤ l; linarith⟩ ⟨by linarith, by change 3*l-y ≤ l; linarith⟩,
      show 3*l-x-(3*l-y)=y-x by ring, abs_of_nonneg (sub_nonneg.mpr hxy)]

private theorem circle_distance {p a b : ℝ} (hp : 0 < p) (h : a ≤ b) (hw : b-a ≤ p) :
    dist (a : AddCircle p) (b : AddCircle p) = min (b-a) (p-(b-a)) := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  have hd : 0 ≤ b-a := sub_nonneg.mpr h
  by_cases hh : b-a ≤ p/2
  · rw [min_eq_left (by linarith), (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr
      (by rw [abs_of_nonneg hd, abs_of_pos hp]; exact hh), abs_of_nonneg hd]
  · have hrepl : ((b-a-p : ℝ) : AddCircle p) = ↑(b-a) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hab : |b-a-p| = p-(b-a) := by rw [abs_of_nonpos (sub_nonpos.mpr hw), neg_sub]
    rw [min_eq_right (by linarith), ← hrepl, (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr
      (by rw [hab, abs_of_pos hp]; linarith), hab]

/-- The two arclength routes on the standard circle, for one ordered pair
of real lifts whose difference does not exceed the circumference. -/
theorem circle_dist_min {p a b : ℝ} (hp : 0 < p) (h : a ≤ b) (hw : b-a ≤ p) :
    dist (a : AddCircle p) (b : AddCircle p) = min (b-a) (p-(b-a)) := circle_distance hp h hw

private theorem trace_dist_ordered {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 3*l) :
    dist (trace hl s) (trace hl t) = dist (s : AddCircle (3*l)) (t : AddCircle (3*l)) := by
  apply le_antisymm
  · rw [circle_distance (by linarith : 0 < 3*l) hst (by linarith)]
    refine le_min (trace_bound hl s t hs hst ht) ?_
    have left := trace_bound hl 0 s le_rfl hs (hst.trans ht)
    have right := trace_bound hl t (3*l) (hs.trans hst) ht le_rfl
    rw [← trace_period hl] at right
    have h := dist_triangle (trace hl s) (trace hl 0) (trace hl t)
    rw [dist_comm (trace hl s) (trace hl 0), dist_comm (trace hl 0) (trace hl t)] at h
    linarith only [left,right,h]
  · simpa only [phase_trace hl ⟨hs,hst.trans ht⟩, phase_trace hl ⟨hs.trans hst,ht⟩] using
      phase_nonexpansive hl (trace hl s) (trace hl t)

theorem trace_dist {s t : ℝ} (hs : s ∈ Icc 0 (3*l)) (ht : t ∈ Icc 0 (3*l)) :
    dist (trace hl s) (trace hl t) = dist (s : AddCircle (3*l)) (t : AddCircle (3*l)) := by
  rcases le_total s t with h | h
  · exact trace_dist_ordered hl hs.1 h ht.2
  · rw [dist_comm, dist_comm (s : AddCircle (3*l))]
    exact trace_dist_ordered hl ht.1 h hs.2

noncomputable def representative (u : AddCircle (3*l)) : ℝ :=
  letI : Fact (0 < 3*l) := ⟨mul_pos (by norm_num) hl⟩
  (AddCircle.equivIco (3*l) 0 u).val

private theorem representative_spec (u : AddCircle (3*l)) :
    representative hl u ∈ Icc 0 (3*l) ∧ ((representative hl u : ℝ) : AddCircle (3*l)) = u := by
  let _ : Fact (0 < 3*l) := ⟨mul_pos (by norm_num) hl⟩
  have h := (AddCircle.equivIco (3*l) 0 u).property
  exact ⟨⟨h.1,h.2.le.trans (zero_add _).le⟩, AddCircle.coe_equivIco⟩

noncomputable def embedding (u : AddCircle (3*l)) : (G hl).Point := trace hl (representative hl u)

theorem embedding_isometry : Isometry (embedding hl) := by
  apply Isometry.of_dist_eq
  intro u v
  exact (trace_dist hl (representative_spec hl u).1 (representative_spec hl v).1).trans
    (congrArg₂ dist (representative_spec hl u).2 (representative_spec hl v).2)

theorem embedding_coe {s : ℝ} (hs : s ∈ Icc 0 (3*l)) : embedding hl (s : AddCircle (3*l)) = trace hl s := by
  apply dist_eq_zero.mp
  unfold embedding
  rw [trace_dist hl (representative_spec hl _).1 hs, (representative_spec hl _).2, dist_self]

theorem phase_embedding (u : AddCircle (3*l)) : phase hl (embedding hl u) = u :=
  (phase_trace hl (representative_spec hl u).1).trans (representative_spec hl u).2

private theorem affine_arc_dist {d a : ℝ} (hd : |d| ≤ 3*l/2) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (embedding hl ↑(a+s*d)) (embedding hl ↑(a+t*d)) = |s-t| * |d| := by
  have hp : 0 < 3*l := by positivity
  have hst : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1,ht.2],by linarith only [hs.2,ht.1]⟩
  have he : a+s*d-(a+t*d) = (s-t)*d := by ring
  rw [(embedding_isometry hl).dist_eq, dist_eq_norm, ← AddCircle.coe_sub,he]
  apply ((AddCircle.norm_coe_eq_abs_iff (3*l) hp.ne').mpr ?_).trans (abs_mul _ _)
  rw [abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_left (abs_nonneg d) hst).trans hd

/-- Two actual minimizing geodesics from the midpoint to p. One passes
through vertex 0 at time 1/3 and the other through vertex 1 at that time. -/
theorem two_geodesics :
    ∃ γ₀ γ₁ : ℝ → (G hl).Point,
      EVIPaper.Sec2.IsGeodesicBetween γ₀ (midpoint hl) (vertex hl 2) ∧
      EVIPaper.Sec2.IsGeodesicBetween γ₁ (midpoint hl) (vertex hl 2) ∧
      γ₀ (1/3) = vertex hl 0 ∧ γ₁ (1/3) = vertex hl 1 ∧ γ₀ ≠ γ₁ := by
  let g (d t : ℝ) := embedding hl ((l/2+t*d : ℝ) : AddCircle (3*l))
  have hg (d : ℝ) (hd : |d| ≤ 3*l/2) : EVIPaper.Sec2.IsGeodesic (g d) := by
    refine ⟨fun s hs t ht ↦ ?_⟩
    dsimp only [g]
    rw [affine_arc_dist hl (a := l/2) hd hs ht,
      affine_arc_dist hl (a := l/2) hd (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
        (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),zero_sub,abs_neg,abs_one,one_mul,abs_sub_comm t s]
  have start (d : ℝ) : g d 0 = midpoint hl := by
    simp only [g,zero_mul,add_zero]
    rw [embedding_coe hl ⟨by linarith, by linarith⟩, trace_first hl (by linarith)]
  have at₀ : embedding hl (0 : AddCircle (3*l)) = vertex hl 0 := by
    change embedding hl ((0:ℝ) : AddCircle (3*l)) = _
    rw [embedding_coe hl ⟨le_rfl,by linarith⟩,trace_first hl hl.le]
    exact (G hl).site_zero e01
  have at₁ : embedding hl (l : AddCircle (3*l)) = vertex hl 1 := by
    rw [embedding_coe hl ⟨hl.le,by linarith⟩,trace_first hl le_rfl]
    exact (G hl).site_end e01
  have at₂ : embedding hl ((2*l : ℝ) : AddCircle (3*l)) = vertex hl 2 := by
    rw [embedding_coe hl ⟨by linarith,by linarith⟩,trace_second hl (by linarith) le_rfl,show 2*l-l=l by ring]
    exact (G hl).site_end e12
  have negend : g (-(3*l/2)) 1 = vertex hl 2 := by
    change embedding hl ↑(l/2+1* -(3*l/2)) = _
    rw [show l/2+1* -(3*l/2) = 2*l-3*l by ring,AddCircle.coe_sub,AddCircle.coe_period,sub_zero,at₂]
  have posend : g (3*l/2) 1 = vertex hl 2 := by
    change embedding hl ↑(l/2+1*(3*l/2)) = _
    rw [show l/2+1*(3*l/2) = 2*l by ring,at₂]
  have negthird : g (-(3*l/2)) (1/3) = vertex hl 0 := by
    change embedding hl ↑(l/2+1/3* -(3*l/2)) = _
    rw [show l/2+1/3* -(3*l/2) = 0 by ring,AddCircle.coe_zero,at₀]
  have posthird : g (3*l/2) (1/3) = vertex hl 1 := by
    change embedding hl ↑(l/2+1/3*(3*l/2)) = _
    rw [show l/2+1/3*(3*l/2) = l by ring,at₁]
  have hn : 0 ≤ 3*l/2 := by positivity
  refine ⟨_,_,⟨hg _ (by rw [abs_neg,abs_of_nonneg hn]),start _,negend⟩,
    ⟨hg _ (abs_of_nonneg hn).le,start _,posend⟩,negthird,posthird,?_⟩
  intro he
  have heq := negthird.symm.trans ((congrFun he (1/3)).trans posthird)
  exact (by decide : (0 : Fin 4) ≠ 1) (EquilateralGraph.Point.vertex.inj heq)

theorem embedding_range : range (embedding hl) =
    ((G hl).linkEdge e01).points ∪ ((G hl).linkEdge e12).points ∪ ((G hl).linkEdge e02).points := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    let s := representative hl u
    have hs := (representative_spec hl u).1
    change trace hl s ∈ ((G hl).linkEdge e01).points ∪ ((G hl).linkEdge e12).points ∪ ((G hl).linkEdge e02).points
    rcases le_or_gt s l with h | h
    · exact Or.inl (Or.inl ⟨s,⟨hs.1,h⟩,(trace_first hl h).symm⟩)
    rcases le_or_gt s (2*l) with k | k
    · exact Or.inl (Or.inr ⟨s-l,⟨by linarith,by change s-l ≤ l; linarith⟩,(trace_second hl h.le k).symm⟩)
    · have hlast : s ≤ 3*l := hs.2
      exact Or.inr ⟨3*l-s,⟨by linarith,by change 3*l-s ≤ l; linarith⟩,(trace_third hl k.le).symm⟩
  · rintro ((⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
    · have hs' : s ∈ Icc 0 l := hs
      exact ⟨↑s,(embedding_coe hl ⟨hs'.1,by linarith only [hs'.2,hl]⟩).trans (trace_first hl hs'.2)⟩
    · have hs' : s ∈ Icc 0 l := hs
      refine ⟨↑(l+s), ?_⟩
      rw [embedding_coe hl ⟨by linarith only [hs'.1,hl],by linarith only [hs'.2,hl]⟩,
        trace_second hl (by linarith only [hs'.1]) (by linarith only [hs'.2]), add_sub_cancel_left]
      rfl
    · have hs' : s ∈ Icc 0 l := hs
      refine ⟨↑(3*l-s), ?_⟩
      rw [embedding_coe hl ⟨by linarith only [hs'.2,hl],by linarith only [hs'.1]⟩,
        trace_third hl (by linarith only [hs'.2]), sub_sub_cancel]
      rfl

noncomputable def retraction (u : (G hl).Point) : (G hl).Point := embedding hl (phase hl u)

theorem retraction_nonexpansive (u v : (G hl).Point) : dist (retraction hl u) (retraction hl v) ≤ dist u v :=
  ((embedding_isometry hl).dist_eq _ _).le.trans (phase_nonexpansive hl u v)

theorem retraction_fixes {u : (G hl).Point} (hu : u ∈ range (embedding hl)) : retraction hl u = u := by
  obtain ⟨u,rfl⟩ := hu
  exact congrArg (embedding hl) (phase_embedding hl u)

end CurvatureSign.GraphCone.TetrahedralCycle
