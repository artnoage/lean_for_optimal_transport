module

public import CurvatureSign.Complexes.SimplicialLinkCompact
public import CurvatureSign.Complexes.ChartTransfer
public import EVIPaper.Found.G.ConeGeodesicCorrespondence
public import EVIPaper.Found.G.PhysicalBallCone

/-!
# Geodesics of the uncapped angular components

A cone chord projects to a base geodesic when the endpoint angle is less than π.
Finite angular strings then give paths of speed arbitrarily close to the uncapped
component distance. Compactness gives a minimizing geodesic at every distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone
open scoped NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point} {u₀ : K.UnitDirection o}

/-- Every pair in the capped link at distance strictly below π is joined by a geodesic. -/
theorem exists_link_geodesic_of_dist_lt_pi (x y : K.AngularLink o) (hπ : dist x y < π) :
    ∃ γ : ℝ → K.AngularLink o, IsGeodesicBetween γ x y := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hz | hd
  · have eq : x = y := dist_eq_zero.mp hz.symm
    exact ⟨_, isGeodesic_const x, rfl, eq⟩
  let C := metricConeOfDiam x (fun p q ↦ (K.linkAngle_mem p.direction q.direction).2)
  obtain ⟨r, hr, e, he⟩ := K.exists_intrinsic_cone_chart o
  have large : 0 < 12*r := by linarith
  have rad (p : K.AngularLink o) : radius (C.scale r p) = r := by
    simp [C, radius_scale hr.le]
  let conePoint (p : K.AngularLink o) :
      Metric.ball (apex : PhysicalCone (K.AngularLink o)) (12*r) :=
    ⟨C.scale r p, by rw [Metric.mem_ball, dist_apex_right, rad]; linarith⟩
  let point (p : K.AngularLink o) := (e.symm (conePoint p)).val
  have img (p : K.AngularLink o) : coneChartMap e (point p) = C.scale r p := by
    simp only [point, coneChartMap, dite_eq_left (e.symm (conePoint p)).property]
    exact congrArg Subtype.val (e.apply_symm_apply (conePoint p))
  have small (p : K.AngularLink o) : point p ∈ Metric.ball o (2*r) := by
    have H := coneChartMap_radius e large he (e.symm (conePoint p)).property
    change radius (coneChartMap e (point p)) = dist (point p) o at H
    rw [img, rad] at H
    rw [Metric.mem_ball, ← H]
    linarith
  obtain ⟨γ, hg⟩ := K.geodesicRealization.exists_geodesic (point x) (point y)
  have inside := (chord_in_double_ball hg (small x) (small y)).mono_right
    (Metric.ball_subset_ball (show 2*(2*r) ≤ 12*r by linarith))
  have chord := chart_geodesic (coneChartMap_dist e) hg inside
  rw [img, img] at chord
  obtain ⟨σ, hσ, _⟩ := C.project_positive_geodesic hr hr hd hπ chord
  exact ⟨σ, hσ⟩

/-- At angular distance less than π, a shortest capped-link path also has its
exact constant speed in the full component metric. -/
theorem exists_component_geodesic_of_angle_lt_pi (x y : K.AngularComponent u₀)
    (hπ : K.linkAngle x.direction y.direction < π) :
    ∃ γ : ℝ → K.AngularComponent u₀, IsGeodesicBetween γ x y := by
  let a : K.AngularLink o := ⟨x.direction⟩
  let b : K.AngularLink o := ⟨y.direction⟩
  have hab : dist a b < π := hπ
  obtain ⟨σ, hσ⟩ := K.exists_link_geodesic_of_dist_lt_pi a b hab
  have short {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      dist (σ s) (σ t) < π := by
    rw [hσ.1.dist_eq s hs t ht, hσ.2.1, hσ.2.2]
    have bound : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    exact (mul_le_of_le_one_left dist_nonneg bound).trans_lt hab
  have conn (t : ℝ) (ht : t ∈ Icc 0 1) : K.InSameAngularComponent u₀ (σ t).direction := by
    have h := short zero_mem_unit ht
    rw [hσ.2.1] at h
    exact .trans _ _ _ x.connected (K.inSameAngularComponent_of_linkAngle_lt_pi h)
  let γ (t : ℝ) : K.AngularComponent u₀ := if ht : t ∈ Icc 0 1 then ⟨_,conn t ht⟩ else x
  have atTime {t : ℝ} (ht : t ∈ Icc 0 1) : (γ t).direction = (σ t).direction := by
    simp only [γ, dite_eq_left ht]
  have start : γ 0 = x := AngularComponent.ext ((atTime zero_mem_unit).trans
    (congrArg AngularLink.direction hσ.2.1))
  have stop : γ 1 = y := AngularComponent.ext ((atTime one_mem_unit).trans
    (congrArg AngularLink.direction hσ.2.2))
  refine ⟨γ, ⟨fun s hs t ht ↦ ?_⟩, start, stop⟩
  have hst : K.linkAngle (γ s).direction (γ t).direction < π := by
    rw [atTime hs, atTime ht]
    exact short hs ht
  rw [start, stop, AngularComponent.dist_eq_of_angle_lt_pi K _ _ hst,
    AngularComponent.dist_eq_of_angle_lt_pi K _ _ hπ, atTime hs, atTime ht]
  change dist (σ s) (σ t) = |t-s| * dist a b
  rw [hσ.1.dist_eq s hs t ht, hσ.2.1, hσ.2.2]

private theorem run_geodesic_on_interval {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hg : IsGeodesicBetween γ x y) {L : ℝ} (hd : dist x y ≤ L) :
    ∃ f : ℝ → X, f 0 = x ∧ f L = y ∧ LipschitzOnWith 1 f (Icc 0 L) := by
  rcases (dist_nonneg.trans hd).eq_or_lt with hz | hL
  · have eq := dist_le_zero.mp (hd.trans_eq hz.symm)
    exact ⟨fun _ ↦ x, rfl, eq, (LipschitzWith.const' (K := 1) x).lipschitzOnWith⟩
  have mem {a : ℝ} (ha : a ∈ Icc 0 L) : a/L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hL.le, (div_le_one hL).mpr ha.2⟩
  refine ⟨fun a ↦ γ (a/L), by simpa only [zero_div] using hg.2.1,
    by simpa only [div_self hL.ne'] using hg.2.2, ?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  calc dist (γ (a/L)) (γ (b/L)) = |b-a|/L * dist x y := by
         rw [hg.1.dist_eq _ (mem ha) _ (mem hb), hg.2.1, hg.2.2, ← sub_div, abs_div, abs_of_pos hL]
       _ ≤ |b-a|/L * L := mul_le_mul_of_nonneg_left hd (div_nonneg (abs_nonneg _) hL.le)
       _ = (↑(1 : ℝ≥0) : ℝ) * dist a b := by
         rw [div_mul_cancel₀ _ hL.ne', NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]

/-- Every finite angular arc string interpolates inside its component to a path of speed
at most one on the interval whose length is the angular string length. -/
theorem AngularArcString.exists_component_path {u v : K.UnitDirection o} {l : ℝ}
    (h : K.AngularArcString o u v l) (hu : K.InSameAngularComponent u₀ u) :
    ∃ hv : K.InSameAngularComponent u₀ v, ∃ f : ℝ → K.AngularComponent u₀,
      f 0 = ⟨u,hu⟩ ∧ f l = ⟨v,hv⟩ ∧ LipschitzOnWith 1 f (Icc 0 l) := by
  revert hu
  induction h with
  | nil u =>
    intro hu
    let x : K.AngularComponent u₀ := ⟨u,hu⟩
    exact ⟨hu, fun _ ↦ x, rfl, rfl, (LipschitzWith.const' (K := 1) x).lipschitzOnWith⟩
  | @cons u v w l s hsu hsv hθ tail ih =>
    intro hu
    have hv : K.InSameAngularComponent u₀ v := .trans _ _ _ hu (.rel _ _ ⟨s,hsu,hsv,hθ⟩)
    let x : K.AngularComponent u₀ := ⟨u,hu⟩
    let y : K.AngularComponent u₀ := ⟨v,hv⟩
    have edge := AngularArcString.single K s hsu hsv hθ
    have short := (K.linkAngle_le_string (edge.toAngularString K)).trans_lt hθ
    obtain ⟨γ,hg⟩ := K.exists_component_geodesic_of_angle_lt_pi x y short
    have hd : dist x y ≤ K.faceAngle s u.val v.val := K.componentDist_le_arcString edge
    obtain ⟨f, f₀, f₁, hf⟩ := run_geodesic_on_interval hg hd
    obtain ⟨hw, g, g₀, g₁, hgp⟩ := ih hv
    obtain ⟨p, p₀, p₁, hp⟩ := join_lipschitz_intervals (dist_nonneg.trans hd)
      ((tail.toAngularString K).length_nonneg K) (f₁.trans g₀.symm) hf hgp
    exact ⟨hw, p, p₀.trans f₀, p₁.trans g₁, hp⟩

/-- Each component with its full angular string metric is a geodesic space,
also when its diameter exceeds π. -/
theorem angularComponentGeodesicSpace (u₀ : K.UnitDirection o) :
    GeodesicSpace (K.AngularComponent u₀) where
  exists_geodesic x y := by
    apply geodesic_of_approximate_lipschitz_paths
    intro L hL
    have ne : ∃ l, K.AngularArcString o x.direction y.direction l :=
      (K.inSameAngularComponent_iff_exists_arcString).1
        (.trans _ _ _ (.symm _ _ x.connected) y.connected)
    obtain ⟨l, h, near⟩ := exists_lt_of_csInf_lt (s := {b | K.AngularArcString o x.direction y.direction b}) ne hL
    obtain ⟨_, f, h₀, h₁, hf⟩ := h.exists_component_path K x.connected
    have nonneg := (h.toAngularString K).length_nonneg K
    have mem (t : unitInterval) : (t:ℝ)*l ∈ Icc 0 l :=
      ⟨mul_nonneg t.property.1 nonneg, (mul_le_mul_of_nonneg_right t.property.2 nonneg).trans_eq (one_mul _)⟩
    refine ⟨fun t ↦ f ((t:ℝ)*l), ?_, ?_, fun s t ↦ ?_⟩
    · change f (0*l) = x
      rwa [zero_mul]
    · change f (1*l) = y
      rwa [one_mul]
    · calc _ ≤ dist s t*l := by
             simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, ← sub_mul, abs_mul,
               abs_of_nonneg nonneg] using hf.dist_le_mul _ (mem s) _ (mem t)
           _ ≤ _ := mul_le_mul_of_nonneg_left near.le dist_nonneg

end CurvatureSign.FiniteEuclideanComplex

