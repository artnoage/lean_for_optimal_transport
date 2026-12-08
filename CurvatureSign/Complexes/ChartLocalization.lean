module

public import CurvatureSign.Complexes.Observer
public import CurvatureSign.Complexes.TurnMidpoint

/-!
# Transporting the turn estimate through a cone chart at the node

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Total coordinates for a cone-ball isometry. Only their restriction to the chart
will be used to measure distances or evaluate a potential on the complex. -/
noncomputable def coneChartMap {Γ : Type*} [MetricSpace Γ] {o : X} {R : ℝ}
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R) (p : X) : PhysicalCone Γ := by
  classical
  exact if h : p ∈ Metric.ball o R then (e ⟨p,h⟩).val else apex

theorem coneChartMap_dist {Γ : Type*} [MetricSpace Γ] {o : X} {R : ℝ}
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (p : X) (hp : p ∈ Metric.ball o R) (q : X) (hq : q ∈ Metric.ball o R) :
    dist (coneChartMap e p) (coneChartMap e q) = dist p q := by
  simpa only [coneChartMap, dite_eq_left hp, dite_eq_left hq, Subtype.dist_eq] using
    e.dist_eq ⟨p,hp⟩ ⟨q,hq⟩

theorem coneChartMap_center {Γ : Type*} [MetricSpace Γ] {o : X} {R : ℝ}
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R) (hR : 0 < R)
    (ho : (e ⟨o, Metric.mem_ball_self hR⟩).val = apex) : coneChartMap e o = apex := by
  simpa only [coneChartMap, dite_eq_left (Metric.mem_ball_self hR)] using ho

/-- A distance-preserving chart carries a prescribed geodesic in its domain
to a prescribed geodesic at the same speed. -/
theorem chart_geodesic {f : X → Y} {S : Set X}
    (hi : ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = dist p q)
    {ξ : ℝ → X} {x a : X} (hξ : IsGeodesicBetween ξ x a) (hS : MapsTo ξ (Icc 0 1) S) :
    IsGeodesicBetween (f ∘ ξ) (f x) (f a) := by
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, congrArg f hξ.2.1, congrArg f hξ.2.2⟩
  simp only [Function.comp_apply, hi _ (hS hs) _ (hS ht),
    hi _ (hS zero_mem_unit) _ (hS one_mem_unit), hξ.1.dist_eq s hs t ht]

/-- A chart need only preserve distances on the two initial arms. The full
two-dimensional lower limit and the turn are preserved at the supplied speeds. -/
theorem chart_pairing_turn {f : X → Y} {S : Set X}
    (hi : ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = dist p q)
    {ξ ζ : ℝ → X} (hξ : MapsTo ξ (Icc 0 1) S) (hζ : MapsTo ζ (Icc 0 1) S) :
    upProd (f ∘ ξ) (f ∘ ζ) = upProd ξ ζ ∧ DeltaSq (f ∘ ξ) (f ∘ ζ) = DeltaSq ξ ζ := by
  have hp : upProd (f ∘ ξ) (f ∘ ζ) = upProd ξ ζ := by
    apply Filter.liminf_congr
    filter_upwards [eventually_dbl_mem] with p ht
    have hs' := hξ (show p.1 ∈ Icc (0:ℝ) 1 from ⟨ht.1.1.le, ht.1.2⟩)
    have ht' := hζ (show p.2 ∈ Icc (0:ℝ) 1 from ⟨ht.2.1.le, ht.2.2⟩)
    simp only [Theta, Function.comp_apply, hi _ (hξ zero_mem_unit) _ hs',
      hi _ (hζ zero_mem_unit) _ ht', hi _ hs' _ ht']
  exact ⟨hp, by simp only [DeltaSq, Function.comp_apply, hi _ (hξ zero_mem_unit) _ (hξ one_mem_unit),
    hi _ (hζ zero_mem_unit) _ (hζ one_mem_unit), hp]⟩

private theorem shortened_geodesic {x a : X} {ξ : ℝ → X} (hξ : IsGeodesicBetween ξ x a)
    {c : ℝ} (hc : c ∈ Icc 0 1) : IsGeodesicBetween (fun t ↦ ξ (c*t)) x (ξ c) := by
  simpa only [zero_add, sub_zero, mul_comm _ c, hξ.2.1] using hξ.restrict zero_mem_unit hc

theorem turn_shorten_both {ξ ζ : ℝ → X} {x a b : X} (hξ : IsGeodesicBetween ξ x a)
    (hζ : IsGeodesicBetween ζ x b) {c : ℝ} (hc : c ∈ Ioc 0 1) :
    upProd (fun t ↦ ξ (c*t)) (fun t ↦ ζ (c*t)) = c^2 * upProd ξ ζ ∧
    DeltaSq (fun t ↦ ξ (c*t)) (fun t ↦ ζ (c*t)) = c^2 * DeltaSq ξ ζ := by
  have hI : c ∈ Icc (0:ℝ) 1 := ⟨hc.1.le, hc.2⟩
  have hp : upProd (fun t ↦ ξ (c*t)) (fun t ↦ ζ (c*t)) = c^2 * upProd ξ ζ := by
    rw [upProd_shorten_observer (shortened_geodesic hξ hI) hζ hc.1,
      upProd_comm _ ζ, upProd_shorten_observer hζ hξ hc.1, upProd_comm ζ ξ]
    ring
  refine ⟨hp, ?_⟩
  simp only [DeltaSq, mul_zero, mul_one, hp, hξ.1.dist_zero_left hI, hζ.1.dist_zero_left hI]
  ring

/-- Every metric chord whose endpoints lie in the open s-ball stays in the open 2s-ball. -/
theorem chord_in_double_ball {o : X} {s : ℝ} {a b : X} {γ : ℝ → X}
    (hγ : IsGeodesicBetween γ a b) (ha : a ∈ Metric.ball o s) (hb : b ∈ Metric.ball o s) :
    MapsTo γ (Icc 0 1) (Metric.ball o (2*s)) := by
  intro t ht
  change dist (γ t) o < 2*s
  have h₀ := hγ.1.dist_zero_left ht
  have h₁ := hγ.1.dist_one_right ht
  rw [hγ.2.1, hγ.2.2, dist_comm a (γ t)] at h₀
  rw [hγ.2.1, hγ.2.2] at h₁
  have hab := dist_triangle a o b
  rw [dist_comm o b] at hab
  linarith only [h₀, h₁, hab, Metric.mem_ball.mp ha, Metric.mem_ball.mp hb,
    dist_triangle (γ t) a o, dist_triangle (γ t) b o]

private theorem chord_in_ball_of_quarter {x p q : X} {R : ℝ} (hR : 0 < R)
    {γ : ℝ → X} (hγ : IsGeodesicBetween γ p q)
    (hp : p ∈ Metric.ball x (R/4)) (hq : q ∈ Metric.ball x (R/4)) :
    MapsTo γ (Icc 0 1) (Metric.ball x R) :=
  (chord_in_double_ball hγ hp hq).mono_right (Metric.ball_subset_ball (by linarith))

/-- At any node having a chart isometric to a cone ball, a sufficiently small
common sample of any two ambient geodesics admits a midpoint at exactly εΔ/2
in the ambient metric. The entire joining chord stays in the chart. -/
theorem conical_chart_sample_midpoint {Γ : Type*} [MetricSpace Γ] (g : GeodesicSpace X)
    {x a b : X} {R : ℝ} (hR : 0 < R)
    (e : Metric.ball x R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hcenter : (e ⟨x, Metric.mem_ball_self hR⟩).val = apex)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b) :
    ∃ ε ∈ Ioc (0:ℝ) 1, ∃ β : ℝ → X, IsGeodesicBetween β (ξ ε) (ζ ε) ∧
      MapsTo β (Icc 0 1) (Metric.ball x R) ∧ dist x (β (1/2)) = ε*sqrt (DeltaSq ξ ζ)/2 := by
  classical
  let S := Metric.ball x R
  let f := coneChartMap e
  have hf (p) (hp : p ∈ S) (q) (hq : q ∈ S) : dist (f p) (f q) = dist p q :=
    coneChartMap_dist e p hp q hq
  have hx : x ∈ S := Metric.mem_ball_self hR
  have hf₀ : f x = apex := coneChartMap_center e hR hcenter
  have hr : 0 < R/4 := by positivity
  have near {y : X} {γ : ℝ → X} (hg : IsGeodesicBetween γ x y) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ Metric.ball x (R/4) := by
    have h := tendsto_geodesic_zero hg.1
    rw [hg.2.1] at h
    exact h.eventually (Metric.ball_mem_nhds _ hr)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨ε, hε, ha, hb⟩ := (he.and ((near hξ).and (near hζ))).exists
  have hI : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le,hε.2⟩
  let A (t : ℝ) := ξ (ε*t)
  let B (t : ℝ) := ζ (ε*t)
  have hA : IsGeodesicBetween A x (ξ ε) := shortened_geodesic hξ hI
  have hB : IsGeodesicBetween B x (ζ ε) := shortened_geodesic hζ hI
  have hAS := chord_in_ball_of_quarter hR hA (Metric.mem_ball_self hr) ha
  have hBS := chord_in_ball_of_quarter hR hB (Metric.mem_ball_self hr) hb
  obtain ⟨β, hβ⟩ := g.exists_geodesic (ξ ε) (ζ ε)
  have hβS := chord_in_ball_of_quarter hR hβ ha hb
  refine ⟨ε,hε,β,hβ,hβS,?_⟩
  have hA' := chart_geodesic hf hA hAS
  have hB' := chart_geodesic hf hB hBS
  rw [hf₀] at hA' hB'
  have hβ' := chart_geodesic hf hβ hβS
  have ht := (chart_pairing_turn hf hAS hBS).2.trans (turn_shorten_both hξ hζ hε).2
  have hmid := GraphCone.turn_midpoint_radius hA' hB' one_mem_unit
    (by simpa only [hA'.2.2,hB'.2.2] using hβ' :
      IsGeodesicBetween (f ∘ β) ((f ∘ A) 1) ((f ∘ B) 1))
  rw [ht, sqrt_mul (sq_nonneg _), sqrt_sq hε.1.le, one_mul] at hmid
  rw [← hf x hx _ (hβS (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)), hf₀, dist_apex_left]
  exact hmid

end CurvatureSign
