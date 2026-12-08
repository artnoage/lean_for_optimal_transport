module

public import CurvatureSign.GraphCones.ThetaArrival

/-!
# The theta arrival obstruction in each apex ball

For each fixed comparison modulus and radius we choose the observer first.
All smaller meshes after a threshold depending on the quadratic allowance fail
the pure arrival test, for every pair of geodesic arms and all three credits.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

/-- Data for a failure of the static test on an exact incoming step, including
existence of all three endpoint geodesics and freedom of choice of the arms. -/
structure PureTestFailure {X : Type*} [MetricSpace X] (φ : X → EReal) (K : Set X)
    (S : X → X → X → ℝ) (lam τ C : ℝ) (a x b w : X) : Prop where
  points : a ∈ K ∧ x ∈ K ∧ b ∈ K ∧ w ∈ K
  exact_step : IsMMStep φ τ a x
  geodesics : ∃ ξ ζ η, IsGeodesicBetween ξ x a ∧ IsGeodesicBetween ζ x b ∧ IsGeodesicBetween η x w
  failure : ∀ ξ ζ η, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b →
    ∀ (I : Set ℝ), τ ∈ I → ∀ B, ExactStepCredit φ lam I a x w ξ η B →
      ∀ L, ¬StaticTestAt K S L C B a x b w ξ ζ

namespace GraphCone.ThetaBook

variable (T : ThetaBook)

theorem arrival_radii (i : Fin T.m) {s : ℝ} (hs : 0 < s) :
    radius (T.anchor (s*T.epsilon)) ≤ s ∧ radius (T.arrivalPoint i s) ≤ 2*s ∧
      radius (T.chartPoint i (s*T.epsilon) (2*s)) ≤ 3*s := by
  let a := T.anchor (s*T.epsilon)
  let x := T.arrivalPoint i s
  let b := T.chartPoint i (s*T.epsilon) (2*s)
  obtain ⟨hxa,hxb,_⟩ := T.arrival_arms i T.epsilon_spec.1.le hs
  change dist x a = s at hxa
  change dist x b = s at hxb
  have ha : radius a ≤ s := by
    change radius (rayPoint _ (s*T.epsilon)) ≤ s
    rw [rayPoint,radius_scale (mul_nonneg hs.le T.epsilon_spec.1.le),radius_unitLift,mul_one]
    exact mul_le_of_le_one_right hs.le (by linarith only [T.epsilon_spec.2.1])
  have hx := dist_triangle x a apex
  rw [dist_apex_right,dist_apex_right,hxa] at hx
  have hb := dist_triangle b x apex
  rw [dist_apex_right,dist_apex_right,dist_comm b x,hxb] at hb
  exact ⟨ha,by linarith only [hx,ha],by linarith only [hb,hx,ha]⟩

theorem arrival_Fsq_le {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ ≤ σ) :
    Fsq (T.arrivalPoint T.observerPage σ) (T.arrivalPoint T.firstPage τ) ≤ 8*σ^2 := by
  let x := T.arrivalPoint T.firstPage τ
  let w := T.arrivalPoint T.observerPage σ
  have h := dist_triangle x apex w
  rw [dist_apex_right,dist_apex_left] at h
  have hx := (T.arrival_radii T.firstPage hτ).2.1
  have hw := (T.arrival_radii T.observerPage (hτ.trans_le hτσ)).2.1
  have hd : dist x w ≤ 4*σ := by change radius x ≤ _ at hx; change radius w ≤ _ at hw; linarith only [hx,hw,h,hτσ]
  change 1/2*dist x w^2 ≤ 8*σ^2
  linarith only [(sq_le_sq₀ dist_nonneg (by linarith only [hτ,hτσ] : 0 ≤ 4*σ)).mpr hd]

/-- A positive scale below b that absorbs any fixed linear coefficient. -/
theorem exists_small_scale {b e : ℝ} (hb : 0 < b) (he : 0 < e) (D : ℝ) :
    ∃ s > 0, s < b ∧ D*s < e := by
  have hD : 0 < |D|+1 := by linarith only [abs_nonneg D]
  let m := min b (e/(|D|+1))
  have hm : 0 < m := lt_min hb (div_pos he hD)
  have hm' := half_lt_self hm
  have hdiv : m/2 < e/(|D|+1) := hm'.trans_le (min_le_right _ _)
  have hs := (lt_div_iff₀ hD).mp hdiv
  refine ⟨m/2,half_pos hm,hm'.trans_le (min_le_left _ _),?_⟩
  rw [mul_comm] at hs
  exact (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self D] : D ≤ |D|+1) (half_pos hm).le).trans_lt hs

/-- The scale hypotheses are separated from the mesh so that the same observer
can also be used for a departure node. -/
theorem arrival_failure_at_scale {R lam σ : ℝ} (hσ : 0 < σ) (hR : 3*σ < R)
    (hsmall : 8*(max 0 (-lam))*σ < T.normalFactor^2) (C : ℝ) :
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      PureTestFailure (fun y ↦ (T.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
        (T.anchor (τ*T.epsilon)) (T.arrivalPoint T.firstPage τ)
        (T.chartPoint T.firstPage (τ*T.epsilon) (2*τ)) (T.arrivalPoint T.observerPage σ) := by
  let ell := max 0 (-lam)
  let v := T.normalFactor
  have he : 0 < σ*v^2 := mul_pos hσ (sq_pos_of_pos T.factors_pos.2)
  have hD : 0 ≤ 1/2+2*|C| := by linarith only [abs_nonneg C]
  obtain ⟨τ₀,h₀,h₀σ,hmesh⟩ := exists_small_scale hσ he (1/2+2*|C|)
  refine ⟨τ₀,h₀,fun τ hτ ht ↦ ?_⟩
  let a := T.anchor (τ*T.epsilon)
  let x := T.arrivalPoint T.firstPage τ
  let b := T.chartPoint T.firstPage (τ*T.epsilon) (2*τ)
  let w := T.arrivalPoint T.observerPage σ
  have hτσ := (ht.trans h₀σ).le
  obtain ⟨ha,hx,hb⟩ := T.arrival_radii T.firstPage hτ
  have hw := (T.arrival_radii T.observerPage hσ).2.1
  obtain ⟨hxa,hxb,harms,hturn⟩ := T.arrival_arms T.firstPage T.epsilon_spec.1.le hτ
  change dist x a = τ at hxa
  change dist x b = τ at hxb
  have hstep := T.arrival_exact (i := T.firstPage) (by change 0 < 2; decide) hτ
  refine ⟨?_,hstep,?_,?_⟩
  · simp only [Metric.mem_ball,dist_apex_right]
    exact ⟨by linarith only [ha,hτσ,hσ,hR],by linarith only [hx,hτσ,hσ,hR],
      by linarith only [hb,hτσ,hR],by linarith only [hw,hσ,hR]⟩
  · obtain ⟨ξ,ζ,hξ,hζ⟩ := harms
    obtain ⟨η,hη⟩ := T.graph.finiteMetricLink.cone_geodesic.exists_geodesic x w
    exact ⟨ξ,ζ,η,hξ,hζ,hη⟩
  intro ξ ζ η hξ hζ I hI B hB L
  apply not_staticTestAt_of_cap_lt (fun _ ↦ EReal.coe_ne_bot _) hτ hI
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) hstep _ hB
  have hex : observedIncrement a x w + τ^2/2 - τ*(T.energy w - T.energy x) = 2*τ*σ*v^2 :=
    T.arrival_excess hτ hσ
  have hweak : ell*Fsq w x < σ*v^2 := calc
    ell*Fsq w x ≤ ell*(8*σ^2) := mul_le_mul_of_nonneg_left (T.arrival_Fsq_le hτ hτσ) (le_max_left _ _)
    _ = (8*ell*σ)*σ := by ring
    _ < v^2*σ := mul_lt_mul_of_pos_right hsmall hσ
    _ = _ := mul_comm _ _
  have hquad : (1/2+2*C)*τ < σ*v^2 := calc
    _ ≤ (1/2+2*|C|)*τ := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) hτ.le
    _ ≤ (1/2+2*|C|)*τ₀ := mul_le_mul_of_nonneg_left ht.le hD
    _ < _ := hmesh
  change τ*((T.energy w : EReal).toReal-(T.energy x : EReal).toReal+ell*Fsq w x) +
    C*(sqrt (DeltaSq ξ ζ)+dist a x^2+dist x b^2) < assignedIncrement (fun _ _ _ ↦ 0) a x b w
  rw [hturn ξ ζ hξ hζ,sqrt_zero,dist_comm a x,hxa,hxb,EReal.toReal_coe,EReal.toReal_coe,
    assignedIncrement,sub_zero,add_zero]
  linarith only [hex,mul_lt_mul_of_pos_left hweak hτ,mul_lt_mul_of_pos_left hquad hτ]

theorem arrival_failure_in_every_ball {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, T.arrivalPoint T.observerPage σ ∈ Metric.ball apex R ∧
      ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
        PureTestFailure (fun y ↦ (T.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
          (T.anchor (τ*T.epsilon)) (T.arrivalPoint T.firstPage τ)
          (T.chartPoint T.firstPage (τ*T.epsilon) (2*τ)) (T.arrivalPoint T.observerPage σ) := by
  obtain ⟨σ,hσ,hball,hsmall⟩ := exists_small_scale (show 0 < R/3 by linarith)
    (sq_pos_of_pos T.factors_pos.2) (8*max 0 (-lam))
  refine ⟨σ,hσ,?_,T.arrival_failure_at_scale hσ (by linarith only [hball]) hsmall⟩
  rw [Metric.mem_ball,dist_apex_right]
  linarith only [(T.arrival_radii T.observerPage hσ).2.1,hσ,hball]

end GraphCone.ThetaBook
end CurvatureSign
