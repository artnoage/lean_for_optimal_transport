module

public import CurvatureSign.GraphCones.ThetaDepartureMinimizer

/-!
# One observer for both pure tests on the theta cone

Fix the comparison modulus and the apex ball. Shrink the observer radius
until its linear contribution to each excess dominates the quadratic
modulus correction. After fixing the observer and the allowance, every
sufficiently small mesh gives both failures.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

theorem PureTestFailure.arrival_no_joint {X : Type*} [MetricSpace X] {φ : X → EReal}
    {K : Set X} {lam τ : ℝ} {a x b w : X}
    (H : PureTestFailure φ K (fun _ _ _ ↦ 0) lam τ 0 a x b w) {I : Set ℝ} (hI : τ ∈ I) :
    ¬JointComparisonOn φ (-max 0 (-lam)) I a x w := by
  intro h
  obtain ⟨ξ,ζ,η,hξ,hζ,_⟩ := H.geodesics
  apply H.failure ξ ζ η hξ hζ I hI _ (.joint h) 0
  constructor
  · intro i _ j _ v _
    simp
  · rw [assignedIncrement,sub_zero,add_zero,jointCreditValue_eq,zero_mul,add_zero]
    linarith only [sq_nonneg (dist a x)]

namespace GraphCone.ThetaBook

variable (T : ThetaBook)

theorem angle_credit_available {x a w : T.Cone} {lam : ℝ} (hlam : lam ≤ 0) (I : Set ℝ)
    {ξ η : ℝ → T.Cone} (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w) :
    ExactStepCredit (fun y ↦ (T.energy y : EReal)) lam I a x w ξ η (upProd ξ η) := by
  apply ExactStepCredit.angle hξ hη
  apply endpointInequality_mono (lam := 0) _ hlam
  intro _ _ t ht
  have h := (T.energy_convex_on_chord hη.1).2 zero_mem_unit one_mem_unit (sub_nonneg.mpr ht.2) ht.1
    (by ring : 1-t+t=1)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,EReal.toReal_coe,zero_div,zero_mul,sub_zero,
    EReal.coe_le_coe_iff] using h

theorem tangentFactor_le_one : T.tangentFactor ≤ 1 := by
  unfold tangentFactor
  linarith only [mul_nonpos_of_nonneg_of_nonpos T.epsilon_spec.1.le T.cos_neg.le]

theorem departure_failure_at_scale {R lam σ : ℝ} (hσ : 0 < σ) (hR : 3*σ < R)
    (hsmall : max 0 (-lam)*T.normalFactor^2*σ < T.departureSlope*T.normalFactor) (C : ℝ) :
    let d := σ*T.tangentFactor
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      PureTestFailure (fun y ↦ (T.energy y : EReal)) (Metric.ball apex R) observedIncrement lam τ C
        (T.departureAnchor d τ) (T.foot d) (T.departureForward d τ) (T.arrivalPoint T.observerPage σ) := by
  let d := σ*T.tangentFactor
  let V := T.normalFactor
  let n := T.departureSlope
  let k := T.departureSpeed
  let w := T.arrivalPoint T.observerPage σ
  let ell := max 0 (-lam)
  obtain ⟨L,hL,hLip⟩ := T.energy_lipschitz
  have hd : 0 < d := mul_pos hσ T.factors_pos.1
  have hdσ : d ≤ σ := mul_le_of_le_one_right hσ.le T.tangentFactor_le_one
  have hn : 0 < n := T.departureSlope_pos
  have hk : 0 < k := T.departureSpeed_pos
  have hV : 0 < V := T.factors_pos.2
  have hC : 0 ≤ 2*|C| * k^2 := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) (sq_nonneg k)
  let D := 1+n+2*k+2*L+2*|C| * k^2
  let m := min (d/2) (min σ (σ*n*V/2))
  have hm : 0 < m := lt_min (half_pos hd) (lt_min hσ (half_pos (mul_pos (mul_pos hσ hn) hV)))
  obtain ⟨τ₀,h₀,_,hmesh⟩ := exists_small_scale one_pos hm D
  refine ⟨τ₀,h₀,fun τ hτ ht ↦ ?_⟩
  have bound {t : ℝ} (ht₀ : 0 ≤ t) (htD : t ≤ D) : t*τ < m :=
    ((mul_le_mul_of_nonneg_left ht.le ht₀).trans (mul_le_mul_of_nonneg_right htD h₀.le)).trans_lt hmesh
  have halfBound : m ≤ d/2 := min_le_left _ _
  have radiusBound : m ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have excessBound : m ≤ σ*n*V/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hgeometry : τ*(1+n) < d := by
    have h := (bound (t := 1+n) (by linarith only [hn]) (by dsimp only [D]; linarith only [hk,hL,hC])).trans_le halfBound
    linarith only [h,hd]
  have hlocal : 2*(τ*k)+2*τ*L < d/2 := by
    have h := (bound (t := 2*k+2*L) (by linarith only [hk,hL])
      (by dsimp only [D]; linarith only [hn,hC])).trans_le halfBound
    linarith only [h]
  have hshift : τ*k < σ := by
    rw [mul_comm]
    exact (bound hk.le (by dsimp only [D]; linarith only [hn,hk,hL,hC])).trans_le radiusBound
  have hquad : (2*|C| * k^2)*τ < σ*n*V/2 :=
    (bound hC (by dsimp only [D]; linarith only [hn,hk,hL])).trans_le excessBound
  let x := T.foot d
  let a := T.departureAnchor d τ
  let b := T.departureForward d τ
  obtain ⟨hxa,hxb,hab⟩ := T.departure_lengths hτ hgeometry
  change dist x a = τ*k at hxa
  change dist x b = τ*k at hxb
  change dist a b = 2*(τ*k) at hab
  have hastep := T.departure_exact_at hτ hgeometry hL hLip hlocal
  have hx : radius x = d := by
    change radius (rayPoint _ d) = d
    rw [rayPoint,radius_scale hd.le,radius_unitLift,mul_one]
  have ha := dist_triangle a x apex
  have hb := dist_triangle b x apex
  rw [dist_apex_right,dist_apex_right,hx,dist_comm a x,hxa] at ha
  rw [dist_apex_right,dist_apex_right,hx,dist_comm b x,hxb] at hb
  have hw : radius w ≤ 2*σ := (T.arrival_radii T.observerPage hσ).2.1
  refine ⟨?_,hastep,?_,?_⟩
  · change a ∈ Metric.ball apex R ∧ x ∈ _ ∧ b ∈ _ ∧ w ∈ _
    simp only [Metric.mem_ball,dist_apex_right]
    exact ⟨by linarith only [ha,hshift,hdσ,hσ,hR],by linarith only [hx,hdσ,hσ,hR],
      by linarith only [hb,hshift,hdσ,hσ,hR],by linarith only [hw,hσ,hR]⟩
  · have g := T.graph.finiteMetricLink.cone_geodesic
    obtain ⟨ξ,hξ⟩ := g.exists_geodesic x a
    obtain ⟨ζ,hζ⟩ := g.exists_geodesic x b
    obtain ⟨η,hη⟩ := g.exists_geodesic x w
    exact ⟨ξ,ζ,η,hξ,hζ,hη⟩
  intro ξ ζ η hξ hζ I hI B hB Ledge
  apply not_staticTestAt_of_cap_lt (fun _ ↦ EReal.coe_ne_bot _) hτ hI
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) hastep _ hB
  have hturn := zero_turn_at_midpoint hξ hζ (hxa.trans hxb.symm) (by
    change dist a b = dist x a + dist x b
    rw [hab,hxa,hxb]; ring)
  obtain ⟨hF,henergy,hex⟩ := T.departure_increment_exact hσ hτ hgeometry
  change Fsq w x = (σ*V)^2/2 at hF
  change T.energy w = T.energy x at henergy
  change observedIncrement x b w = τ*n*(σ*V)+τ^2*(1+n^2)/2 at hex
  have hweak : ell*Fsq w x < σ*n*V/2 := by
    rw [hF]
    change ell*V^2*σ < n*V at hsmall
    linarith only [mul_lt_mul_of_pos_right hsmall hσ]
  have hquadratic : (2*C*k^2)*τ ≤ (2*|C| * k^2)*τ := by
    gcongr; exact le_abs_self C
  change τ*((T.energy w : EReal).toReal-(T.energy x : EReal).toReal+ell*Fsq w x) +
    C*(sqrt (DeltaSq ξ ζ)+dist a x^2+dist x b^2) < assignedIncrement observedIncrement a x b w
  rw [EReal.toReal_coe,EReal.toReal_coe,henergy,sub_self,zero_add,hturn,sqrt_zero,zero_add,
    dist_comm a x,hxa,hxb,assignedIncrement,sub_self,zero_add,hex]
  have hnon : 0 ≤ τ^2*(1+n^2) := mul_nonneg (sq_nonneg _) (by linarith only [sq_nonneg n])
  linarith only [mul_lt_mul_of_pos_left hweak hτ,mul_lt_mul_of_pos_left (hquadratic.trans_lt hquad) hτ,hnon]

theorem common_observer_failures {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, let w := T.arrivalPoint T.observerPage σ
             let d := σ*T.tangentFactor
             w ∈ Metric.ball apex R ∧ ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
               PureTestFailure (fun y ↦ (T.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
                 (T.anchor (τ*T.epsilon)) (T.arrivalPoint T.firstPage τ)
                 (T.chartPoint T.firstPage (τ*T.epsilon) (2*τ)) w ∧
               PureTestFailure (fun y ↦ (T.energy y : EReal)) (Metric.ball apex R) observedIncrement lam τ C
                 (T.departureAnchor d τ) (T.foot d) (T.departureForward d τ) w := by
  let ell := max 0 (-lam)
  obtain ⟨s,hs,hR',h₁⟩ := exists_small_scale (show 0 < R/3 by linarith) (sq_pos_of_pos T.factors_pos.2) (8*ell)
  obtain ⟨σ,hσ,hσs,h₂⟩ := exists_small_scale hs (mul_pos T.departureSlope_pos T.factors_pos.2) (ell*T.normalFactor^2)
  have hball : 3*σ < R := by linarith only [hR',hσs]
  have harr := (mul_le_mul_of_nonneg_left hσs.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (le_max_left 0 (-lam)))).trans_lt h₁
  refine ⟨σ,hσ,?_,fun C ↦ ?_⟩
  · rw [Metric.mem_ball,dist_apex_right]
    linarith only [(T.arrival_radii T.observerPage hσ).2.1,hσ,hball]
  obtain ⟨ta,ha,hA⟩ := T.arrival_failure_at_scale hσ hball harr C
  obtain ⟨td,hd,hD⟩ := T.departure_failure_at_scale hσ hball h₂ C
  exact ⟨min ta td,lt_min ha hd,fun τ hτ ht ↦ ⟨hA τ hτ (lt_min_iff.mp ht).1,hD τ hτ (lt_min_iff.mp ht).2⟩⟩

/-- The theta arrival triple excludes a joint AGS comparison at the proposed
weaker modulus, for every set of permitted steps containing the test mesh. -/
theorem arrival_no_joint_in_every_ball {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, let w := T.arrivalPoint T.observerPage σ
             w ∈ Metric.ball apex R ∧ ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ → ∀ I : Set ℝ, τ ∈ I →
               ¬JointComparisonOn (fun z ↦ (T.energy z : EReal)) (-max 0 (-lam)) I
                 (T.anchor (τ*T.epsilon)) (T.arrivalPoint T.firstPage τ) w := by
  obtain ⟨σ,hσ,hw,h⟩ := T.common_observer_failures hR lam
  obtain ⟨τ₀,h₀,hfail⟩ := h 0
  exact ⟨σ,hσ,hw,τ₀,h₀,fun τ hτ ht _ hI ↦ ((hfail τ hτ ht).1).arrival_no_joint hI⟩

/-- Localized form retaining both endpoints and the exactness of the step. -/
theorem exact_arrival_no_joint_in_every_ball {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, let w := T.arrivalPoint T.observerPage σ
             w ∈ Metric.ball apex R ∧ ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
               let a := T.anchor (τ*T.epsilon)
               let x := T.arrivalPoint T.firstPage τ
               a ∈ Metric.ball apex R ∧ x ∈ Metric.ball apex R ∧
                 IsMMStep (fun y ↦ (T.energy y : EReal)) τ a x ∧ ∀ I : Set ℝ, τ ∈ I →
                   ¬JointComparisonOn (fun y ↦ (T.energy y : EReal)) (-max 0 (-lam)) I a x w := by
  obtain ⟨σ,hσ,hw,h⟩ := T.common_observer_failures hR lam
  obtain ⟨τ₀,h₀,hfail⟩ := h 0
  refine ⟨σ,hσ,hw,τ₀,h₀,fun τ hτ ht ↦ ?_⟩
  have f := (hfail τ hτ ht).1
  exact ⟨f.points.1,f.points.2.1,f.exact_step,fun _ hI ↦ f.arrival_no_joint hI⟩

/-- In the same ball, every mesh below R/2 has two distinct ambient global
minimizers from the moving anchor. -/
theorem two_minimizers_in_ball {R τ : ℝ} (hτ : 0 < τ) (hR : τ < R/2) :
    let a := T.anchor (τ*T.epsilon)
    let x := T.arrivalPoint T.firstPage τ
    let y := T.arrivalPoint T.observerPage τ
    a ∈ Metric.ball apex R ∧ x ∈ Metric.ball apex R ∧ y ∈ Metric.ball apex R ∧ x ≠ y ∧
      IsMMStep (fun z ↦ (T.energy z : EReal)) τ a x ∧ IsMMStep (fun z ↦ (T.energy z : EReal)) τ a y := by
  dsimp only
  simp only [Metric.mem_ball,dist_apex_right]
  obtain ⟨ha,hx,_⟩ := T.arrival_radii T.firstPage hτ
  have hy := (T.arrival_radii T.observerPage hτ).2.1
  have hne : T.firstPage ≠ T.observerPage := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
  exact ⟨by linarith only [ha,hR,hτ],by linarith only [hx,hR],by linarith only [hy,hR],
    T.chartPoint_ne_of_pages hne (mul_pos hτ T.epsilon_spec.1) hτ,
    T.arrival_exact (by change 0<2; decide) hτ,T.arrival_exact (by change 1<2; decide) hτ⟩

end GraphCone.ThetaBook
end CurvatureSign
