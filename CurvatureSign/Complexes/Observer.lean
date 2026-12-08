module

public import CurvatureSign.Complexes.CommonPotential
public import EVIPaper.Found.G.ComparisonAngles

/-!
# Shortening an observer and bounding long steps

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- Shortening only the observer arm scales its up-product by the positive
parameter, including zero-length arms. -/
theorem upProd_shorten_observer {ξ η : ℝ → X} {x a w : X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w) {c : ℝ} (hc : 0 < c) :
    upProd ξ (fun t ↦ η (c*t)) = c*upProd ξ η := by
  let f (z : ℝ × ℝ) := Theta ξ η z.1 z.2
  let m (z : ℝ × ℝ) := (z.1,c*z.2)
  have he : (fun z : ℝ × ℝ ↦ Theta ξ (fun t ↦ η (c*t)) z.1 z.2) = (fun z ↦ c*f z) ∘ m := by
    funext z
    dsimp [f,m,Theta]
    rw [mul_zero]
    by_cases h₁ : z.1 = 0
    · simp [h₁]
    by_cases h₂ : z.2 = 0
    · simp [h₂]
    field_simp
  have hm : map m (𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ)) = 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ) := by
    simpa only [m,one_mul] using map_positive_times zero_lt_one hc
  have h₀ := hξ.2.1.trans hη.2.1.symm
  have hmono : Monotone (fun z : ℝ ↦ c*z) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le
  unfold upProd
  rw [he,liminf_comp,hm]
  exact (hmono.map_liminf_of_continuousAt _ (continuous_const.mul continuous_id).continuousAt
    (isBoundedUnder_Theta_le hξ.1 hη.1 h₀).isCoboundedUnder_ge
    (isBoundedUnder_Theta_ge hξ.1 hη.1 h₀)).symm

/-- Uniform shortening of the squared-distance increment along the specified observer chord. -/
theorem fsq_shorten_observer {x w b : X} {η : ℝ → X} (hη : IsGeodesicBetween η x w)
    {c : ℝ} (hc : c ∈ Icc 0 1) :
    c*(Fsq w b - Fsq w x) ≤ Fsq (η c) b - Fsq (η c) x := by
  have hx := hη.1.dist_zero_left hc
  have hw := hη.1.dist_one_right hc
  rw [hη.2.1,hη.2.2] at hx hw
  have htri := dist_triangle b (η c) w
  rw [hw] at htri
  have hsq := pow_le_pow_left₀ dist_nonneg htri 2
  unfold Fsq
  rw [hx]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hc.1,
    mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg (dist b (η c)-c*dist x w))]

/-- The reciprocal of the paper's maximum length ratio shortens every
observer to the chart radius, including when the base diameter is zero. -/
theorem uniform_short_observer {D δ : ℝ} (hδ : 0 < δ) (hd : ∀ x w : X, dist x w ≤ D) :
    let c := (max 1 (D/δ))⁻¹
    c ∈ Ioc (0:ℝ) 1 ∧ ∀ {x w : X} {η : ℝ → X}, IsGeodesicBetween η x w →
      IsGeodesicBetween (fun t ↦ η (c*t)) x (η c) ∧ dist x (η c) ≤ δ := by
  let T := max 1 (D/δ)
  have hT : 1 ≤ T := le_max_left _ _
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hI : T⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr hp, inv_le_one_of_one_le₀ hT⟩
  refine ⟨hI, ?_⟩
  intro x w η hη
  have hc : T⁻¹ ∈ Icc (0:ℝ) 1 := ⟨hI.1.le, hI.2⟩
  refine ⟨?_, ?_⟩
  · simpa only [zero_add, sub_zero, mul_comm _ T⁻¹, hη.2.1, T] using
      hη.restrict zero_mem_unit hc
  · change dist x (η T⁻¹) ≤ δ
    have h := hη.1.dist_zero_left hc
    rw [hη.2.1, hη.2.2, inv_mul_eq_div] at h
    rw [h, div_le_iff₀ hp]
    have hD := (div_le_iff₀ hδ).mp (show D/δ ≤ T from le_max_right _ _)
    linarith only [hd x w, hD]

/-- Combining the shortened chart estimate for V with a second-difference
bound for the residual B − V/c yields the comparison for the full observer. -/
theorem comparison_of_short_observer {a x b w : X} {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w)
    {c : ℝ} (hc : c ∈ Ioc 0 1) {B V : X → ℝ} {C K E : ℝ}
    (hv : Fsq (η c) b - Fsq (η c) x - (V a+V b-2*V x) ≤
      upProd ξ (fun t ↦ η (c*t)) + C*E)
    (hr : -K*E ≤ (B a+B b-2*B x) - (V a+V b-2*V x)/c) :
    Fsq w b-Fsq w x-(B a+B b-2*B x) ≤ upProd ξ η + (C/c+K)*E := by
  have hF := fsq_shorten_observer (b := b) hη ⟨hc.1.le, hc.2⟩
  rw [upProd_shorten_observer hξ hη hc.1] at hv
  have hshort : Fsq w b - Fsq w x - upProd ξ η ≤ ((V a+V b-2*V x) + C*E)/c := by
    apply (le_div_iff₀ hc.1).2
    linarith only [hF, hv]
  rw [add_div, mul_div_right_comm] at hshort
  linarith only [hshort, hr]

/-- A common potential need only be tested on moving arms of length at most a fixed
positive cutoff on a bounded space. The observer retains its full length. -/
theorem commonPotentialBound_of_short {B : X → ℝ} {D C δ : ℝ} {L : ℝ≥0}
    (hD : 0 ≤ D) (hd : ∀ x y : X, dist x y ≤ D) (hB : LipschitzWith L B) (hδ : 0 < δ)
    (hs : ∀ {a x b w : X} {ξ ζ η : ℝ → X}, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b →
      IsGeodesicBetween η x w → dist x a ≤ δ → dist x b ≤ δ →
      Fsq w b-Fsq w x-(B a+B b-2*B x) ≤
        upProd ξ η + C*(sqrt (DeltaSq ξ ζ)+dist x a^2+dist x b^2)) :
    CommonPotentialBound B (max C ((2*D^2+2*L*D)/δ^2)) := by
  intro a x b w ξ ζ η hξ hζ hη
  let E := sqrt (DeltaSq ξ ζ)+dist x a^2+dist x b^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  by_cases hs' : dist x a ≤ δ ∧ dist x b ≤ δ
  · exact (hs hξ hζ hη hs'.1 hs'.2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hE))
  have hb (y : X) : -(L*D : ℝ) ≤ B y - B x := by
    have H := hB.dist_le_mul y x
    rw [Real.dist_eq] at H
    exact (abs_le.mp (H.trans (mul_le_mul_of_nonneg_left (hd y x) L.coe_nonneg))).1
  have hf : Fsq w b - Fsq w x ≤ D^2 := by
    unfold Fsq
    nlinarith only [pow_le_pow_left₀ dist_nonneg (hd b w) 2,sq_nonneg (dist x w),sq_nonneg D]
  have hp := (abs_le.mp (abs_upProd_le hξ.1 hη.1 (hξ.2.1.trans hη.2.1.symm))).1
  rw [hξ.2.1,hξ.2.2,hη.2.1,hη.2.2] at hp
  have hdprod := mul_le_mul (hd x a) (hd x w) dist_nonneg hD
  have hcost : 2*D^2+2*L*D ≤ ((2*D^2+2*L*D)/δ^2)*E := by
    have he : δ^2 ≤ E := by
      dsimp [E]
      push Not at hs'
      rcases le_or_gt (dist x a) δ with ha | ha
      · linarith only [pow_le_pow_left₀ hδ.le (hs' ha).le 2,sqrt_nonneg (DeltaSq ξ ζ),sq_nonneg (dist x a)]
      · linarith only [pow_le_pow_left₀ hδ.le ha.le 2,sqrt_nonneg (DeltaSq ξ ζ),sq_nonneg (dist x b)]
    calc
      _ = ((2*D^2+2*L*D)/δ^2)*(δ^2) := (div_mul_cancel₀ _ (sq_pos_of_pos hδ).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hmax := hcost.trans (mul_le_mul_of_nonneg_right (le_max_right C _) hE)
  change _ ≤ upProd ξ η + _*E
  linarith only [hmax,hp,hdprod,hf,hb a,hb b]

end CurvatureSign
