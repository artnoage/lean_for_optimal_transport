module

public import MetricFlows.Endpoint

/-!
# The one-step Euler inequality at an arbitrary anchor

The starting point of the proximal objective may have infinite energy.
Finiteness is needed only for the minimizer and the observer. The argument
uses the ordinary metric first variation and the convexity inequality on
this one observer chord.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

/-- Lemma l:euler-endpoint in the manuscript. The anchor need not have finite
energy. No global convexity or lower semicontinuity of the energy is required. -/
theorem one_step_euler {X : Type*} [MetricSpace X] {φ : X → EReal} {ℓ τ : ℝ} {a x w : X}
    (hbot : NeverBot φ) (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hstep : IsMMStep φ τ a x)
    (hx : x ∈ dom φ) (hw : w ∈ dom φ) {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w) (hc : EndpointInequality φ (-ℓ) η) :
    1/τ * upProd ξ η - ℓ/2 * dist x w^2 + (φ x).toReal ≤ (φ w).toReal := by
  have hadm : IsEAdmissible φ ℓ η := ⟨hη.1,hη.2.1 ▸ hx,hη.2.2 ▸ hw,hc⟩
  have hback : IsGeodesicBetween ξ (η 0) a := hη.2.1 ▸ hξ
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t,hvar,ht⟩ := ((cp_firstvar_eventually hη.1 hback (mul_pos hτ hε)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hmin := mmStep_toReal_le hstep hbot hx (hadm.mem_dom ht')
  rw [dist_comm a x,dist_comm a (η t)] at hmin
  have H : (φ x).toReal - (φ (η t)).toReal ≤ (dist (η t) a^2-dist x a^2)/(2*τ) := by
    rw [sub_div]
    linarith only [hmin]
  rw [hη.2.1, upProd_comm η ξ, div_le_iff₀ (show 0 < 2*t from mul_pos two_pos ht.1)] at hvar
  have h := ((le_div_iff₀ (show 0 < 2*τ by positivity)).mp H).trans hvar
  have he := hadm.toReal_le hbot ht'
  rw [hη.2.1,hη.2.2] at he
  suffices hp : upProd ξ η/τ ≤ (φ w).toReal-(φ x).toReal+ℓ/2*dist x w^2+ε by
    rw [one_div_mul_eq_div]
    linarith only [hp]
  apply (div_le_iff₀ hτ).mpr
  apply le_of_mul_le_mul_left (a := t) _ ht.1
  linarith only [h,mul_le_mul_of_nonneg_left he (show 0 ≤ 2*τ by positivity),
    mul_nonneg (mul_nonneg hℓ hτ.le) (mul_nonneg (sq_nonneg t) (sq_nonneg (dist x w)))]

end CurvatureSign

