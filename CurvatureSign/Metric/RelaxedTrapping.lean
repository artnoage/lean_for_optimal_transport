module

public import CurvatureSign.Metric.RelaxedGrid

/-!
# Trapping and regularizing relaxed grids at finite energy

The quadratic lower bound and the separate descent inequality control displacement throughout
a short time interval independently of the initial slope.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {τ ρ : ℝ} {a x : X} {U : ℕ → X}

/-- The separate descent condition gives an energy bound on the squared displacement. -/
theorem IsRelaxedMMStep.dist_sq_le (h : IsRelaxedMMStep φ τ ρ a x) (hbot : NeverBot φ)
    (hτ : 0 < τ) (ha : a ∈ dom φ) :
    dist a x ^ 2 ≤ 2 * τ * ((φ a).toReal - (φ x).toReal) := by
  have hd := h.descent
  unfold mmFunctional at hd
  rw [← coe_toReal_of_mem_dom hbot (h.mem_dom hτ ha), ← coe_toReal_of_mem_dom hbot ha,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
  have he : dist a x ^ 2 / (2 * τ) ≤ (φ a).toReal - (φ x).toReal := by linarith
  simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp he

/-- Distance from the initial node in terms of elapsed time and total energy drop. -/
theorem IsRelaxedMMScheme.displacement_sq (h : IsRelaxedMMScheme φ τ ρ U) (hbot : NeverBot φ)
    (hτ : 0 < τ) (n : ℕ) :
    dist (U 0) (U n) ^ 2 ≤ 2 * (n * τ) * ((φ (U 0)).toReal - (φ (U n)).toReal) := by
  let d := fun j ↦ dist (U j) (U (j + 1))
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun i _ ↦
    (h.step i).dist_sq_le hbot hτ (h.mem_dom hτ i)
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ (φ (U j)).toReal)] at hsum
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at cs
  have hd : dist (U 0) (U n) ≤ ∑ j ∈ Finset.range n, d j := by
    simpa [d, Nat.Ico_zero_eq_range] using dist_le_Ico_sum_dist U (Nat.zero_le n)
  have h₁ := (pow_le_pow_left₀ dist_nonneg hd 2).trans cs
  have h₂ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n (α := ℝ))
  exact h₁.trans (by simpa only [d, mul_assoc, mul_comm, mul_left_comm] using h₂)

/-- Every relaxed grid starting sufficiently near a finite-energy center below its initial energy
stays in a common ball for a time independent of the slope and the relaxation. -/
theorem relaxed_grid_trapping (hbot : NeverBot φ) {x₀ : X} (hx₀ : x₀ ∈ dom φ)
    {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R)
    (hq : ∀ z, ((-A - B * dist z x₀ ^ 2 : ℝ) : EReal) ≤ φ z) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∀ {τ ρ : ℝ} {U : ℕ → X}, 0 < τ →
      IsRelaxedMMScheme φ τ ρ U → φ (U 0) ≤ φ x₀ → dist (U 0) x₀ ≤ R / 4 →
      ∀ n : ℕ, n * τ ≤ H → dist (U n) x₀ ≤ R := by
  let P := max (φ x₀).toReal 0 + A + 1
  have hP : 0 < P := by dsimp [P]; linarith [le_max_right (φ x₀).toReal 0]
  let H := min 1 (min (1 / (8 * B + 1)) (R ^ 2 / (32 * P)))
  have hH : 0 < H := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hHB : 4 * H * B ≤ 1 / 2 := by
    have h' : H ≤ 1 / (8 * B + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  have hHP : 4 * H * P ≤ R ^ 2 / 8 := by
    have h : H ≤ R ^ 2 / (32 * P) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨H, hH, min_le_left _ _, ?_⟩
  intro τ ρ U hτ hU hE hnear n hn
  let z := dist (U n) x₀
  have he := EReal.toReal_le_toReal hE (hbot _) hx₀.ne
  have hz := hq (U n)
  rw [← coe_toReal_of_mem_dom hbot (hU.mem_dom hτ n), EReal.coe_le_coe_iff] at hz
  have hbound : (φ (U 0)).toReal - (φ (U n)).toReal ≤ P + B * z ^ 2 := by
    dsimp [P, z]
    linarith [le_max_left (φ x₀).toReal 0]
  have hmove := (hU.displacement_sq hbot hτ n).trans
    (mul_le_mul_of_nonneg_left hbound (by positivity))
  have htime := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * (P + B * z ^ 2) by positivity)
  have ht := dist_triangle (U n) (U 0) x₀
  rw [dist_comm (U n) (U 0)] at ht
  have hgeom : z ^ 2 ≤ 2 * dist (U 0) (U n) ^ 2 + 2 * dist (U 0) x₀ ^ 2 := by
    dsimp [z]
    nlinarith only [pow_le_pow_left₀ dist_nonneg ht 2, sq_nonneg (dist (U 0) (U n) - dist (U 0) x₀)]
  apply (sq_le_sq₀ dist_nonneg hR.le).mp
  change z ^ 2 ≤ R ^ 2
  nlinarith only [hmove, htime, hgeom, pow_le_pow_left₀ dist_nonneg hnear 2, hHP,
    mul_le_mul_of_nonneg_right hHB (sq_nonneg z), sq_nonneg R]

/-- Every neighborhood of a finite-energy point contains a finite-slope point of no greater
energy. This uses a positive-relaxation step, so an exact resolvent need not be attained. -/
theorem exists_nearby_finite_slope [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {lam : ℝ} (hw : MSConvex φ lam) {x₀ : X}
    (hx : x₀ ∈ dom φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ dom φ, metricSlope φ y < ⊤ ∧ φ y ≤ φ x₀ ∧ dist y x₀ < ε := by
  obtain ⟨A, B, hA, hB, _, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hx
  obtain ⟨T, hT, _, trap⟩ := relaxed_grid_trapping hbot hx hA hB (half_pos hε) hq
  obtain ⟨τ₀, hτ₀, res⟩ := exists_relaxedMMScheme_small hbot hlsc hw hx
  let σ := min τ₀ T
  have hσ : 0 < σ := lt_min hτ₀ hT
  obtain ⟨U, h0, hstep⟩ := res σ hσ (min_le_left _ _) 1 one_pos x₀ hx
  have hU : IsRelaxedMMScheme φ σ 1 U := ⟨h0 ▸ hx, hstep⟩
  have htrap := trap hσ hU (by rw [h0]) (by rw [h0, dist_self]; positivity) 1
    (by simpa only [Nat.cast_one, one_mul] using min_le_right τ₀ T)
  exact ⟨U 1, hU.mem_dom hσ 1, ((hstep 0).slope_le hbot hσ zero_le_one hU.init_mem_dom).trans_lt
    (EReal.coe_lt_top _), h0 ▸ (hstep 0).energy_le hσ, htrap.trans_lt (half_lt_self hε)⟩

end CurvatureSign
