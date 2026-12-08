module

public import CurvatureSign.Transport.HyperbolicTrainProfile

/-!
# Scales for the hyperbolic particle train

Taking a square number of particles makes the arclength and second-moment estimates
algebraic. In any prescribed ball and below any length cutoff, the scalar switching
cost exceeds the variation permitted by fixed split constants.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real
open scoped NNReal

/-- Parameters with n+1 moving particles, arclength speed q, and mass q²/(n+1)
per particle. Both radius bounds and the chord length cutoff are strict. The last
inequality is the violation of the split budget in the original time coordinate. -/
theorem exists_train_scales {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (L KG : ℝ≥0) :
    ∃ (n : ℕ) (Z E q : ℝ), 3 ≤ n ∧ Z = 10*((n:ℝ)+1) ∧
      0 < q ∧ q ≤ 1/4 ∧ 4*(Z+2) ≤ E ∧
      q*(Z+2*n) < ρ ∧ q^2/((n:ℝ)+1)*(Z+E)^2 < ρ^2 ∧
      2*n*q ≤ ρ/24 ∧ 2*n*q < r ∧
      2*n*(q^2/((n:ℝ)+1))*switchSlope Z E 1 > 2*(L:ℝ)*q + KG*q^2*(2*n) := by
  let δ := min (min ρ r) 1
  have hd : 0 < δ := lt_min (lt_min hρ hr) zero_lt_one
  have dρ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have dr : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have d1 : δ ≤ 1 := min_le_right _ _
  have ht : 0 < tanh 1 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr zero_lt_one) (cosh_pos 1)
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max 2 (4*(2*(L:ℝ)+KG*δ/24)/(δ*tanh 1)))
  let s : ℝ := k
  have hs : 2 < s := (le_max_left _ _).trans_lt hk
  have target : 4*(2*(L:ℝ)+KG*δ/24) < s*(δ*tanh 1) :=
    (div_lt_iff₀ (mul_pos hd ht)).mp ((le_max_right _ _).trans_lt hk)
  have hs0 : 0 < s := by linarith only [hs]
  let n := k^2-1
  have hk2 : 2 < k := by exact_mod_cast (show (2:ℝ) < (k:ℝ) from hs)
  have nk : n+1 = k^2 := Nat.sub_add_cancel (by nlinarith only [hk2] : 1 ≤ k^2)
  have hn : (n:ℝ)+1 = s^2 := by change (n:ℝ)+1 = (k:ℝ)^2; exact_mod_cast nk
  have hn0 : 3 ≤ n := by nlinarith only [nk, hk2]
  have s4 : 4 ≤ s^2 := by nlinarith only [hs, sq_nonneg (s-2)]
  let q := δ/(48*s^2)
  let Z := 10*s^2
  let E := 24*s^3
  have qpos : 0 < q := div_pos hd (by positivity)
  have cancel : q*s^2 = δ/48 := by dsimp [q]; field_simp [hs0.ne']
  have qsmall : q ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 48*s^2)).mpr
    linarith only [s4,d1]
  have zpos : 0 < Z := by dsimp [Z]; positivity
  have Ebig : 4*(Z+2) ≤ E := by
    dsimp [Z,E]
    nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs.le), s4]
  have len : 2*n*q ≤ δ/24 := by
    nlinarith only [cancel, qpos.le, congrArg (fun z : ℝ ↦ z*q) hn]
  have moving : q*(Z+2*n) < ρ := by
    dsimp [Z]
    nlinarith only [qpos, cancel, congrArg (fun z : ℝ ↦ z*q) hn, hd, dρ]
  have site : q/s*(Z+E) < ρ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs0]
    dsimp [Z,E]
    nlinarith only [cancel, congrArg (fun z : ℝ ↦ z*s) cancel,
      mul_nonneg (sub_nonneg.mpr dρ) hs0.le, mul_pos hd (sub_pos.mpr hs), hd]
  have observer : q^2/((n:ℝ)+1)*(Z+E)^2 < ρ^2 := by
    have H := pow_lt_pow_left₀ site (show 0 ≤ q/s*(Z+E) by dsimp [Z,E]; positivity)
      (by decide : 2 ≠ 0)
    rwa [mul_pow,div_pow,← hn] at H
  refine ⟨n,Z,E,q,hn0,by rw [hn],qpos,qsmall,Ebig,moving,observer,
    len.trans (by linarith only [dρ]), len.trans_lt (by linarith only [hd,dr]),?_⟩
  have slope := switchSlope_one_lower zpos (by linarith only [Ebig,zpos] : 2*(Z+2) ≤ E)
  have mass : 0 ≤ 2*(n:ℝ)*(q^2/((n:ℝ)+1)) := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left slope mass)
  have drift := mul_le_mul_of_nonneg_left len (show 0 ≤ (KG:ℝ) from KG.2)
  have first : 2*(L:ℝ)*q + KG*q^2*(2*n) ≤ q*(2*L+KG*δ/24) := by
    nlinarith only [mul_le_mul_of_nonneg_left drift qpos.le]
  apply first.trans_lt
  have target' : 2*(L:ℝ)+KG*δ/24 < s*(δ*tanh 1)/4 := by linarith only [target]
  apply (mul_lt_mul_of_pos_left target' qpos).trans_le
  have half : s^2/2 ≤ n := by linarith only [s4,hn]
  have H := mul_le_mul_of_nonneg_right half
    (show 0 ≤ 24*q^2*s*tanh 1 by positivity)
  rw [hn]
  dsimp [E]
  have eqfrac : 2*(n:ℝ)*(q^2/s^2)*(tanh 1*(24*s^3/2)) = n*(24*q^2*s*tanh 1) := by
    field_simp [hs0.ne']
  rw [eqfrac]
  nlinarith only [H, congrArg (fun z : ℝ ↦ 12*q*s*tanh 1*z) cancel]

/-- At these scales the analytic assignment profile admits no split with the
stated arclength constants. The semiconvexity constant is unrestricted. -/
theorem exists_trainProfile_without_split {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (L KG : ℝ≥0) :
    ∃ (n : ℕ) (Z E q : ℝ), 3 ≤ n ∧ Z = 10*((n:ℝ)+1) ∧
      0 < q ∧ q ≤ 1/4 ∧ 4*(Z+2) ≤ E ∧
      q*(Z+2*n) < ρ ∧ q^2/((n:ℝ)+1)*(Z+E)^2 < ρ^2 ∧
      2*n*q ≤ ρ/24 ∧ 2*n*q < r ∧
      ¬ ∃ (A G : ℝ → ℝ) (KA : ℝ),
        EqOn (fun t ↦ A t+G t) (trainProfile n Z E (q^2/((n:ℝ)+1))) (Icc 0 (2*(n:ℝ))) ∧
        LipschitzOnWith (L * q.toNNReal) G (Icc 0 (2*(n:ℝ))) ∧
        ConvexOn ℝ (Icc 0 (2*(n:ℝ))) (fun t ↦ A t + KA*t^2/2) ∧
        ConcaveOn ℝ (Icc 0 (2*(n:ℝ))) (fun t ↦ G t - ((KG:ℝ)*q^2)*t^2/2) := by
  obtain ⟨n,Z,E,q,hn,hZ,hq,hq',hE,h₁,h₂,h₃,h₄,excess⟩ := exists_train_scales hρ hr L KG
  refine ⟨n,Z,E,q,hn,hZ,hq,hq',hE,h₁,h₂,h₃,h₄,?_⟩
  rintro ⟨A,G,KA,split,lip,cA,cG⟩
  have Zpos : 0 < Z := by rw [hZ]; positivity
  have H := trainProfile_split_budget (KG := (KG:ℝ)*q^2) Zpos (by linarith only [Zpos,hE] : Z ≤ E)
    (mul_nonneg KG.2 (sq_nonneg q)) split lip cA cG
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hq.le] at H
  exact (not_lt_of_ge H) (by simpa only [mul_assoc] using excess)

end CurvatureSign.Transport
