module

public import CurvatureSign.Rates.GirthRateBlock
public import CurvatureSign.Rates.GirthMinimizers

/-!
# The uniform first-order error bound on finite graphs of girth greater than π

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped ENNReal BigOperators

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal} {ell h M : ℝ}
  {U : ℕ → PhysicalCone Γ} {u : ℝ → PhysicalCone Γ}

private theorem off_grid_error (P : ExactFlowComparison φ ell h U u) {N : ℕ}
    (H : GridSpeedBounds φ h M U u N) {t : ℝ} (ht : 0 ≤ t) (hn : ⌈t/h⌉₊ ≤ N) :
    dist (U ⌈t/h⌉₊) (u t) ≤ gridFlowError h U u ⌈t/h⌉₊ + M*h := by
  let n := ⌈t/h⌉₊
  have hh := P.step_pos
  have hhi := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hn) hh.le
  have Ht := H.flow _ _ ht (le_ceil_div_mul hh t) hhi
  have hnear := ceil_div_mul_lt hh ht
  have hf : dist (u t) (u ((n : ℝ)*h)) ≤ M*h :=
    Ht.trans (mul_le_mul_of_nonneg_left (by linarith only [hnear]) H.nonneg)
  have := dist_triangle (u t) (u ((n:ℝ)*h)) (U n)
  rw [dist_comm (U ⌈t/h⌉₊)]
  change dist (u t) (U n) ≤ dist (u ((n:ℝ)*h)) (U n)+M*h
  linarith only [this,hf]

/-- First line of Theorem `t:firstorder`. All positive mesh sizes are allowed for a
nonnegative original convexity modulus, and the bound is uniform in time. -/
theorem ArclengthGraph.first_order_nonnegative (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    {lam : ℝ} (hlam : 0 ≤ lam) (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) (hu : IsEVISolution φ lam u) (hs : StartsAt u (u 0))
    (hU : IsMMScheme φ h U) (hinit : u 0 = U 0) (hfin : metricSlope φ (U 0) < ⊤)
    (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    dist (U ⌈t/h⌉₊) (u t) ≤ 317*slopeR φ (U 0)*h := by
  have hmod : -(0:ℝ) ≤ lam := by simpa using hlam
  have P : ExactFlowComparison φ 0 h U u :=
    ⟨hbot,hlsc,msConvex_mono hφ hmod,hu.mono_lam hmod,hs,hU,hinit,hfin,le_rfl,hh,by norm_num⟩
  let N := ⌈t/h⌉₊
  have H : GridSpeedBounds φ h (slopeR φ (U 0)) U u N := by simpa using P.speed_bounds N
  have hnode := (G.rate_block_nodes hg P H (i := 0) (k := N) (Nat.zero_le _) le_rfl).1 rfl
  have hzero : gridFlowError h U u 0 = 0 := by simp [gridFlowError,hinit]
  have hoff := off_grid_error P H ht (le_refl N)
  have hQ := mul_nonneg (slopeR_nonneg φ (U 0)) hh.le
  linarith only [hnode,hzero,hoff,hQ]

private noncomputable def blockSum (k : ℕ) : ℝ := ∑ q ∈ Finset.range k, (384 : ℝ)^q

private theorem blockSum_succ (k : ℕ) : blockSum (k+1) = 384*blockSum k + 1 := by
  simp only [blockSum, Finset.sum_range_succ', pow_succ, ← Finset.sum_mul, pow_zero]
  ring

/-- The explicit negative-curvature constant in Theorem `t:firstorder`. -/
noncomputable def firstOrderConstant (ell T : ℝ) : ℝ :=
  exp (2*ell*(T+2))*max (80000*ell*(T+1))
    (1651*∑ q ∈ Finset.range ⌈T/(1/(20000*ell))⌉₊, (384:ℝ)^q)

private theorem coarse_grid_error (P : ExactFlowComparison φ ell h U u) {T t : ℝ}
    (ht : t ∈ Icc 0 T) (hhsmall : h ≤ 1/2)
    (H : GridSpeedBounds φ h M U u ⌈T/h⌉₊) : dist (U ⌈t/h⌉₊) (u t) ≤ 2*M*(T+1) := by
  let N := ⌈T/h⌉₊
  have hh := P.step_pos
  have Hstep (n : ℕ) (hn : n ≤ N) : dist (U 0) (U n) ≤ M*((n:ℝ)*h) := by
    induction n with
    | zero => simp
    | succ j ih =>
      have Ht := dist_triangle (U 0) (U j) (U (j+1))
      rw [Nat.cast_succ]
      linarith only [Ht, ih (by omega), H.step j hn]
  have htN := ht.2.trans (le_ceil_div_mul hh T)
  have hn := ceil_div_le_of_le hh htN
  have hflow := H.flow 0 t le_rfl ht.1 htN
  rw [P.initial, sub_zero] at hflow
  have hgrid := Hstep _ hn
  have hlast := ceil_div_mul_lt hh ht.1
  have htri := dist_triangle (U ⌈t/h⌉₊) (U 0) (u t)
  rw [dist_comm (U ⌈t/h⌉₊) (U 0)] at htri
  have hnT : (⌈t/h⌉₊:ℝ)*h ≤ T+1 := by linarith only [hlast,ht.2,hhsmall]
  linarith only [htri,hgrid,hflow,mul_le_mul_of_nonneg_left hnT H.nonneg,
    mul_le_mul_of_nonneg_left (show t ≤ T+1 by linarith only [ht.2]) H.nonneg]

private theorem iterate_rate_blocks (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    (P : ExactFlowComparison φ ell h U u) {N q : ℕ} (H : GridSpeedBounds φ h M U u N)
    (hlen : ell*((q:ℝ)*h) ≤ 1/10000) (k j : ℕ) (hjN : j ≤ N) (hj : j ≤ k*q) :
    gridFlowError h U u j ≤ 1646*blockSum k*(M*h) := by
  have hQ := mul_nonneg H.nonneg P.step_pos.le
  have hzero : gridFlowError h U u 0 = 0 := by simp [gridFlowError,P.initial]
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this,hzero,blockSum]
  | succ k ih =>
    let i := min j (k*q)
    have hij : i ≤ j := min_le_left _ _
    have hiN := hij.trans hjN
    have Hstart := ih i hiN (min_le_right _ _)
    have hdiff : j ≤ i+q := by
      dsimp [i]
      rw [Nat.succ_mul] at hj
      omega
    have hreal : (j:ℝ) ≤ (i:ℝ)+(q:ℝ) := by exact_mod_cast hdiff
    have hs : ell*(((j:ℝ)-(i:ℝ))*h) ≤ 1/10000 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hreal]) P.step_pos.le)
        P.ell_nonneg).trans hlen
    have Hend := (G.rate_block_nodes hg P H hij hjN).2 hs
    rw [blockSum_succ]
    linarith only [Hend,Hstart]

/-- Second line of Theorem `t:firstorder` for the right-endpoint interpolant, with
the paper's explicit horizon constant and its stated mesh restriction. -/
theorem ArclengthGraph.first_order_negative (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    {lam T : ℝ} (hlam : lam < 0) (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) (hu : IsEVISolution φ lam u) (hs : StartsAt u (u 0))
    (hU : IsMMScheme φ h U) (hinit : u 0 = U 0) (hfin : metricSlope φ (U 0) < ⊤)
    (hh : 0 < h) (hmesh : h ≤ min (1/2) (1/(4*(-lam)))) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (U ⌈t/h⌉₊) (u t) ≤ firstOrderConstant (-lam) T*slopeR φ (U 0)*h := by
  let ell := -lam
  have he : 0 < ell := neg_pos.mpr hlam
  have hmod : -ell = lam := neg_neg lam
  have hhalf := hmesh.trans (min_le_left _ _)
  have hc : h*(4*ell) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hmesh.trans (min_le_right _ _))
  have P : ExactFlowComparison φ ell h U u :=
    ⟨hbot,hlsc,msConvex_mono hφ hmod.le,hu.mono_lam hmod.le,hs,hU,hinit,hfin,he.le,hh,by linarith⟩
  let M := exp (2*ell*(T+2))*slopeR φ (U 0)
  let N := ⌈T/h⌉₊
  have H : GridSpeedBounds φ h M U u N := P.horizon_speed_bounds hT (Or.inr hhalf)
  let p := 1/(20000*ell)
  let K := ⌈T/p⌉₊
  let q := ⌈p/h⌉₊
  have hp : 0 < p := by dsimp [p]; positivity
  have hp_id : p*(20000*ell) = 1 := by dsimp [p]; field_simp
  have hQ := mul_nonneg H.nonneg hh.le
  have bound : dist (U ⌈t/h⌉₊) (u t) ≤ max (80000*ell*(T+1)) (1651*blockSum K)*(M*h) := by
    by_cases hlarge : p/2 < h
    · have hrate : 1 ≤ 40000*ell*h := by
        have hph : p ≤ 2*h := by linarith
        linarith only [mul_le_mul_of_nonneg_right hph (show 0 ≤ 20000*ell by positivity), hp_id]
      have hcoarse := coarse_grid_error P ht hhalf H
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
      nlinarith only [hcoarse, mul_le_mul_of_nonneg_right hrate (mul_nonneg H.nonneg (show 0 ≤ T+1 by linarith))]
    · have hcap : (q:ℝ)*h ≤ 2*p := by
        have htq := ceil_div_mul_lt hh hp.le
        dsimp [q]; linarith
      have hlen : ell*((q:ℝ)*h) ≤ 1/10000 := by
        linarith only [mul_le_mul_of_nonneg_left hcap he.le, hp_id]
      have hKN : N ≤ K*q := by
        apply ceil_div_le_of_le hh
        rw [Nat.cast_mul, mul_assoc]
        exact (le_ceil_div_mul hp T).trans
          (mul_le_mul_of_nonneg_left (le_ceil_div_mul hh p) (Nat.cast_nonneg K))
      have htN : ⌈t/h⌉₊ ≤ N := ceil_div_le_of_le hh (ht.2.trans (le_ceil_div_mul hh T))
      have hj := iterate_rate_blocks G hg P H hlen K ⌈t/h⌉₊ htN (htN.trans hKN)
      have hoff := off_grid_error P H ht.1 htN
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)
      rcases hT.eq_or_lt with hz | hpos
      · subst T; have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst t; simp [K,blockSum,hinit]
      · have hk : 0 < K := Nat.ceil_pos.mpr (div_pos hpos hp)
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hk1 : 1 ≤ blockSum K := by
          rw [hk, blockSum_succ]
          have : 0 ≤ blockSum k := by dsimp [blockSum]; positivity
          linarith
        calc
          _ ≤ 1646*blockSum K*(M*h) + M*h := hoff.trans (add_le_add hj le_rfl)
          _ = (1646*blockSum K+1)*(M*h) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hk1]) hQ
  calc
    _ ≤ _ := bound
    _ = _ := by dsimp [firstOrderConstant,blockSum,K,p,M,ell]; ring

/-- Existence at the allowed meshes and the uniform error for every selection of exact
minimizers, expressed using the right-endpoint interpolant. -/
def FirstOrderSchemes {X : Type*} [MetricSpace X] (φ : X → EReal) (lam : ℝ)
    (S : ℝ → X → X) : Prop :=
  ∀ x ∈ dom φ, metricSlope φ x < ⊤ → ∀ h : ℝ, 0 < h →
    (0 ≤ lam ∨ h ≤ min (1/2) (1/(4*(-lam)))) →
      (∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U) ∧
      ∀ U : ℕ → X, U 0 = x → IsMMScheme φ h U →
        (0 ≤ lam → ∀ t : ℝ, 0 ≤ t →
          dist (piecewiseConstant h U t) (S t x) ≤ 317*slopeR φ x*h) ∧
        (lam < 0 → ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T,
          dist (piecewiseConstant h U t) (S t x) ≤ firstOrderConstant (-lam) T*slopeR φ x*h)

/-- Theorem `t:firstorder` on an arclength graph, including generation and arbitrary choices of
minimizers for the given original modulus. -/
theorem ArclengthGraph.t_firstorder (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) : ∃ S, GeneratesEVI φ lam S ∧ FirstOrderSchemes φ lam S := by
  obtain ⟨S,hS⟩ := G.generation hbot hdom hlsc hφ
  refine ⟨S,hS.flow,?_⟩
  intro x hx hfin h hh hm
  have hc := subset_closure hx
  have hzero := hS.flow.1.map_zero x hc
  have hus : StartsAt (fun t ↦ S t x) (S 0 x) := hzero.symm ▸ hS.flow.1.startsAt x hc
  have hu := hS.flow.1.solution x hc
  constructor
  · rcases le_or_gt 0 lam with hl | hl
    · exact G.exists_scheme_of_finite_slope hbot hlsc hφ (ell := 0) le_rfl (by simpa) hh
        (by norm_num) hx hfin
    · have he := neg_pos.mpr hl
      have hb := (hm.resolve_left hl.not_ge).trans (min_le_right _ _)
      have hd : h*(4*(-lam)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hb
      exact G.exists_scheme_of_finite_slope hbot hlsc hφ he.le (neg_neg lam).le hh
        (by linarith only [hd]) hx hfin
  · intro U hinit hU
    have Hinit := hzero.trans hinit.symm
    have hf := hinit.symm ▸ hfin
    constructor
    · intro hl t ht
      simpa only [piecewiseConstant,hinit] using
        G.first_order_nonnegative hg hl hbot hlsc hφ hu hus hU Hinit hf hh ht
    · intro hl T hT t ht
      simpa only [piecewiseConstant,hinit] using
        G.first_order_negative hg hl hbot hlsc hφ hu hus hU Hinit hf hh (hm.resolve_left hl.not_ge) hT ht

end CurvatureSign.GraphCone
