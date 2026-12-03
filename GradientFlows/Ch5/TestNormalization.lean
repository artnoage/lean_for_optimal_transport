module

public import GradientFlows.Ch5.NarrowTests
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

/-!
# Normalization of the finite minima of rational cones

AGS, *Gradient Flows*, second edition, p. 107, (5.1.5a–c).

Author: codex
-/

@[expose] public section

open Set Function Finset
open scoped NNReal

namespace GradientFlows

variable {X : Type*} [PseudoMetricSpace X] {D : Set X}

/-- The rational data of one truncated distance function in (5.1.5a). -/
structure TruncatedDistanceCone (D : Set X) where
  center : D
  intercept : ℚ
  slope : ℚ
  cap : ℚ
  slope_mem : slope ∈ Set.Ioo 0 1
  cap_mem : cap ∈ Set.Ioo 0 1

namespace TruncatedDistanceCone

/-- The cone with intercept `q₁`, slope `q₂`, and cap `k`. -/
def eval (c : TruncatedDistanceCone D) (x : X) : ℝ :=
  min ((c.intercept : ℝ) + (c.slope : ℝ) * dist x c.center) (c.cap : ℝ)

/-- Divide all three rational parameters by one positive integer. -/
def divide (c : TruncatedDistanceCone D) (N : ℕ) (hN : 0 < N) : TruncatedDistanceCone D where
  center := c.center
  intercept := c.intercept / N
  slope := c.slope / N
  cap := c.cap / N
  slope_mem := ⟨div_pos c.slope_mem.1 (by exact_mod_cast hN), by
    rw [div_lt_iff₀ (by exact_mod_cast hN : (0 : ℚ) < N), one_mul]
    exact c.slope_mem.2.trans_le (by exact_mod_cast hN)⟩
  cap_mem := ⟨div_pos c.cap_mem.1 (by exact_mod_cast hN), by
    rw [div_lt_iff₀ (by exact_mod_cast hN : (0 : ℚ) < N), one_mul]
    exact c.cap_mem.2.trans_le (by exact_mod_cast hN)⟩

theorem mul_eval_divide (c : TruncatedDistanceCone D) (N : ℕ) (hN : 0 < N) (x : X) :
    (N : ℝ) * (c.divide N hN).eval x = c.eval x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold eval divide
  push_cast
  rw [mul_min_of_nonneg _ _ hN'.le]
  congr 1 <;> field_simp [hN'.ne']

private theorem abs_eval_le (c : TruncatedDistanceCone D) (x : X) :
    |c.eval x| ≤ max (-(c.intercept : ℝ)) (c.cap : ℝ) := by
  have hc : 0 < (c.cap : ℝ) := by exact_mod_cast c.cap_mem.1
  have hs : 0 ≤ (c.slope : ℝ) := by exact_mod_cast c.slope_mem.1.le
  rw [abs_le, eval]
  refine ⟨le_min ?_ ?_, min_le_right _ _ |>.trans (le_max_right _ _)⟩
  · linarith [le_max_left (-(c.intercept : ℝ)) (c.cap : ℝ), mul_nonneg hs (dist_nonneg (x := x) (y := c.center))]
  · linarith [le_max_right (-(c.intercept : ℝ)) (c.cap : ℝ)]

private theorem eval_le_add (c : TruncatedDistanceCone D) (x z : X) :
    c.eval x ≤ c.eval z + (c.slope : ℝ) * dist x z := by
  have hs : 0 ≤ (c.slope : ℝ) := by exact_mod_cast c.slope_mem.1.le
  unfold eval
  rw [← min_add_add_right]
  apply min_le_min
  · linarith [mul_le_mul_of_nonneg_left (dist_triangle x z c.center) hs]
  · linarith [mul_nonneg hs (dist_nonneg (x := x) (y := z))]

end TruncatedDistanceCone

/-- A pointwise minimum of a finite nonempty family of cones. -/
def finiteConeMin {n : ℕ} (c : Fin (n + 1) → TruncatedDistanceCone D) (x : X) : ℝ :=
  univ.inf' univ_nonempty (fun i => (c i).eval x)

/-- Every printed finite minimum is one positive integer times a normalized minimum,
using that same integer for every intercept, slope and cap. -/
theorem exists_normalizing_integer_finiteConeMin {n : ℕ} (c : Fin (n + 1) → TruncatedDistanceCone D) :
    ∃ (N : ℕ) (hN : 0 < N), (∀ i, -1 < ((c i).divide N hN).intercept) ∧
      ∀ x, (N : ℝ) * finiteConeMin (fun i => (c i).divide N hN) x = finiteConeMin c x := by
  let B : ℚ := univ.sup' univ_nonempty (fun i => -(c i).intercept)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B)
  have hNQ : (0 : ℚ) < N := (le_max_left _ _).trans_lt hN
  have hN' : 0 < N := by exact_mod_cast hNQ
  refine ⟨N, hN', fun i => ?_, fun x => ?_⟩
  · have hi : -(c i).intercept ≤ B := le_sup' (fun j => -(c j).intercept) (mem_univ i)
    change -1 < (c i).intercept / N
    rw [lt_div_iff₀ hNQ]
    linarith [le_max_right (0 : ℚ) B]
  · have hNR : (0 : ℝ) ≤ N := by positivity
    apply le_antisymm
    · apply le_inf'
      intro i _
      calc _ ≤ (N : ℝ) * ((c i).divide N hN').eval x := mul_le_mul_of_nonneg_left
               (inf'_le _ (mem_univ i)) hNR
        _ = _ := (c i).mul_eval_divide N hN' x
    · obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (n + 1)))
        (fun i => ((c i).divide N hN').eval x)
      change finiteConeMin c x ≤ (N : ℝ) * univ.inf' univ_nonempty _
      rw [he, (c i).mul_eval_divide]
      exact inf'_le _ hi

/-- The finite minima in (5.1.5a), optionally restricting the set of allowable intercepts. -/
def finiteConeTests (D : Set X) (I : Set ℚ) : Set (X → ℝ) :=
  {h | ∃ (n : ℕ) (c : Fin (n + 1) → TruncatedDistanceCone D),
    (∀ i, (c i).intercept ∈ I) ∧ finiteConeMin c = h}

/-- The rational multiples in (5.1.5c). -/
def rationalTestMultiples (S : Set (X → ℝ)) : Set (X → ℝ) :=
  {f | ∃ (q : ℚ) (h : X → ℝ), h ∈ S ∧ f = fun x => (q : ℝ) * h x}

/-- **AGS (5.1.5c).** Requiring `-1 < q₁` leaves the family of rational multiples unchanged. -/
theorem rationalTestMultiples_finiteConeTests_eq (D : Set X) :
    rationalTestMultiples (finiteConeTests D univ) =
      rationalTestMultiples (finiteConeTests D (Set.Ioi (-1))) := by
  ext f
  constructor
  · rintro ⟨q, _, ⟨n, c, _, rfl⟩, rfl⟩
    obtain ⟨N, hN, hnorm, hmul⟩ := exists_normalizing_integer_finiteConeMin c
    refine ⟨q * N, _, ⟨n, _, hnorm, rfl⟩, ?_⟩
    ext x
    simp only [Rat.cast_mul, Rat.cast_natCast, mul_assoc, hmul x]
  · rintro ⟨q, h, ⟨n, c, _, he⟩, hq⟩
    exact ⟨q, h, ⟨n, c, fun _ => mem_univ _, he⟩, hq⟩

/-- The strict Lipschitz bound in (5.1.5b) holds for the entire printed family. -/
theorem finiteConeMin_lipschitz_lt_one {n : ℕ} (c : Fin (n + 1) → TruncatedDistanceCone D) :
    ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K (finiteConeMin c) := by
  let K : ℝ := univ.sup' univ_nonempty (fun i => ((c i).slope : ℝ))
  have hK (i) : ((c i).slope : ℝ) ≤ K := le_sup' (fun j => ((c j).slope : ℝ)) (mem_univ i)
  have hK0 : 0 ≤ K := (by exact_mod_cast (c 0).slope_mem.1.le : (0 : ℝ) ≤ (c 0).slope).trans (hK 0)
  let L : ℝ≥0 := ⟨K, hK0⟩
  have hK1 : K < 1 := (sup'_lt_iff _).2 fun i _ => by exact_mod_cast (c i).slope_mem.2
  refine ⟨L, hK1, LipschitzWith.of_le_add_mul L (fun x z => ?_)⟩
  obtain ⟨i, hi, hz⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (n + 1))) (fun i => (c i).eval z)
  change finiteConeMin c x ≤ univ.inf' univ_nonempty _ + K * dist x z
  rw [hz]
  exact (inf'_le (fun j => (c j).eval x) hi).trans (((c i).eval_le_add x z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (hK i) dist_nonneg) _))

/-- **AGS (5.1.5b), normalized.** A finite minimum has strict bounds on both the uniform
norm and the Lipschitz constant. The same constants work at every point of the domain. -/
theorem strict_bounds_of_mem_normalized_finiteConeTests {h : X → ℝ}
    (hh : h ∈ finiteConeTests D (Set.Ioi (-1))) :
    (⨆ x, |h x|) < 1 ∧ ∃ K : ℝ≥0, K < 1 ∧ LipschitzWith K h := by
  obtain ⟨n, c, hc, rfl⟩ := hh
  let : Nonempty X := ⟨(c 0).center⟩
  let C := univ.sup' univ_nonempty (fun i => max (-((c i).intercept : ℝ)) ((c i).cap : ℝ))
  have hC (i) (x : X) : |(c i).eval x| ≤ C :=
    ((c i).abs_eval_le x).trans (le_sup' (fun j => max (-((c j).intercept : ℝ)) ((c j).cap : ℝ)) (mem_univ i))
  have hCu : C < 1 := sup'_lt_iff _ |>.2 fun i _ => max_lt
    (by have hi : (-1 : ℝ) < (c i).intercept := by exact_mod_cast (hc i : -1 < (c i).intercept)
        linarith)
    (by exact_mod_cast (c i).cap_mem.2)
  refine ⟨(ciSup_le fun x => ?_).trans_lt hCu, ?_⟩
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (n + 1))) (fun i => (c i).eval x)
    simpa only [finiteConeMin, hi] using hC i x
  · exact finiteConeMin_lipschitz_lt_one c

/-- Each normalized test takes values in the closed unit ball. -/
theorem abs_le_one_of_mem_normalized_finiteConeTests {h : X → ℝ}
    (hh : h ∈ finiteConeTests D (Set.Ioi (-1))) (x : X) : |h x| ≤ 1 := by
  obtain ⟨n, c, hc, rfl⟩ := hh
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (n + 1)))
    (fun i => (c i).eval x)
  rw [finiteConeMin, hi]
  apply ((c i).abs_eval_le x).trans
  apply max_le
  · have hh : (-1 : ℝ) < (c i).intercept := by exact_mod_cast (hc i : -1 < (c i).intercept)
    linarith
  · exact_mod_cast (c i).cap_mem.2.le

/-- The literal unnormalized family contains a one-cone test with value `-2` at its center. -/
theorem exists_mem_finiteConeTests_value_neg_two {y : X} (hy : y ∈ D) :
    ∃ h ∈ finiteConeTests D univ, h y = -2 ∧ 2 ≤ ⨆ x, |h x| := by
  let c : TruncatedDistanceCone D := ⟨⟨y, hy⟩, -2, 1/2, 1/2, by norm_num, by norm_num⟩
  have hmin : finiteConeMin (fun _ : Fin 1 => c) = c.eval := by
    funext x; simp [finiteConeMin]
  have hy2 : c.eval y = -2 := by norm_num [TruncatedDistanceCone.eval, c]
  refine ⟨c.eval, ⟨0, fun _ => c, fun _ => mem_univ _, hmin⟩, hy2, ?_⟩
  have hb : BddAbove (range (fun x => |c.eval x|)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact c.abs_eval_le x⟩
  have := le_ciSup hb y
  simpa [hy2] using this

/-- A countable set of centers yields countably many finite minima. -/
theorem finiteConeTests_countable (hD : D.Countable) (I : Set ℚ) :
    (finiteConeTests D I).Countable := by
  let : Countable D := hD.to_subtype
  let encode (c : TruncatedDistanceCone D) : D × ℚ × ℚ × ℚ :=
    (c.center, c.intercept, c.slope, c.cap)
  have hinj : Injective encode := by
    rintro ⟨y, a, b, d, _, _⟩ ⟨y', a', b', d', _, _⟩ h
    simp only [encode, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  let : Countable (TruncatedDistanceCone D) := hinj.countable
  let eval (v : Σ n : ℕ, Fin (n + 1) → TruncatedDistanceCone D) := finiteConeMin v.2
  apply (Set.countable_range eval).mono
  rintro h ⟨n, c, _, rfl⟩
  exact ⟨⟨n, c⟩, rfl⟩

omit [PseudoMetricSpace X] in
/-- Taking rational multiples preserves countability. -/
theorem rationalTestMultiples_countable {S : Set (X → ℝ)} (hS : S.Countable) :
    (rationalTestMultiples S).Countable := by
  let : Countable S := hS.to_subtype
  apply (Set.countable_range (fun w : ℚ × S => fun x => (w.1 : ℝ) * w.2.1 x)).mono
  rintro f ⟨q, h, hh, rfl⟩
  exact ⟨(q, ⟨h, hh⟩), rfl⟩

open Filter MeasureTheory Topology BoundedContinuousFunction

section Approximation

variable [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem exists_cone_above_lipschitz [Nonempty X] (hD : D.Countable) (hd : Dense D)
    (g : X →ᵇ ℝ) {K : ℝ≥0} (hg : LipschitzWith K g) (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X →ᵇ ℝ, (H : X → ℝ) ∈ rationalTestMultiples (finiteConeTests D (Set.Ioi (-1))) ∧
      g ≤ H ∧ ∫ x, H x ∂μ ≤ ∫ x, g x ∂μ + ε := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt ‖g‖
  obtain ⟨k, hk⟩ := exists_nat_gt (K : ℝ)
  let N := max B k + 1
  have hBN : B < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hkN : k < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have hNQ : (0 : ℚ) < N := by exact_mod_cast (Nat.zero_le B).trans_lt hBN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNQ
  have hBR : (0 : ℝ) < B := (norm_nonneg _).trans_lt hB
  have hkR : (0 : ℝ) < k := K.coe_nonneg.trans_lt hk
  let : Countable D := hD.to_subtype
  let A := {w : D × ℚ // g w.1 ≤ (w.2 : ℝ)}
  let : Nonempty A := by
    obtain ⟨y, hy⟩ := hd.nonempty
    refine ⟨⟨(⟨y, hy⟩, B), ?_⟩⟩
    simpa using (le_abs_self (g y)).trans ((g.norm_coe_le_norm y).trans hB.le)
  obtain ⟨e, he⟩ : ∃ e : ℕ → A, Surjective e :=
    (countable_iff_exists_surjective).1 inferInstance
  let c (w : A) : TruncatedDistanceCone D :=
    { center := w.1.1, intercept := w.1.2 / N, slope := (k : ℚ) / N, cap := (B : ℚ) / N
      slope_mem := ⟨div_pos (by exact_mod_cast hkR) hNQ,
        (div_lt_one hNQ).2 (by exact_mod_cast hkN)⟩
      cap_mem := ⟨div_pos (by exact_mod_cast hBR) hNQ,
        (div_lt_one hNQ).2 (by exact_mod_cast hBN)⟩ }
  have hnormalized (w : A) : -1 < (c w).intercept := by
    change -1 < w.1.2 / N
    rw [lt_div_iff₀ hNQ]
    have hlow := neg_le_of_abs_le (g.norm_coe_le_norm (w.1.1 : X))
    have hBN' : (B : ℝ) < N := by exact_mod_cast hBN
    have hq : -(N : ℝ) < (w.1.2 : ℝ) := by linarith [w.2]
    simpa only [neg_one_mul] using (show -(N : ℚ) < w.1.2 by exact_mod_cast hq)
  have hform (w : A) (x : X) : (N : ℝ) * (c w).eval x =
      min ((w.1.2 : ℝ) + (k : ℝ) * dist x w.1.1) (B : ℝ) := by
    simp only [c, TruncatedDistanceCone.eval, Rat.cast_div, Rat.cast_natCast]
    rw [mul_min_of_nonneg _ _ hNR.le]
    congr 1 <;> field_simp [hNR.ne']
  have habove (w : A) (x : X) : g x ≤ (N : ℝ) * (c w).eval x := by
    rw [hform]
    have hdist := hg.dist_le_mul x (w.1.1 : X)
    rw [Real.dist_eq] at hdist
    refine le_min ?_ ((le_abs_self _).trans ((g.norm_coe_le_norm x).trans hB.le))
    linarith [le_of_abs_le hdist, w.2, mul_le_mul_of_nonneg_right hk.le
      (dist_nonneg (x := x) (y := (w.1.1 : X)))]
  let cones (m : ℕ) (i : Fin (m + 1)) := c (e i.val)
  let s (m : ℕ) (x : X) := (N : ℝ) * finiteConeMin (cones m) x
  have hbounds (m : ℕ) (x : X) : g x ≤ s m x ∧ s m x ≤ B := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (m + 1)))
      (fun i => (cones m i).eval x)
    simp only [s, finiteConeMin, hi]
    exact ⟨habove _ _, (hform (e i.val) x).trans_le (min_le_right _ _)⟩
  have hlim (x : X) : Tendsto (fun m => s m x) atTop (𝓝 (g x)) := by
    refine tendsto_order.2 ⟨fun _ hl => Eventually.of_forall fun m =>
      hl.trans_le (hbounds m x).1, fun b hb => ?_⟩
    let V := {y : X | g y + (k : ℝ) * dist x y < b}
    have hopen : IsOpen V := isOpen_lt
      (g.continuous.add (continuous_const.mul (continuous_const.dist continuous_id))) continuous_const
    obtain ⟨y, hyD, hy⟩ := hd.exists_mem_open hopen ⟨x, by simpa [V] using hb⟩
    change g y + (k : ℝ) * dist x y < b at hy
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show g y < b - (k : ℝ) * dist x y by linarith)
    let w : A := ⟨(⟨y, hyD⟩, q), hq₁.le⟩
    obtain ⟨j, hj⟩ := he w
    filter_upwards [eventually_ge_atTop j] with m hm
    let i : Fin (m + 1) := ⟨j, by omega⟩
    calc
      s m x ≤ (N : ℝ) * (cones m i).eval x :=
        mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ i)) hNR.le
      _ = (N : ℝ) * (c w).eval x := by change _ * (c (e j)).eval x = _; rw [hj]
      _ ≤ (q : ℝ) + (k : ℝ) * dist x y := (hform w x).trans_le (min_le_left _ _)
      _ < b := by linarith
  have hbound (m : ℕ) (x : X) : ‖s m x‖ ≤ (B : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg hB.le).trans
      ((neg_le_of_abs_le (g.norm_coe_le_norm x)).trans (hbounds m x).1), (hbounds m x).2⟩
  let H (m : ℕ) : X →ᵇ ℝ := ofNormedAddCommGroup (s m)
    (continuous_const.mul (finiteConeMin_lipschitz_lt_one (cones m)).choose_spec.2.continuous)
    B (hbound m)
  have hint : Tendsto (fun m => ∫ x, H m x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (B : ℝ))
      (fun m => (H m).continuous.aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall (hbound m)) (Eventually.of_forall hlim)
  obtain ⟨m, hm⟩ := (hint.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  refine ⟨H m, ⟨N, _, ⟨m, cones m, fun i => hnormalized _, rfl⟩, ?_⟩,
    fun x => (hbounds m x).1, hm.le⟩
  funext x
  exact congrArg (fun r : ℝ => r * finiteConeMin (cones m) x) (Rat.cast_natCast N).symm

/-- **AGS (5.1.2b) and (5.1.5c).** Rational multiples of normalized finite minima
approximate every bounded continuous function from above in integral. -/
theorem exists_normalized_cone_ge_integral_sub [Nonempty X] (hD : D.Countable) (hd : Dense D)
    (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X →ᵇ ℝ, (H : X → ℝ) ∈ rationalTestMultiples (finiteConeTests D (Set.Ioi (-1))) ∧
      f ≤ H ∧ ∫ x, H x ∂μ ≤ ∫ x, f x ∂μ + ε := by
  obtain ⟨g, ⟨_, hg⟩, hfg, hi⟩ := exists_lipschitz_ge_integral_sub f μ (half_pos hε)
  obtain ⟨H, hH, hgH, hj⟩ := exists_cone_above_lipschitz hD hd g hg μ (half_pos hε)
  exact ⟨H, hH, hfg.trans hgH, by linarith⟩

/-- **AGS (5.1.2a) and (5.1.5c).** The same rational multiples give approximation
from below in integral. -/
theorem exists_normalized_cone_le_integral_add [Nonempty X] (hD : D.Countable) (hd : Dense D)
    (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X →ᵇ ℝ, (H : X → ℝ) ∈ rationalTestMultiples (finiteConeTests D (Set.Ioi (-1))) ∧
      H ≤ f ∧ ∫ x, f x ∂μ ≤ ∫ x, H x ∂μ + ε := by
  obtain ⟨H, ⟨q, h, hh, he⟩, hfg, hi⟩ := exists_normalized_cone_ge_integral_sub hD hd (-f) μ hε
  refine ⟨-H, ⟨-q, h, hh, ?_⟩, fun x => by simpa using neg_le_neg (hfg x), ?_⟩
  · funext x
    change -(H x) = (((-q : ℚ) : ℝ) * h x)
    rw [congrFun he x, Rat.cast_neg, neg_mul]
  · simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hi ⊢
    linarith

/-- **AGS (5.1.5).** Convergence of integrals on the normalized finite minima with
centers in any countable dense set is equivalent to narrow convergence of probabilities. -/
theorem tendsto_iff_forall_normalized_finiteConeTests (hD : D.Countable) (hd : Dense D)
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X} :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ h ∈ finiteConeTests D (Set.Ioi (-1)),
      Tendsto (fun n => ∫ x, h x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, h x ∂(μ : Measure X))) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  constructor
  · intro hn h hh
    let H : X →ᵇ ℝ := ofNormedAddCommGroup h
      (strict_bounds_of_mem_normalized_finiteConeTests hh).2.choose_spec.2.continuous 1
      (abs_le_one_of_mem_normalized_finiteConeTests hh)
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hn H
  · intro hn
    apply tendsto_of_forall_approx
      (C₀ := {F : X →ᵇ ℝ | (F : X → ℝ) ∈ rationalTestMultiples (finiteConeTests D (Set.Ioi (-1)))})
      (C := Set.univ)
    · rintro F ⟨q, h, hh, he⟩
      simpa only [he, integral_const_mul] using (hn h hh).const_mul (q : ℝ)
    · exact fun f _ _ hε => exists_normalized_cone_le_integral_add hD hd f μ hε
    · exact fun f _ _ hε => exists_normalized_cone_ge_integral_sub hD hd f μ hε
    · simp [Submodule.span_univ]

end Approximation

end GradientFlows
