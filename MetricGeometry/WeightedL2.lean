module

/- Part of the shared library `MetricGeometry` (first written for the CurvatureSign project):
   Countable weighted `ℓ²` products of pointed metric spaces: metric, completeness, geodesics, and
   `CBB(0)`.
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import MetricGeometry.CBB0

/-!
# Weighted `ℓ²` products

For pointed metric spaces `(X i, o i)`, `i ∈ ℕ`, and positive weights `w i`,
`WeightedL2 X o w` is the space of sequences `x` with `∑ w i d(x i, o i)² < ∞` and the distance
`d(x, y) = (∑ w i d(x i, y i)²)^{1/2}`. Positivity of the weights is the instance argument
`[Fact (∀ i, 0 < w i)]`.

* `WeightedL2.metricSpace`, `WeightedL2.dist_sq`, `WeightedL2.coord_dist_le` — the metric.
* `WeightedL2.completeSpace` — complete when every factor is complete.
* `WeightedL2.geodesicSpace` — geodesic when every factor is geodesic.
* `WeightedL2.cbb0` — `CBB(0)` when every factor is `CBB(0)`, proved linearly in `d²` through
  `cbb0_iff_quadForm`.
-/

@[expose] public section

namespace MetricGeometry

universe u

open Set Filter Topology
open EVIPaper.Sec2

/-- The weighted `ℓ²` product of the pointed metric spaces `(X i, o i)` with weights `w i`: the
sequences `x` with `∑ w i d(x i, o i)² < ∞`. -/
structure WeightedL2 (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (w : ℕ → ℝ) where
  val : ∀ i : ℕ, X i
  bdd : Summable (fun i : ℕ => w i * dist (val i) (o i) ^ 2)

namespace WeightedL2

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {w : ℕ → ℝ}
  [Fact (∀ i, 0 < w i)]

/-- The weights are positive. -/
theorem weight_pos (w : ℕ → ℝ) [Fact (∀ i, 0 < w i)] (i : ℕ) : 0 < w i :=
  (Fact.out : ∀ i, 0 < w i) i

omit [Fact (∀ i, 0 < w i)] in
@[ext]
theorem ext {x y : WeightedL2 X o w}
    (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

/-- Basepoint `(o i)_{i ∈ ℕ}` of `WeightedL2 X o w`. -/
noncomputable def origin : WeightedL2 X o w where
  val := fun i => (o i)
  bdd := by simp [dist_self]

theorem dist_sq_summable (x y : WeightedL2 X o w) :
    Summable (fun i : ℕ => w i * dist (x.val i) (y.val i) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (weight_pos w i).le (sq_nonneg _)) (fun i => ?_)
    ((x.bdd.mul_left 2).add (y.bdd.mul_left 2))
  have htri : dist (x.val i) (y.val i) ≤
      dist (x.val i) (o i) + dist (y.val i) (o i) := by
    rw [dist_comm (y.val i) (o i)]
    exact dist_triangle (x.val i) (o i) (y.val i)
  have hsq : dist (x.val i) (y.val i) ^ 2 ≤
      2 * dist (x.val i) (o i) ^ 2 + 2 * dist (y.val i) (o i) ^ 2 := by
    nlinarith [sq_nonneg (dist (x.val i) (o i) - dist (y.val i) (o i)),
      dist_nonneg (x := x.val i) (y := y.val i)]
  have hw := (weight_pos w i).le
  nlinarith

noncomputable def distFn (x y : WeightedL2 X o w) : ℝ :=
  Real.sqrt (∑' i : ℕ, w i * dist (x.val i) (y.val i) ^ 2)

theorem distFn_sq (x y : WeightedL2 X o w) :
    distFn x y ^ 2 = ∑' i : ℕ, w i * dist (x.val i) (y.val i) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i => mul_nonneg (weight_pos w i).le (sq_nonneg _))

omit [Fact (∀ i, 0 < w i)] in
theorem distFn_nonneg (x y : WeightedL2 X o w) : 0 ≤ distFn x y :=
  Real.sqrt_nonneg _

theorem distFn_triangle (x y z : WeightedL2 X o w) :
    distFn x z ≤ distFn x y + distFn y z := by
  have hts : (∑' i : ℕ, w i * dist (x.val i) (z.val i) ^ 2) ≤
      (distFn x y + distFn y z) ^ 2 := by
    refine (dist_sq_summable x z).tsum_le_of_sum_range_le fun M => ?_
    let a : ℕ → ℝ := fun i => Real.sqrt (w i) * dist (x.val i) (y.val i)
    let b : ℕ → ℝ := fun i => Real.sqrt (w i) * dist (y.val i) (z.val i)
    have hcs : (∑ i ∈ Finset.range M, a i * b i) ^ 2 ≤
        (∑ i ∈ Finset.range M, a i ^ 2) * (∑ i ∈ Finset.range M, b i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) a b
    have ha_sq : ∑ i ∈ Finset.range M, a i ^ 2 =
        ∑ i ∈ Finset.range M, w i * dist (x.val i) (y.val i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (weight_pos w i).le]
    have hb_sq : ∑ i ∈ Finset.range M, b i ^ 2 =
        ∑ i ∈ Finset.range M, w i * dist (y.val i) (z.val i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (weight_pos w i).le]
    have hA : ∑ i ∈ Finset.range M, a i ^ 2 ≤ distFn x y ^ 2 := by
      rw [ha_sq, distFn_sq]
      exact (dist_sq_summable x y).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (weight_pos w i).le (sq_nonneg _))
    have hB : ∑ i ∈ Finset.range M, b i ^ 2 ≤ distFn y z ^ 2 := by
      rw [hb_sq, distFn_sq]
      exact (dist_sq_summable y z).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (weight_pos w i).le (sq_nonneg _))
    have hAB : ∑ i ∈ Finset.range M, a i * b i ≤ distFn x y * distFn y z := by
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range M, a i * b i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      have hsq : (∑ i ∈ Finset.range M, a i * b i) ^ 2 ≤ (distFn x y * distFn y z) ^ 2 := by
        rw [mul_pow]
        exact hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _))
      exact (pow_le_pow_iff_left₀ hnonneg
        (mul_nonneg (distFn_nonneg x y) (distFn_nonneg y z)) two_ne_zero).1 hsq
    have hstep : ∑ i ∈ Finset.range M, w i * dist (x.val i) (z.val i) ^ 2 ≤
        (∑ i ∈ Finset.range M, a i ^ 2) + 2 * (∑ i ∈ Finset.range M, a i * b i) +
        (∑ i ∈ Finset.range M, b i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri := dist_triangle (x.val i) (y.val i) (z.val i)
      have hsq : dist (x.val i) (z.val i) ^ 2 ≤
          (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      have hrhs : a i ^ 2 + 2 * (a i * b i) + b i ^ 2 =
          w i * (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 := by
        dsimp only [a, b]
        have hw1 : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (weight_pos w i).le
        have hw2 : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
          Real.mul_self_sqrt (weight_pos w i).le
        calc (Real.sqrt (w i) * dist (x.val i) (y.val i)) ^ 2 +
              2 * (Real.sqrt (w i) * dist (x.val i) (y.val i) *
                (Real.sqrt (w i) * dist (y.val i) (z.val i))) +
              (Real.sqrt (w i) * dist (y.val i) (z.val i)) ^ 2
            = Real.sqrt (w i) ^ 2 * dist (x.val i) (y.val i) ^ 2 +
              2 * ((Real.sqrt (w i) * Real.sqrt (w i)) *
                (dist (x.val i) (y.val i) * dist (y.val i) (z.val i))) +
              Real.sqrt (w i) ^ 2 * dist (y.val i) (z.val i) ^ 2 := by ring
          _ = w i * (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 := by
              rw [hw1, hw2]; ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hsq (weight_pos w i).le
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (distFn_nonneg x y) (distFn_nonneg y z), hts⟩

/-- Metric space structure on `WeightedL2 X o w`. -/
noncomputable instance metricSpace :
    MetricSpace (WeightedL2 X o w) where
  dist := distFn
  dist_self x := by simp [distFn, dist_self]
  dist_comm x y := by simp [distFn, dist_comm]
  dist_triangle := distFn_triangle
  eq_of_dist_eq_zero {x y} h := by
    have hsq : (∑' i : ℕ, w i * dist (x.val i) (y.val i) ^ 2) = 0 := by
      rw [← distFn_sq x y, show distFn x y = 0 from h]; norm_num
    ext i
    have hle : w i * dist (x.val i) (y.val i) ^ 2 ≤ 0 := by
      rw [← hsq]
      exact (dist_sq_summable x y).le_tsum i
        (fun j _ => mul_nonneg (weight_pos w j).le (sq_nonneg _))
    have h0 : dist (x.val i) (y.val i) ^ 2 = 0 := by
      nlinarith [weight_pos w i, sq_nonneg (dist (x.val i) (y.val i))]
    exact dist_eq_zero.1 (sq_eq_zero_iff.1 h0)

theorem dist_sq (x y : WeightedL2 X o w) :
    dist x y ^ 2 = ∑' i : ℕ, w i * dist (x.val i) (y.val i) ^ 2 :=
  distFn_sq x y

theorem coord_dist_sq_le (x y : WeightedL2 X o w) (i : ℕ) :
    w i * dist (x.val i) (y.val i) ^ 2 ≤ dist x y ^ 2 := by
  rw [dist_sq]
  exact (dist_sq_summable x y).le_tsum i (fun j _ => mul_nonneg (weight_pos w j).le (sq_nonneg _))

theorem coord_dist_le (x y : WeightedL2 X o w) (i : ℕ) :
    Real.sqrt (w i) * dist (x.val i) (y.val i) ≤ dist x y := by
  have hsq : (Real.sqrt (w i) * dist (x.val i) (y.val i)) ^ 2 ≤ dist x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (weight_pos w i).le]
    exact coord_dist_sq_le x y i
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    dist_nonneg two_ne_zero).1 hsq

theorem continuous_eval (i : ℕ) :
    Continuous (fun x : WeightedL2 X o w => x.val i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨Real.sqrt (w i) * ε, mul_pos (Real.sqrt_pos.2 (weight_pos w i)) hε, fun y hy => ?_⟩
  have h1 := coord_dist_le y x i
  have h2 : Real.sqrt (w i) * dist (y.val i) (x.val i) < Real.sqrt (w i) * ε :=
    lt_of_le_of_lt h1 hy
  exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (weight_pos w i))).1 h2

/-- Completeness of `WeightedL2 X o w`. -/
instance completeSpace [∀ i, CompleteSpace (X i)] : CompleteSpace (WeightedL2 X o w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ i, ∃ z : (X i), Tendsto (fun n => (u n).val i) atTop (𝓝 z) := by
    intro i
    have hci : CauchySeq (fun n => (u n).val i) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (Real.sqrt (w i) * ε) (mul_pos (Real.sqrt_pos.2 (weight_pos w i)) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := coord_dist_le (u m) (u n) i
      exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (weight_pos w i))).1
        (lt_of_le_of_lt h1 (hN m hm n hn))
    exact cauchySeq_tendsto_of_complete hci
  let zval : ∀ i, (X i) := fun i => Classical.choose (hcoord i)
  have hzval : ∀ i, Tendsto (fun n => (u n).val i) atTop (𝓝 (zval i)) :=
    fun i => Classical.choose_spec (hcoord i)
  have htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℕ,
      ∑ i ∈ Finset.range M, w i * dist ((u n).val i) (zval i) ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn M => ?_⟩
    have htend : Tendsto
        (fun m => ∑ i ∈ Finset.range M, w i * dist ((u n).val i) ((u m).val i) ^ 2)
        atTop (𝓝 (∑ i ∈ Finset.range M, w i * dist ((u n).val i) (zval i) ^ 2)) :=
      tendsto_finsetSum (Finset.range M) fun i _ =>
        (((tendsto_const_nhds.dist (hzval i)).pow 2).const_mul (w i))
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : ∑ i ∈ Finset.range M, w i * dist ((u n).val i) ((u m).val i) ^ 2 ≤
        dist (u n) (u m) ^ 2 := by
      rw [dist_sq]
      exact (dist_sq_summable (u n) (u m)).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (weight_pos w i).le (sq_nonneg _))
    exact h1.trans (pow_le_pow_left₀ dist_nonneg (hN n hn m hm).le 2)
  obtain ⟨N0, hN0⟩ := htail 1 one_pos
  have hsum_N0 : Summable (fun i => w i * dist ((u N0).val i) (zval i) ^ 2) :=
    summable_of_sum_range_le (c := 1) (fun i => mul_nonneg (weight_pos w i).le (sq_nonneg _))
      (fun M => (hN0 N0 le_rfl M).trans_eq (one_pow 2))
  have hz_bdd : Summable (fun i => w i * dist (zval i) (o i) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (weight_pos w i).le (sq_nonneg _)) (fun i => ?_)
      ((hsum_N0.mul_left 2).add ((u N0).bdd.mul_left 2))
    have htri := dist_triangle (zval i) ((u N0).val i) (o i)
    rw [dist_comm (zval i) ((u N0).val i)] at htri
    have hsq : dist (zval i) (o i) ^ 2 ≤
        2 * dist ((u N0).val i) (zval i) ^ 2 + 2 * dist ((u N0).val i) (o i) ^ 2 := by
      nlinarith [sq_nonneg (dist ((u N0).val i) (zval i) - dist ((u N0).val i) (o i)),
        dist_nonneg (x := zval i) (y := (o i))]
    have hw := (weight_pos w i).le
    nlinarith
  let z : WeightedL2 X o w := ⟨zval, hz_bdd⟩
  refine ⟨z, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hsq : dist (u n) z ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [dist_sq]
    exact (dist_sq_summable (u n) z).tsum_le_of_sum_range_le (fun M => hN n hn M)
  have hle : dist (u n) z ≤ ε / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (half_pos hε).le two_ne_zero).1 hsq
  linarith

/-- Geodesic space structure on `WeightedL2 X o w` via coordinatewise geodesics. -/
instance geodesicSpace [∀ i, GeodesicSpace (X i)] : GeodesicSpace (WeightedL2 X o w) := by
  refine ⟨fun x y => ?_⟩
  let γi : ∀ i, ℝ → (X i) := fun i =>
    Classical.choose (GeodesicSpace.exists_geodesic (x.val i) (y.val i))
  have hγi : ∀ i, IsGeodesicBetween (γi i) (x.val i) (y.val i) :=
    fun i => Classical.choose_spec (GeodesicSpace.exists_geodesic (x.val i) (y.val i))
  let γ : ℝ → WeightedL2 X o w := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨fun i => γi i t, by
        refine Summable.of_nonneg_of_le
          (fun i => mul_nonneg (weight_pos w i).le (sq_nonneg _)) (fun i => ?_)
          (((dist_sq_summable x y).mul_left 2).add (x.bdd.mul_left 2))
        have h1 := dist_triangle (γi i t) (x.val i) (o i)
        have h2 := (hγi i).1.dist_eq t ht 0 zero_mem_unit
        rw [(hγi i).2.1, (hγi i).2.2, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
        have h3 : t * dist (x.val i) (y.val i) ≤ dist (x.val i) (y.val i) :=
          mul_le_of_le_one_left dist_nonneg ht.2
        have htri : dist (γi i t) (o i) ≤
            dist (x.val i) (y.val i) + dist (x.val i) (o i) := by linarith
        have hsq : dist (γi i t) (o i) ^ 2 ≤
            2 * dist (x.val i) (y.val i) ^ 2 + 2 * dist (x.val i) (o i) ^ 2 := by
          nlinarith [sq_nonneg (dist (x.val i) (y.val i) - dist (x.val i) (o i)),
            dist_nonneg (x := γi i t) (y := (o i))]
        have hw := (weight_pos w i).le
        nlinarith⟩
    else x
  have hγ0 : γ 0 = x := by
    ext i; simp only [γ, dite_eq_left zero_mem_unit]; exact (hγi i).2.1
  have hγ1 : γ 1 = y := by
    ext i; simp only [γ, dite_eq_left one_mem_unit]; exact (hγi i).2.2
  refine ⟨γ, ⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  have hsq : dist (γ s) (γ t) ^ 2 = (|t - s| * dist x y) ^ 2 := by
    rw [dist_sq, mul_pow, dist_sq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [γ, dite_eq_left hs, dite_eq_left ht]
    have h := (hγi i).1.dist_eq s hs t ht
    rw [(hγi i).2.1, (hγi i).2.2] at h
    rw [h, mul_pow]; ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq

/-- `WeightedL2 X o w` satisfies `CBB0`, proved linearly in `d²` via `cbb0_iff_quadForm`. -/
theorem cbb0 (hcbb : ∀ i, CBB0 (X i)) : CBB0 (WeightedL2 X o w) := by
  rw [cbb0_iff_quadForm]
  intro m a b c ta tb tc hta htb htc
  have hq : ∀ i, 0 ≤ w i *
      ((ta + tb + tc) *
          (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
            tc * dist (m.val i) (c.val i) ^ 2) -
        (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
          tc * ta * dist (c.val i) (a.val i) ^ 2)) := fun i => by
    have hi := (cbb0_iff_quadForm.1 (hcbb i)) (m.val i) (a.val i) (b.val i) (c.val i)
      ta tb tc hta htb htc
    have hring :
        (ta + tb + tc) *
            (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
              tc * dist (m.val i) (c.val i) ^ 2) -
          (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
            tc * ta * dist (c.val i) (a.val i) ^ 2) =
        ta ^ 2 * dist (m.val i) (a.val i) ^ 2 + tb ^ 2 * dist (m.val i) (b.val i) ^ 2 +
          tc ^ 2 * dist (m.val i) (c.val i) ^ 2 +
          ta * tb * (dist (m.val i) (a.val i) ^ 2 + dist (m.val i) (b.val i) ^ 2 -
            dist (a.val i) (b.val i) ^ 2) +
          tb * tc * (dist (m.val i) (b.val i) ^ 2 + dist (m.val i) (c.val i) ^ 2 -
            dist (b.val i) (c.val i) ^ 2) +
          tc * ta * (dist (m.val i) (c.val i) ^ 2 + dist (m.val i) (a.val i) ^ 2 -
            dist (c.val i) (a.val i) ^ 2) := by ring
    rw [hring]
    exact mul_nonneg (weight_pos w i).le hi
  have hsma := (dist_sq_summable m a).mul_left ((ta + tb + tc) * ta)
  have hsmb := (dist_sq_summable m b).mul_left ((ta + tb + tc) * tb)
  have hsmc := (dist_sq_summable m c).mul_left ((ta + tb + tc) * tc)
  have hsab := (dist_sq_summable a b).mul_left (ta * tb)
  have hsbc := (dist_sq_summable b c).mul_left (tb * tc)
  have hsca := (dist_sq_summable c a).mul_left (tc * ta)
  have heq :
      (ta + tb + tc) * (ta * dist m a ^ 2 + tb * dist m b ^ 2 + tc * dist m c ^ 2) -
        (ta * tb * dist a b ^ 2 + tb * tc * dist b c ^ 2 + tc * ta * dist c a ^ 2) =
      ∑' i : ℕ, w i *
        ((ta + tb + tc) *
            (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
              tc * dist (m.val i) (c.val i) ^ 2) -
          (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
            tc * ta * dist (c.val i) (a.val i) ^ 2)) := by
    have h1 := ((hsma.add hsmb).add hsmc).tsum_sub ((hsab.add hsbc).add hsca)
    rw [((hsma.add hsmb).tsum_add hsmc), (hsma.tsum_add hsmb),
      ((hsab.add hsbc).tsum_add hsca), (hsab.tsum_add hsbc),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h1
    rw [dist_sq m a, dist_sq m b, dist_sq m c, dist_sq a b, dist_sq b c, dist_sq c a]
    convert h1.symm using 1
    · ring
    · refine tsum_congr fun i => by ring
  have hgoal :
      ta ^ 2 * dist m a ^ 2 + tb ^ 2 * dist m b ^ 2 + tc ^ 2 * dist m c ^ 2 +
        ta * tb * (dist m a ^ 2 + dist m b ^ 2 - dist a b ^ 2) +
        tb * tc * (dist m b ^ 2 + dist m c ^ 2 - dist b c ^ 2) +
        tc * ta * (dist m c ^ 2 + dist m a ^ 2 - dist c a ^ 2) =
      (ta + tb + tc) * (ta * dist m a ^ 2 + tb * dist m b ^ 2 + tc * dist m c ^ 2) -
        (ta * tb * dist a b ^ 2 + tb * tc * dist b c ^ 2 + tc * ta * dist c a ^ 2) := by ring
  rw [hgoal, heq]
  exact tsum_nonneg hq

end WeightedL2

end MetricGeometry
