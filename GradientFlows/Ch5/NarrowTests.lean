module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# AGS §5.1: test families for narrow convergence, (5.1.1)–(5.1.4)

Formalises part of `AGS-5.1.0` (pp. 106–107).

## Main definitions
* `GradientFlows.infConv f k` — the inf-convolution `x ↦ inf_y f(y) + k d(x, y)` of (5.1.4), the
  Moreau–Yosida approximation of exponent `1`.

## Main theorems
* `GradientFlows.tendsto_of_forall_approx` — (5.1.2)–(5.1.3): if `C₀` approximates every `f ∈ C`
  from below and from above in `μ`-integral, `span C` is uniformly dense in `C_b(X)`, and
  `∫ h dμₙ → ∫ h dμ` for every `h ∈ C₀`, then `μₙ → μ` narrowly.
* `GradientFlows.infConv_le`, `GradientFlows.le_infConv`, `GradientFlows.lipschitzWith_infConv`,
  `GradientFlows.infConv_mono`, `GradientFlows.tendsto_infConv` — (5.1.4): `inf f ≤ f_k ≤ f`,
  `f_k` is `k`-Lipschitz, nondecreasing in `k`, and `f_k → f` at every point of lower
  semicontinuity.
* `GradientFlows.exists_lipschitz_le_integral_add`, `GradientFlows.exists_lipschitz_ge_integral_sub`
  — bounded Lipschitz functions satisfy (5.1.2a) and (5.1.2b) for every bounded continuous `f` and
  every finite measure.
* `GradientFlows.tendsto_of_forall_lipschitz` — hence convergence on bounded Lipschitz functions is
  narrow convergence (also Mathlib's `tendsto_iff_forall_lipschitz_integral_tendsto`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric BoundedContinuousFunction TopologicalSpace
open scoped ENNReal NNReal

namespace GradientFlows

/-! ### (5.1.2)–(5.1.3) -/

section Approx

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For a probability measure, integration of bounded continuous functions is `1`-Lipschitz for
the uniform distance. -/
theorem abs_integral_sub_le_dist (ν : ProbabilityMeasure X) (f g : X →ᵇ ℝ) :
    |∫ x, f x ∂(ν : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ dist f g := by
  rw [← integral_sub (f.integrable _) (g.integrable _)]
  have := norm_integral_le_of_norm_le_const (μ := (ν : Measure X)) (f := fun x ↦ f x - g x)
    (C := dist f g) (Eventually.of_forall fun x ↦ by
      rw [dist_eq_norm]; exact (f - g).norm_coe_le_norm x)
  simpa using this

/-- **(5.1.2)–(5.1.3)**. -/
theorem tendsto_of_forall_approx {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    {C₀ C : Set (X →ᵇ ℝ)}
    (hC₀ : ∀ h ∈ C₀, Tendsto (fun n ↦ ∫ x, h x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, h x ∂(μ : Measure X))))
    (hbelow : ∀ f ∈ C, ∀ ε : ℝ, 0 < ε → ∃ h ∈ C₀, h ≤ f ∧
      ∫ x, f x ∂(μ : Measure X) ≤ ∫ x, h x ∂(μ : Measure X) + ε)
    (habove : ∀ f ∈ C, ∀ ε : ℝ, 0 < ε → ∃ h ∈ C₀, f ≤ h ∧
      ∫ x, h x ∂(μ : Measure X) ≤ ∫ x, f x ∂(μ : Measure X) + ε)
    (hdense : Dense (Submodule.span ℝ C : Set (X →ᵇ ℝ))) :
    Tendsto μs atTop (𝓝 μ) := by
  set I : ProbabilityMeasure X → (X →ᵇ ℝ) → ℝ := fun ν f ↦ ∫ x, f x ∂(ν : Measure X) with hI
  -- the subspace of good test functions
  let S : Submodule ℝ (X →ᵇ ℝ) :=
    { carrier := {f | Tendsto (fun n ↦ I (μs n) f) atTop (𝓝 (I μ f))}
      add_mem' := by
        intro f g hf hg
        simp only [mem_ofPred_eq, hI, coe_add, Pi.add_apply] at hf hg ⊢
        simp_rw [integral_add (f.integrable _) (g.integrable _)]
        exact hf.add hg
      zero_mem' := by simp [hI]
      smul_mem' := by
        intro c f hf
        simp only [mem_ofPred_eq, hI, coe_smul, smul_eq_mul] at hf ⊢
        simp_rw [integral_const_mul]
        exact hf.const_mul c }
  have hCS : C ⊆ S := by
    intro f hf
    show Tendsto (fun n ↦ I (μs n) f) atTop (𝓝 (I μ f))
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨h, hh, hhf, hint⟩ := hbelow f hf ((I μ f - a) / 2) (by linarith)
      have : a < I μ h := by simp only [hI] at ha hint ⊢; linarith
      filter_upwards [(tendsto_order.1 (hC₀ h hh)).1 a this] with n hn
      exact lt_of_lt_of_le hn (integral_mono (h.integrable _) (f.integrable _) hhf)
    · obtain ⟨h, hh, hfh, hint⟩ := habove f hf ((a - I μ f) / 2) (by linarith)
      have : I μ h < a := by simp only [hI] at ha hint ⊢; linarith
      filter_upwards [(tendsto_order.1 (hC₀ h hh)).2 a this] with n hn
      exact lt_of_le_of_lt (integral_mono (f.integrable _) (h.integrable _) hfh) hn
  have hclosed : IsClosed (S : Set (X →ᵇ ℝ)) := by
    refine isClosed_of_closure_subset fun f hf ↦ ?_
    show Tendsto (fun n ↦ I (μs n) f) atTop (𝓝 (I μ f))
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n ↦ I (μs n) g) atTop
      (𝓝 (I μ g)) from hg) (ε / 3) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := abs_integral_sub_le_dist (μs n) f g
    have h2 := abs_integral_sub_le_dist μ f g
    have h3 := hN n hn
    rw [Real.dist_eq] at h3 ⊢
    simp only [hI] at h1 h2 h3 ⊢
    calc |∫ x, f x ∂(μs n : Measure X) - ∫ x, f x ∂(μ : Measure X)|
        ≤ |∫ x, f x ∂(μs n : Measure X) - ∫ x, g x ∂(μs n : Measure X)| +
          |∫ x, g x ∂(μs n : Measure X) - ∫ x, g x ∂(μ : Measure X)| +
          |∫ x, g x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)| := by
            have := abs_sub_le (∫ x, f x ∂(μs n : Measure X)) (∫ x, g x ∂(μs n : Measure X))
              (∫ x, f x ∂(μ : Measure X))
            have := abs_sub_le (∫ x, g x ∂(μs n : Measure X)) (∫ x, g x ∂(μ : Measure X))
              (∫ x, f x ∂(μ : Measure X))
            linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [abs_sub_comm (∫ x, g x ∂(μ : Measure X))]; linarith
      _ = ε := by ring
  have hall : ∀ f : X →ᵇ ℝ, f ∈ S := by
    intro f
    have hspan : (Submodule.span ℝ C : Set (X →ᵇ ℝ)) ⊆ S := Submodule.span_le.2 hCS
    exact closure_minimal hspan hclosed (hdense f)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ hall f

end Approx

/-! ### (5.1.4): inf-convolution -/

section InfConv

variable {X : Type*} [PseudoMetricSpace X]

/-- **(5.1.4)**: the inf-convolution `f_k(x) = inf_y f(y) + k d(x, y)`. -/
noncomputable def infConv (f : X → ℝ) (k : ℝ) (x : X) : ℝ := ⨅ y, f y + k * dist x y

variable {f : X → ℝ} {m : ℝ}

theorem bddBelow_range_infConv (hm : ∀ y, m ≤ f y) {k : ℝ} (hk : 0 ≤ k) (x : X) :
    BddBelow (range fun y ↦ f y + k * dist x y) :=
  ⟨m, by rintro _ ⟨y, rfl⟩; have := mul_nonneg hk (dist_nonneg (x := x) (y := y)); linarith [hm y]⟩

/-- `f_k ≤ f`. -/
theorem infConv_le (hm : ∀ y, m ≤ f y) {k : ℝ} (hk : 0 ≤ k) (x : X) : infConv f k x ≤ f x :=
  (ciInf_le (bddBelow_range_infConv hm hk x) x).trans_eq (by simp)

/-- `inf f ≤ f_k`. -/
theorem le_infConv (hm : ∀ y, m ≤ f y) {k : ℝ} (hk : 0 ≤ k) (x : X) : m ≤ infConv f k x :=
  have : Nonempty X := ⟨x⟩
  le_ciInf fun y ↦ by have := mul_nonneg hk (dist_nonneg (x := x) (y := y)); linarith [hm y]

/-- `f_k` is `k`-Lipschitz. -/
theorem lipschitzWith_infConv (hm : ∀ y, m ≤ f y) (k : ℝ≥0) :
    LipschitzWith k (infConv f k) := by
  refine LipschitzWith.of_le_add_mul k fun x x' ↦ ?_
  have : Nonempty X := ⟨x⟩
  have h : infConv f k x - k * dist x x' ≤ infConv f k x' := by
    refine le_ciInf fun y ↦ ?_
    have h1 : infConv f k x ≤ f y + k * dist x y := ciInf_le (bddBelow_range_infConv hm k.2 x) y
    have h2 : dist x y ≤ dist x x' + dist x' y := dist_triangle _ _ _
    have h3 : (k : ℝ) * dist x y ≤ k * dist x x' + k * dist x' y := by nlinarith [k.2]
    linarith
  linarith

/-- `f_k` is nondecreasing in `k`. -/
theorem infConv_mono (hm : ∀ y, m ≤ f y) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') (x : X) :
    infConv f k x ≤ infConv f k' x := by
  have : Nonempty X := ⟨x⟩
  exact ciInf_mono (bddBelow_range_infConv hm hk x) fun y ↦ by
    have := dist_nonneg (x := x) (y := y); nlinarith

/-- **(5.1.4)**: `f_k(x) → f(x)` at every point where `f` is lower semicontinuous. -/
theorem tendsto_infConv (hm : ∀ y, m ≤ f y) {x : X} (hf : LowerSemicontinuousAt f x) :
    Tendsto (fun k : ℕ ↦ infConv f k x) atTop (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦
    Eventually.of_forall fun k ↦ lt_of_le_of_lt (infConv_le hm k.cast_nonneg x) hb⟩
  obtain ⟨a', haa', ha'⟩ := exists_between ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf a' ha')
  obtain ⟨K, hK⟩ := exists_nat_ge ((a' - m) / δ)
  refine eventually_atTop.2 ⟨K, fun k hk ↦ lt_of_lt_of_le haa' ?_⟩
  have : Nonempty X := ⟨x⟩
  refine le_ciInf fun y ↦ ?_
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  by_cases hy : dist y x < δ
  · have := mul_nonneg hk0 (dist_nonneg (x := x) (y := y))
    linarith [hball hy]
  · have hyx : δ ≤ dist x y := by rw [dist_comm]; exact not_lt.1 hy
    have hKk : (a' - m) / δ ≤ k := hK.trans (by exact_mod_cast hk)
    have : a' - m ≤ k * δ := by rwa [div_le_iff₀ hδ] at hKk
    have : k * δ ≤ k * dist x y := mul_le_mul_of_nonneg_left hyx hk0
    linarith [hm y]

end InfConv

/-! ### Bounded Lipschitz functions satisfy (5.1.2a,b) -/

section Lipschitz

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem norm_infConv_le (f : X →ᵇ ℝ) (k : ℕ) (x : X) : ‖infConv f k x‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_infConv (fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y)) k.cast_nonneg x,
    (infConv_le (fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y)) k.cast_nonneg x).trans
      (le_of_abs_le (f.norm_coe_le_norm x))⟩

/-- The inf-convolution of a bounded continuous function, as a bounded continuous function. -/
noncomputable def infConvBCF (f : X →ᵇ ℝ) (k : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (infConv f k)
    (lipschitzWith_infConv (m := -‖f‖) (fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y))
      (k : ℝ≥0)).continuous ‖f‖ (norm_infConv_le f k)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem infConvBCF_apply (f : X →ᵇ ℝ) (k : ℕ) (x : X) : infConvBCF f k x = infConv f k x := rfl

/-- The integrals of the inf-convolutions converge (dominated convergence). -/
theorem tendsto_integral_infConvBCF (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun k : ℕ ↦ ∫ x, infConvBCF f k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hm : ∀ y, -‖f‖ ≤ f y := fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (infConvBCF f k).continuous.aestronglyMeasurable) (integrable_const _)
    (fun k ↦ Eventually.of_forall fun x ↦ norm_infConv_le f k x) ?_
  exact Eventually.of_forall fun x ↦ tendsto_infConv hm f.continuous.continuousAt.lowerSemicontinuousAt

/-- **(5.1.2a)** for bounded Lipschitz functions: every bounded continuous `f` is approximated
from below in integral, for every finite measure. -/
theorem exists_lipschitz_le_integral_add (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) : ∃ h : X →ᵇ ℝ, (∃ K, LipschitzWith K h) ∧ h ≤ f ∧
      ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ + ε := by
  have hm : ∀ y, -‖f‖ ≤ f y := fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y)
  have hlim := tendsto_integral_infConvBCF f μ
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).1 _ (sub_lt_self _ hε)).exists
  refine ⟨infConvBCF f k, ⟨k, lipschitzWith_infConv hm (k : ℝ≥0)⟩,
    fun x ↦ infConv_le hm k.cast_nonneg x, ?_⟩
  linarith

/-- **(5.1.2b)** for bounded Lipschitz functions. -/
theorem exists_lipschitz_ge_integral_sub (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) : ∃ h : X →ᵇ ℝ, (∃ K, LipschitzWith K h) ∧ f ≤ h ∧
      ∫ x, h x ∂μ ≤ ∫ x, f x ∂μ + ε := by
  obtain ⟨h, ⟨K, hK⟩, hle, hint⟩ := exists_lipschitz_le_integral_add (-f) μ hε
  refine ⟨-h, ⟨K, hK.neg⟩, fun x ↦ by simpa using neg_le_neg (hle x), ?_⟩
  simp only [coe_neg, Pi.neg_apply, integral_neg] at hint ⊢
  linarith

/-- Convergence of the integrals of all bounded Lipschitz functions is narrow convergence: (5.1.3)
with `C = C_b(X)` and `C₀` the bounded Lipschitz functions. -/
theorem tendsto_of_forall_lipschitz {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (h : ∀ g : X →ᵇ ℝ, (∃ K, LipschitzWith K g) →
      Tendsto (fun n ↦ ∫ x, g x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_of_forall_approx (C₀ := {g | ∃ K, LipschitzWith K g}) (C := univ) h
    (fun f _ ε hε ↦ let ⟨g, hg, hgf, hi⟩ := exists_lipschitz_le_integral_add f μ hε
      ⟨g, hg, hgf, hi⟩)
    (fun f _ ε hε ↦ let ⟨g, hg, hgf, hi⟩ := exists_lipschitz_ge_integral_sub f μ hε
      ⟨g, hg, hgf, hi⟩)
    (by simp [Submodule.span_univ])

end Lipschitz

/-! ### (5.1.5): a countable family of bounded Lipschitz tests -/

section Countable

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X]

/-- Centres of the cones: the `n`-th pair of the enumeration of `ℕ × ℚ`, first coordinate read
through a dense sequence. -/
noncomputable def coneCenter (n : ℕ) : X := denseSeq X (Nat.unpair n).1

/-- Heights of the cones. -/
noncomputable def coneHeight (n : ℕ) : ℝ := (Denumerable.ofNat ℚ (Nat.unpair n).2 : ℝ)

theorem exists_cone_index (i : ℕ) (r : ℚ) :
    ∃ n, coneCenter (X := X) n = denseSeq X i ∧ coneHeight n = r :=
  let ⟨m, hm⟩ : ∃ m, Denumerable.ofNat ℚ m = r := ⟨_, Denumerable.ofNat_encode r⟩
  ⟨Nat.pair i m, by simp [coneCenter], by simp only [coneHeight, Nat.unpair_pair, hm]⟩

/-- The finite maximum of the floor `c` and the cones `qₙ - k d(·, yₙ)`, `n ∈ s`. -/
noncomputable def coneMax (c k : ℝ) (s : Finset ℕ) (x : X) : ℝ :=
  s.fold max c fun n ↦ coneHeight n - k * dist x (coneCenter n)

theorem le_coneMax (c k : ℝ) (s : Finset ℕ) (x : X) : c ≤ coneMax c k s x :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem coneMax_le_heights {c k : ℝ} (hk : 0 ≤ k) (s : Finset ℕ) (x : X) :
    coneMax c k s x ≤ s.fold max c coneHeight :=
  (Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun n hn ↦
    (Finset.le_fold_max _).2 (Or.inr ⟨n, hn, by
      have := mul_nonneg hk (dist_nonneg (x := x) (y := coneCenter n)); linarith⟩)⟩

theorem lipschitzWith_coneMax (c : ℝ) (k : ℝ≥0) (s : Finset ℕ) :
    LipschitzWith k (coneMax (X := X) c k s) := by
  refine LipschitzWith.of_le_add_mul k fun x x' ↦ (Finset.fold_max_le _).2
    ⟨?_, fun n hn ↦ ?_⟩
  · exact le_add_of_le_of_nonneg (le_coneMax c k s x') (mul_nonneg k.2 dist_nonneg)
  · have h1 : coneHeight n - k * dist x' (coneCenter n) ≤ coneMax c k s x' :=
      (Finset.le_fold_max _).2 (Or.inr ⟨n, hn, le_rfl⟩)
    have h2 : dist x' (coneCenter n) ≤ dist x' x + dist x (coneCenter n) := dist_triangle _ _ _
    have h3 : (k : ℝ) * dist x' (coneCenter n) ≤ k * dist x' x + k * dist x (coneCenter n) := by
      nlinarith [k.2]
    rw [dist_comm x' x] at h3
    linarith

/-- The cone functions as bounded continuous functions. -/
noncomputable def coneBCF (t : ℚ × ℕ × Finset ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coneMax (t.1 : ℝ) (t.2.1 : ℝ) t.2.2)
    (lipschitzWith_coneMax (t.1 : ℝ) (t.2.1 : ℝ≥0) t.2.2).continuous
    (max |(t.1 : ℝ)| |t.2.2.fold max (t.1 : ℝ) coneHeight|) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (le_coneMax _ _ _ x) (coneMax_le_heights t.2.1.cast_nonneg _ x)

theorem coneBCF_apply (t : ℚ × ℕ × Finset ℕ) (x : X) :
    coneBCF t x = coneMax (t.1 : ℝ) (t.2.1 : ℝ) t.2.2 x := rfl

/-- The selected cones below a `k`-Lipschitz function `g`. -/
noncomputable def coneSel (g : X → ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n ↦ coneHeight n ≤ g (coneCenter n)

theorem coneMax_coneSel_le {g : X → ℝ} {k : ℕ} (hg : LipschitzWith k g) {c : ℝ}
    (hc : ∀ x, c ≤ g x) (N : ℕ) (x : X) : coneMax c k (coneSel g N) x ≤ g x := by
  refine (Finset.fold_max_le _).2 ⟨hc x, fun n hn ↦ ?_⟩
  have hq := (Finset.mem_filter.1 hn).2
  have hL := hg.dist_le_mul (coneCenter n) x
  rw [Real.dist_eq, NNReal.coe_natCast, dist_comm] at hL
  have := le_of_abs_le hL
  linarith

theorem tendsto_coneMax_coneSel {g : X → ℝ} {k : ℕ} (hg : LipschitzWith k g) {c : ℝ}
    (hc : ∀ x, c ≤ g x) (x : X) :
    Tendsto (fun N ↦ coneMax c k (coneSel g N) x) atTop (𝓝 (g x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦
    Eventually.of_forall fun N ↦ lt_of_le_of_lt (coneMax_coneSel_le hg hc N x) hb⟩
  set ε := g x - a with hε
  have hεpos : 0 < ε := by linarith
  have hk1 : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
  obtain ⟨i, hi⟩ := (denseRange_denseSeq X).exists_dist_lt x (div_pos hεpos hk1)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show g (denseSeq X i) - ε / 2 < g (denseSeq X i) by linarith)
  obtain ⟨n, hny, hnr⟩ := exists_cone_index (X := X) i r
  refine eventually_atTop.2 ⟨n + 1, fun N hN ↦ ?_⟩
  have hmem : n ∈ coneSel g N := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), by rw [hny, hnr]; exact hr2.le⟩
  have hle : coneHeight n - k * dist x (coneCenter n) ≤ coneMax c k (coneSel g N) x :=
    (Finset.le_fold_max _).2 (Or.inr ⟨n, hmem, le_rfl⟩)
  rw [hny, hnr] at hle
  have hL := hg.dist_le_mul x (denseSeq X i)
  rw [Real.dist_eq, NNReal.coe_natCast] at hL
  have hgy := le_abs_self (g x - g (denseSeq X i))
  have hd : (k : ℝ) * dist x (denseSeq X i) ≤ (k : ℝ) * (ε / (4 * ((k : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hi.le k.cast_nonneg
  have hkε : (k : ℝ) * (ε / (4 * ((k : ℝ) + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hk1 (by norm_num)]
    nlinarith
  linarith

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The cones approximate every bounded continuous function from below in integral. -/
theorem exists_cone_le_integral_add (f : X →ᵇ ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) : ∃ t : ℚ × ℕ × Finset ℕ, coneBCF t ≤ f ∧
      ∫ x, f x ∂μ ≤ ∫ x, coneBCF t x ∂μ + ε := by
  have hm : ∀ y, -‖f‖ ≤ f y := fun y ↦ neg_le_of_abs_le (f.norm_coe_le_norm y)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 (tendsto_integral_infConvBCF f μ)).1 _
    (sub_lt_self _ (half_pos hε))).exists
  set c : ℚ := ((⌊-‖f‖⌋ : ℤ) : ℚ) with hcdef
  have hc : (c : ℝ) ≤ -‖f‖ := by rw [hcdef]; push_cast; exact Int.floor_le _
  set g : X → ℝ := infConv f k with hgdef
  have hgL : LipschitzWith k g := lipschitzWith_infConv hm (k : ℝ≥0)
  have hgc : ∀ x, (c : ℝ) ≤ g x := fun x ↦ hc.trans (le_infConv hm k.cast_nonneg x)
  have hlim : Tendsto (fun N ↦ ∫ x, coneBCF (c, k, coneSel g N) x ∂μ) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max |(c : ℝ)| ‖f‖)
      (fun N ↦ (coneBCF (c, k, coneSel g N)).continuous.aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ tendsto_coneMax_coneSel hgL hgc x)
    rw [Real.norm_eq_abs, coneBCF_apply]
    exact abs_le_max_abs_abs (le_coneMax _ _ _ x)
      ((coneMax_coneSel_le hgL hgc N x).trans ((infConv_le hm k.cast_nonneg x).trans
        (le_of_abs_le (f.norm_coe_le_norm x))))
      |>.trans (max_le_max le_rfl (by rw [abs_norm]))
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).1 _ (sub_lt_self _ (half_pos hε))).exists
  refine ⟨(c, k, coneSel g N), fun x ↦ (coneMax_coneSel_le hgL hgc N x).trans
    (infConv_le hm k.cast_nonneg x), ?_⟩
  have : ∫ x, infConvBCF f k x ∂μ = ∫ x, g x ∂μ := rfl
  linarith

/-- **(5.1.5)**: a countable family `C₀` of bounded Lipschitz functions satisfying (5.1.2a) and
(5.1.2b) for every bounded continuous `f` and every finite measure. -/
theorem exists_countable_lipschitz_approx :
    ∃ C₀ : Set (X →ᵇ ℝ), C₀.Countable ∧ (∀ h ∈ C₀, ∃ K, LipschitzWith K h) ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ] (f : X →ᵇ ℝ) (ε : ℝ), 0 < ε →
        (∃ h ∈ C₀, h ≤ f ∧ ∫ x, f x ∂μ ≤ ∫ x, h x ∂μ + ε) ∧
        (∃ h ∈ C₀, f ≤ h ∧ ∫ x, h x ∂μ ≤ ∫ x, f x ∂μ + ε) := by
  refine ⟨range coneBCF ∪ range fun t ↦ -coneBCF (X := X) t,
    (countable_range _).union (countable_range _), ?_, fun μ _ f ε hε ↦ ⟨?_, ?_⟩⟩
  · rintro h (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨t.2.1, lipschitzWith_coneMax _ _ _⟩
    · exact ⟨t.2.1, (lipschitzWith_coneMax (X := X) _ _ _).neg⟩
  · obtain ⟨t, ht, hi⟩ := exists_cone_le_integral_add f μ hε
    exact ⟨coneBCF t, Or.inl ⟨t, rfl⟩, ht, hi⟩
  · obtain ⟨t, ht, hi⟩ := exists_cone_le_integral_add (-f) μ hε
    refine ⟨-coneBCF t, Or.inr ⟨t, rfl⟩, fun x ↦ by simpa using neg_le_neg (ht x), ?_⟩
    simp only [coe_neg, Pi.neg_apply, integral_neg] at hi ⊢
    linarith

/-- Narrow convergence is tested on a countable family of bounded Lipschitz functions. -/
theorem exists_countable_tests :
    ∃ C₀ : Set (X →ᵇ ℝ), C₀.Countable ∧ (∀ h ∈ C₀, ∃ K, LipschitzWith K h) ∧
      ∀ (μ : ProbabilityMeasure X) (μs : ℕ → ProbabilityMeasure X),
        Tendsto μs atTop (𝓝 μ) ↔ ∀ h ∈ C₀,
          Tendsto (fun n ↦ ∫ x, h x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, h x ∂(μ : Measure X))) := by
  obtain ⟨C₀, hc, hL, happ⟩ := exists_countable_lipschitz_approx (X := X)
  refine ⟨C₀, hc, hL, fun μ μs ↦ ⟨fun h g _ ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h g, fun h ↦ ?_⟩⟩
  exact tendsto_of_forall_approx (C := univ) h
    (fun f _ ε hε ↦ (happ μ f ε hε).1) (fun f _ ε hε ↦ (happ μ f ε hε).2)
    (by simp [Submodule.span_univ])

end Countable

/-! ### Remarks 5.1.1–5.1.2: metrizability and separability of `P(X)` -/

section Embedding

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X]

/-- **Remark 5.1.1**: integration against a sequence of bounded Lipschitz tests embeds `P(X)`, with
the narrow topology, into `ℝ^ℕ`. The pulled-back product metric is a distance inducing narrow
convergence, in the spirit of (5.1.6). -/
theorem exists_isEmbedding_integrals : ∃ h : ℕ → X →ᵇ ℝ, (∀ j, ∃ K, LipschitzWith K (h j)) ∧
    Topology.IsEmbedding (fun (μ : ProbabilityMeasure X) (j : ℕ) ↦ ∫ x, h j x ∂(μ : Measure X)) := by
  obtain ⟨C₀, hc, hL, htests⟩ := exists_countable_tests (X := X)
  obtain ⟨h, hh⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 C₀)
  refine ⟨h, fun j ↦ ?_, ?_⟩
  · have : h j ∈ insert 0 C₀ := hh ▸ mem_range_self j
    rcases this with h0 | hC
    · exact ⟨0, by rw [h0]; exact LipschitzWith.const (0 : ℝ)⟩
    · exact hL _ hC
  set Φ := fun (μ : ProbabilityMeasure X) (j : ℕ) ↦ ∫ x, h j x ∂(μ : Measure X) with hΦ
  have hcont : Continuous Φ := continuous_pi fun j ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (h j)
  have hseq : ∀ (μ : ProbabilityMeasure X) (u : ℕ → ProbabilityMeasure X),
      Tendsto (Φ ∘ u) atTop (𝓝 (Φ μ)) → Tendsto u atTop (𝓝 μ) := by
    intro μ u hu
    refine (htests μ u).2 fun f hf ↦ ?_
    obtain ⟨j, rfl⟩ : f ∈ range h := hh ▸ mem_insert_of_mem 0 hf
    exact tendsto_pi_nhds.1 hu j
  have hind : Topology.IsInducing Φ := by
    refine Topology.isInducing_iff_nhds.2 fun μ ↦ le_antisymm (hcont.tendsto μ).le_comap ?_
    refine tendsto_id'.1 ?_
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    exact hseq μ u (tendsto_comap_iff.1 hu)
  refine ⟨hind, fun μ ν hμν ↦ ?_⟩
  have : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    hseq ν _ (by simp [Function.comp_def, hμν])
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- `P(X)` with the narrow topology is second countable. -/
theorem secondCountableTopology_probabilityMeasure :
    SecondCountableTopology (ProbabilityMeasure X) :=
  let ⟨_, _, he⟩ := exists_isEmbedding_integrals (X := X)
  he.isInducing.secondCountableTopology

/-- **Remark 5.1.2**: `P(X)` is separable for the narrow topology. -/
theorem separableSpace_probabilityMeasure : SeparableSpace (ProbabilityMeasure X) := by
  have := secondCountableTopology_probabilityMeasure (X := X)
  infer_instance

end Embedding

end GradientFlows
