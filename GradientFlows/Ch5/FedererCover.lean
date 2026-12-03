module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch5.AreaFormula

/-!
# Federer 3.1.8 and the unconditional area formula (5.5.2)

AGS (p. 129) quote Federer, *Geometric Measure Theory*, 3.1.8: the set `Σ_f` of points of
approximate differentiability of `f` is an increasing union of sets `Σₙ` on which the approximate
limit `f̃` is Lipschitz. This file proves that statement, the Lebesgue measurability of `Σ_f` for
an a.e.-measurable `f`, and then the area formula (5.5.2) on all of `Σ_f` with no hypothesis
from the literature.

**The cover.** Fix `v : E → F` (later `v = f̃`). Call `y` bad for `x` at level `M` if
`dist (f y) (v x) > M · dist y x`. Suppose the bad set has density `0` at `x` for some `M`. Then for
some `k` the bad set fills at most a fraction `(2^d + 2)⁻¹` of every closed ball about `x` of radius
`≤ 1/(k+1)`; here `d = dim E`. If `a, b` both have this property with the same `M, k` and
`2|a - b| ≤ 1/(k+1)`, a point of `B(b, |a-b|)` is good for both, so
`dist (v a) (v b) ≤ 3M |a - b|`. Bounding also `dist (v x) c ≤ n` makes `v` Lipschitz on the whole
piece with index `n = M = k`, and the pieces increase with `n`.

**Measurability.** Extend `f̃` from the `n`-th piece to a Lipschitz `gₙ` on `E`. Then `Σ_f` lies in
`⋃ {f̃ = gₙ}`, and by Rademacher's theorem and Lebesgue's density theorem a.e. point of
`{f̃ = gₙ}` lies in `Σ_f`. So `Σ_f` differs from a null-measurable set by a null set. The book
says `Σ_f` is Borel, citing [7]; the area formula needs only null-measurability.

## Main theorems
* `GradientFlows.exists_monotone_lipschitzOnWith_approxLimit` — Federer 3.1.8.
* `GradientFlows.nullMeasurableSet_approxDifferentiableAt` — `Σ_f` is Lebesgue measurable.
* `GradientFlows.lintegral_fiberSum_of_lipschitz_cover` — area formula on a null-measurable set
  covered by countably many arbitrary sets on which the map is Lipschitz.
* `GradientFlows.lintegral_fiberSum_approxDifferentiableAt` — (5.5.2) on `Σ_f`, unconditional.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

namespace GradientFlows

section FedererCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {F : Type*} [PseudoMetricSpace F]

/-- The points `y` that are bad for `x` at level `M`: `dist (f y) (v x) > M · dist y x`. -/
def badSet (f v : E → F) (M : ℝ) (x : E) : Set E := {y | M * dist y x < dist (f y) (v x)}

variable (E) in
/-- The fraction `(2^d + 2)⁻¹`, `d = dim E`, used in the covering argument. -/
noncomputable def coverFrac : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ finrank ℝ E + 2)⁻¹

/-- Points `x` whose bad set at level `M` fills at most the fraction `coverFrac E` of every closed
ball about `x` of radius in `(0, 1/(k+1)]`. -/
def coverPiece (f v : E → F) (M k : ℕ) : Set E :=
  {x | ∀ r : ℝ, 0 < r → r ≤ 1 / ((k : ℝ) + 1) →
    μ (badSet f v M x ∩ closedBall x r) ≤ coverFrac E * μ (closedBall x r)}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
theorem badSet_anti {f v : E → F} {M M' : ℝ} (hM : M ≤ M') (x : E) :
    badSet f v M' x ⊆ badSet f v M x := fun _ hy ↦
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hM dist_nonneg) hy

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem coverPiece_mono {f v : E → F} {M M' k k' : ℕ} (hM : M ≤ M') (hk : k ≤ k') :
    coverPiece μ f v M k ⊆ coverPiece μ f v M' k' := by
  intro x hx r hr hrk
  refine (measure_mono (inter_subset_inter_left _ (badSet_anti (by exact_mod_cast hM) x))).trans
    (hx r hr (hrk.trans ?_))
  gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coverFrac_pos : 0 < coverFrac E := ENNReal.inv_pos.2 (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coverFrac_mul_lt_one : coverFrac E * ((2 : ℝ≥0∞) ^ finrank ℝ E + 1) < 1 := by
  have hne : (2 : ℝ≥0∞) ^ finrank ℝ E + 2 ≠ ⊤ := by simp
  have hne0 : (2 : ℝ≥0∞) ^ finrank ℝ E + 2 ≠ 0 := by simp
  rw [coverFrac, mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hne0) (Or.inl hne), one_mul]
  exact ENNReal.add_lt_add_left (by simp) (by norm_num)

omit [BorelSpace E] in
/-- If the bad set at level `M` has density `0` at `x`, then `x` lies in some `coverPiece`. -/
theorem exists_mem_coverPiece {f v : E → F} {M : ℕ} {x : E}
    (h : HasDensity μ (badSet f v M x) x 0) : ∃ k : ℕ, x ∈ coverPiece μ f v M k := by
  have hev := h.eventually (gt_mem_nhds (coverFrac_pos (E := E)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun r hr hrk ↦ ?_⟩
  have hlt := hball (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith) hr
  exact ((ENNReal.div_lt_iff (Or.inl (measure_closedBall_pos μ x hr).ne')
    (Or.inl measure_closedBall_lt_top.ne)).1 hlt).le

/-- The key estimate: two points of the same `coverPiece` at distance `≤ 1/(2(k+1))` have values
of `v` at most `3M` times their distance apart. -/
theorem dist_le_of_mem_coverPiece {f v : E → F} {M k : ℕ} {a b : E}
    (ha : a ∈ coverPiece μ f v M k) (hb : b ∈ coverPiece μ f v M k)
    (hab : 2 * dist a b ≤ 1 / ((k : ℝ) + 1)) : dist (v a) (v b) ≤ 3 * M * dist a b := by
  rcases (dist_nonneg : 0 ≤ dist a b).eq_or_lt with h0 | hpos
  · rw [dist_eq_zero.1 h0.symm]; simp
  set d := dist a b with hd
  have h1 := ha (2 * d) (by positivity) hab
  have h2 := hb d hpos (by linarith)
  have hsub : closedBall b d ⊆ closedBall a (2 * d) :=
    closedBall_subset_closedBall' (by rw [dist_comm]; linarith)
  obtain ⟨y, hyb, hya, hyb'⟩ : ∃ y ∈ closedBall b d, y ∉ badSet f v M a ∧ y ∉ badSet f v M b := by
    by_contra hcon
    push Not at hcon
    have hcov : closedBall b d ⊆
        (badSet f v M a ∩ closedBall a (2 * d)) ∪ (badSet f v M b ∩ closedBall b d) := by
      intro y hy
      by_cases hya : y ∈ badSet f v M a
      · exact Or.inl ⟨hya, hsub hy⟩
      · exact Or.inr ⟨hcon y hy hya, hy⟩
    have hdbl : μ (closedBall a (2 * d)) = 2 ^ finrank ℝ E * μ (closedBall b d) := by
      rw [Measure.addHaar_closedBall' μ a (by positivity), Measure.addHaar_closedBall' μ b hpos.le,
        mul_pow, ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hV0 : μ (closedBall b d) ≠ 0 := (measure_closedBall_pos μ b hpos).ne'
    have hVt : μ (closedBall b d) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hle : μ (closedBall b d) ≤
        coverFrac E * ((2 : ℝ≥0∞) ^ finrank ℝ E + 1) * μ (closedBall b d) :=
      calc μ (closedBall b d)
          ≤ μ (badSet f v M a ∩ closedBall a (2 * d)) + μ (badSet f v M b ∩ closedBall b d) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ coverFrac E * (2 ^ finrank ℝ E * μ (closedBall b d)) +
              coverFrac E * μ (closedBall b d) := by rw [← hdbl]; exact add_le_add h1 h2
        _ = coverFrac E * ((2 : ℝ≥0∞) ^ finrank ℝ E + 1) * μ (closedBall b d) := by ring
    have h1le : 1 ≤ coverFrac E * ((2 : ℝ≥0∞) ^ finrank ℝ E + 1) :=
      (ENNReal.mul_le_mul_iff_left hV0 hVt).1 (by rwa [one_mul])
    exact absurd h1le (not_le.2 (coverFrac_mul_lt_one (E := E)))
  simp only [badSet, mem_ofPred_eq, not_lt] at hya hyb'
  have hyb'' : dist y b ≤ d := mem_closedBall.1 hyb
  have hya' : dist y a ≤ 2 * d := by
    calc dist y a ≤ dist y b + dist b a := dist_triangle _ _ _
      _ ≤ 2 * d := by rw [dist_comm b a]; linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc dist (v a) (v b) ≤ dist (f y) (v a) + dist (f y) (v b) := dist_triangle_left _ _ _
    _ ≤ M * dist y a + M * dist y b := add_le_add hya hyb'
    _ ≤ M * (2 * d) + M * d := by gcongr
    _ = 3 * M * d := by ring

/-- The `n`-th Lipschitz piece: `coverPiece μ f v n n` with values `dist (v x) c ≤ n`. -/
def lipPiece (f v : E → F) (c : F) (n : ℕ) : Set E :=
  {x | x ∈ coverPiece μ f v n n ∧ dist (v x) c ≤ n}

theorem lipschitzOnWith_lipPiece (f v : E → F) (c : F) (n : ℕ) :
    LipschitzOnWith ((4 * n * (n + 1) : ℕ) : ℝ≥0) v (lipPiece μ f v c n) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 ≤ dist a b := dist_nonneg
  by_cases h2 : 2 * dist a b ≤ 1 / ((n : ℝ) + 1)
  · have := dist_le_of_mem_coverPiece μ ha.1 hb.1 h2
    nlinarith [mul_nonneg (mul_nonneg hn hd) (by linarith : (0 : ℝ) ≤ 4 * n + 1)]
  · push Not at h2
    rw [div_lt_iff₀ (by positivity)] at h2
    have hab : dist (v a) (v b) ≤ 2 * n := by
      calc dist (v a) (v b) ≤ dist (v a) c + dist (v b) c := dist_triangle_right _ _ _
        _ ≤ n + n := add_le_add ha.2 hb.2
        _ = 2 * n := by ring
    nlinarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem lipPiece_mono (f v : E → F) (c : F) : Monotone (lipPiece μ f v c) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ⟨coverPiece_mono μ n.le_succ n.le_succ hx.1, ?_⟩
  exact hx.2.trans (by push_cast; linarith)

/-- **The covering lemma behind Federer 3.1.8.** The points `x` at which, for some `M`, the bad set
`{y | dist (f y) (v x) > M · dist y x}` has density `0` lie in an increasing union of sets on each
of which `v` is Lipschitz. -/
theorem exists_monotone_lipschitzOnWith_cover (f v : E → F) (c : F) :
    ∃ P : ℕ → Set E, Monotone P ∧ (∀ n, ∃ K, LipschitzOnWith K v (P n)) ∧
      {x | ∃ M : ℝ, HasDensity μ (badSet f v M x) x 0} ⊆ ⋃ n, P n := by
  refine ⟨lipPiece μ f v c, lipPiece_mono μ f v c, fun n ↦ ⟨_, lipschitzOnWith_lipPiece μ f v c n⟩,
    fun x ⟨M, hM⟩ ↦ ?_⟩
  have hM' : HasDensity μ (badSet f v (⌈M⌉₊ : ℕ) x) x 0 :=
    hasDensity_zero_mono (badSet_anti (Nat.le_ceil M) x) hM
  obtain ⟨k, hk⟩ := exists_mem_coverPiece μ hM'
  set n := max (max ⌈M⌉₊ k) ⌈dist (v x) c⌉₊
  refine mem_iUnion.2 ⟨n, coverPiece_mono μ (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) hk, ?_⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

end FedererCover

section ApproxDifferentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a point of approximate differentiability the bad set of `f̃` at level `‖∇̃f‖ + 1` has
density `0`. -/
theorem ApproxDifferentiableAt.exists_hasDensity_badSet {f : E → F} {x : E}
    (hx : ApproxDifferentiableAt μ f x) :
    ∃ M : ℝ, HasDensity μ (badSet f (approxLimit μ f) M x) x 0 := by
  obtain ⟨z, L, hz⟩ := hx
  have hzx : approxLimit μ f x = z := hz.hasApproxLimitAt.approxLimit_eq
  refine ⟨‖L‖ + 1, hasDensity_zero_mono ?_ (hasApproxFDerivAt_iff_hasDensity_zero.1 hz 1 one_pos)⟩
  intro y hy
  simp only [badSet, mem_ofPred_eq, hzx, dist_eq_norm] at hy ⊢
  have h1 := L.le_opNorm (y - x)
  have h2 := norm_sub_norm_le (f y - z) (L (y - x))
  nlinarith [norm_nonneg (y - x)]

/-- **Federer 3.1.8** (used by AGS on p. 129): the set `Σ_f` of points of approximate
differentiability of any `f` is an increasing union of sets `Σₙ` on each of which the approximate
limit `f̃` is Lipschitz. No measurability of `f` is needed. -/
theorem exists_monotone_lipschitzOnWith_approxLimit (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) :
    ∃ P : ℕ → Set E, Monotone P ∧ (⋃ n, P n) = {x | ApproxDifferentiableAt μ f x} ∧
      ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (P n) := by
  obtain ⟨P, hmono, hlip, hcov⟩ := exists_monotone_lipschitzOnWith_cover μ f (approxLimit μ f) 0
  refine ⟨fun n ↦ P n ∩ {x | ApproxDifferentiableAt μ f x},
    fun m n hmn ↦ inter_subset_inter_left _ (hmono hmn), ?_,
    fun n ↦ (hlip n).imp fun K hK ↦ hK.mono inter_subset_left⟩
  refine Subset.antisymm (iUnion_subset fun n ↦ inter_subset_right) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hx.exists_hasDensity_badSet)
  exact mem_iUnion.2 ⟨n, hn, hx⟩

/-- If `f̃ = f` a.e., then at every point of approximate differentiability `f̃` is approximately
differentiable with the same approximate limit and differential. -/
theorem ApproxDifferentiableAt.hasApproxFDerivAt_approxLimit {f : E → F} {x : E}
    (hnull : μ {y | approxLimit μ f y ≠ f y} = 0) (hx : ApproxDifferentiableAt μ f x) :
    HasApproxFDerivAt μ (approxLimit μ f) (approxLimit μ f x) (approxFDeriv μ f x) x := by
  obtain ⟨z, L, hz⟩ := hx
  rw [hz.approxFDeriv_eq, hz.hasApproxLimitAt.approxLimit_eq]
  obtain ⟨g, hg, hgx, hd⟩ := hz
  refine ⟨g, hg, hgx, hasDensity_zero_mono (fun y hy ↦ ?_)
    (hasDensity_zero_union hd (hasDensity_zero_of_measure_zero hnull))⟩
  by_cases hfy : f y = g y
  · exact Or.inr fun h' ↦ hy (h'.symm ▸ hfy ▸ rfl)
  · exact Or.inl hfy

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- For an a.e.-measurable `f`, the approximate limit `f̃` is a.e.-measurable. -/
theorem aemeasurable_approxLimit {f : E → F} (hf : AEMeasurable f μ) :
    AEMeasurable (approxLimit μ f) μ :=
  hf.congr (approxLimit_ae_eq_of_aemeasurable hf).symm

/-- **`Σ_f` is Lebesgue measurable** for an a.e.-measurable `f` (AGS p. 129 state that it is
Borel, citing [7]; the area formula needs only this). -/
theorem nullMeasurableSet_approxDifferentiableAt {f : E → F} (hf : AEMeasurable f μ) :
    NullMeasurableSet {x | ApproxDifferentiableAt μ f x} μ := by
  obtain ⟨P, -, hPU, hlip⟩ := exists_monotone_lipschitzOnWith_approxLimit μ f
  choose K hK using hlip
  choose g hg hEq using fun n ↦ (hK n).extend_finite_dimension
  have hnull : μ {y | approxLimit μ f y ≠ f y} = 0 :=
    ae_iff.1 (approxLimit_ae_eq_of_aemeasurable hf)
  set G : ℕ → Set E := fun n ↦ {x | approxLimit μ f x = g n x}
  have hG : ∀ n, NullMeasurableSet (G n) μ := fun n ↦
    nullMeasurableSet_eq_fun (aemeasurable_approxLimit hf) (hg n).continuous.aemeasurable
  have hsub : {x | ApproxDifferentiableAt μ f x} ⊆ ⋃ n, G n := by
    rw [← hPU]
    exact iUnion_mono fun n x hx ↦ hEq n hx
  have hdiff : ∀ n, μ (G n \ {x | ApproxDifferentiableAt μ f x}) = 0 := by
    intro n
    have hae : ∀ᵐ x ∂μ.restrict (G n), ApproxDifferentiableAt μ f x := by
      filter_upwards [ae_restrict_of_ae ((hg n).ae_differentiableAt (μ := μ)),
        ae_hasDensity_zero_compl (μ := μ) (hG n)] with x hd hdens
      refine ⟨g n x, fderiv ℝ (g n) x, g n, hd.hasFDerivAt, rfl, hasDensity_zero_mono ?_
        (hasDensity_zero_union hdens (hasDensity_zero_of_measure_zero hnull))⟩
      intro y hy
      by_cases hfy : approxLimit μ f y = f y
      · exact Or.inl fun h' ↦ hy (hfy ▸ h')
      · exact Or.inr hfy
    rw [ae_restrict_iff'₀ (hG n)] at hae
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro x hx h'
    exact hx.2 (h' hx.1)
  refine (NullMeasurableSet.iUnion hG).congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun x hx ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨n, hn, hx.2⟩) (measure_iUnion_null hdiff)
  · rw [sdiff_eq_empty.2 hsub, measure_empty]

end ApproxDifferentiable

section AreaFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Area formula for a null-measurable set with an arbitrary countable Lipschitz cover.** Let
`S` be null-measurable, `φ` a.e.-measurable, `S ⊆ ⋃ Pₙ` with `φ` Lipschitz on each (arbitrary)
`Pₙ`, and `L x` the approximate differential of `φ` at a.e. `x ∈ S`. Then
`∫_S h |det L| dx = ∫ Σ_{x ∈ S ∩ φ⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum_of_lipschitz_cover {S : Set E} (hS : NullMeasurableSet S μ)
    {φ : E → E} (hφ : AEMeasurable φ μ) {L : E → E →L[ℝ] E} {P : ℕ → Set E}
    (hSP : S ⊆ ⋃ n, P n) (hlip : ∀ n, ∃ K, LipschitzOnWith K φ (P n))
    (hL : ∀ᵐ x ∂μ.restrict S, HasApproxFDerivAt μ φ (φ x) (L x) x)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, ENNReal.ofReal |(L x).det| * h x ∂μ := by
  choose K hK using hlip
  choose g hg hEq using fun n ↦ (hK n).extend_finite_dimension
  set G : ℕ → Set E := fun n ↦ S ∩ {x | φ x = g n x}
  have hG : ∀ n, NullMeasurableSet (G n) μ := fun n ↦
    hS.inter (nullMeasurableSet_eq_fun hφ (hg n).continuous.aemeasurable)
  choose T hTG hTm hTae using fun n ↦ (hG n).exists_measurable_subset_ae_eq
  have hTlip : ∀ n, ∃ K', LipschitzOnWith K' φ (T n) := by
    refine fun n ↦ ⟨lipschitzExtensionConstant E * K n, fun x hx y hy ↦ ?_⟩
    have e1 : φ x = g n x := (hTG n hx).2
    have e2 : φ y = g n y := (hTG n hy).2
    rw [e1, e2]
    exact hg n x y
  set S' := ⋃ n, T n
  have hS'S : S' ⊆ S := iUnion_subset fun n ↦ (hTG n).trans inter_subset_left
  have hdiff : μ (S \ S') = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦ (ae_eq_set.1 (hTae n)).2)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hSP hx.1)
    exact mem_iUnion.2 ⟨n, ⟨hx.1, hEq n hn⟩, fun hT ↦ hx.2 (mem_iUnion.2 ⟨n, hT⟩)⟩
  have himg : μ (φ '' (S \ S')) = 0 := by
    have hcov : φ '' (S \ S') ⊆ ⋃ n, φ '' (P n ∩ (S \ S')) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hSP hx.1)
      exact mem_iUnion.2 ⟨n, x, ⟨hn, hx⟩, rfl⟩
    exact measure_mono_null hcov (measure_iUnion_null fun n ↦
      addHaar_image_eq_zero_of_lipschitzOnWith μ ((hK n).mono inter_subset_left)
        (measure_mono_null inter_subset_right hdiff))
  have hfib : fiberSum S φ h =ᵐ[μ] fiberSum S' φ h := by
    filter_upwards [ae_fiberSum_eq_zero μ himg h] with y hy
    have hsplit : S = S' ∪ (S \ S') := (union_sdiff_cancel hS'S).symm
    rw [hsplit, fiberSum_union disjoint_sdiff_right, hy, add_zero]
  have hS'ae : S' =ᵐ[μ] S :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hS'S, measure_empty], hdiff⟩
  rw [lintegral_congr_ae hfib, lintegral_fiberSum_of_lipschitzOnWith μ hTm rfl hTlip
    (ae_restrict_of_ae_restrict_of_subset hS'S hL) hh]
  exact setLIntegral_congr hS'ae

/-- **Area formula (5.5.2), on any null-measurable set of points of approximate
differentiability.** For a.e.-measurable `f` and null-measurable `S ⊆ Σ_f`,
`∫_S h |det ∇̃f| dx = ∫ Σ_{x ∈ S ∩ f̃⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum_approxLimit_of_subset {f : E → E} (hf : AEMeasurable f μ) {S : Set E}
    (hS : NullMeasurableSet S μ) (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum S (approxLimit μ f) h y ∂μ =
      ∫⁻ x in S, ENNReal.ofReal |(approxFDeriv μ f x).det| * h x ∂μ := by
  obtain ⟨P, -, hPU, hlip⟩ := exists_monotone_lipschitzOnWith_approxLimit μ f
  have hnull : μ {y | approxLimit μ f y ≠ f y} = 0 :=
    ae_iff.1 (approxLimit_ae_eq_of_aemeasurable hf)
  refine lintegral_fiberSum_of_lipschitz_cover μ hS (aemeasurable_approxLimit hf)
    (fun x hx ↦ hPU.symm ▸ hSsub x hx) hlip ?_ hh
  rw [ae_restrict_iff'₀ hS]
  exact Eventually.of_forall fun x hx ↦ (hSsub x hx).hasApproxFDerivAt_approxLimit hnull

/-- **Area formula (5.5.2)** (AGS p. 129), unconditional: for every a.e.-measurable `f : E → E`,
with `Σ_f` the set of points of approximate differentiability,
`∫_{Σ_f} h |det ∇̃f| dx = ∫ Σ_{x ∈ Σ_f ∩ f̃⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum_approxDifferentiableAt {f : E → E} (hf : AEMeasurable f μ)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum {x | ApproxDifferentiableAt μ f x} (approxLimit μ f) h y ∂μ =
      ∫⁻ x in {x | ApproxDifferentiableAt μ f x},
        ENNReal.ofReal |(approxFDeriv μ f x).det| * h x ∂μ :=
  lintegral_fiberSum_approxLimit_of_subset μ hf (nullMeasurableSet_approxDifferentiableAt hf)
    (fun _ hx ↦ hx) hh

end AreaFormula

end GradientFlows
