module

public import CurvatureSign.Metric.ChainErrorSums
public import CurvatureSign.Metric.GridLimit
public import CurvatureSign.Metric.LocalApproximation
public import CurvatureSign.Metric.RelaxedTrapping

/-!
# Local generation from grids with a common error bound

All comparisons take place on ambient grids. Only their nodes through the extra successor,
and the observer of a discrete EVI, are tested for membership of the patch.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam r Λ : ℝ} {K : Set X}

/-- Local discrete EVIs whose total interior errors vanish along every trapped grid sequence
with bounded speed. The boundary coefficient is uniform in the mesh. -/
structure LocalGridComparison (φ : X → EReal) (lam : ℝ) (K : Set X) (r Λ : ℝ) : Prop where
  r_pos : 0 < r
  Λ_nonneg : 0 ≤ Λ
  grids : ∀ {ρ M T : ℝ}, 0 ≤ ρ → 0 < M → 0 ≤ T → ∀ {τ : ℕ → ℝ} {N : ℕ → ℕ} {U : ℕ → ℕ → X},
    Tendsto τ atTop (𝓝 0) → (∀ i, 0 < τ i) → (∀ i, M * τ i ≤ r) → (∀ i, N i * τ i ≤ T) →
    (∀ i, IsRelaxedMMScheme φ (τ i) ρ (U i)) → (∀ i n, n ≤ N i + 1 → U i n ∈ K) →
    (∀ i n, n ≤ N i → dist (U i n) (U i (n + 1)) ≤ M * τ i) →
    ∃ e : ℕ → ℕ → ℝ, (∀ i, DiscreteEVI (restrictTop φ K) (ell lam) (τ i) (N i) (U i) (e i)
      (2 * Λ * (M * τ i))) ∧ Tendsto (fun i ↦ ∑ n ∈ Finset.Icc 1 (N i), e i n) atTop (𝓝 0)

/-- The finite-chain condition supplies the vanishing errors, including the modulus term
on its original cutoff interval. -/
theorem FiniteChainComparison.localGrids {back : X → X → ℝ → X} {c D : ℝ} {ω : ℝ → ℝ}
    (H : FiniteChainComparison (dom φ ∩ K) φ lam back r Λ c ω)
    (hbot : NeverBot φ) (hw : MSConvex φ lam) (hD : 0 ≤ D) (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    LocalGridComparison φ lam K r Λ := by
  refine ⟨H.r_pos, H.Λ_nonneg, ?_⟩
  intro ρ M T hρ hM _ τ N U hτ0 hτ hr hT hU hK speed
  choose fwd hfwd using fun i n ↦ hw _ ((hU i).mem_dom (hτ i) n) _ ((hU i).mem_dom (hτ i) (n + 1))
  let e := fun i ↦ chainError (U i) back (fwd i) c ω (τ i) ρ D
  have he (i : ℕ) := H.discreteEVI hbot hw (hτ i) hρ hD diam (hU i) (hK i) hM.le
    (hr i) (speed i) (hfwd i)
  refine ⟨e, he, ?_⟩
  have hpos : Tendsto (fun i ↦ M * τ i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hτ0.const_mul M, .of_forall fun i ↦ mul_pos hM (hτ i)⟩
  have hω := H.modulus_lim.comp hpos
  have hsq : Tendsto (fun i ↦ Real.sqrt (τ i)) atTop (𝓝 0) := by simpa using hτ0.sqrt
  apply squeeze_zero (fun i ↦ Finset.sum_nonneg fun n _ ↦ (he i).e_nonneg n)
    (fun i ↦ H.sum_chainError_le hbot (hτ i) hρ hD (hU i) (hK i) hM.le (hr i) (speed i)
      (hfwd i) (hT i))
  simpa using ((((hsq.const_mul M).mul_const (Real.sqrt T)).mul_const
    (Real.sqrt (1 + 2 * (ell lam + ρ) * T))).const_mul c).add
      (((hτ0.const_mul (2 * c * M ^ 2 + ρ / 2 * M * D)).add (hω.const_mul M)).const_mul T)

private theorem exists_small_meshes {v : ℝ} (hv : 0 < v) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 < τ i ∧ τ i ≤ v) ∧ Tendsto τ atTop (𝓝 0) := by
  refine ⟨fun i ↦ v * (1 / ((i : ℝ) + 1)), fun i ↦ ⟨by positivity, ?_⟩, ?_⟩
  · apply mul_le_of_le_one_right hv.le
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul v

private theorem LocalGridComparison.solution_finiteSlope [CompleteSpace X]
    (H : LocalGridComparison φ lam K r Λ) (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) (hc : IsClosed K) {m : ℝ} (hm : ∀ z, (m : EReal) ≤ restrictTop φ K z)
    {x₀ p : X} {R T : ℝ} (closedBall : Metric.closedBall p R ⊆ interior K) (hT : 0 < T)
    (hx : x₀ ∈ dom φ) (hf : metricSlope φ x₀ < ⊤)
    (trap : ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → IsRelaxedMMScheme φ τ 1 U → U 0 = x₀ →
      ∀ n : ℕ, n * τ ≤ 2 * T → dist (U n) p ≤ R) :
    ∃ u, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u := by
  obtain ⟨v, hv, hres⟩ := exists_relaxedMMScheme_small hbot hlsc hw hx
  let ℓ := ell lam
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  let M := Real.exp (2 * (ℓ + 1) * (2 * T)) * slopeR φ x₀ + 1
  have hM : 0 < M := by dsimp [M]; have := slopeR_nonneg φ x₀; positivity
  let b := min (min v (T / 4)) (min (1 / (2 * (ℓ + 1) + 1)) (r / M))
  have hb : 0 < b := lt_min (lt_min hv (by positivity)) (lt_min (by positivity) (div_pos H.r_pos hM))
  obtain ⟨τ, hτb, hτ0⟩ := exists_small_meshes hb
  have hτ (i : ℕ) := (hτb i).1
  have small (i : ℕ) : (ℓ + 1) * τ i ≤ 1 / 2 := by
    have h : τ i ≤ 1 / (2 * (ℓ + 1) + 1) :=
      (hτb i).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith [hτ i]
  have hr (i : ℕ) : M * τ i ≤ r := by
    have h : τ i ≤ r / M := (hτb i).2.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm] using (le_div_iff₀ hM).mp h
  have ht (i : ℕ) : τ i ≤ T / 4 := (hτb i).2.trans ((min_le_left _ _).trans (min_le_right _ _))
  choose U hU0 hs using fun i ↦ hres (τ i) (hτ i)
    ((hτb i).2.trans ((min_le_left _ _).trans (min_le_left _ _))) 1 one_pos x₀ hx
  have hU (i : ℕ) : IsRelaxedMMScheme φ (τ i) 1 (U i) := ⟨hU0 i ▸ hx, hs i⟩
  let N := fun i ↦ ⌈(3 / 2 * T) / τ i⌉₊
  have time (i n : ℕ) (hn : n ≤ N i + 1) : n * τ i ≤ 2 * T := by
    have h₁ := ceil_div_mul_lt (hτ i) (show 0 ≤ 3 / 2 * T by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hn) (hτ i).le
    simp only [N, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h₂
    linarith only [h₁, h₂, ht i]
  have radius (i n : ℕ) (hn : n ≤ N i + 1) := trap (hτ i) (hU i) (hU0 i) n (time i n hn)
  have speed (i n : ℕ) (hn : n ≤ N i) : dist (U i n) (U i (n + 1)) ≤ M * τ i := by
    have hd := (hU i).dist_le_exp hbot (hτ i) zero_le_one hℓ (msConvex_mono hw (neg_ell_le lam))
      (small i) (hU0 i ▸ hf) n
    rw [hU0] at hd
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (time i (n + 1) (by omega))
      (show 0 ≤ 2 * (ℓ + 1) by positivity))
    have h₁ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (hτ i).le (slopeR_nonneg φ x₀))
    dsimp only [M]
    nlinarith only [hd, h₁, hτ i]
  obtain ⟨e, he, herr⟩ := H.grids zero_le_one hM (show 0 ≤ 2 * T by positivity) hτ0 hτ hr
    (fun i ↦ time i (N i) (by omega)) hU
    (fun i n hn ↦ interior_subset (closedBall (radius i n hn))) speed
  have hN (i : ℕ) : 3 / 2 * T ≤ N i * τ i := le_ceil_div_mul (hτ i) _
  obtain ⟨u, hu0, hu, hconv⟩ := solutionUpTo_of_discreteGrids (neverBot_restrictTop hbot K)
    (lowerSemicontinuous_restrictTop hlsc hc) hm hT H.Λ_nonneg hM hτ0 hN hU0 he
    (fun i n hn ↦ speed i n hn.le) herr
  refine ⟨u, hu0, isEVISolutionUpTo_of_restrictTop_interior hbot hlsc hw hc hu (fun t ht' ↦ ?_)⟩
  apply closedBall
  exact Metric.isClosed_closedBall.mem_of_tendsto (hconv.tendsto_at ht') (.of_forall fun i ↦
    radius i _ ((ceil_div_le_of_le (hτ i) (by linarith only [ht'.2, hT, hN i])).trans (Nat.le_succ _)))

/-- Ambient short-time solutions for every point of the effective domain from local grid
comparisons. The finite-energy approximation uses the same horizon for every nearby datum. -/
theorem local_solution_of_gridComparison [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam) {p : X} (hp : p ∈ dom φ)
    (hK : IsClosed K) (hbounded : Bornology.IsBounded K) (hpK : p ∈ interior K)
    (H : LocalGridComparison φ lam K r Λ) : ∃ T : ℝ, 0 < T ∧ ∃ u, u 0 = p ∧
      IsEVISolutionUpTo φ lam T u := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hpK)
  have hball' : Metric.closedBall p (R / 2) ⊆ interior K :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  obtain ⟨A, B, hA, hB, _, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hp
  obtain ⟨D, diam⟩ := Metric.isBounded_iff.1 hbounded
  have hm (z : X) : ((-A - B * D ^ 2 : ℝ) : EReal) ≤ restrictTop φ K z := by
    by_cases hz : z ∈ K
    · rw [restrictTop_of_mem hz]
      apply le_trans _ (hq z)
      apply EReal.coe_le_coe_iff.2
      have h := pow_le_pow_left₀ dist_nonneg (diam hz (interior_subset hpK)) 2
      linarith only [mul_le_mul_of_nonneg_left h hB]
    · simp [restrictTop, hz]
  obtain ⟨H₀, hH, _, trap⟩ := relaxed_grid_trapping hbot hp hA hB (half_pos hR) hq
  have hT := half_pos hH
  obtain ⟨δ, hδ, hδ0⟩ := exists_small_meshes (show 0 < R / 2 / 4 by positivity)
  choose y hyd hys hyE hyR using fun i ↦ exists_nearby_finite_slope hbot hlsc hw hp (hδ i).1
  have hy0 : Tendsto y atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (hyR i).le) hδ0)
  have hu (i : ℕ) : ∃ u, u 0 = y i ∧ IsEVISolutionUpTo φ lam (H₀ / 2) u := by
    apply H.solution_finiteSlope hbot hlsc hw hK hm hball' hT (hyd i) (hys i)
    intro τ U hτ hU hu0 n hn
    apply trap hτ hU (hu0 ▸ hyE i) (hu0 ▸ (hyR i).le.trans (hδ i).2)
    linarith only [hn]
  choose u hu0 hus using hu
  exact ⟨H₀ / 2, hT, solutionUpTo_of_initial_approximation hbot hlsc hw hp hT hy0 hyE hu0 hus⟩

end CurvatureSign
