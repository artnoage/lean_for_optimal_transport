module

public import CurvatureSign.Metric.PatchBounds
public import MetricFlows.LocalUpToGlobal
public import MetricFlows.Limit

/-!
# A local EVI limit from grids with vanishing total error

The total interior error may vanish at any rate. The boundary error is proportional to the mesh.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

/-- Local EVI existence on the common time horizon of a sequence of finer discrete EVIs.
The surplus half-horizon provides the last block of the two-grid comparison. -/
theorem solutionUpTo_of_discreteGrids [CompleteSpace X] {ψ : X → EReal} {x₀ : X}
    {τ : ℕ → ℝ} {U : ℕ → ℕ → X} {N : ℕ → ℕ} {e : ℕ → ℕ → ℝ} {ℓ Λ M T m : ℝ}
    (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ) (hm : ∀ z, (m : EReal) ≤ ψ z)
    (hT : 0 < T) (hΛ : 0 ≤ Λ) (hM : 0 < M) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hN : ∀ i, 3 / 2 * T ≤ N i * τ i) (hU0 : ∀ i, U i 0 = x₀)
    (he : ∀ i, DiscreteEVI ψ ℓ (τ i) (N i) (U i) (e i) (2 * Λ * (M * τ i)))
    (hstep : ∀ i n, n < N i → dist (U i n) (U i (n + 1)) ≤ M * τ i)
    (herr : Tendsto (fun i ↦ ∑ n ∈ Finset.Icc 1 (N i), e i n) atTop (𝓝 0)) :
    ∃ u, u 0 = x₀ ∧ IsEVISolutionUpTo ψ (-ℓ) T u ∧
      TendstoUniformlyOn (fun i ↦ pcInterp (τ i) (U i)) u atTop (Icc 0 T) := by
  have : Nonempty X := ⟨x₀⟩
  let F := fun i ↦ pcInterp (τ i) (U i)
  let B := fun i ↦ ∑ n ∈ Finset.Icc 1 (N i), e i n
  let E := Real.exp (16 * ℓ * (T + 1))
  let a := (ψ x₀).toReal - m
  let K := 32 * M ^ 2 + 8 * E * ((T + 1) * (2 * a + 16 * ℓ * M ^ 2 + 4 * Λ * M) + 2 * a)
  have hτ (i : ℕ) := (he i).tau_pos
  have hℓ := (he 0).ell_nonneg
  have hm' (i n : ℕ) (hn : n ≤ N i) : m ≤ (ψ (U i n)).toReal := by
    have h := hm (U i n)
    rw [← coe_toReal_of_mem_dom hbot ((he i).mem_dom n hn)] at h
    exact EReal.coe_le_coe_iff.1 h
  have ha : 0 ≤ a := by
    have h := hm' 0 0 (Nat.zero_le _)
    rw [hU0] at h
    exact sub_nonneg.2 h
  have hB (i : ℕ) : 0 ≤ B i := Finset.sum_nonneg fun n _ ↦ (he i).e_nonneg n
  let mesh := fun p : ℕ × ℕ ↦ Real.sqrt (max (τ p.1) (τ p.2))
  have hm0 : Tendsto mesh (atTop ×ˢ atTop) (𝓝 0) := by
    have hl := (hτ0.comp tendsto_fst).max (hτ0.comp tendsto_snd)
    simpa [mesh] using hl.sqrt
  have hb0 : Tendsto (fun p : ℕ × ℕ ↦ K * mesh p + (8 * E * 2) * (B p.1 + B p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hm0.const_mul K).add
      (((herr.comp tendsto_fst).add (herr.comp tendsto_snd)).const_mul (8 * E * 2))
  have hUC : UniformCauchySeqOn F atTop (Icc 0 T) := by
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    filter_upwards [hm0.eventually (ge_mem_nhds one_pos),
      hm0.eventually (ge_mem_nhds (half_pos hT)),
      (hm0.const_mul (4 * ℓ)).eventually (ge_mem_nhds (by norm_num : 4 * ℓ * 0 < 1 / 2)),
      hb0.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))] with p hh1 hhT hch hbound t ht
    have hh : 0 < mesh p := Real.sqrt_pos.2 (lt_max_of_lt_left (hτ p.1))
    have hs : mesh p ^ 2 = max (τ p.1) (τ p.2) :=
      Real.sq_sqrt (le_max_of_le_left (hτ p.1).le)
    have h1 : τ p.1 ≤ mesh p ^ 2 := hs ▸ le_max_left _ _
    have h2 : τ p.2 ≤ mesh p ^ 2 := hs ▸ le_max_right _ _
    have hhh : mesh p ^ 2 ≤ mesh p := by nlinarith
    have hpair := two_grid (he p.1) (he p.2) hbot ((hU0 _).trans (hU0 _).symm)
      (hstep _) (hstep _) hM.le (hm' _) (hm' _) (h1.trans hhh) (h2.trans hhh) hh1 hch hT.le
      (by linarith only [hhT, hN p.1]) (by linarith only [hhT, hN p.2]) ht
    rw [hU0, ← Icc_succ_eq_Ioc, ← Icc_succ_eq_Ioc] at hpair
    have hu : B p.1 ≤ 0 * mesh p + 1 * (B p.1 + B p.2) := by linarith only [hB p.2]
    have hv : B p.2 ≤ 0 * mesh p + 1 * (B p.1 + B p.2) := by linarith only [hB p.1]
    have hp := pair_arith hM.le (Real.exp_pos _).le hT.le hℓ hΛ ha h1 h2 hh hh1 hpair hu hv
    have hr : dist (F p.1 t) (F p.2 t) ^ 2 ≤ K * mesh p + (8 * E * 2) * (B p.1 + B p.2) := by
      simpa only [K, E, a, F, mul_zero, add_zero, mul_one] using hp
    exact hεV ((pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (hr.trans_lt hbound))
  let u := fun t ↦ limUnder atTop (fun i ↦ F i t)
  have hlim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun i ↦ F i t) atTop (𝓝 (u t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hUC.cauchySeq ht))
  have hconv := hUC.tendstoUniformlyOn_of_tendsto hlim
  have hu0 : u 0 = x₀ := by
    apply tendsto_nhds_unique (hlim 0 ⟨le_rfl, hT.le⟩)
    have hf : (fun i ↦ F i 0) = fun _ ↦ x₀ :=
      funext fun i ↦ (pcInterp_of_nonpos (hτ i) (U i) le_rfl).trans (hU0 i)
    rw [hf]
    exact tendsto_const_nhds
  have htN (i : ℕ) : T ≤ N i * τ i := by linarith only [hT, hN i]
  have hinc (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      dist (u s) (u t) ≤ M * (t - s) := by
    have htend : Tendsto (fun i ↦ M * (t - s + τ i)) atTop (𝓝 (M * (t - s))) := by
      simpa using (hτ0.const_add (t - s)).const_mul M
    exact le_of_tendsto_of_tendsto' ((hlim s hs).dist (hlim t ht)) htend fun i ↦
      pcInterp_dist_le (hτ i) hM.le (hstep i) hs.1 hst
        (ceil_div_le_of_le (hτ i) (ht.2.trans (htN i)))
  have hcont : ContinuousOn u (Icc 0 T) := by
    suffices hl : LipschitzOnWith ⟨M, hM.le⟩ u (Icc 0 T) from hl.continuousOn
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro s hs t ht
    change dist (u s) (u t) ≤ M * dist s t
    rcases le_total s t with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      exact hinc s t hs ht h
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
      exact hinc t s ht hs h
  have htotal : Tendsto (fun i ↦ B i + 2 * Λ * (M * τ i)) atTop (𝓝 0) := by
    simpa using herr.add ((hτ0.const_mul M).const_mul (2 * Λ))
  obtain ⟨hd, hi, hI⟩ := limit_evi hlsc hm hτ0 htN he hU0 htotal hcont hconv
  have hu : WeakEVISolUpTo ψ (-ℓ) T u := ⟨fun t ht ↦ (hd t ht).1, hcont, hi, hI⟩
  exact ⟨u, hu0, hu.toIsEVISolutionUpTo hbot hlsc hT (fun t ht ↦ hu0 ▸ (hd t ht).2), hconv⟩

end CurvatureSign
