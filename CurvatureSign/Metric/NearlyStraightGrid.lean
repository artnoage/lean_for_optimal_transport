module

public import CurvatureSign.Metric.NearlyStraight
public import CurvatureSign.Metric.GenerationConclusions

/-!
# Generation from a vanishing relative deficit at nearly straight nodes

The observer supremum is taken once per node. The same array of errors therefore serves
every observer and every consecutive time block of a grid.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ ρ r L KA KG M D : ℝ} {K : Set X}
  {back : X → X → ℝ → X} {A G : X → X → ℝ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {N : ℕ}

private noncomputable def spatialGridError (s : Set X) (φ : X → EReal) (lam : ℝ)
    (A : X → X → ℝ) (back : X → X → ℝ → X) (U : ℕ → X) (fwd : ℕ → ℝ → X)
    (τ J : ℝ) (n : ℕ) : ℝ :=
  observerDeficit s φ lam A (U n) (back (U n) (U (n - 1))) (fwd n) + τ ^ 2 * J

private theorem SpatialSplitData.grid (H : SpatialSplitData (dom φ ∩ K) φ lam back A G r L KA KG)
    (hbot : NeverBot φ) (hw : MSConvex φ lam) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hU : IsRelaxedMMScheme φ τ ρ U)
    (hK : ∀ n ≤ N + 1, U n ∈ K) (hr : M * τ ≤ r)
    (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ lam (fwd n)) :
    DiscreteEVI (restrictTop φ K) (ell lam) τ N U
      (spatialGridError (dom φ ∩ K) φ lam A back U fwd τ ((KA + KG) / 2 * M ^ 2 + ρ / 2 * M * D))
      (2 * L * (M * τ)) := by
  let e := spatialGridError (dom φ ∩ K) φ lam A back U fwd τ ((KA + KG) / 2 * M ^ 2 + ρ / 2 * M * D)
  have hL := H.L_nonneg
  have hA := H.KA_nonneg
  have hG := H.KG_nonneg
  have hdom := hU.mem_dom hτ
  have mem (n : ℕ) (hn : n ≤ N + 1) : U n ∈ dom φ ∩ K := ⟨hdom n, hK n hn⟩
  refine ⟨hτ, ell_nonneg lam, fun n hn ↦ dom_restrictTop φ K ▸ mem n (by omega), ?_, ?_,
    by positivity, ?_⟩
  · intro n hn
    rw [restrictTop_of_mem (hK _ (by omega)), restrictTop_of_mem (hK _ (by omega))]
    exact (hU.step n).energy_le hτ
  · intro n
    exact add_nonneg (le_max_left _ _) (by positivity)
  intro w hwK j k hj hjk hk
  rw [dom_restrictTop] at hwK
  let Q := fun n ↦ A w (U n) + G w (U (n + 1))
  let test := fun n ↦ τ * ((restrictTop φ K w).toReal - (restrictTop φ K (U n)).toReal +
    ell lam / 2 * dist (U n) w ^ 2) + e n
  have node (n : ℕ) (hn : n < N) : Q (n + 1) - Q n ≤ test (n + 1) := by
    have hi := mem n (by omega)
    have hx := mem (n + 1) (by omega)
    have hb := mem (n + 2) (by omega)
    have hxa := (dist_comm _ _).trans_le ((speed n hn.le).trans hr)
    have hxb := (speed (n + 1) hn).trans hr
    obtain ⟨η, hg, hc⟩ := hw _ hx.1 w hwK.1
    have mix := H.observer_node (fun _ hx _ hy ↦ diam _ hx.2 _ hy.2) hi hx hb hxa hxb
      (hf (n + 1)).1 (hf (n + 1)).2 hwK hg hc
    have pairing := (hU.step n).pairing_le hbot hτ (ell_nonneg lam) hi.1 hwK.1
      (H.back_between _ hx _ hi hxa) hg (endpointInequality_mono hc (neg_ell_le lam))
    have q₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (speed n hn.le) 2) hA
    have q₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (speed (n + 1) hn) 2) hG
    have penalty := mul_le_mul (speed n hn.le) (diam _ hx.2 w hwK.2) dist_nonneg (mul_nonneg hM hτ.le)
    dsimp only [test, Q, e, spatialGridError]
    rw [restrictTop_of_mem hwK.2, restrictTop_of_mem hx.2]
    simp only [Nat.add_one_sub_one, Fsq] at pairing ⊢
    rw [dist_comm (U (n + 1)) (U n)] at mix
    nlinarith only [mix, pairing, q₁, q₂, mul_le_mul_of_nonneg_left penalty (mul_nonneg hτ.le hρ)]
  have sum (l : ℕ) (hjl : j ≤ l) (hl : l ≤ N) : Q l - Q (j - 1) ≤ ∑ n ∈ Finset.Icc j l, test n := by
    induction l, hjl using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      simpa only [Nat.sub_add_cancel hj] using node (j - 1) (by omega)
    | succ n hjn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith only [ih (by omega), node n (by omega)]
  have ends (i : ℕ) (hi : i ≤ N) : |Q i - Fsq w (U i)| ≤ L * (M * τ) := by
    rw [H.split w hwK _ (mem i (by omega))]
    simp only [Q, add_sub_add_left_eq_sub]
    exact ((H.lip w hwK _ (mem i (by omega)) _ (mem (i + 1) (by omega))).2).trans
      (mul_le_mul_of_nonneg_left (speed i hi) hL)
  change _ ≤ (∑ n ∈ Finset.Icc j k, test n) + _
  linarith only [sum k hjk hk, (abs_le.mp (ends k hk)).1, (abs_le.mp (ends (j - 1) (by omega))).2]

/-- The nearly-straight hypothesis gives a common discrete EVI error tending to zero. -/
theorem NearlyStraightSplitOn.localGrids
    (H : NearlyStraightSplitOn (dom φ ∩ K) φ lam back A G r L KA KG)
    (hbot : NeverBot φ) (hw : MSConvex φ lam) (hD : 0 ≤ D)
    (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) : LocalGridComparison φ lam K r L := by
  refine ⟨H.r_pos, H.L_nonneg, ?_⟩
  intro ρ M T hρ hM hT τ N U hτ0 hτ hr horizon hU hK speed
  choose fwd hf using fun i n ↦ hw _ ((hU i).mem_dom (hτ i) n) _ ((hU i).mem_dom (hτ i) (n + 1))
  let J := (KA + KG) / 2 * M ^ 2 + ρ / 2 * M * D
  have hJ : 0 ≤ J := by dsimp [J]; have := H.KA_nonneg; have := H.KG_nonneg; positivity
  let e := fun i ↦ spatialGridError (dom φ ∩ K) φ lam A back (U i) (fwd i) (τ i) J
  have he (i : ℕ) := H.toSpatialSplitData.grid hbot hw (hτ i) hρ hM.le hD diam (hU i) (hK i)
    (hr i) (speed i) (hf i)
  refine ⟨e, he, tendsto_order.2 ⟨fun z hz ↦ .of_forall fun i ↦ hz.trans_le
    (Finset.sum_nonneg fun n _ ↦ (he i).e_nonneg n), ?_⟩⟩
  intro ε hε
  let B := 2 * M * T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ε' := ε / (2 * (B + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hεB : ε' * B < ε / 2 := by
    have heq : ε' * (2 * (B + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [heq, hε']
  obtain ⟨q, c, hq, hc, bound⟩ := H.observer_bound hD (fun _ hx _ hy ↦ diam _ hx.2 _ hy.2) hε'
  let P := M * Real.sqrt T * Real.sqrt (1 + 2 * (ell lam + ρ) * T)
  have hshort : Tendsto (fun i ↦ 2 * M * τ i) atTop (𝓝 0) := by simpa using hτ0.const_mul (2 * M)
  have tend : Tendsto (fun i ↦ c * P * Real.sqrt (τ i) + T * J * τ i) atTop (𝓝 0) := by
    simpa using (hτ0.sqrt.const_mul (c * P)).add (hτ0.const_mul (T * J))
  filter_upwards [hshort.eventually (Iio_mem_nhds hq), tend.eventually (Iio_mem_nhds (half_pos hε))]
    with i hi hlim
  have mem (n : ℕ) (hn : n ≤ N i + 1) : U i n ∈ dom φ ∩ K :=
    ⟨(hU i).mem_dom (hτ i) n, hK i n hn⟩
  let Δ := fun n ↦ Real.sqrt (DeltaSq (back (U i n) (U i (n - 1))) (fwd i n))
  have hturn := sum_relaxed_turns_le hbot (hτ i) hρ (ell_nonneg lam) (hU i) hM.le (speed i)
    (fun n hn ↦ H.back_between _ (mem _ (by omega)) _ (mem _ (by omega))
      ((dist_comm _ _).trans_le ((speed i n hn.le).trans (hr i))))
    (fun n ↦ ⟨(hf i n).1, endpointInequality_mono (hf i n).2 (neg_ell_le lam)⟩) (horizon i)
  have each (n : ℕ) (hn : n ∈ Finset.Icc 1 (N i)) :
      e i n ≤ c * Δ n + τ i * (ε' * (2 * M) + τ i * J) := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have da := (dist_comm _ _).trans_le (speed i j (by omega))
    have db := speed i (j + 1) hh
    have hlen : dist (U i (j + 1)) (U i j) + dist (U i (j + 1)) (U i (j + 2)) ≤ 2 * M * τ i := by
      linarith only [da, db]
    have hb := bound _ (mem j (by omega)) _ (mem (j + 1) (by omega)) _ (mem (j + 2) (by omega))
      (da.trans (hr i)) (db.trans (hr i)) _ (hf i (j + 1)).1 (hf i (j + 1)).2
      (hlen.trans (le_of_lt hi))
    dsimp only [e, spatialGridError, Δ]
    simp only [Nat.add_one_sub_one]
    linarith only [hb, mul_le_mul_of_nonneg_left hlen hε'.le]
  have hs := Finset.sum_le_sum (s := Finset.Icc 1 (N i)) each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_one_sub_one, nsmul_eq_mul] at hs
  have hn := mul_le_mul_of_nonneg_right (horizon i)
    (show 0 ≤ ε' * (2 * M) + τ i * J by have := hτ i; positivity)
  change (∑ n ∈ Finset.Icc 1 (N i), Δ n) ≤ _ at hturn
  change c * P * Real.sqrt (τ i) + T * J * τ i < ε / 2 at hlim
  dsimp only [P] at hlim
  dsimp only [B] at hεB
  linarith only [hs, hn, mul_le_mul_of_nonneg_left hturn hc, hlim, hεB]

/-- Corollary `c:near-straight`. Short, nearly straight arms with uniformly vanishing relative deficit
give the same generation, convergence and finite-slope rate as the spatial split. -/
theorem nearlyStraight_generation (h : GenerationStanding φ lam)
    (patches : OnEnergyPatches φ fun s ↦ ∃ back A G r L KA KG,
      NearlyStraightSplitOn s φ lam back A G r L KA KG) : ∃ S, MovementConclusions φ lam S := by
  obtain ⟨S, hS⟩ := generatesEVI_of_localGrids h fun p hp ↦ by
    obtain ⟨K, hc, hb, hi, back, A, G, r, L, KA, KG, hs⟩ := patches p hp
    obtain ⟨D, diam⟩ := Metric.isBounded_iff.1 hb
    have hD := dist_nonneg.trans (diam (interior_subset hi) (interior_subset hi))
    exact ⟨K, hc, hb, hi, r, L, hs.localGrids h.neverBot h.convex hD (fun _ hx _ hy ↦ diam hx hy)⟩
  exact ⟨S, movementConclusions_of_flow h hS⟩

end CurvatureSign
