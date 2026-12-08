module

public import CurvatureSign.Metric.Spatial
public import MetricFlows.Endpoint

/-!
# Telescoping the spatial split on finite chains

The endpoint set can be the intersection of an energy domain and a closed patch.
The chords are in the ambient space. There is one designated backward chord per ordered
pair and the forward and observer chords can be any endpoint-admissible ones.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

/-- Hypothesis (H) on an endpoint set. The arguments of `A` and `G` are the observer and
then the point. There is no cutoff on the observer and no containment condition on chords. -/
structure SpatialSplitData (s : Set X) (φ : X → EReal) (lam : ℝ) (back : X → X → ℝ → X)
    (A G : X → X → ℝ) (r L KA KG : ℝ) : Prop where
  r_pos : 0 < r
  L_nonneg : 0 ≤ L
  KA_nonneg : 0 ≤ KA
  KG_nonneg : 0 ≤ KG
  split : ∀ w ∈ s, ∀ x ∈ s, Fsq w x = A w x + G w x
  lip : ∀ w ∈ s, ∀ x ∈ s, ∀ y ∈ s,
    |A w y - A w x| ≤ L * dist x y ∧ |G w y - G w x| ≤ L * dist x y
  back_between : ∀ x ∈ s, ∀ a ∈ s, dist x a ≤ r → IsGeodesicBetween (back x a) x a
  chord : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, dist x y ≤ r → ∀ γ : ℝ → X,
    IsGeodesicBetween γ x y → (γ = back x y ∨ EndpointInequality φ lam γ) →
    SpatialChord w (A w) (G w) L KA KG γ

/-- Local spatial hypotheses (H) and (*) on the designated and admissible arms. -/
structure SpatialSplitOn (s : Set X) (φ : X → EReal) (lam : ℝ) (back : X → X → ℝ → X)
    (A G : X → X → ℝ) (r L KA KG C : ℝ) : Prop extends SpatialSplitData s φ lam back A G r L KA KG where
  C_nonneg : 0 ≤ C
  angle : ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, ∀ w ∈ s, dist x a ≤ r → dist x b ≤ r →
    ∀ ζ η : ℝ → X, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
    IsGeodesicBetween η x w → EndpointInequality φ lam η →
    -(C * Real.sqrt (DeltaSq (back x a) ζ)) ≤
      upProd (back x a) η + upProd ζ η + chordRightDeriv (A w) (back x a) + chordRightDeriv (A w) ζ

/-- Test the spatial inequality at a node on precisely the permitted arms. -/
theorem SpatialSplitOn.node {s : Set X} {φ : X → EReal} {lam r L KA KG C : ℝ}
    {back : X → X → ℝ → X} {A G : X → X → ℝ}
    (H : SpatialSplitOn s φ lam back A G r L KA KG C) {a x b w : X}
    (ha : a ∈ s) (hx : x ∈ s) (hb : b ∈ s) (hw : w ∈ s)
    (hxa : dist x a ≤ r) (hxb : dist x b ≤ r) {ζ η : ℝ → X}
    (hζ : IsGeodesicBetween ζ x b) (hζφ : EndpointInequality φ lam ζ)
    (hη : IsGeodesicBetween η x w) (hηφ : EndpointInequality φ lam η) :
    A w x - A w a + (G w b - G w x) ≤ upProd (back x a) η + C * Real.sqrt (DeltaSq (back x a) ζ) +
      KA / 2 * dist x a ^ 2 + KG / 2 * dist x b ^ 2 := by
  have hξ := H.back_between x hx a ha hxa
  exact spatial_node_le hξ hζ hη H.KA_nonneg H.KG_nonneg
    (H.chord x hx a ha w hw hxa _ hξ (Or.inl rfl)) (H.chord x hx b hb w hw hxb ζ hζ (Or.inr hζφ))
    (H.angle a ha x hx b hb w hw hxa hxb ζ η hζ hζφ hη hηφ)

/-- The two boundary increments survive the sum of mixed node bounds. Index `i` tests the node
`i+1` and includes its successor even when that edge is stationary. -/
theorem sum_spatial_nodes (A G E : ℕ → ℝ) (N : ℕ)
    (h : ∀ i < N, A (i + 1) - A i + (G (i + 2) - G (i + 1)) ≤ E i) :
    (A N + G N) - (A 0 + G 0) ≤
      (∑ i ∈ Finset.range N, E i) + (G 1 - G 0) - (G (N + 1) - G N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have hlast := h N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ]
    linarith

/-- A chain with nodes `0,…,N+1` and `N` tests. The two moving chords at node `i+1`
need not be the same chord viewed at consecutive nodes. -/
structure AdmissibleChain (s : Set X) (φ : X → EReal) (lam r : ℝ) (N : ℕ)
    (u : ℕ → X) (w : X) (fwd obs : ℕ → ℝ → X) : Prop where
  mem : ∀ i ≤ N + 1, u i ∈ s
  observer : w ∈ s
  short : ∀ i ≤ N, dist (u i) (u (i + 1)) ≤ r
  forward : ∀ i < N, IsGeodesicBetween (fwd i) (u (i + 1)) (u (i + 2)) ∧
    EndpointInequality φ lam (fwd i)
  observed : ∀ i < N, IsGeodesicBetween (obs i) (u (i + 1)) w ∧ EndpointInequality φ lam (obs i)

/-- The sharp spatial chain estimate, equation `e:chain`. The bound holds on arbitrary lists,
independently of whether any step minimizes an energy. -/
theorem SpatialSplitOn.chain {s : Set X} {φ : X → EReal} {lam r L KA KG C : ℝ}
    {back : X → X → ℝ → X} {A G : X → X → ℝ} (H : SpatialSplitOn s φ lam back A G r L KA KG C)
    {N : ℕ} {u : ℕ → X} {w : X} {fwd obs : ℕ → ℝ → X}
    (h : AdmissibleChain s φ lam r N u w fwd obs) :
    Fsq w (u N) - Fsq w (u 0) ≤
      (∑ i ∈ Finset.range N, upProd (back (u (i + 1)) (u i)) (obs i)) +
      L * (dseq u 1 + dseq u (N + 1)) +
      ∑ i ∈ Finset.range N, (C * Real.sqrt (DeltaSq (back (u (i + 1)) (u i)) (fwd i)) +
        KA / 2 * dseq u (i + 1) ^ 2 + KG / 2 * dseq u (i + 2) ^ 2) := by
  let P := fun i ↦ upProd (back (u (i + 1)) (u i)) (obs i)
  let E := fun i ↦ C * Real.sqrt (DeltaSq (back (u (i + 1)) (u i)) (fwd i)) +
    KA / 2 * dseq u (i + 1) ^ 2 + KG / 2 * dseq u (i + 2) ^ 2
  have hs := sum_spatial_nodes (fun i ↦ A w (u i)) (fun i ↦ G w (u i)) (fun i ↦ P i + E i) N
  have hsum := hs fun i hi ↦ by
    obtain ⟨hζ, hζφ⟩ := h.forward i hi
    obtain ⟨hη, hηφ⟩ := h.observed i hi
    have hn := H.node (h.mem i (by omega)) (h.mem (i + 1) (by omega))
      (h.mem (i + 2) (by omega)) h.observer ((dist_comm _ _).trans_le (h.short i hi.le))
      (h.short (i + 1) hi) hζ hζφ hη hηφ
    simpa [P, E, dseq_succ, dist_comm (u (i + 1)) (u i), add_assoc] using hn
  have hfirst := (le_abs_self _).trans
    (H.lip w h.observer (u 0) (h.mem 0 (by omega)) (u 1) (h.mem 1 (by omega))).2
  have hlast := (neg_abs_le _).trans' (neg_le_neg
    (H.lip w h.observer (u N) (h.mem N (by omega)) (u (N + 1)) (h.mem _ le_rfl)).2)
  rw [H.split w h.observer _ (h.mem N (by omega)), H.split w h.observer _ (h.mem 0 (by omega))]
  rw [Finset.sum_add_distrib] at hsum
  change _ ≤ (∑ i ∈ Finset.range N, P i) + L * (dseq u 1 + dseq u (N + 1)) +
    ∑ i ∈ Finset.range N, E i
  rw [dseq_one, dseq_succ]
  linarith only [hsum, hfirst, hlast]

/-- The patch hypothesis of finite-chain comparison. The only modulus data used are its
values on the closed interval up to the moving-arm cutoff. -/
structure FiniteChainComparison (s : Set X) (φ : X → EReal) (lam : ℝ)
    (back : X → X → ℝ → X) (r Λ c : ℝ) (ω : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  Λ_nonneg : 0 ≤ Λ
  c_nonneg : 0 ≤ c
  modulus_nonneg : ∀ t ∈ Icc 0 r, 0 ≤ ω t
  modulus_mono : MonotoneOn ω (Icc 0 r)
  modulus_zero : ω 0 = 0
  modulus_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  back_between : ∀ x ∈ s, ∀ a ∈ s, dist x a ≤ r → IsGeodesicBetween (back x a) x a
  bound : ∀ (N : ℕ), 0 < N → ∀ u w fwd obs, AdmissibleChain s φ lam r N u w fwd obs →
    Fsq w (u N) - Fsq w (u 0) ≤
      (∑ i ∈ Finset.range N, upProd (back (u (i + 1)) (u i)) (obs i)) +
      Λ * (dseq u 1 + dseq u (N + 1)) +
      ∑ i ∈ Finset.range N, (c * (Real.sqrt (DeltaSq (back (u (i + 1)) (u i)) (fwd i)) +
        dseq u (i + 1) ^ 2 + dseq u (i + 2) ^ 2) + dseq u (i + 1) * ω (dseq u (i + 1)))

private theorem spatial_remainder_le (C KA KG h k δ : ℝ) (hδ : 0 ≤ δ) :
    C * δ + KA / 2 * h ^ 2 + KG / 2 * k ^ 2 ≤
      max C (max (KA / 2) (KG / 2)) * (δ + h ^ 2 + k ^ 2) := by
  let c := max C (max (KA / 2) (KG / 2))
  have hC : C ≤ c := le_max_left _ _
  have hA : KA / 2 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hG : KG / 2 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  change _ ≤ c * _
  linarith only [mul_le_mul_of_nonneg_right hC hδ, mul_le_mul_of_nonneg_right hA (sq_nonneg h),
    mul_le_mul_of_nonneg_right hG (sq_nonneg k)]

/-- (H) and (*) give finite-chain comparison with zero modulus on the same endpoint set,
with the same cutoff and the same backward selector. -/
theorem SpatialSplitOn.toFiniteChainComparison {s : Set X} {φ : X → EReal} {lam r L KA KG C : ℝ}
    {back : X → X → ℝ → X} {A G : X → X → ℝ} (H : SpatialSplitOn s φ lam back A G r L KA KG C) :
    FiniteChainComparison s φ lam back r L (max C (max (KA / 2) (KG / 2))) (fun _ ↦ 0) := by
  refine ⟨H.r_pos, H.L_nonneg, H.C_nonneg.trans (le_max_left _ _), fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, rfl, tendsto_const_nhds, H.back_between, ?_⟩
  intro N _ u w fwd obs h
  apply (H.chain h).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_zero, add_zero] using spatial_remainder_le C KA KG (dseq u (i + 1))
    (dseq u (i + 2)) _ (Real.sqrt_nonneg (DeltaSq (back (u (i + 1)) (u i)) (fwd i)))

/-- When the chord and angle bounds hold on every geodesic, the spatial functions also give
the older split comparison. Its node-indexed forward part is the outgoing function `G w`. -/
theorem splitComparison_of_spatial_all {s : Set X} {A G : X → X → ℝ} {r L KA KG C : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hA : 0 ≤ KA) (hG : 0 ≤ KG) (hC : 0 ≤ C)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, dist x y ≤ r → |G w y - G w x| ≤ L * dist x y)
    (hchord : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, dist x y ≤ r → ∀ γ : ℝ → X,
      IsGeodesicBetween γ x y → SpatialChord w (A w) (G w) L KA KG γ)
    (hangle : ∀ a x b w, a ∈ s → x ∈ s → b ∈ s → w ∈ s → dist x a ≤ r → dist x b ≤ r →
      ∀ ξ ζ η : ℝ → X, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b →
      IsGeodesicBetween η x w → -(C * Real.sqrt (DeltaSq ξ ζ)) ≤
        upProd ξ η + upProd ζ η + chordRightDeriv (A w) ξ + chordRightDeriv (A w) ζ) :
    SplitComparison s (fun _ y w ↦ G w y) r (max C (max (KA / 2) (KG / 2))) L (fun _ ↦ 0) := by
  refine ⟨hr, hC.trans (le_max_left _ _), hL, zero_modulus.1, zero_modulus.2, ?_, ?_, ?_⟩
  · intro a x b w ha hx hb hw hxa hxb ξ ζ η hξ hζ hη
    have hin := hchord x hx a ha w hw hxa ξ hξ
    have ho := hchord x hx b hb w hw hxb ζ hζ
    have hn := spatial_node_le hξ hζ hη hA hG hin ho
      (hangle a x b w ha hx hb hw hxa hxb ξ ζ η hξ hζ hη)
    have hxF := hin.split 0 zero_mem_unit
    have haF := hin.split 1 one_mem_unit
    rw [hξ.2.1] at hxF
    rw [hξ.2.2] at haF
    simp only [backPart, hxF, haF]
    linarith only [hn, spatial_remainder_le C KA KG (dist x a) (dist x b) _
      (Real.sqrt_nonneg (DeltaSq ξ ζ))]
  · intro x y w hx hy hw hxy
    exact hlip x hx y hy w hw hxy
  · intro a x w _ _ _ _
    simp [Hterm]

end CurvatureSign
