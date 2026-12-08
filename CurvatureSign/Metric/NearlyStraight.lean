module

public import CurvatureSign.Metric.SpatialChain

/-!
# The observer deficit along nearly straight steps

The supremum ranges over all observers in the endpoint set and all their admissible arms.
The shortness and small relative turn requirements apply only to the moving arms.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {s : Set X} {φ : X → EReal} {lam r L KA KG D : ℝ}
  {back : X → X → ℝ → X} {A G : X → X → ℝ}

/-- The positive part of the deficit in (*) on the three given arms. -/
noncomputable def spatialDeficit (A : X → ℝ) (ξ ζ η : ℝ → X) : ℝ :=
  max 0 (-(upProd ξ η + upProd ζ η + chordRightDeriv A ξ + chordRightDeriv A ζ))

/-- Corollary `c:near-straight` assumes small relative deficit only for short, nearly straight arms.
Both cutoffs are uniform over all nodes, forward arms and observers on the patch. -/
structure NearlyStraightSplitOn (s : Set X) (φ : X → EReal) (lam : ℝ) (back : X → X → ℝ → X)
    (A G : X → X → ℝ) (r L KA KG : ℝ) : Prop extends SpatialSplitData s φ lam back A G r L KA KG where
  near : ∀ ε : ℝ, 0 < ε → ∃ q θ : ℝ, 0 < q ∧ 0 < θ ∧
    ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, ∀ w ∈ s, dist x a ≤ r → dist x b ≤ r →
    ∀ ζ η : ℝ → X, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
      IsGeodesicBetween η x w → EndpointInequality φ lam η →
      0 < dist x a + dist x b → dist x a + dist x b ≤ q →
      Real.sqrt (DeltaSq (back x a) ζ) ≤ θ * (dist x a + dist x b) →
      spatialDeficit (A w) (back x a) ζ η ≤ ε * (dist x a + dist x b)

/-- The uniform crude bound on the deficit, including when both arms are stationary. -/
theorem SpatialSplitData.deficit_le (H : SpatialSplitData s φ lam back A G r L KA KG)
    {a x b w : X} (ha : a ∈ s) (hx : x ∈ s) (hb : b ∈ s) (hw : w ∈ s)
    (hxa : dist x a ≤ r) (hxb : dist x b ≤ r) {ζ η : ℝ → X} (hζ : IsGeodesicBetween ζ x b)
    (hf : EndpointInequality φ lam ζ) (hη : IsGeodesicBetween η x w) :
    spatialDeficit (A w) (back x a) ζ η ≤ (dist x w + L) * (dist x a + dist x b) := by
  have hξ := H.back_between x hx a ha hxa
  have hi := (H.chord x hx a ha w hw hxa _ hξ (Or.inl rfl)).abs_incoming_deriv_le hξ.1 H.KA_nonneg
  have ho := (H.chord x hx b hb w hw hxb _ hζ (Or.inr hf)).abs_incoming_deriv_le hζ.1 H.KA_nonneg
  have p := abs_upProd_le hξ.1 hη.1 (hξ.2.1.trans hη.2.1.symm)
  have q := abs_upProd_le hζ.1 hη.1 (hζ.2.1.trans hη.2.1.symm)
  simp only [hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2, hη.2.1, hη.2.2] at p q hi ho
  apply max_le (mul_nonneg (add_nonneg dist_nonneg H.L_nonneg) (add_nonneg dist_nonneg dist_nonneg))
  linarith only [(abs_le.mp p).1, (abs_le.mp q).1, (abs_le.mp hi).1, (abs_le.mp ho).1]

/-- Values of the spatial deficit at a fixed pair of moving arms. -/
def observerValues (s : Set X) (φ : X → EReal) (lam : ℝ) (A : X → X → ℝ)
    (x : X) (ξ ζ : ℝ → X) : Set ℝ :=
  {v | ∃ w ∈ s, ∃ η, IsGeodesicBetween η x w ∧ EndpointInequality φ lam η ∧
    v = spatialDeficit (A w) ξ ζ η}

/-- A bound for the deficit independent of the observer. The added zero includes an empty
family of observers and makes the value at unused grid indices nonnegative. -/
noncomputable def observerDeficit (s : Set X) (φ : X → EReal) (lam : ℝ) (A : X → X → ℝ)
    (x : X) (ξ ζ : ℝ → X) : ℝ :=
  max 0 (sSup (insert 0 (observerValues s φ lam A x ξ ζ)))

private theorem observerDeficit_le {x : X} {ξ ζ : ℝ → X} {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ w ∈ s, ∀ η, IsGeodesicBetween η x w → EndpointInequality φ lam η →
      spatialDeficit (A w) ξ ζ η ≤ B) :
    observerDeficit s φ lam A x ξ ζ ≤ B := by
  apply max_le hB
  apply csSup_le (insert_nonempty _ _)
  rintro v (rfl | ⟨w, hw, η, hg, hc, rfl⟩)
  · exact hB
  · exact bound w hw η hg hc

variable {a x b : X} {ζ : ℝ → X}

/-- The mixed node increment is bounded by the pairing and the common observer deficit. -/
theorem SpatialSplitData.observer_node (H : SpatialSplitData s φ lam back A G r L KA KG)
    (diam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (ha : a ∈ s) (hx : x ∈ s) (hb : b ∈ s)
    (hxa : dist x a ≤ r) (hxb : dist x b ≤ r) (hζ : IsGeodesicBetween ζ x b)
    (hf : EndpointInequality φ lam ζ) {w : X} (hw : w ∈ s) {η : ℝ → X}
    (hη : IsGeodesicBetween η x w) (hc : EndpointInequality φ lam η) :
    A w x - A w a + (G w b - G w x) ≤ upProd (back x a) η +
      observerDeficit s φ lam A x (back x a) ζ + KA / 2 * dist x a ^ 2 + KG / 2 * dist x b ^ 2 := by
  let V := observerValues s φ lam A x (back x a) ζ
  have hlen : 0 ≤ dist x a + dist x b := add_nonneg dist_nonneg dist_nonneg
  have B : BddAbove (insert 0 V) := by
    refine ⟨(D + L) * (dist x a + dist x b), ?_⟩
    rintro v (rfl | ⟨y, hy, η', hg, _, rfl⟩)
    · exact mul_nonneg (add_nonneg (dist_nonneg.trans (diam x hx x hx)) H.L_nonneg) hlen
    · exact (H.deficit_le ha hx hb hy hxa hxb hζ hf hg).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (diam x hx y hy) _) hlen)
  have hsup := le_csSup B (show spatialDeficit (A w) (back x a) ζ η ∈ insert 0 V from
    Or.inr ⟨w, hw, η, hη, hc, rfl⟩)
  have hξ := H.back_between x hx a ha hxa
  apply spatial_node_le hξ hζ hη H.KA_nonneg H.KG_nonneg
    (H.chord x hx a ha w hw hxa _ hξ (Or.inl rfl)) (H.chord x hx b hb w hw hxb _ hζ (Or.inr hf))
  exact neg_le.mp ((le_max_right _ _).trans (hsup.trans (le_max_right _ _)))

/-- For each relative error there is a uniform turn coefficient on sufficiently short arms.
The coefficient may increase as the relative error decreases. -/
theorem NearlyStraightSplitOn.observer_bound (H : NearlyStraightSplitOn s φ lam back A G r L KA KG)
    (hD : 0 ≤ D) (diam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {ε : ℝ} (hε : 0 < ε) : ∃ q c : ℝ, 0 < q ∧ 0 ≤ c ∧
      ∀ a ∈ s, ∀ x ∈ s, ∀ b ∈ s, dist x a ≤ r → dist x b ≤ r →
      ∀ ζ, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
      dist x a + dist x b ≤ q → observerDeficit s φ lam A x (back x a) ζ ≤
        ε * (dist x a + dist x b) + c * Real.sqrt (DeltaSq (back x a) ζ) := by
  obtain ⟨q, θ, hq, hθ, near⟩ := H.near ε hε
  let B := D + L
  have hB : 0 ≤ B := add_nonneg hD H.L_nonneg
  have hc : 0 ≤ B / θ := div_nonneg hB hθ.le
  refine ⟨q, B / θ, hq, hc, ?_⟩
  intro a ha x hx b hb hxa hxb ζ hg hf hshort
  let len := dist x a + dist x b
  let Δ := Real.sqrt (DeltaSq (back x a) ζ)
  have hlen : 0 ≤ len := add_nonneg dist_nonneg dist_nonneg
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  apply observerDeficit_le (add_nonneg (mul_nonneg hε.le hlen) (mul_nonneg hc hΔ))
  intro w hw η hη hηφ
  have crude : spatialDeficit (A w) (back x a) ζ η ≤ B * len :=
    (H.deficit_le ha hx hb hw hxa hxb hg hf hη).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (diam x hx w hw) _) hlen)
  rcases hlen.eq_or_lt with he | hp
  · change _ ≤ ε * len + (B / θ) * Δ
    rw [← he, mul_zero] at crude ⊢
    exact crude.trans (by positivity)
  by_cases small : Δ ≤ θ * len
  · exact (near a ha x hx b hb w hw hxa hxb ζ η hg hf hη hηφ hp hshort small).trans
      (le_add_of_nonneg_right (mul_nonneg hc hΔ))
  · have hlen' : len ≤ Δ / θ := (le_div_iff₀ hθ).2 (by simpa [mul_comm] using (le_of_not_ge small))
    have h := mul_le_mul_of_nonneg_left hlen' hB
    rw [← mul_div_assoc, mul_div_right_comm] at h
    exact crude.trans (h.trans (le_add_of_nonneg_left (mul_nonneg hε.le hlen)))

end CurvatureSign
