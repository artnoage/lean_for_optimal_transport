module

public import EVIPaper.Sec2.EVI

/-!
# Quadratic growth and joint comparison at a node

The metric part of Lemma `l:hk-qg` uses the minimizing-movement functional from
`EVIPaper.Sec2`. The two bounds in the joint comparison are tested at the same point.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2

variable {X : Type*} [PseudoMetricSpace X]

/-- Quadratic growth of the minimizing-movement functional at a finite-energy node. -/
def NodeQuadraticGrowth (φ : X → EReal) (τ : ℝ) (ζ u : X) : Prop :=
  u ∈ dom φ ∧ ∀ z, mmFunctional φ τ ζ u + ((dist u z ^ 2 / (2 * τ) : ℝ) : EReal) ≤
    mmFunctional φ τ ζ z

/-- A node with quadratic growth is an exact minimizing-movement step. -/
theorem NodeQuadraticGrowth.isMMStep {φ : X → EReal} {τ : ℝ} {ζ u : X}
    (h : NodeQuadraticGrowth φ τ ζ u) (hτ : 0 < τ) : IsMMStep φ τ ζ u := by
  intro z
  exact (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans (h.2 z)

private theorem mmFunctional_eq_coe {φ : X → EReal} (hbot : NeverBot φ) {x : X} (hx : x ∈ dom φ)
    (τ : ℝ) (ζ : X) :
    mmFunctional φ τ ζ x = (((φ x).toReal + dist ζ x ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rw [mmFunctional, EReal.coe_add, EReal.coe_toReal (ne_of_lt hx) (hbot x)]

private theorem weighted_dist_sq (o x y : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t * (1 - t) * dist x y ^ 2 ≤ (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 := by
  have hxy := dist_triangle x o y
  rw [dist_comm x o] at hxy
  calc
    _ ≤ t * (1 - t) * (dist o x + dist o y) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hxy 2)
        (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    _ ≤ _ := by nlinarith [sq_nonneg ((1 - t) * dist o x - t * dist o y)]

/-- Lemma `l:hk-qg` (a). The endpoints may have infinite energy, including at weights zero
and one. The correction is on the left so the inequality uses only finite subtraction. -/
theorem l_hk_qg_a {φ : X → EReal} (hbot : NeverBot φ) {τ : ℝ} (hτ : 0 < τ) {ζ u : X}
    (h : NodeQuadraticGrowth φ τ ζ u) (x y : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    mmFunctional φ τ ζ u + ((t * (1 - t) * dist x y ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      ((1 - t : ℝ) : EReal) * mmFunctional φ τ ζ x + (t : EReal) * mmFunctional φ τ ζ y := by
  let m := (φ u).toReal + dist ζ u ^ 2 / (2 * τ)
  have hm : mmFunctional φ τ ζ u = (m : EReal) := mmFunctional_eq_coe hbot h.1 τ ζ
  have hweight := div_le_div_of_nonneg_right (weighted_dist_sq u x y ht) (by positivity : 0 ≤ 2 * τ)
  have hreal : m + t * (1 - t) * dist x y ^ 2 / (2 * τ) ≤
      (1 - t) * (m + dist u x ^ 2 / (2 * τ)) + t * (m + dist u y ^ 2 / (2 * τ)) := by
    convert add_le_add_left hweight m using 1 <;> ring
  have hx := h.2 x
  have hy := h.2 y
  rw [hm] at hx hy ⊢
  have hcast := EReal.coe_le_coe_iff.mpr hreal
  simp only [EReal.coe_add, EReal.coe_mul] at hcast
  exact hcast.trans (add_le_add
    (mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.2 (sub_nonneg.mpr ht.2)))
    (mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 ht.1)))

private def attainableBounds (φ : X → EReal) (ζ : X) : Set (ℝ × ℝ) :=
  {p | ∃ x, φ x ≤ (p.1 : EReal) ∧ dist ζ x ^ 2 ≤ p.2}

private theorem attainableBounds_closed {φ : X → EReal} (hφ : LowerSemicontinuous φ)
    {ζ : X} (hcompact : ∀ R : ℝ, IsCompact (Metric.closedBall ζ R)) :
    IsClosed (attainableBounds φ ζ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro s p hs hp
  choose x he hd using hs
  have hcost : Tendsto (fun n ↦ (s n).2) atTop (𝓝 p.2) := continuous_snd.tendsto _ |>.comp hp
  have hball : ∀ᶠ n in atTop, x n ∈ Metric.closedBall ζ (p.2 + 2) := by
    filter_upwards [hcost.eventually_lt_const (show p.2 < p.2 + 1 by linarith)] with n hn
    rw [Metric.mem_closedBall, dist_comm]
    nlinarith [hd n, sq_nonneg (dist ζ (x n) - 1 / 2)]
  obtain ⟨z, _, k, hk, hzk⟩ := (hcompact _).tendsto_subseq' hball.frequently
  have hpk := hp.comp hk.tendsto_atTop
  refine ⟨z, ?_, ?_⟩
  · apply hφ.isClosed_epigraph.mem_of_tendsto
      (hzk.prodMk_nhds (continuous_coe_real_ereal.tendsto _ |>.comp
        (continuous_fst.tendsto _ |>.comp hpk)))
    exact Eventually.of_forall fun n ↦ he (k n)
  · exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hzk).pow 2)
      (hcost.comp hk.tendsto_atTop) (fun n ↦ hd (k n))

private theorem attainableBounds_convex {φ : X → EReal} (hbot : NeverBot φ) {ζ : X}
    (mix : ℝ → X → X → X)
    (hmix : ∀ x ∈ dom φ, ∀ y ∈ dom φ, ∀ t ∈ Icc (0 : ℝ) 1,
      φ (mix t x y) ≤ (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) ∧
      dist ζ (mix t x y) ^ 2 ≤ (1 - t) * dist ζ x ^ 2 + t * dist ζ y ^ 2) :
    Convex ℝ (attainableBounds φ ζ) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨x, hxe, hxd⟩ := hp
  obtain ⟨y, hye, hyd⟩ := hq
  have hx : x ∈ dom φ := lt_of_le_of_lt hxe (EReal.coe_lt_top _)
  have hy : y ∈ dom φ := lt_of_le_of_lt hye (EReal.coe_lt_top _)
  obtain ⟨he, hd⟩ := hmix x hx y hy b ⟨hb, by linarith⟩
  have hab' : 1 - b = a := by linarith
  rw [hab'] at he hd
  rw [← EReal.coe_toReal hx.ne (hbot x)] at hxe
  rw [← EReal.coe_toReal hy.ne (hbot y)] at hye
  refine ⟨mix b x y, he.trans (EReal.coe_le_coe_iff.mpr ?_), hd.trans ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxe) ha)
      (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hye) hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left hxd ha) (mul_le_mul_of_nonneg_left hyd hb)

private theorem scalarized_bound {φ : X → EReal} (hbot : NeverBot φ) {ζ : X}
    (hgrowth : ∀ τ > 0, ∃ u, NodeQuadraticGrowth φ τ ζ u)
    {x y : X} (hx : x ∈ dom φ) (hy : y ∈ dom φ) {t : ℝ} (ht : t ∈ Icc 0 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ z ∈ dom φ, a * (φ z).toReal + b * dist ζ z ^ 2 ≤
      a * ((1 - t) * (φ x).toReal + t * (φ y).toReal) +
      b * ((1 - t) * dist ζ x ^ 2 + t * dist ζ y ^ 2 - t * (1 - t) * dist x y ^ 2) := by
  let τ := a / (2 * b)
  have hτ : 0 < τ := div_pos ha (by positivity)
  obtain ⟨z, hz⟩ := hgrowth τ hτ
  refine ⟨z, hz.1, ?_⟩
  have h := l_hk_qg_a hbot hτ hz x y ht
  rw [mmFunctional_eq_coe hbot hz.1, mmFunctional_eq_coe hbot hx,
    mmFunctional_eq_coe hbot hy] at h
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  dsimp [τ] at h
  field_simp at h
  linarith only [h]

private theorem eval_pair (f : StrongDual ℝ (ℝ × ℝ)) (r s : ℝ) :
    f (r, s) = f (1, 0) * r + f (0, 1) * s := by
  have heq : (r, s) = r • ((1, 0) : ℝ × ℝ) + s • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [heq, map_add, map_smul, map_smul]
  simp [mul_comm]

/-- Lemma `l:hk-qg` (b), at metric level. Compact closed balls at the previous node and a
mixing operation giving the ordinary energy and squared-distance chords are the geometric
inputs. Quadratic growth at every positive step gives a single point with the corrected
squared-distance bound and the energy chord. -/
theorem l_hk_qg_b {φ : X → EReal} (hφ : IsProperLSC φ) {ζ : X} (hζ : ζ ∈ dom φ)
    (hcompact : ∀ R : ℝ, IsCompact (Metric.closedBall ζ R)) (mix : ℝ → X → X → X)
    (hmix : ∀ x ∈ dom φ, ∀ y ∈ dom φ, ∀ t ∈ Icc (0 : ℝ) 1,
      φ (mix t x y) ≤ (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) ∧
      dist ζ (mix t x y) ^ 2 ≤ (1 - t) * dist ζ x ^ 2 + t * dist ζ y ^ 2)
    (hgrowth : ∀ τ > 0, ∃ u, NodeQuadraticGrowth φ τ ζ u)
    {x y : X} (hx : x ∈ dom φ) (hy : y ∈ dom φ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ z ∈ dom φ,
      dist ζ z ^ 2 ≤ (1 - t) * dist ζ x ^ 2 + t * dist ζ y ^ 2 - t * (1 - t) * dist x y ^ 2 ∧
      φ z ≤ (((1 - t) * (φ x).toReal + t * (φ y).toReal : ℝ) : EReal) := by
  let A := (1 - t) * (φ x).toReal + t * (φ y).toReal
  let B := (1 - t) * dist ζ x ^ 2 + t * dist ζ y ^ 2 - t * (1 - t) * dist x y ^ 2
  have hB : 0 ≤ B := sub_nonneg.mpr (weighted_dist_sq ζ x y ht)
  have hmem : (A, B) ∈ attainableBounds φ ζ := by
    by_contra hout
    obtain ⟨f, c, hfc, hcf⟩ := geometric_hahn_banach_point_closed
      (attainableBounds_convex hφ.neverBot mix hmix) (attainableBounds_closed hφ.lsc hcompact) hout
    have contradicts (e d : ℝ) (hw : (e, d) ∈ attainableBounds φ ζ)
        (hle : f (1, 0) * e + f (0, 1) * d ≤ f (1, 0) * A + f (0, 1) * B) : False := by
      have h := hcf (e, d) hw
      rw [eval_pair] at h hfc
      linarith
    by_cases ha : 0 < f (1, 0)
    · by_cases hb : 0 < f (0, 1)
      · obtain ⟨z, hz, h⟩ := scalarized_bound hφ.neverBot hgrowth hx hy ht ha hb
        exact contradicts _ _ ⟨z, (EReal.coe_toReal hz.ne (hφ.neverBot z)).ge, le_rfl⟩ h
      · let z := mix t x y
        have he : φ z ≤ (A : EReal) := (hmix x hx y hy t ht).1
        apply contradicts A (max B (dist ζ z ^ 2)) ⟨z, he, le_max_right _ _⟩
        exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (le_max_left _ _) (le_of_not_gt hb))
    · let e := max A (φ ζ).toReal
      have he : φ ζ ≤ (e : EReal) := (EReal.coe_toReal hζ.ne (hφ.neverBot ζ)).ge.trans
        (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
      apply contradicts e B ⟨ζ, he, by simpa using hB⟩
      exact add_le_add (mul_le_mul_of_nonpos_left (le_max_left _ _) (le_of_not_gt ha)) le_rfl
  obtain ⟨z, he, hd⟩ := hmem
  exact ⟨z, lt_of_le_of_lt he (EReal.coe_lt_top _), hd, he⟩

end CurvatureSign
