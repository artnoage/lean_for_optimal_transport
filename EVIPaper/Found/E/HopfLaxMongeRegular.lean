module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import EVIPaper.Found.E.LETMongeOptimality
public import EVIPaper.Found.R.HopfLaxMongeLog
import Mathlib.Tactic

/-!
# The logarithmic Monge coordinates along a Hopf–Lax characteristic

codex. For a later target time in LMS23, Theorem 5.2, the real backward profile
determines the source logarithm in (5.3). Its regular set consists of contact points
with positive source factor. The logarithmic Monge coordinates agree with the
characteristic on the whole contact set, including static annihilation points.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set Filter
open scoped Topology

/-- The regular domain for the logarithmic source of the step from `s` to `t`. -/
def stepMongeDomain {X : Type*} [PseudoMetricSpace X] (s t : ℝ) (u v : X → EReal) : Set X :=
  hopfLaxContactSet s u v ∩ {x | 0 < 1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal}

/-- The logarithm's finite contact domain is Borel, including for a target at time one. -/
theorem measurableSet_stepMongeDomain {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (t : ℝ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : X → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) :
    MeasurableSet (stepMongeDomain s t u v) := by
  have hb := (lipschitzWith_backwardHopfLax (a := -1 / 2) (sub_pos.mpr hs')
    (by linarith) (fun y ↦ by simpa only [neg_div, EReal.coe_neg, neg_neg] using hv y)).continuous
  exact (isClosed_hopfLaxContactSet hs hs' hu hv).measurableSet.inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul hb))).measurableSet

/-- For an interior target time every source contact belongs to the regular domain. -/
theorem stepMongeDomain_eq_contactSet_of_interior {X : Type*} [PseudoMetricSpace X] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) {u v : X → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    stepMongeDomain s t u v = hopfLaxContactSet s u v := by
  apply Subset.antisymm inter_subset_left
  intro x hx
  refine ⟨hx, ?_⟩
  change 0 < 1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal
  rw [mem_hopfLaxContactSet.mp hx]
  exact hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x

private theorem hasDerivAt_logAffine {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < 1 + 2 * τ * a) :
    HasDerivAt (fun z : ℝ ↦ Real.log (1 + 2 * τ * z) / (2 * τ)) (1 + 2 * τ * a)⁻¹ a := by
  have h : HasDerivAt (fun z : ℝ ↦ 1 + 2 * τ * z) (2 * τ) a := by
    simpa using (((hasDerivAt_id a).const_mul (2 * τ)).const_add 1)
  convert (h.log ha.ne').div_const (2 * τ) using 1
  field_simp

private theorem eventually_pos_sourceFactor {X : Type*} [TopologicalSpace X] {b : X → ℝ}
    {τ : ℝ} {x : X} (hb : ContinuousAt b x) (hx : 0 < 1 + 2 * τ * b x) :
    ∀ᶠ z in 𝓝 x, 0 < 1 + 2 * τ * b z := by
  have hc : ContinuousAt (fun z ↦ 1 + 2 * τ * b z) x :=
    continuousAt_const.add (continuousAt_const.mul hb)
  exact hc (Ioi_mem_nhds hx)

section RegularPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ : ℝ} {b : E → ℝ} {p x : E}

/-- At positive source factor the logarithm is locally finite. Its spatial gradient equals
the gradient of the additive potential divided by that factor. -/
theorem stepSourceLog_regularAt (hτ : 0 < τ) (hb : HasGradientAt b p x)
    (hx : 0 < 1 + 2 * τ * b x) :
    (∀ᶠ z in 𝓝 x, stepSourceLog τ (b z) ≠ ⊤ ∧ stepSourceLog τ (b z) ≠ ⊥) ∧
      HasGradientAt (fun z ↦ (stepSourceLog τ (b z)).toReal) ((1 + 2 * τ * b x)⁻¹ • p) x := by
  have hpos := eventually_pos_sourceFactor hb.hasFDerivAt.continuousAt hx
  constructor
  · filter_upwards [hpos] with z hz
    simp [stepSourceLog, hz]
  · have hd : HasGradientAt (fun z ↦ Real.log (1 + 2 * τ * b z) / (2 * τ))
        ((1 + 2 * τ * b x)⁻¹ • p) x := by
      simp only [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hasDerivAt_logAffine hτ hx).comp_hasFDerivAt x hb.hasFDerivAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hpos] with z hz
    simp [stepSourceLog, hz]

private theorem logMonge_coordinates_stepSourceLog (hτ : 0 < τ) {D : Set E} (hxD : x ∈ D)
    (hb : HasGradientAt b p x) (hx : 0 < 1 + 2 * τ * b x) :
    logMongeTarget τ (fun z ↦ stepSourceLog τ (b z)) D x = hopfLaxCharTarget τ (b x) p x ∧
      (logMongeGrowth τ (fun z ↦ stepSourceLog τ (b z)) D x : ℝ) = hopfLaxCharGrowth τ (b x) p := by
  obtain ⟨hfin, hd⟩ := stepSourceLog_regularAt hτ hb hx
  have hξ : (fun z ↦ (dualSourcePotential τ (stepSourceLog τ (b z))).toReal) =ᶠ[𝓝 x] b := by
    filter_upwards [eventually_pos_sourceFactor hb.hasFDerivAt.continuousAt hx] with z hz
    simp only [dualSourcePotential_stepSourceLog hτ hz.le, EReal.toReal_coe]
  obtain ⟨hT, hq⟩ := logMonge_coordinates_dualSourcePotential (f := fun z ↦ stepSourceLog τ (b z))
    hτ hxD hfin hd.hasFDerivAt.differentiableAt
  dsimp only at hT hq
  have hxξ : (dualSourcePotential τ (stepSourceLog τ (b x))).toReal = b x := hξ.self_of_nhds
  rw [hxξ, (hb.congr_of_eventuallyEq hξ).gradient] at hT hq
  refine ⟨hT, (sq_eq_sq₀ (NNReal.coe_nonneg _) (hopfLaxCharGrowth_nonneg _ _ _)).mp ?_⟩
  simpa only [hopfLaxCharGrowth_sq, hopfLaxCharFactor] using hq

end RegularPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s t : ℝ} {u v : E → EReal}

/-- At the terminal time the regular domain omits precisely the static annihilation sites. -/
theorem stepMongeDomain_one_eq_diff_annihilationSet (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) :
    stepMongeDomain s 1 u v = hopfLaxContactSet s u v \ hopfLaxAnnihilationSet u := by
  ext x
  simp only [stepMongeDomain, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_hopfLaxContactSet.mp hx]
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hzero := hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx
  change 0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal ↔ _
  rw [(hopfLaxCharFactor_forward_nonneg hs hs' ht hu x).lt_iff_ne']
  simpa only [one_ne_zero, false_and, true_and, false_or] using hzero.not

private theorem step_backward_gradient (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    HasGradientAt (fun z ↦ (backwardHopfLax (1 - s) v z).toReal) (hopfLaxContactGradient s u x) x :=
  (hopfLaxContactGradient_spec hs hs' (a := ((-1 / 2 : ℝ) : EReal)) le_rfl
    (b := ((-1 / 2 : ℝ) : EReal)) le_rfl hu (fun y ↦ (huv y).trans (by
      simpa only [neg_div, EReal.coe_neg, neg_neg, mul_one] using
        forwardHopfLax_le_cap zero_lt_one u y)) huv hx).2.2.1

/-- The later-step logarithmic potential satisfies the differentiability hypothesis of
the LET Monge theorem on its Borel regular domain. -/
theorem logMongeRegularOn_stepSourceLog (hs : 0 < s) (hs' : s < 1) (hst : s < t)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    LogMongeRegularOn (fun z ↦ stepSourceLog (t - s) (backwardHopfLax (1 - s) v z).toReal)
      (stepMongeDomain s t u v) := by
  intro x hx
  obtain ⟨hfin, hd⟩ := stepSourceLog_regularAt (sub_pos.mpr hst)
    (step_backward_gradient hs hs' hu huv hx.1) hx.2
  exact ⟨hfin, hd.hasFDerivAt.differentiableAt⟩

/-- On every contact point, the logarithmic Monge pair equals the prescribed characteristic.
At zero source factor both spatial maps fix the point and both radii vanish. -/
theorem logMonge_eq_characteristic_later (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    let f := fun z ↦ stepSourceLog (t - s) (backwardHopfLax (1 - s) v z).toReal
    let D := stepMongeDomain s t u v
    logMongeTarget (t - s) f D x = hopfLaxCharacteristicMap s t u x ∧
      (logMongeGrowth (t - s) f D x : ℝ) = hopfLaxCharacteristicGrowth s t u x := by
  dsimp only
  have hs' := hst.trans_le ht
  have htI : t ∈ Icc 0 1 := ⟨(hs.trans hst).le, ht⟩
  by_cases hD : x ∈ stepMongeDomain s t u v
  · have h := logMonge_coordinates_stepSourceLog (sub_pos.mpr hst) hD
      (step_backward_gradient hs hs' hu huv hx) hD.2
    simpa only [hopfLaxCharacteristicMap, hopfLaxCharacteristicGrowth,
      ← mem_hopfLaxContactSet.mp hx] using h
  · have hzero : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hopfLaxCharFactor_forward_nonneg hs hs' htI hu x)
      intro hp
      apply hD ⟨hx, ?_⟩
      change 0 < 1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal
      rwa [mem_hopfLaxContactSet.mp hx]
    have hg := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' htI hu hls hus huv hx hzero
    obtain ⟨hT, hq⟩ := hopfLaxCharacteristic_of_zero_gradient hs hs' htI hu hg
    simp only [logMongeTarget_of_notMem hD, logMongeGrowth_of_notMem hD, NNReal.coe_zero, hT, hq, hzero,
      and_self]

end EVIPaper.LogEntropyTransport
