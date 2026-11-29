module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxJacobianTime
public import EVIPaper.Found.E.HopfLaxCharacteristicFlow
public import EVIPaper.Found.M.FullDensityJacobian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! codex. The characteristic Jacobian is positive between interior times and has a
nonnegative limit at each regular physical endpoint. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem dist_le_reverseBound_mul_characteristic {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x z : E} (hx : x ∈ hopfLaxContactSet s u v) (hz : z ∈ hopfLaxContactSet s u v) :
    dist z x ≤ (hopfLaxCharacteristicMapLipBound t (s - t) (min ((1 - s) / (1 - t)) (s / t)) : ℝ) *
      dist (hopfLaxCharacteristicMap s t u z) (hopfLaxCharacteristicMap s t u x) := by
  have h := (lipschitzOnWith_hopfLaxCharacteristicMap ht ht' hs hs' hu huv).dist_le_mul
    _ (hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hz)
    _ (hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hx)
  simpa only [(hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv hz).1,
    (hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv hx).1] using h

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- In each direction the relative derivative of the interior characteristic satisfies
the same lower distance bound as the map itself. -/
theorem norm_le_mul_hopfLaxCharacteristicDifferential {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) (w : E) :
    ‖w‖ ≤ (hopfLaxCharacteristicMapLipBound t (s - t) (min ((1 - s) / (1 - t)) (s / t)) : ℝ) *
      ‖hopfLaxCharacteristicDifferential s t u v x w‖ := by
  have hd := hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne'
  exact hx.1.2.norm_le_mul_fderivWithin hd
    (fun _ hz ↦ dist_le_reverseBound_mul_characteristic hs hs' ht ht' hu huv hx.1.1 hz) w

/-- The interior spatial derivative is an invertible continuous linear map. Density at
the source and the Lipschitz inverse suffice, without differentiating at the image. -/
theorem exists_equiv_hopfLaxCharacteristicDifferential {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = hopfLaxCharacteristicDifferential s t u v x := by
  have hd := hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne'
  exact hx.1.2.exists_continuousLinearEquiv_of_dist_le hd
    (fun _ hz ↦ dist_le_reverseBound_mul_characteristic hs hs' ht ht' hu huv hx.1.1 hz)

/-- The characteristic preserves orientation between any two interior times. -/
theorem hopfLaxCharacteristicJacobian_pos {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    0 < hopfLaxCharacteristicJacobian s t u v x := by
  let δ := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
  have hn (r : ℝ) (hr : r ∈ Ioo 0 1) : δ r ≠ 0 := by
    obtain ⟨e, he⟩ := exists_equiv_hopfLaxCharacteristicDifferential hs hs' hr.1 hr.2 hu huv hx
    change (hopfLaxCharacteristicDifferential s r u v x).det ≠ 0
    rw [← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  have hc : ContinuousOn δ (Ioo 0 1) :=
    (contDiffOn_hopfLaxCharacteristicDifferential hs hs' hu huv hx).2.continuousOn
  have hstart : δ s = 1 := hopfLaxCharacteristicJacobian_self hx.1
  by_contra! h
  obtain ⟨r, hr, hzero⟩ := isPreconnected_Ioo.intermediate_value
    (show t ∈ Ioo 0 1 from ⟨ht, ht'⟩) (show s ∈ Ioo 0 1 from ⟨hs, hs'⟩) hc
    (show (0 : ℝ) ∈ Icc (δ t) (δ s) from ⟨h, by rw [hstart]; norm_num⟩)
  exact hn r hr hzero

/-- At every physical target with positive factor, the Jacobian is the limit of the
interior Jacobians and is nonnegative. This includes either regular endpoint. -/
theorem hopfLaxCharacteristicJacobian_limit_nonneg {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0) :
    Tendsto (fun r ↦ hopfLaxCharacteristicJacobian s r u v x) (𝓝[Ioo 0 1] t)
      (𝓝 (hopfLaxCharacteristicJacobian s t u v x)) ∧ 0 ≤ hopfLaxCharacteristicJacobian s t u v x := by
  have hlim := (contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx hF).2.continuousAt
    |>.continuousWithinAt (s := Ioo 0 1)
  refine ⟨hlim, ?_⟩
  have : (𝓝[Ioo 0 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo zero_ne_one])
  apply isClosed_Ici.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioo 0 1) (a := t)] with r hr
  exact (hopfLaxCharacteristicJacobian_pos hs hs' hr.1 hr.2 hu huv hx).le

omit [MeasurableSpace E] [BorelSpace E] in
private theorem charFactor_ne_zero_of_regular {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (hl : LowerSemicontinuous u) (hr : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v)
    (hplus : t = 0 → x ∉ hopfLaxCreationSet v) (hminus : t = 1 → x ∉ hopfLaxAnnihilationSet u) :
    hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0 := by
  intro hz
  rcases (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hl hr huv hx).mp hz with h | h
  · exact hplus h.1 h.2
  · exact hminus h.1 h.2

/-- Under the endpoint semicontinuity hypotheses, (4.59a), time smoothness and a
nonnegative Jacobian extend to time zero off the creation set and time one off the
annihilation set. -/
theorem hopfLaxCharacteristicDifferential_regular_target {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (hl : LowerSemicontinuous u) (hr : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hplus : t = 0 → x ∉ hopfLaxCreationSet v) (hminus : t = 1 → x ∉ hopfLaxAnnihilationSet u) :
    HasFDerivWithinAt (hopfLaxCharacteristicMap s t u)
      (hopfLaxJacobianOperator (t - s) (forwardHopfLax s u x).toReal (hopfLaxContactGradient s u x)
        (hopfLaxContactDifferential s u v x)) (hopfLaxContactSet s u v) x ∧
      ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicDifferential s r u v x) t ∧
      ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicJacobian s r u v x) t ∧
      0 ≤ hopfLaxCharacteristicJacobian s t u v x := by
  have hF := charFactor_ne_zero_of_regular hs hs' ht hu hl hr huv hx.1.1 hplus hminus
  have htime := contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx hF
  exact ⟨hasFDerivWithinAt_hopfLaxCharacteristicMap hs hs' hu huv hx hF, htime.1, htime.2,
    (hopfLaxCharacteristicJacobian_limit_nonneg hs hs' ht hu huv hx hF).2⟩

end EVIPaper
