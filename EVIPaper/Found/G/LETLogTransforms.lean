module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! codex. The forward and backward logarithmic cost transforms of LMS23 (3.3)–(3.5).
Each candidate is evaluated on a strictly short pair, so the translated cost is real
even when the input potential takes an infinite value. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The backward logarithmic transform takes the supremum over the open cutoff ball. -/
noncomputable def logBackward (τ : ℝ) (g : X → EReal) (x : X) : EReal :=
  ⨆ y : X, ⨆ (_ : dist x y < Real.pi / 2),
    g y - ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)

/-- The forward logarithmic transform takes the infimum over the open cutoff ball. -/
noncomputable def logForward (τ : ℝ) (f : X → EReal) (y : X) : EReal :=
  ⨅ x : X, ⨅ (_ : dist x y < Real.pi / 2),
    f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)

theorem sub_cost_le_logBackward (τ : ℝ) (g : X → EReal) {x y : X} (hd : dist x y < Real.pi / 2) :
    g y - ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) ≤ logBackward τ g x :=
  le_iSup_of_le y (le_iSup_of_le hd le_rfl)

theorem logForward_le_add_cost (τ : ℝ) (f : X → EReal) {x y : X} (hd : dist x y < Real.pi / 2) :
    logForward τ f y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) :=
  iInf_le_of_le x (iInf_le_of_le hd le_rfl)

/-- The backward transform gives the least source potential satisfying the short-pair inequalities. -/
theorem logBackward_le_iff (τ : ℝ) (g f : X → EReal) :
    logBackward τ g ≤ f ↔ ∀ x y, dist x y < Real.pi / 2 →
      g y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) := by
  constructor
  · intro h x y hd
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp
      ((sub_cost_le_logBackward τ g hd).trans (h x))
  · intro h x
    exact iSup_le fun y ↦ iSup_le fun hd ↦ EReal.sub_le_of_le_add (h x y hd)

/-- The forward transform gives the greatest target potential satisfying the short-pair inequalities. -/
theorem le_logForward_iff (τ : ℝ) (g f : X → EReal) :
    g ≤ logForward τ f ↔ ∀ x y, dist x y < Real.pi / 2 →
      g y ≤ f x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) := by
  constructor
  · exact fun h x y hd ↦ (h y).trans (logForward_le_add_cost τ f hd)
  · exact fun h y ↦ le_iInf fun x ↦ le_iInf fun hd ↦ h x y hd

theorem logBackward_admissible (τ : ℝ) (g : X → EReal) (x y : X) (hd : dist x y < Real.pi / 2) :
    g y ≤ logBackward τ g x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) :=
  (logBackward_le_iff τ g _).mp le_rfl x y hd

/-- Backward and forward logarithmic transforms form an adjoint pair on all extended potentials. -/
theorem logTransforms_galoisConnection (τ : ℝ) :
    GaloisConnection (logBackward τ : (X → EReal) → X → EReal) (logForward τ) :=
  fun g f ↦ (logBackward_le_iff τ g f).trans (le_logForward_iff τ g f).symm

theorem logBackward_logForward_le (τ : ℝ) (f : X → EReal) :
    logBackward τ (logForward τ f) ≤ f := (logTransforms_galoisConnection τ).l_u_le f

theorem le_logForward_logBackward (τ : ℝ) (g : X → EReal) :
    g ≤ logForward τ (logBackward τ g) := (logTransforms_galoisConnection τ).le_u_l g

theorem logBackward_logForward_logBackward (τ : ℝ) (g : X → EReal) :
    logBackward τ (logForward τ (logBackward τ g)) = logBackward τ g :=
  (logTransforms_galoisConnection τ).l_u_l_eq_l g

theorem logForward_logBackward_logForward (τ : ℝ) (f : X → EReal) :
    logForward τ (logBackward τ (logForward τ f)) = logForward τ f :=
  (logTransforms_galoisConnection τ).u_l_u_eq_u f

private theorem neg_iSup_ereal {ι : Sort*} (v : ι → EReal) : -(⨆ i, v i) = ⨅ i, -(v i) :=
  EReal.negOrderIso.map_iSup v

/-- Reflection exchanges the two directions of the symmetric logarithmic cost. -/
theorem logForward_eq_neg_logBackward_neg (τ : ℝ) (f : X → EReal) :
    logForward τ f = -logBackward τ (-f) := by
  funext y
  simp only [logBackward, logForward, Pi.neg_apply, neg_iSup_ereal]
  congr 1
  funext x
  rw [dist_comm y x]
  congr 1
  funext _
  rw [EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))]
  rw [neg_neg]

private theorem continuousAt_short_cost (τ : ℝ) {x y : X} (hd : dist x y < Real.pi / 2) :
    ContinuousAt (fun z ↦ -Real.log (Real.cos (dist z y)) / τ) x := by
  have hc : 0 < Real.cos (dist x y) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [dist_nonneg (x := x) (y := y), Real.pi_pos], hd⟩
  have hdist : ContinuousAt (fun z : X ↦ dist z y) x := continuousAt_id.dist continuousAt_const
  exact ((Real.continuous_cos.continuousAt.comp hdist).log hc.ne').neg.div_const τ

/-- Local continuity of a fixed short candidate gives lower semicontinuity of the
supremum, including at the two possible infinite values. -/
theorem lowerSemicontinuous_logBackward (τ : ℝ) (g : X → EReal) :
    LowerSemicontinuous (logBackward τ g) := by
  intro x a ha
  simp only [logBackward, lt_iSup_iff] at ha
  obtain ⟨y, hd, hv⟩ := ha
  have hdist : ContinuousAt (fun z : X ↦ dist z y) x := continuousAt_id.dist continuousAt_const
  have hball : ∀ᶠ z in 𝓝 x, dist z y < Real.pi / 2 :=
    hdist.tendsto (Iio_mem_nhds hd)
  let c (z : X) := -Real.log (Real.cos (dist z y)) / τ
  have hreal : ContinuousAt (fun z : X ↦ -c z) x := (continuousAt_short_cost τ hd).neg
  have hpair : ContinuousAt (fun z : X ↦ (g y, ((-c z : ℝ) : EReal))) x :=
    continuousAt_const.prodMk (continuous_coe_real_ereal.continuousAt.comp hreal)
  have hcont : ContinuousAt (fun z : X ↦ g y - (c z : EReal)) x := by
    simpa only [Function.comp_def, sub_eq_add_neg, EReal.coe_neg] using
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp hpair
  filter_upwards [hball, hcont.tendsto (Ioi_mem_nhds hv)] with z hshort hz
  exact hz.trans_le (sub_cost_le_logBackward τ g hshort)

/-- The forward infimum is upper semicontinuous for arbitrary extended input data. -/
theorem upperSemicontinuous_logForward (τ : ℝ) (f : X → EReal) :
    UpperSemicontinuous (logForward τ f) := by
  rw [logForward_eq_neg_logBackward_neg]
  intro y a ha
  have h := (lowerSemicontinuous_logBackward τ (-f) y (-a)) (EReal.neg_lt_comm.mp ha)
  exact h.mono fun _ hz ↦ EReal.neg_lt_comm.mpr hz

theorem isOpen_logBackward_gt_bot (τ : ℝ) (g : X → EReal) :
    IsOpen {x | ⊥ < logBackward τ g x} := (lowerSemicontinuous_logBackward τ g).isOpen_preimage ⊥

theorem isOpen_logForward_lt_top (τ : ℝ) (f : X → EReal) :
    IsOpen {y | logForward τ f y < ⊤} := (upperSemicontinuous_logForward τ f).isOpen_preimage ⊤

private theorem bot_lt_sub_coe_iff (a : EReal) (c : ℝ) : ⊥ < a - (c : EReal) ↔ ⊥ < a := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => simp [← EReal.coe_sub]

private theorem add_coe_lt_top_iff (a : EReal) (c : ℝ) : a + (c : EReal) < ⊤ ↔ a < ⊤ := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => simp [← EReal.coe_add]

/-- The backward open domain consists exactly of points with a strictly short
neighbor at which the target value exceeds negative infinity. -/
theorem bot_lt_logBackward_iff (τ : ℝ) (g : X → EReal) (x : X) :
    ⊥ < logBackward τ g x ↔ ∃ y, dist x y < Real.pi / 2 ∧ ⊥ < g y := by
  simp only [logBackward, lt_iSup_iff, bot_lt_sub_coe_iff, exists_prop]

/-- The forward open domain consists exactly of points with a strictly short
neighbor at which the source value is below positive infinity. -/
theorem logForward_lt_top_iff (τ : ℝ) (f : X → EReal) (y : X) :
    logForward τ f y < ⊤ ↔ ∃ x, dist x y < Real.pi / 2 ∧ f x < ⊤ := by
  simp only [logForward, iInf_lt_iff, add_coe_lt_top_iff, exists_prop]

/-- Geometric domain formula for the backward transform, including an empty target domain. -/
theorem logBackward_domain_eq_thickening (τ : ℝ) (g : X → EReal) :
    {x | ⊥ < logBackward τ g x} = Metric.thickening (Real.pi / 2) {y | ⊥ < g y} := by
  ext x
  simp only [mem_ofPred_eq, bot_lt_logBackward_iff, Metric.mem_thickening_iff]
  exact exists_congr fun _ ↦ and_comm

/-- Geometric domain formula for the forward transform, including an empty source domain. -/
theorem logForward_domain_eq_thickening (τ : ℝ) (f : X → EReal) :
    {y | logForward τ f y < ⊤} = Metric.thickening (Real.pi / 2) {x | f x < ⊤} := by
  ext y
  simp only [mem_ofPred_eq, logForward_lt_top_iff, Metric.mem_thickening_iff]
  exact exists_congr fun x ↦ (and_comm.trans (and_congr_right fun _ ↦ by rw [dist_comm x y]))

/-- The same base point is an admissible candidate of zero cost for each transform. -/
theorem self_le_logBackward (τ : ℝ) (g : X → EReal) : g ≤ logBackward τ g := by
  intro x
  simpa only [dist_self, Real.cos_zero, Real.log_one, neg_zero, zero_div, EReal.coe_zero, sub_zero]
    using sub_cost_le_logBackward τ g (x := x) (y := x) (by rw [dist_self]; exact Real.pi_div_two_pos)

theorem logForward_le_self (τ : ℝ) (f : X → EReal) : logForward τ f ≤ f := by
  intro x
  simpa only [dist_self, Real.cos_zero, Real.log_one, neg_zero, zero_div, EReal.coe_zero, add_zero]
    using logForward_le_add_cost τ f (x := x) (y := x) (by rw [dist_self]; exact Real.pi_div_two_pos)

/-- The backward transform at positive scale takes values between the infimum and supremum
of the target potential as asserted in LMS23 Theorem 3.2(1). -/
theorem logBackward_extrema_bounds {τ : ℝ} (hτ : 0 < τ) (g : X → EReal) :
    (⨅ x, g x) ≤ (⨅ x, logBackward τ g x) ∧ (⨆ x, logBackward τ g x) ≤ ⨆ x, g x := by
  refine ⟨iInf_mono (self_le_logBackward τ g), iSup_le ?_⟩
  apply (logBackward_le_iff τ g (fun _ ↦ ⨆ z, g z)).mpr
  intro x y hd
  have hc : 0 < Real.cos (dist x y) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [dist_nonneg (x := x) (y := y), Real.pi_pos], hd⟩
  have hp : 0 ≤ -Real.log (Real.cos (dist x y)) / τ :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hc.le (Real.cos_le_one _))) hτ.le
  exact (le_iSup g y).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr hp))

theorem isOpen_logBackward_finiteInterior (τ : ℝ) (g : X → EReal) :
    IsOpen ({x | ⊥ < logBackward τ g x} ∩ interior {x | logBackward τ g x < ⊤}) :=
  (isOpen_logBackward_gt_bot τ g).inter isOpen_interior

end EVIPaper.LogEntropyTransport
