module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxKernel
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

/-! Lower semicontinuity and compact attainment for the generalized Hopf–Lax formula.
Author: codex. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology

/-- Below the cap, a strict lower bound on the kernel amounts to a strict lower bound
on the initial potential. The equivalence includes the value `a = ⊤`. -/
theorem lt_hopfLaxKernel_iff {t k b : ℝ} {a : EReal} (ht : 0 < t) (ha : a ≠ ⊥)
    (hd : 0 < 1 + 2 * t * a.toReal) (hb : b < 1 / (2 * t)) :
    (b : EReal) < hopfLaxKernel t k a ↔
      (((k ^ 2 / (1 - 2 * t * b) - 1) / (2 * t) : ℝ) : EReal) < a := by
  have hp : 0 < 2 * t := by positivity
  have hdb : 0 < 1 - 2 * t * b := by
    linarith only [(lt_div_iff₀ hp).mp hb]
  induction a using EReal.rec with
  | bot => exact (ha rfl).elim
  | top =>
    rw [hopfLaxKernel_top]
    exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ EReal.coe_lt_coe_iff.mpr hb⟩
  | coe v =>
    rw [EReal.toReal_coe] at hd
    rw [hopfLaxKernel_regular hd, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    calc
      b < 1 / (2 * t) * (1 - k ^ 2 / (1 + 2 * t * v))
          ↔ b * (2 * t) < 1 - k ^ 2 / (1 + 2 * t * v) := by
            rw [show 1 / (2 * t) * (1 - k ^ 2 / (1 + 2 * t * v)) =
              (1 - k ^ 2 / (1 + 2 * t * v)) / (2 * t) by ring, lt_div_iff₀ hp]
      _ ↔ k ^ 2 / (1 + 2 * t * v) < 1 - 2 * t * b := by
        constructor <;> intro h <;> linarith only [h]
      _ ↔ k ^ 2 < (1 - 2 * t * b) * (1 + 2 * t * v) := div_lt_iff₀ hd
      _ ↔ k ^ 2 / (1 - 2 * t * b) < 1 + 2 * t * v := by
        rw [div_lt_iff₀ hdb, mul_comm (1 + 2 * t * v)]
      _ ↔ (k ^ 2 / (1 - 2 * t * b) - 1) / (2 * t) < v := by
        rw [div_lt_iff₀ hp]
        constructor <;> intro h <;> linarith only [h]

/-- An admissible initial value is in the positive-denominator branch at every interior
time, with the `toReal` denominator also positive when the initial value is `⊤`. -/
theorem hopfLaxKernel_posDenom_of_subcritical {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a : EReal} (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) :
    a ≠ ⊥ ∧ 0 < 1 + 2 * t * a.toReal := by
  induction a using EReal.rec with
  | bot => simp at ha
  | top => simp
  | coe v =>
    have hv := EReal.coe_le_coe_iff.mp ha
    refine ⟨EReal.coe_ne_bot _, ?_⟩
    rw [EReal.toReal_coe]
    nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr hv)]

/-- A continuous angular factor and lower semicontinuous initial data give a lower
semicontinuous kernel wherever the denominators are positive. -/
theorem lowerSemicontinuous_hopfLaxKernel {Y : Type*} [TopologicalSpace Y]
    {t : ℝ} (ht : 0 < t) {k : Y → ℝ} (hk : Continuous k) {u : Y → EReal}
    (hu : LowerSemicontinuous u) (hden : ∀ y, u y ≠ ⊥ ∧ 0 < 1 + 2 * t * (u y).toReal) :
    LowerSemicontinuous (fun y ↦ hopfLaxKernel t (k y) (u y)) := by
  intro y a ha
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real ha
  have hbcap : b < 1 / (2 * t) :=
    EReal.coe_lt_coe_iff.mp (hb.trans_le (hopfLaxKernel_le_cap ht _ _))
  let threshold (z : Y) : ℝ := (k z ^ 2 / (1 - 2 * t * b) - 1) / (2 * t)
  have hthreshold (z : Y) : (b : EReal) < hopfLaxKernel t (k z) (u z) ↔
      (threshold z : EReal) < u z := lt_hopfLaxKernel_iff ht (hden z).1 (hden z).2 hbcap
  obtain ⟨m, hym, hmu⟩ := EReal.exists_between_coe_real ((hthreshold y).mp hb)
  have hcont : Continuous threshold := by dsimp [threshold]; fun_prop
  have hnear : ∀ᶠ z in 𝓝 y, (threshold z : EReal) < (m : EReal) :=
    (continuous_coe_real_ereal.comp hcont).continuousAt.tendsto (Iio_mem_nhds hym)
  filter_upwards [hnear, hu y (m : EReal) hmu] with z hz₁ hz₂
  exact hab.trans ((hthreshold z).mpr (hz₁.trans hz₂))

variable {X : Type*} [PseudoMetricSpace X]

/-- Lower semicontinuity in the trial point of the concrete forward formula. -/
theorem lowerSemicontinuous_hopfLaxCandidate {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu : LowerSemicontinuous u)
    (hu₀ : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    LowerSemicontinuous (fun y ↦ hopfLaxKernel t (hopfLaxCos (dist x y)) (u y)) := by
  apply lowerSemicontinuous_hopfLaxKernel ht _ hu
    (fun y ↦ hopfLaxKernel_posDenom_of_subcritical ht ht' (hu₀ y))
  unfold hopfLaxCos
  fun_prop

/-- The positive-time angular minimizers, with the singleton convention of (4.6) at time zero. -/
noncomputable def forwardHopfLaxArgmin (t : ℝ) (u : X → EReal) (x : X) : Set X :=
  if t = 0 then {x} else {y | hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) = forwardHopfLax t u x}

@[simp] theorem forwardHopfLaxArgmin_zero (u : X → EReal) (x : X) : forwardHopfLaxArgmin 0 u x = {x} := by
  simp [forwardHopfLaxArgmin]

theorem mem_forwardHopfLaxArgmin_of_pos {t : ℝ} (ht : 0 < t) {u : X → EReal} {x y : X} :
    y ∈ forwardHopfLaxArgmin t u x ↔
      hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) = forwardHopfLax t u x := by
  simp [forwardHopfLaxArgmin, ht.ne']

/-- When the forward value lies strictly below the cap and the denominators are
positive, all minimizers form a nonempty compact subset of the open cutoff ball. -/
theorem forwardHopfLaxArgmin_of_posDenom {t : ℝ} (ht : 0 < t) {u : X → EReal}
    (hu : LowerSemicontinuous u) (hden : ∀ y, u y ≠ ⊥ ∧ 0 < 1 + 2 * t * (u y).toReal)
    (x : X) (hcpt : IsCompact (Metric.closedBall x (Real.pi / 2)))
    (hgap : forwardHopfLax t u x < ((1 / (2 * t) : ℝ) : EReal)) :
    (forwardHopfLaxArgmin t u x).Nonempty ∧ IsCompact (forwardHopfLaxArgmin t u x) ∧
      forwardHopfLaxArgmin t u x ⊆ Metric.ball x (Real.pi / 2) := by
  let f (y : X) := hopfLaxKernel t (hopfLaxCos (dist x y)) (u y)
  have hf : LowerSemicontinuous f := by
    apply lowerSemicontinuous_hopfLaxKernel ht _ hu hden
    unfold hopfLaxCos
    fun_prop
  have hfar (y : X) (hy : y ∉ Metric.ball x (Real.pi / 2)) :
      f y = ((1 / (2 * t) : ℝ) : EReal) := by
    apply hopfLaxKernel_of_far _ (hden y).1 (hden y).2.le
    simpa only [Metric.mem_ball, not_lt, dist_comm y x] using hy
  obtain ⟨z, _, hz⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨x, Metric.mem_closedBall_self Real.pi_div_two_pos.le⟩ hcpt (hf.lowerSemicontinuousOn _)
  have hzle : f z ≤ forwardHopfLax t u x := by
    rw [forwardHopfLax_of_pos ht]
    apply le_iInf
    intro y
    change f z ≤ f y
    by_cases hy : y ∈ Metric.closedBall x (Real.pi / 2)
    · exact isMinOn_iff.mp hz y hy
    · rw [hfar y (fun h ↦ hy (Metric.ball_subset_closedBall h))]
      exact hopfLaxKernel_le_cap ht _ _
  have hsub : forwardHopfLaxArgmin t u x ⊆ Metric.ball x (Real.pi / 2) := by
    intro y hy
    by_contra h
    exact hgap.ne (((mem_forwardHopfLaxArgmin_of_pos ht).mp hy).symm.trans (hfar y h))
  have heq : forwardHopfLaxArgmin t u x = f ⁻¹' Iic (forwardHopfLax t u x) := by
    ext y
    rw [mem_forwardHopfLaxArgmin_of_pos ht]
    change (f y = _) ↔ f y ≤ _
    exact ⟨Eq.le, fun h ↦ le_antisymm h (forwardHopfLax_le_kernel ht u x y)⟩
  have hclosed : IsClosed (forwardHopfLaxArgmin t u x) := heq ▸ hf.isClosed_preimage _
  exact ⟨⟨z, (mem_forwardHopfLaxArgmin_of_pos ht).mpr (le_antisymm hzle (forwardHopfLax_le_kernel ht u x z))⟩,
    hcpt.of_isClosed_subset hclosed (hsub.trans Metric.ball_subset_closedBall), hsub⟩

/-- Compact attainment at interior times for all admissible initial data on a proper
pseudometric space, including Euclidean spaces. -/
theorem forwardHopfLaxArgmin_nonempty_isCompact_subset_ball [ProperSpace X] {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) {u : X → EReal} (hu : LowerSemicontinuous u)
    (hu₀ : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X)
    (hgap : forwardHopfLax t u x < ((1 / (2 * t) : ℝ) : EReal)) :
    (forwardHopfLaxArgmin t u x).Nonempty ∧ IsCompact (forwardHopfLaxArgmin t u x) ∧
      forwardHopfLaxArgmin t u x ⊆ Metric.ball x (Real.pi / 2) :=
  forwardHopfLaxArgmin_of_posDenom ht hu
    (fun y ↦ hopfLaxKernel_posDenom_of_subcritical ht ht' (hu₀ y)) x
    (isCompact_closedBall x _) hgap

end EVIPaper
