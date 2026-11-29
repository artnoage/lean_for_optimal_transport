module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxFlowOptimality
public import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Tactic

/-! codex. Forward/backward comparison and the interior contact set of LMS23 Theorem 4.3(1).
The comparison at the critical time follows from symmetry of the finite action on the
physical cone, including when an endpoint potential takes an infinite value. -/

@[expose] public section

namespace EVIPaper

open Set

variable {X : Type*}

private theorem metricHopfLax_reflect_order [MetricSpace X] {τ : ℝ} {f g : X → EReal}
    (h : g ≤ metricHopfLax τ f) (p : X) : -metricHopfLax τ (-g) p ≤ f p := by
  apply EReal.neg_le.mpr
  apply le_iInf
  intro q
  change -f p ≤ -(g q) + (metricHopfLaxAction τ p q : EReal)
  have hc := (h q).trans (metricHopfLax_le_candidate τ f q p)
  have hn := EReal.neg_le_neg_iff.mpr (EReal.sub_le_of_le_add hc)
  rw [EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))] at hn
  simpa only [metricHopfLaxAction, dist_comm q p] using hn

/-- The reverse comparison for one positive time step. The terminal cap follows from the
hypothesis on `v`; both potentials may take extended values. -/
theorem backwardHopfLax_le_of_le_forwardHopfLax [MetricSpace X] {τ : ℝ} (hτ : 0 < τ)
    {u v : X → EReal} (hu : ∀ y, ((-1 / (2 * τ) : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax τ u) : backwardHopfLax τ v ≤ u := by
  intro x
  have hlift : conePotentialLift v ≤ metricHopfLax τ (conePotentialLift u) := by
    rw [← conePotentialLift_forwardHopfLax hτ u hu x]
    intro p
    obtain ⟨⟨y, r⟩, rfl⟩ := coneCoordinates_project_surjective x p
    rw [conePotentialLift_project, conePotentialLift_project]
    exact mul_le_mul_of_nonneg_right (huv y) (EReal.coe_nonneg.mpr (sq_nonneg _))
  have hneg : conePotentialLift (-v) = -(conePotentialLift v) := by
    funext p
    obtain ⟨⟨y, r⟩, rfl⟩ := coneCoordinates_project_surjective x p
    simp only [Pi.neg_apply, conePotentialLift_project, EReal.neg_mul]
  rw [backwardHopfLax, forwardHopfLax_eq_metricHopfLax hτ, hneg]
  simpa only [conePotentialLift_project, NNReal.coe_one, one_pow, EReal.coe_one, mul_one]
    using metricHopfLax_reflect_order hlift (ConeCoordinates.project (x, 1))

/-- For admissible extended endpoints the reflected evolution and the forward evolution
satisfy the two directions of the order comparison. -/
theorem backwardHopfLax_le_iff_le_forwardHopfLax [MetricSpace X] {τ : ℝ} (hτ : 0 < τ)
    {u v : X → EReal} (hu : ∀ y, ((-1 / (2 * τ) : ℝ) : EReal) ≤ u y)
    (hv : ∀ y, v y ≤ ((1 / (2 * τ) : ℝ) : EReal)) :
    backwardHopfLax τ v ≤ u ↔ v ≤ forwardHopfLax τ u := by
  refine ⟨?_, backwardHopfLax_le_of_le_forwardHopfLax hτ hu⟩
  intro h x
  have hneg : -u ≤ forwardHopfLax τ (-v) := fun y ↦ EReal.neg_le.mp (h y)
  have hv' (y : X) : ((-1 / (2 * τ) : ℝ) : EReal) ≤ (-v) y := by
    simpa only [Pi.neg_apply, neg_div, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hv y)
  have hr := backwardHopfLax_le_of_le_forwardHopfLax hτ hv' hneg x
  simpa only [backwardHopfLax, neg_neg, Pi.neg_apply, EReal.neg_le_neg_iff] using hr

/-- The Hopf–Lax comparison in physical time, including the critical initial time and the
terminal time. It holds on every real normed space. -/
theorem backwardHopfLax_le_forwardHopfLax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) (x : E) :
    backwardHopfLax (1 - t) v x ≤ forwardHopfLax t u x := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [forwardHopfLax_between ht.1 hlt le_rfl u hu] at huv
    exact backwardHopfLax_le_of_le_forwardHopfLax (sub_pos.mpr hlt)
      (forwardHopfLax_floor_le ht.1 hlt hu) huv x
  · simpa only [sub_self, backwardHopfLax_zero] using huv x

/-- The actual equality set of the two extended-valued evolutions. -/
def hopfLaxContactSet [PseudoMetricSpace X] (t : ℝ) (u v : X → EReal) : Set X :=
  {x | backwardHopfLax (1 - t) v x = forwardHopfLax t u x}

@[simp] theorem mem_hopfLaxContactSet [PseudoMetricSpace X] {t : ℝ} {u v : X → EReal} {x : X} :
    x ∈ hopfLaxContactSet t u v ↔ backwardHopfLax (1 - t) v x = forwardHopfLax t u x := Iff.rfl

/-- Interior contact can equally be tested on the real-valued spatial profiles. -/
theorem mem_hopfLaxContactSet_iff_toReal [PseudoMetricSpace X] {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) {u v : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    x ∈ hopfLaxContactSet t u v ↔
      (backwardHopfLax (1 - t) v x).toReal = (forwardHopfLax t u x).toReal := by
  obtain ⟨hb₁, hb₂⟩ := backwardHopfLax_ne_top_and_ne_bot ht ht' hv x
  obtain ⟨hf₁, hf₂⟩ := forwardHopfLax_ne_top_and_ne_bot ht ht' hu x
  exact (EReal.toReal_eq_toReal hb₁ hb₂ hf₁ hf₂).symm

/-- The contact set is closed at every interior time. Both spatial profiles are continuous. -/
theorem isClosed_hopfLaxContactSet [PseudoMetricSpace X] {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u v : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) : IsClosed (hopfLaxContactSet t u v) := by
  have hb := continuous_forwardHopfLax_subcritical (sub_pos.mpr ht') (by linarith)
    (neg_terminal_ge_half hv)
  exact isClosed_eq hb.neg (continuous_forwardHopfLax_subcritical ht ht' hu)

end EVIPaper
