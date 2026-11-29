module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxStaticContact
public import EVIPaper.Found.G.ContactGradientBounds
public import EVIPaper.Found.G.HopfLaxExtendedRegularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! codex. The corrected common gradient and static critical points of LMS23 Theorem 4.3(2)–(3).
The common gradient has Lipschitz constant at most the larger of the two curvature bounds. -/

@[expose] public section

namespace EVIPaper

open Set

private theorem terminal_half_of_bound {E : Type*} {b : EReal} (hb : ((-1 / 2 : ℝ) : EReal) ≤ b)
    {v : E → EReal} (hv : ∀ y, v y ≤ -b) (y : E) : v y ≤ ((1 / 2 : ℝ) : EReal) := by
  exact (hv y).trans (by
    simpa only [neg_div, EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hb)

private theorem terminal_bound_of_admissible {X : Type*} [PseudoMetricSpace X] {u v : X → EReal}
    (huv : v ≤ forwardHopfLax 1 u) (y : X) : v y ≤ -((-1 / 2 : ℝ) : EReal) :=
  (huv y).trans (by simpa only [neg_div, EReal.coe_neg, neg_neg, mul_one] using
    forwardHopfLax_le_cap zero_lt_one u y)

private theorem contact_profile_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (huv : v ≤ forwardHopfLax 1 u) (x : E) :
    (backwardHopfLax (1 - t) v x).toReal ≤ (forwardHopfLax t u x).toReal :=
  EReal.toReal_le_toReal (backwardHopfLax_le_forwardHopfLax ⟨ht.le, ht'.le⟩ hu huv x)
    (backwardHopfLax_ne_top_and_ne_bot ht ht' hv x).2
    (forwardHopfLax_ne_top_and_ne_bot ht ht' hu x).1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial gradient of the forward profile. On the interior contact set it is also
the spatial gradient of the backward profile. -/
noncomputable def hopfLaxContactGradient [CompleteSpace E] (t : ℝ) (u : E → EReal) : E → E :=
  gradient (fun y ↦ (forwardHopfLax t u y).toReal)

variable [FiniteDimensional ℝ E]

/-- The slope satisfying the corrected sandwich (4.40) exists, is unique, and is the
Fréchet gradient of both actual Hopf–Lax profiles at each interior contact point. -/
theorem hopfLaxContactGradient_spec {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b : EReal} (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) (hb : ((-1 / 2 : ℝ) : EReal) ≤ b)
    {u v : E → EReal} (hu : ∀ y, a ≤ u y) (hv : ∀ y, v y ≤ -b)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxContactSet t u v) :
    let F := fun y ↦ (forwardHopfLax t u y).toReal
    let G := fun y ↦ (backwardHopfLax (1 - t) v y).toReal
    let S := ContactSandwichAt F G (hopfLaxExtendedLambda t a) (hopfLaxExtendedLambda (1 - t) b) x
    let g := hopfLaxContactGradient t u x
    S g ∧ HasGradientAt F g x ∧ HasGradientAt G g x ∧ ∀ p, S p → p = g := by
  dsimp only
  have hA := hopfLaxExtendedLambda_nonneg ht ht' ha
  have hB := hopfLaxExtendedLambda_nonneg (sub_pos.mpr ht') (sub_lt_self 1 ht) hb
  have hord := contact_profile_order ht ht' (fun y ↦ ha.trans (hu y)) (terminal_half_of_bound hb hv) huv
  have heq := congrArg EReal.toReal (mem_hopfLaxContactSet.mp hx)
  obtain ⟨p, hp, huniq⟩ := existsUnique_contactSandwichAt hA hB
    (forwardHopfLax_extended_regularity ht ht' ha hu).2
    (backwardHopfLax_extended_regularity ht ht' hb hv).2 hord heq
  obtain ⟨hF, hG⟩ := hp.hasGradientAt hA hB hord heq
  rw [show hopfLaxContactGradient t u x = p from hF.gradient]
  exact ⟨hp, hF, hG, huniq⟩

/-- On the whole interior contact set, the larger curvature bound is a Lipschitz constant
for the common gradient. Its norm is bounded by half the smaller curvature bound. -/
theorem hopfLaxContactGradient_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {a b : EReal} (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) (hb : ((-1 / 2 : ℝ) : EReal) ≤ b)
    {u v : E → EReal} (hu : ∀ y, a ≤ u y) (hv : ∀ y, v y ≤ -b)
    (huv : v ≤ forwardHopfLax 1 u) :
    let A := hopfLaxExtendedLambda t a
    let B := hopfLaxExtendedLambda (1 - t) b
    LipschitzOnWith (Real.toNNReal (max A B)) (hopfLaxContactGradient t u) (hopfLaxContactSet t u v) ∧
      ∀ x ∈ hopfLaxContactSet t u v, ‖hopfLaxContactGradient t u x‖ ≤ min (A / 2) (B / 2) := by
  dsimp only
  have hA := hopfLaxExtendedLambda_nonneg ht ht' ha
  have hB := hopfLaxExtendedLambda_nonneg (sub_pos.mpr ht') (sub_lt_self 1 ht) hb
  have hspec := fun x (hx : x ∈ hopfLaxContactSet t u v) ↦
    hopfLaxContactGradient_spec ht ht' ha hb hu hv huv hx
  constructor
  · exact lipschitzOnWith_contact_gradient_max hA
      (contact_profile_order ht ht' (fun y ↦ ha.trans (hu y)) (terminal_half_of_bound hb hv) huv)
      (fun _ hx ↦ (congrArg EReal.toReal (mem_hopfLaxContactSet.mp hx)).symm)
      (fun x hx ↦ (hspec x hx).1)
  · intro x hx
    have h := norm_common_gradient_le_min (forwardHopfLax_extended_regularity ht ht' ha hu).1
      (backwardHopfLax_extended_regularity ht ht' hb hv).1 (hspec x hx).2.1 (hspec x hx).2.2.1
    simpa only [Real.coe_toNNReal _ (div_nonneg hA zero_le_two),
      Real.coe_toNNReal _ (div_nonneg hB zero_le_two)] using h

/-- In particular the common gradient has time-only Lipschitz bound `1/(t(1-t))`. -/
theorem lipschitzOnWith_hopfLaxContactGradient {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) :
    LipschitzOnWith (Real.toNNReal (1 / (t * (1 - t)))) (hopfLaxContactGradient t u)
      (hopfLaxContactSet t u v) := by
  let a : EReal := ((-1 / 2 : ℝ) : EReal)
  apply (hopfLaxContactGradient_bounds ht ht' (a := a) (b := a) le_rfl le_rfl
    hu (terminal_bound_of_admissible huv) huv).1.weaken
  apply Real.toNNReal_mono
  refine max_le (hopfLaxExtendedLambda_le_time_bound ht ht' le_rfl) ?_
  simpa only [sub_sub_cancel, mul_comm (1 - t) t] using
    hopfLaxExtendedLambda_le_time_bound (a := a) (sub_pos.mpr ht') (sub_lt_self 1 ht) le_rfl

/-- The time-only pointwise norm estimate for the common gradient at any interior contact. -/
theorem norm_hopfLaxContactGradient_le_time_bound {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet t u v) :
    ‖hopfLaxContactGradient t u x‖ ≤ 1 / (2 * t * (1 - t)) := by
  let a : EReal := ((-1 / 2 : ℝ) : EReal)
  have h := (hopfLaxContactGradient_bounds ht ht' (a := a) (b := a) le_rfl le_rfl
    hu (terminal_bound_of_admissible huv) huv).2 x hx
  calc
    _ ≤ hopfLaxExtendedLambda t a / 2 := h.trans (min_le_left _ _)
    _ ≤ (1 / (t * (1 - t))) / 2 :=
      div_le_div_of_nonneg_right (hopfLaxExtendedLambda_le_time_bound ht ht' le_rfl) zero_le_two
    _ = _ := by rw [div_div, mul_comm (t * (1 - t)) 2, ← mul_assoc]

/-- The static annihilation and creation sets lie in the zero set of the common gradient
at every interior time. The forward profile attains its global minimum or maximum there. -/
theorem hopfLaxContactGradient_eq_zero_on_static {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hv : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxAnnihilationSet u ∪ hopfLaxCreationSet v) :
    hopfLaxContactGradient t u x = 0 := by
  have hfin := forwardHopfLax_ne_top_and_ne_bot ht ht' hu
  have hbounds := forwardHopfLax_real_bounds ht ht' hu
  suffices h : fderiv ℝ (fun z ↦ (forwardHopfLax t u z).toReal) x = 0 by
    rw [hopfLaxContactGradient, gradient, h, map_zero]
  rcases hx with hminus | hplus
  · have hxval := forwardHopfLax_of_mem_annihilationSet hu hminus ht.le ht'
    apply IsLocalMin.fderiv_eq_zero
    apply Filter.Eventually.of_forall
    intro y
    change (forwardHopfLax t u x).toReal ≤ (forwardHopfLax t u y).toReal
    rw [hxval]
    exact EReal.toReal_le_toReal (hbounds y).1 (EReal.coe_ne_bot _) (hfin y).1
  · have hxcap := ((hopfLaxCreationSet_eq_contact_ceiling ht ht' hv hu huv).le hplus)
    have hxval := (mem_hopfLaxContactSet.mp hxcap.1).symm.trans hxcap.2
    apply IsLocalMax.fderiv_eq_zero
    apply Filter.Eventually.of_forall
    intro y
    change (forwardHopfLax t u y).toReal ≤ (forwardHopfLax t u x).toReal
    rw [hxval]
    exact EReal.toReal_le_toReal (hbounds y).2 (hfin y).2 (EReal.coe_ne_top _)

end EVIPaper
