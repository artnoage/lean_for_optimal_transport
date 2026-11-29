module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactOrder
public import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Tactic

/-! codex. The time-independent annihilation and creation sets in LMS23 (4.41)–(4.42). -/

@[expose] public section

namespace EVIPaper

open Set

/-- Initial points where the admissible lower bound is attained. -/
def hopfLaxAnnihilationSet {X : Type*} (u : X → EReal) : Set X :=
  {x | u x = ((-1 / 2 : ℝ) : EReal)}

/-- Terminal points where the admissible upper bound is attained. -/
def hopfLaxCreationSet {X : Type*} (v : X → EReal) : Set X :=
  {x | v x = ((1 / 2 : ℝ) : EReal)}

theorem isClosed_hopfLaxAnnihilationSet {X : Type*} [TopologicalSpace X] {u : X → EReal}
    (hsc : LowerSemicontinuous u) (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) :
    IsClosed (hopfLaxAnnihilationSet u) := by
  have h : hopfLaxAnnihilationSet u = u ⁻¹' Iic ((-1 / 2 : ℝ) : EReal) :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.le, fun hx ↦ le_antisymm hx (hu x)⟩
  rw [h]
  exact hsc.isClosed_preimage _

theorem isClosed_hopfLaxCreationSet {X : Type*} [TopologicalSpace X] {v : X → EReal}
    (hsc : UpperSemicontinuous v) (hv : ∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) :
    IsClosed (hopfLaxCreationSet v) := by
  have h : hopfLaxCreationSet v = v ⁻¹' Ici ((1 / 2 : ℝ) : EReal) :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.ge, fun hx ↦ le_antisymm (hv x) hx⟩
  rw [h]
  exact hsc.isClosed_preimage _

/-- At a static annihilation point the forward profile equals the floor up to time one. -/
theorem forwardHopfLax_of_mem_annihilationSet {X : Type*} [PseudoMetricSpace X] {u : X → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) {x : X} (hx : x ∈ hopfLaxAnnihilationSet u)
    {t : ℝ} (ht : 0 ≤ t) (h₁ : t < 1) :
    forwardHopfLax t u x = ((-1 / (2 * (1 - t)) : ℝ) : EReal) := by
  obtain rfl | ht := ht.eq_or_lt
  · simpa only [sub_zero, mul_one, forwardHopfLax_zero] using (show u x = _ from hx)
  refine le_antisymm ?_ ((forwardHopfLax_real_bounds ht h₁ hu x).1)
  have h := forwardHopfLax_le_kernel ht u x x
  rwa [dist_self, hopfLaxCos_zero, show u x = _ from hx, hopfLaxKernel_floor ht h₁] at h

/-- At time one the forward profile takes value `−∞` at every static annihilation point. -/
theorem forwardHopfLax_one_of_mem_annihilationSet {X : Type*} [PseudoMetricSpace X]
    {u : X → EReal} {x : X}
    (hx : x ∈ hopfLaxAnnihilationSet u) : forwardHopfLax 1 u x = ⊥ := by
  apply le_bot_iff.mp
  have h := forwardHopfLax_le_kernel zero_lt_one u x x
  rwa [dist_self, hopfLaxCos_zero, show u x = _ from hx,
    hopfLaxKernel_critical_pos (by norm_num) zero_lt_one] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every annihilation point belongs to every contact set, including times zero and one. -/
theorem hopfLaxAnnihilationSet_subset_contactSet {t : ℝ} (ht : t ∈ Icc 0 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxAnnihilationSet u ⊆ hopfLaxContactSet t u v := by
  intro x hx
  apply le_antisymm (backwardHopfLax_le_forwardHopfLax ht hu huv x)
  obtain h₁ | rfl := ht.2.lt_or_eq
  · rw [forwardHopfLax_of_mem_annihilationSet hu hx ht.1 h₁, backwardHopfLax, neg_div, EReal.coe_neg]
    exact EReal.neg_le_neg_iff.mpr (forwardHopfLax_le_cap (sub_pos.mpr h₁) (-v) x)
  · rw [forwardHopfLax_one_of_mem_annihilationSet hx]
    exact bot_le

/-- Every creation point belongs to every contact set, including times zero and one. -/
theorem hopfLaxCreationSet_subset_contactSet {t : ℝ} (ht : t ∈ Icc 0 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) : hopfLaxCreationSet v ⊆ hopfLaxContactSet t u v := by
  intro x hx
  apply le_antisymm (backwardHopfLax_le_forwardHopfLax ht hu huv x)
  have hx' : x ∈ hopfLaxAnnihilationSet (-v) := by
    change -(v x) = ((-1 / 2 : ℝ) : EReal)
    rw [show v x = _ from hx, neg_div, EReal.coe_neg]
  obtain rfl | h₀ := ht.1.eq_or_lt
  · rw [sub_zero, backwardHopfLax, forwardHopfLax_one_of_mem_annihilationSet hx', EReal.neg_bot]
    exact le_top
  · have hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal) :=
      fun y ↦ (huv y).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u y)
    rw [backwardHopfLax, forwardHopfLax_of_mem_annihilationSet (neg_terminal_ge_half hv) hx'
      (sub_nonneg.mpr ht.2) (sub_lt_self 1 h₀), sub_sub_cancel, neg_div, EReal.coe_neg, neg_neg]
    exact forwardHopfLax_le_cap h₀ u x

/-- The points of contact at the forward floor are exactly the static annihilation set. -/
theorem hopfLaxAnnihilationSet_eq_contact_floor [ProperSpace E] {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) {u v : E → EReal} (hsc : LowerSemicontinuous u)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxAnnihilationSet u = hopfLaxContactSet t u v ∩
      {x | forwardHopfLax t u x = ((-1 / (2 * (1 - t)) : ℝ) : EReal)} := by
  ext x
  constructor
  · intro hx
    exact ⟨hopfLaxAnnihilationSet_subset_contactSet ⟨ht.le, ht'.le⟩ hu huv hx,
      forwardHopfLax_of_mem_annihilationSet hu hx ht.le ht'⟩
  · intro hx
    exact (forwardHopfLax_eq_floor_iff ht ht' hsc hu x).mp hx.2

/-- The points of contact at the backward ceiling are exactly the static creation set. -/
theorem hopfLaxCreationSet_eq_contact_ceiling [ProperSpace E] {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) {u v : E → EReal} (hsc : UpperSemicontinuous v)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxCreationSet v = hopfLaxContactSet t u v ∩
      {x | backwardHopfLax (1 - t) v x = ((1 / (2 * t) : ℝ) : EReal)} := by
  have hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal) :=
    fun y ↦ (huv y).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u y)
  ext x
  exact ⟨fun hx ↦ ⟨hopfLaxCreationSet_subset_contactSet ⟨ht.le, ht'.le⟩ hu huv hx,
    (backwardHopfLax_eq_ceiling_iff ht ht' hsc hv x).mpr hx⟩,
    fun hx ↦ (backwardHopfLax_eq_ceiling_iff ht ht' hsc hv x).mp hx.2⟩

end EVIPaper
