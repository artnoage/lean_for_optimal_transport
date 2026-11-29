/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxContactSharpness
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! codex. The two-point example in erratum 3.17 to LMS23 Theorem 4.3(1), evaluated
by the canonical forward and backward operators. Contact at an endpoint includes equality
of two infinite values. -/

namespace EVIPaper.HopfLaxContactChecks

open Real Set Filter
open scoped Topology

/-- The canonical cutoff datum at zero in LMS23 Example 4.5. -/
noncomputable abbrev initial := HopfLaxCutoff.initial

/-- The canonical reflected datum at the cutoff distance. -/
noncomputable abbrev terminal := HopfLaxCutoff.terminal

theorem endpoint_bounds (x : ℝ) :
    ((-1 / 2 : ℝ) : EReal) ≤ initial x ∧ terminal x ≤ ((1 / 2 : ℝ) : EReal) :=
  HopfLaxCutoff.endpoint_bounds x

theorem endpoint_semicontinuity : LowerSemicontinuous initial ∧ UpperSemicontinuous terminal :=
  HopfLaxCutoff.endpoint_semicontinuity

theorem forward_at_one (x : ℝ) :
    forwardHopfLax 1 initial x = if -(π / 2) < x ∧ x < π / 2 then ⊥ else ((1 / 2 : ℝ) : EReal) := by
  simpa only [initial, HopfLaxCutoff.initial, Real.dist_eq, sub_zero, abs_lt] using
    HopfLaxCutoff.forward_well_one 0 x

theorem backward_at_zero (x : ℝ) :
    backwardHopfLax 1 terminal x = if 0 < x ∧ x < π then ⊤ else ((-1 / 2 : ℝ) : EReal) := by
  have hball : dist x (π / 2) < π / 2 ↔ 0 < x ∧ x < π := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [backwardHopfLax, HopfLaxCutoff.neg_terminal_eq_well, HopfLaxCutoff.forward_well_one]
  by_cases hx : 0 < x ∧ x < π <;> simp [hball, hx, neg_div]

/-- The two endpoint potentials satisfy the dual hypothesis of the canonical order theorem. -/
theorem endpoint_admissible : terminal ≤ forwardHopfLax 1 initial :=
  HopfLaxCutoff.endpoint_admissible

/-- The endpoint contact sets are exactly the two half-open intervals in erratum 3.17. -/
theorem endpoint_contact_sets :
    hopfLaxContactSet 0 initial terminal = Ico 0 π ∧
      hopfLaxContactSet 1 initial terminal = Ioc (-(π / 2)) (π / 2) := by
  constructor
  · ext x
    rw [mem_hopfLaxContactSet, sub_zero, forwardHopfLax_zero, backward_at_zero, mem_Ico]
    by_cases h0 : x = 0
    · subst x
      simp [initial, HopfLaxCutoff.initial, HopfLaxCutoff.well, Real.pi_pos]
    · by_cases hx : 0 < x ∧ x < π
      · simp [initial, HopfLaxCutoff.initial, HopfLaxCutoff.well, h0, hx, hx.1.le]
      · have hn : ¬ (0 ≤ x ∧ x < π) := fun h ↦ hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩
        simp [initial, HopfLaxCutoff.initial, HopfLaxCutoff.well, h0, hx, hn]
  · ext x
    rw [mem_hopfLaxContactSet, sub_self, backwardHopfLax_zero, forward_at_one, mem_Ioc]
    by_cases hp : x = π / 2
    · subst x
      simp [terminal, HopfLaxCutoff.terminal, neg_lt_self Real.pi_div_two_pos]
    · by_cases hx : -(π / 2) < x ∧ x < π / 2
      · simp [terminal, HopfLaxCutoff.terminal, hp, hx, hx.2.le]
      · have hn : ¬ (-(π / 2) < x ∧ x ≤ π / 2) := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hp⟩
        simp [terminal, HopfLaxCutoff.terminal, hp, hx, hn]

theorem endpoint_contacts_not_closed :
    ¬ IsClosed (hopfLaxContactSet 0 initial terminal) ∧
      ¬ IsClosed (hopfLaxContactSet 1 initial terminal) := by
  rw [endpoint_contact_sets.1, endpoint_contact_sets.2, isClosed_Ico_iff, isClosed_Ioc_iff]
  constructor <;> linarith [Real.pi_pos]

/-- Both static sites in the example are critical at every interior time. -/
theorem static_site_gradients {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    hopfLaxContactGradient t initial 0 = 0 ∧ hopfLaxContactGradient t initial (π / 2) = 0 := by
  have h (x : ℝ) := hopfLaxContactGradient_eq_zero_on_static (x := x) ht ht'
    (fun y ↦ (endpoint_bounds y).1) endpoint_semicontinuity.2 endpoint_admissible
  exact ⟨h 0 (Or.inl (by simp [hopfLaxAnnihilationSet, initial, HopfLaxCutoff.initial, HopfLaxCutoff.well])),
    h (π / 2) (Or.inr (by simp [hopfLaxCreationSet, terminal, HopfLaxCutoff.terminal]))⟩

/-- Unequal curvatures at a nonzero contact distinguish the two sides of (4.40).
The corrected sandwich gives the common slope five. Swapping the constants leaves no slope. -/
theorem unequal_curvature_contact :
    let F := fun y : ℝ ↦ 5 * (y - 1) + (y - 1) ^ 2
    let G := fun y : ℝ ↦ 5 * (y - 1) - 3 * (y - 1) ^ 2
    HasGradientAt F (5 : ℝ) 1 ∧ HasGradientAt G (5 : ℝ) 1 ∧
      ¬ ∃ p, ContactSandwichAt F G 6 2 1 p := by
  dsimp only
  have hs : ContactSandwichAt (fun y : ℝ ↦ 5 * (y - 1) + (y - 1) ^ 2)
      (fun y : ℝ ↦ 5 * (y - 1) - 3 * (y - 1) ^ 2) 2 6 1 5 := by
    intro y
    simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply]
    constructor <;> linarith
  obtain ⟨hF, hG⟩ := hs.hasGradientAt (by norm_num) (by norm_num)
    (fun y ↦ by nlinarith [sq_nonneg (y - 1)]) (by norm_num)
  refine ⟨hF, hG, ?_⟩
  rintro ⟨p, hp⟩
  have h₀ := (hp 0).2
  have h₂ := (hp 2).2
  norm_num [Real.inner_apply, Real.norm_eq_abs] at h₀ h₂
  linarith

/-- At physical time one half the gradient has Lipschitz constant exactly four
on the contact set, and its norm reaches two at the midpoint of the spatial segment. -/
theorem half_time_constants :
    LipschitzOnWith 4 (hopfLaxContactGradient (1 / 2) initial) (hopfLaxContactSet (1 / 2) initial terminal) ∧
      ¬ LipschitzOnWith 3 (hopfLaxContactGradient (1 / 2) initial) (hopfLaxContactSet (1 / 2) initial terminal) ∧
      ‖hopfLaxContactGradient (1 / 2) initial (π / 4)‖ = 2 := by
  have hc := HopfLaxCutoff.lipschitzOnWith_contactGradient_iff (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(hc 4).mpr (by norm_num), fun h ↦ ?_, ?_⟩
  · have := (hc 3).mp h
    norm_num at this
  · rw [HopfLaxCutoff.norm_contactGradient_at_pi_div_four (by norm_num) (by norm_num)]
    norm_num

#print axioms endpoint_bounds
#print axioms endpoint_semicontinuity
#print axioms forward_at_one
#print axioms backward_at_zero
#print axioms endpoint_admissible
#print axioms endpoint_contact_sets
#print axioms endpoint_contacts_not_closed
#print axioms static_site_gradients
#print axioms unequal_curvature_contact
#print axioms half_time_constants

end EVIPaper.HopfLaxContactChecks
