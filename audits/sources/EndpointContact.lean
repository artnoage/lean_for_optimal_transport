/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# The endpoint contact sets in LMS23, Theorem 4.3(1)

Author: codex

This uses (4.4) at time one for the single-site datum with value -1/2 at z
and +∞ elsewhere. The infimum is over the open ball. Every numerator there
is strictly positive. Hence the paper's division conventions give cost -∞
at the site and 1/2 elsewhere. Time reversal negates the same infimum.
-/

namespace Codex.LMS23.EndpointContact

open Real Set
open scoped Classical

private noncomputable abbrev p : ℝ := π / 2
private noncomputable abbrev c : EReal := ((1 / 2 : ℝ) : EReal)

private noncomputable def datum (z y : ℝ) : EReal := if y = z then -c else ⊤

/-- The cost (4.4) at time one, on its domain v ≥ -1/2 and positive numerator. -/
private noncomputable def cost (v : EReal) (a : {r : ℝ // 0 < r}) : EReal :=
  if v = -c then ⊥ else if v = ⊤ then c else ((1 - a.val / (1 + 2 * v.toReal)) / 2 : ℝ)

private noncomputable def numerator (x : ℝ) (y : Metric.ball x p) : {r : ℝ // 0 < r} := by
  have hd : dist (y : ℝ) x < p := y.property
  have hcos := cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr pi_div_two_pos) dist_nonneg, hd⟩
  exact ⟨cos (min (dist (y : ℝ) x) p) ^ 2, by
    simpa [min_eq_left hd.le] using sq_pos_of_pos hcos⟩

private noncomputable def oneStep (z x : ℝ) : EReal :=
  ⨅ y : Metric.ball x p, cost (datum z y) (numerator x y)

private theorem oneStep_costs (z x : ℝ) :
    oneStep z x = ⨅ y : Metric.ball x p, if (y : ℝ) = z then ⊥ else c := by
  apply iInf_congr
  intro y
  have ht : (⊤ : EReal) ≠ -c := EReal.top_ne_coe (-(1 / 2))
  by_cases h : (y : ℝ) = z <;> simp [cost, datum, h, ht]

private theorem oneStep_value (z x : ℝ) :
    oneStep z x = if z ∈ Metric.ball x p then ⊥ else c := by
  rw [oneStep_costs]
  by_cases hz : z ∈ Metric.ball x p
  · rw [ite_eq_left hz]
    apply le_bot_iff.mp
    calc
      _ ≤ (if ((⟨z, hz⟩ : Metric.ball x p) : ℝ) = z then ⊥ else c) :=
        iInf_le (fun y : Metric.ball x p ↦ if (y : ℝ) = z then (⊥ : EReal) else c) ⟨z, hz⟩
      _ = ⊥ := ite_eq_left rfl
  · let _ : Nonempty (Metric.ball x p) := ⟨⟨x, Metric.mem_ball_self pi_div_two_pos⟩⟩
    have hne (y : Metric.ball x p) : (y : ℝ) ≠ z := by
      intro h
      exact hz (h ▸ y.property)
    simp [hne, hz]

private noncomputable def initial (x : ℝ) : EReal := if x = 0 then -c else ⊤
private noncomputable def terminal (x : ℝ) : EReal := if x = p then c else ⊥

def contactAtZero : Set ℝ := {x | initial x = -oneStep p x}
def contactAtOne : Set ℝ := {x | oneStep 0 x = terminal x}

theorem endpoint_bounds (x : ℝ) : -c ≤ initial x ∧ terminal x ≤ c := by
  constructor
  · unfold initial
    split <;> simp
  · unfold terminal
    split <;> simp

theorem endpoint_semicontinuity : LowerSemicontinuous initial ∧ UpperSemicontinuous terminal := by
  constructor
  · intro x b hb
    by_cases hx : x = 0
    · have h : b < -c := by simpa [initial, hx] using hb
      exact Filter.Eventually.of_forall (fun y ↦ h.trans_le (endpoint_bounds y).1)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      simpa [initial, hy] using (show b < ⊤ by simpa [initial, hx] using hb)
  · intro x b hb
    by_cases hx : x = p
    · have h : c < b := by simpa [terminal, hx] using hb
      exact Filter.Eventually.of_forall (fun y ↦ (endpoint_bounds y).2.trans_lt h)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      simpa [terminal, hy] using (show ⊥ < b by simpa [terminal, hx] using hb)

private theorem site_in_ball (x : ℝ) :
    (p ∈ Metric.ball x p ↔ 0 < x ∧ x < 2 * p) ∧
    (0 ∈ Metric.ball x p ↔ -p < x ∧ x < p) := by
  simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The extended initial and terminal potentials obey the required dual inequality. -/
theorem admissible (x : ℝ) : terminal x ≤ oneStep 0 x := by
  by_cases hx : x = p
  · subst x
    simp [terminal, oneStep_value, (site_in_ball p).2]
  · simp [terminal, hx]

/-- Exact endpoint equality sets, including equality of two infinite potentials. -/
theorem endpoint_contact_sets :
    contactAtZero = Ico 0 (2 * p) ∧ contactAtOne = Ioc (-p) p := by
  constructor
  · ext x
    change (initial x = -oneStep p x) ↔ 0 ≤ x ∧ x < 2 * p
    rw [oneStep_value, (site_in_ball x).1]
    by_cases h0 : x = 0
    · subst x
      have hp : 0 < 2 * p := by positivity
      simp [initial, hp]
    · by_cases hx : 0 < x ∧ x < 2 * p
      · simp [initial, h0, hx, hx.1.le]
      · have hc : ¬ (0 ≤ x ∧ x < 2 * p) := fun h ↦ hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩
        have ht : (⊤ : EReal) ≠ -c := EReal.top_ne_coe (-(1 / 2))
        simp [initial, h0, hx, hc, ht]
  · ext x
    change (oneStep 0 x = terminal x) ↔ -p < x ∧ x ≤ p
    rw [oneStep_value, (site_in_ball x).2]
    by_cases hp : x = p
    · subst x
      have hh : -p < p := neg_lt_self pi_div_two_pos
      simp [terminal, hh]
    · by_cases hx : -p < x ∧ x < p
      · simp [terminal, hp, hx, hx.2.le]
      · have hc : ¬ (-p < x ∧ x ≤ p) := fun h ↦ hx ⟨h.1, lt_of_le_of_ne h.2 hp⟩
        simp [terminal, hp, hx, hc, c]

theorem endpoint_contacts_not_closed : ¬ IsClosed contactAtZero ∧ ¬ IsClosed contactAtOne := by
  rw [endpoint_contact_sets.1, endpoint_contact_sets.2]
  rw [isClosed_Ico_iff, isClosed_Ioc_iff]
  have hp : 0 < p := pi_div_two_pos
  constructor <;> linarith

#print axioms admissible
#print axioms endpoint_bounds
#print axioms endpoint_semicontinuity
#print axioms endpoint_contact_sets
#print axioms endpoint_contacts_not_closed

end Codex.LMS23.EndpointContact
