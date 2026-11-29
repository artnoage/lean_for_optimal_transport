module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxAttainment

/-! The backward generalized Hopf–Lax operator and its optimal points, LMS23 (4.29).
The argument `τ` is the elapsed time. Terminal data at time one evolve to physical time
`t` by taking `τ = 1 - t`. codex, 2026-11-21. -/

@[expose] public section

namespace EVIPaper

variable {X : Type*} [PseudoMetricSpace X]

/-- The backward operator is the negative of the forward operator on negated terminal data. -/
noncomputable def backwardHopfLax (τ : ℝ) (u : X → EReal) (x : X) : EReal :=
  -forwardHopfLax τ (-u) x

/-- Backward optimal points at a time separation `τ`, including the time-zero singleton. -/
noncomputable def backwardHopfLaxArgmax (τ : ℝ) (u : X → EReal) (x : X) : Set X :=
  forwardHopfLaxArgmin τ (-u) x

@[simp] theorem backwardHopfLax_zero (u : X → EReal) (x : X) : backwardHopfLax 0 u x = u x := by
  simp [backwardHopfLax]

@[simp] theorem backwardHopfLaxArgmax_zero (u : X → EReal) (x : X) :
    backwardHopfLaxArgmax 0 u x = {x} := forwardHopfLaxArgmin_zero _ x

@[simp] theorem neg_backwardHopfLax (τ : ℝ) (u : X → EReal) :
    -(backwardHopfLax τ u) = forwardHopfLax τ (-u) := by
  funext x
  exact neg_neg _

omit [PseudoMetricSpace X] in
/-- The upper bound on terminal data becomes the forward lower bound after reflection. -/
theorem neg_terminal_ge_half {u : X → EReal} (hu : ∀ x, u x ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    ((-1 / 2 : ℝ) : EReal) ≤ (-u) x := by
  simpa only [Pi.neg_apply, neg_div, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hu x)

/-- Upper semicontinuity of terminal data is the lower semicontinuity of the reflected data. -/
theorem lowerSemicontinuous_neg_terminal {u : X → EReal} (hu : UpperSemicontinuous u) :
    LowerSemicontinuous (-u) := by
  intro x a ha
  exact (hu x (-a) (EReal.lt_neg_comm.mp ha)).mono fun _ h ↦ EReal.lt_neg_comm.mpr h

end EVIPaper
