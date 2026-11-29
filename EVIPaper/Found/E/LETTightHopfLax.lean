module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.LETLogTransforms
public import EVIPaper.Found.G.BackwardHopfLax
public import EVIPaper.Found.R.LETLogTransformFactors

/-!
# Tight logarithmic potentials and the Hopf–Lax operators

codex. The unit-time changes of variables commute with the forward and backward envelopes
for arbitrary extended potentials on a pseudometric space. The infimum is taken on a
nonempty open ball so the finite endpoint of the target transform causes no exception.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

variable {X : Type*} [PseudoMetricSpace X]

private theorem logForward_one_eq_iInf_ball (f : X → EReal) (y : X) :
    logForward 1 f y = ⨅ x : Metric.ball y (Real.pi / 2),
      f x + ((-Real.log (Real.cos (dist y x)) : ℝ) : EReal) := by
  apply le_antisymm
  · apply le_iInf
    intro x
    simpa only [div_one, dist_comm (x : X) y] using
      logForward_le_add_cost 1 f (x := (x : X)) (y := y) (Metric.mem_ball.mp x.property)
  · apply le_iInf
    intro x
    apply le_iInf
    intro hxy
    let z : Metric.ball y (Real.pi / 2) := ⟨x, Metric.mem_ball.mpr hxy⟩
    exact (iInf_le (fun w : Metric.ball y (Real.pi / 2) ↦
      f w + ((-Real.log (Real.cos (dist y w)) : ℝ) : EReal)) z).trans_eq
      (by simp only [z, div_one, dist_comm y x])

/-- The target transform of the forward logarithmic envelope is the time-one forward
Hopf–Lax evolution of the source transform. -/
theorem dualTargetPotential_logForward_one (f : X → EReal) :
    (fun y ↦ dualTargetPotential 1 (logForward 1 f y)) =
      forwardHopfLax 1 (fun x ↦ dualSourcePotential 1 (f x)) := by
  funext y
  have : Nonempty (Metric.ball y (Real.pi / 2)) := ⟨y, Metric.mem_ball_self Real.pi_div_two_pos⟩
  rw [forwardHopfLax_eq_iInf_ball zero_lt_one _ _ (fun x ↦ dualSourcePotential_one_admissible (f x)),
    logForward_one_eq_iInf_ball, Monotone.map_ciInf_of_continuousAt
      (continuous_dualTargetPotential 1).continuousAt strictMono_dualTargetPotential_one.monotone]
  apply iInf_congr
  intro x
  exact dualTargetPotential_one_add_shortCost (f x) dist_nonneg
    ((dist_comm y (x : X)).trans_lt (Metric.mem_ball.mp x.property))

/-- The source transform of the backward logarithmic envelope is the unit elapsed-time
backward Hopf–Lax evolution of the target transform. -/
theorem dualSourcePotential_logBackward_one (g : X → EReal) :
    (fun x ↦ dualSourcePotential 1 (logBackward 1 g x)) =
      backwardHopfLax 1 (fun y ↦ dualTargetPotential 1 (g y)) := by
  funext x
  have hin : (fun y ↦ dualSourcePotential 1 ((-g) y)) = -(fun y ↦ dualTargetPotential 1 (g y)) :=
    funext fun y ↦ dualSourcePotential_neg 1 (g y)
  have hreflect : logForward 1 (-g) x = -(logBackward 1 g x) := by
    simpa only [neg_neg, Pi.neg_apply] using congrFun (logForward_eq_neg_logBackward_neg 1 (-g)) x
  have hp := congrFun (dualTargetPotential_logForward_one (-g)) x
  change dualTargetPotential 1 (logForward 1 (-g) x) =
    forwardHopfLax 1 (fun y ↦ dualSourcePotential 1 ((-g) y)) x at hp
  rw [backwardHopfLax, ← hin, ← hp, hreflect, ← dualSourcePotential_neg, neg_neg]

/-- At unit time the two logarithmic tightness equations are equivalent to the two
Hopf–Lax equations for the transformed endpoint potentials. -/
theorem log_tight_iff_hopfLax_tight (f g : X → EReal) :
    (g = logForward 1 f ∧ f = logBackward 1 g) ↔
    ((fun y ↦ dualTargetPotential 1 (g y)) = forwardHopfLax 1 (fun x ↦ dualSourcePotential 1 (f x)) ∧
      (fun x ↦ dualSourcePotential 1 (f x)) = backwardHopfLax 1 (fun y ↦ dualTargetPotential 1 (g y))) := by
  rw [← dualTargetPotential_logForward_one, ← dualSourcePotential_logBackward_one]
  constructor
  · rintro ⟨hf, hg⟩
    exact ⟨funext fun y ↦ congrArg _ (congrFun hf y), funext fun x ↦ congrArg _ (congrFun hg x)⟩
  · rintro ⟨hf, hg⟩
    exact ⟨funext fun y ↦ strictMono_dualTargetPotential_one.injective (congrFun hf y),
      funext fun x ↦ strictMono_dualSourcePotential_one.injective (congrFun hg x)⟩

end EVIPaper.LogEntropyTransport
