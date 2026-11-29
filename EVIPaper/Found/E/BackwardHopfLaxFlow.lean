module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.BackwardHopfLax
public import EVIPaper.Found.E.HopfLaxSemigroup
import Mathlib.Tactic

/-! Time reversal of the generalized Hopf–Lax semigroup, LMS23 (4.29)–(4.33).
Elapsed time increases towards the past. codex, 2026-11-21. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward evolution from terminal data composes on the entire closed time interval. -/
theorem backwardHopfLax_between {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (u : E → EReal) (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) :
    backwardHopfLax (1 - s) u = backwardHopfLax (t - s) (backwardHopfLax (1 - t) u) := by
  have h := forwardHopfLax_between (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_le_self 1 hs) (-u) (neg_terminal_ge_half hu)
  rw [show 1 - s - (1 - t) = t - s by ring] at h
  funext x
  simpa only [backwardHopfLax, neg_backwardHopfLax] using congrArg Neg.neg (congrFun h x)

variable {X : Type*} [MetricSpace X]

/-- At a fixed spatial point the backward solution is nonincreasing in physical time. -/
theorem backwardHopfLax_antitoneOn (u : X → EReal) (x : X) :
    AntitoneOn (fun t : ℝ ↦ backwardHopfLax (1 - t) u x) (Iio 1) := by
  intro s hs t ht hst
  exact EReal.neg_le_neg_iff.mpr
    (forwardHopfLax_antitoneOn (-u) x (sub_pos.mpr ht) (sub_pos.mpr hs) (sub_le_sub_left hst 1))

/-- The right limit in physical time equals the backward value, including at time zero. -/
theorem backwardHopfLax_tendsto_right (u : X → EReal) (x : X) {t : ℝ} (ht : t < 1) :
    Tendsto (fun s ↦ backwardHopfLax (1 - s) u x) (𝓝[>] t)
      (𝓝 (backwardHopfLax (1 - t) u x)) := by
  have hrev : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[>] t) (𝓝[<] (1 - t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hside : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
      exact hside.mono fun s hs ↦ sub_lt_sub_left hs 1
  exact ((forwardHopfLax_tendsto_left (-u) x (sub_pos.mpr ht)).comp hrev).neg

end EVIPaper
