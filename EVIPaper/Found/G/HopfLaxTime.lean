module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

/-! Time dependence of the quadratic Hopf–Lax infimum. Author: codex. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology

/-- The infimum of the initial values plus a quadratic action at time `t`. -/
noncomputable def quadraticActionInf {ι : Type*} (f : ι → EReal) (c : ι → ℝ)
    (t : ℝ) : EReal :=
  ⨅ i, f i + ((c i / (2 * t) : ℝ) : EReal)

/-- For nonnegative costs, increasing positive time decreases the infimum. -/
theorem quadraticActionInf_antitoneOn {ι : Type*} (f : ι → EReal) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : AntitoneOn (quadraticActionInf f c) (Ioi 0) := by
  intro s hs t _ hst
  change 0 < s at hs
  apply iInf_mono
  intro i
  apply add_le_add_right
  exact_mod_cast div_le_div_of_nonneg_left (hc i) (by positivity : 0 < 2 * s)
    (by linarith : 2 * s ≤ 2 * t)

/-- At each nonzero time every trial action is continuous, so their infimum is
upper semicontinuous even for extended-real initial values. -/
theorem quadraticActionInf_upperSemicontinuousAt {ι : Type*} (f : ι → EReal)
    (c : ι → ℝ) {t : ℝ} (ht : t ≠ 0) : UpperSemicontinuousAt (quadraticActionInf f c) t := by
  apply upperSemicontinuousAt_iInf
  intro i
  apply ContinuousAt.upperSemicontinuousAt
  have hreal : ContinuousAt (fun s : ℝ ↦ c i / (2 * s)) t := by
    fun_prop (disch := positivity)
  have hpair : ContinuousAt
      (fun s : ℝ ↦ (f i, ((c i / (2 * s) : ℝ) : EReal))) t :=
    continuousAt_const.prodMk (continuous_coe_real_ereal.continuousAt.comp hreal)
  exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
    (Or.inr (EReal.coe_ne_top _))).comp hpair

/-- The left limit at every positive time equals the action infimum at that time. -/
theorem quadraticActionInf_tendsto_left {ι : Type*} (f : ι → EReal) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) {t : ℝ} (ht : 0 < t) :
    Tendsto (quadraticActionInf f c) (𝓝[<] t) (𝓝 (quadraticActionInf f c t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs hst
    exact ha.trans_le (quadraticActionInf_antitoneOn f c hc hs ht (le_of_lt hst))
  · intro b hb
    exact ((quadraticActionInf_upperSemicontinuousAt f c ht.ne') b hb).filter_mono
      nhdsWithin_le_nhds

end EVIPaper
