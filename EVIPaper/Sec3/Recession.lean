module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Found.R.EnergyIncrement
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec3.Planar
public import EVIPaper.Sec3.Transfer

/-!
# Section 3.2 (end): energies with finite recession slope (`tr:global`)

Paper: `sec-transfer.tex`, Corollary `tr:global`.

The paper's proof has a scalar step, a measure-level step and the transfer:

1. *scalar*: convexity and `E'_∞ < ∞` give `E(c + a) - E(c) ≤ E'_∞ a`
   via `increment_le_slopeInf` in `Found/R/EnergyIncrement`;
2. *measure level*: integrating, `𝓔(r² ν) - 𝓔(s² ν) ≤ (r² - s²) E'_∞` for a probability `ν`
   and `0 < s ≤ r`, including singular mass. The concrete measure estimate is in
   `Found/R/EnergyUpper`. Using it as `RadialGrowthBound K φ L` on the HK metric cone
   requires identifying its rays with scalar multiples of probability measures;
3. *transfer*: `RadialGrowthBound` gives `D_r φ ≤ 2L` (`RadialGrowthBound.radialDeriv_le`)
   and, with strong convexity on the cone, finiteness along base geodesics between finite
   endpoints; Theorem `tr:T1` then gives `tr_global`.

`tr_global` is stated on an abstract `MetricCone` all of whose base distances are `< π`.
It does not assume that `φ` is finite on the whole sphere (the paper obtains this from
`𝓔 ≤ E'_∞` on probabilities); finiteness along a geodesic is derived from finiteness at its
endpoints.
-/

@[expose] public section

namespace EVIPaper.Sec3

open Set Filter Topology
open EVIPaper.Sec2

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- **Interface for the measure-level step of `tr:global`.**  `RadialGrowthBound K φ L`:
along every ray, `φ(r² ν) ≤ φ(s² ν) + L (r² - s²)` for `0 < s ≤ r`.  For the relaxed
internal energy with recession slope `E'_∞ = L < ∞` this is the integrated form of
`E(c + a) - E(c) ≤ E'_∞ a`; it is a hypothesis here, not proved. -/
def RadialGrowthBound (K : MetricCone P C) (φ : C → EReal) (L : ℝ) : Prop :=
  ∀ ν : P, ∀ s r : ℝ, 0 < s → s ≤ r →
    φ (K.scale r ν) ≤ φ (K.scale s ν) + ((L * (r ^ 2 - s ^ 2) : ℝ) : EReal)

namespace RadialGrowthBound

variable {K : MetricCone P C} {φ : C → EReal} {L : ℝ}

/-- Finiteness propagates outwards along rays. -/
theorem mem_dom (h : RadialGrowthBound K φ L) {ν : P} {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hfin : K.scale s ν ∈ dom φ) : K.scale r ν ∈ dom φ :=
  lt_of_le_of_lt (h ν s r hs hsr) (add_coe_lt_top_iff.2 hfin)

/-- `D_r φ ≤ 2L` at every unit point where `φ` is finite ("Thus `D_r 𝓔 ≤ 2 E'_∞`"). -/
theorem radialDeriv_le (h : RadialGrowthBound K φ L) (hbot : NeverBot φ) {ν : P}
    (hfin : K.scale 1 ν ∈ dom φ) : radialDeriv K φ ν ≤ ((2 * L : ℝ) : EReal) := by
  have ha : φ (K.scale 1 ν) = (((φ (K.scale 1 ν)).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_of_lt hfin) (hbot _)).symm
  have hc : Tendsto (fun u : ℝ => L * (2 + u)) (𝓝[>] 0) (𝓝 (L * (2 + 0))) :=
    ((by fun_prop : Continuous fun u : ℝ => L * (2 + u)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have key := rightDerivAtOne_le_of_tendsto (ψ := fun r : ℝ => φ (K.scale r ν)) ha
    (c := fun u : ℝ => L * (2 + u)) (c0 := L * (2 + 0)) ?_ hc
  · have e : L * (2 + 0) = 2 * L := by ring
    rw [e] at key
    exact key
  · intro u hu
    have h1 := h ν 1 (1 + u) one_pos (by linarith)
    rw [ha, ← EReal.coe_add] at h1
    refine h1.trans_eq ?_
    congr 1
    ring

end RadialGrowthBound

/-- **Corollary `tr:global`, abstract form.**  Let `φ : C → (-∞,+∞]` be lower
semicontinuous, strongly geodesically `Λ`-convex on the cone, and satisfy the radial growth
bound with constant `L` (for internal energies: `L = E'_∞ < ∞`).  If all distances in the
base are `< π`, then the restriction of `φ` to the base is strongly geodesically
`(Λ - 2L)`-convex. -/
theorem tr_global (K : MetricCone P C) (hπ : ∀ ν₀ ν₁ : P, dist ν₀ ν₁ < Real.pi)
    {φ : C → EReal} {Λ L : ℝ} (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ Λ) (hgrow : RadialGrowthBound K φ L) :
    StronglyGeodesicallyConvex (fun ν' : P => φ (K.scale 1 ν')) (Λ - 2 * L) := by
  intro ν hν h0 h1
  have h0' : K.scale 1 (ν 0) ∈ dom φ := h0
  have h1' : K.scale 1 (ν 1) ∈ dom φ := h1
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, K.scale 1 (ν t) ∈ dom φ := by
    intro t ht
    rcases (dist_nonneg : 0 ≤ dist (ν 0) (ν 1)).eq_or_lt with hz | hpos
    · show φ (K.scale 1 (ν t)) < ⊤
      rw [eq_unit_of_length_zero K hlsc hν hz.symm ht]
      exact h0'
    · obtain ⟨γ, hγ, hγ0, hγ1, hγt⟩ := exists_chord K hν hpos (hπ _ _)
      obtain ⟨u, hu, ρ, hρ0, hρ1, hγu⟩ := hγt t ht
      have hd0 : γ 0 ∈ dom φ := by rw [hγ0]; exact h0'
      have hd1 : γ 1 ∈ dom φ := by rw [hγ1]; exact h1'
      have hm := (hconv γ hγ hd0 hd1).mem_dom hd0 hd1 hu
      rw [hγu] at hm
      have hpi := Real.pi_pos
      have hcos : 0 < Real.cos (dist (ν 0) (ν 1) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hπ (ν 0) (ν 1)]⟩
      exact hgrow.mem_dom (lt_of_lt_of_le hcos hρ0) hρ1 hm
  exact tr_T1 K hlsc hbot hconv hν (hπ _ _) hfin
    (fun t ht => hgrow.radialDeriv_le hbot (hfin t ht))

/-- **Corollary `tr:global`** for a base of diameter at most `π/2` (as `SHK`). -/
theorem tr_global_of_baseDiam (K : MetricCone P C) (hP : BaseDiamLeHalfPi P)
    {φ : C → EReal} {Λ L : ℝ} (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ Λ) (hgrow : RadialGrowthBound K φ L) :
    StronglyGeodesicallyConvex (fun ν' : P => φ (K.scale 1 ν')) (Λ - 2 * L) :=
  tr_global K (fun ν₀ ν₁ => lt_of_le_of_lt (hP ν₀ ν₁) (by linarith [Real.pi_pos])) hlsc hbot
    hconv hgrow

end EVIPaper.Sec3
