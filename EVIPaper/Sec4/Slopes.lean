module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy

/-!
# Computing the slopes `e₀ = E'(0⁺)` and `E'_∞` of concrete densities

The Sec2 slopes `slopeZero E`, `slopeInf E` are the infimum and the supremum of `E(c)/c`.
For an `IsEnergyDensity` they are the limits of `E(c)/c` at `0⁺` and at `∞`
(`IsEnergyDensity.tendsto_quotient_zero`, `…_atTop`, Sec2).  The lemmas here turn a computed
real limit, or a derivative at zero, into the value of the slope; they are used for the
examples of Section 4 (`ex:kernel`, `ex:shifted`, `ex:d1`).
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology
open EVIPaper.Sec2

variable {E : ℝ → ℝ}

/-- If `E(c)/c → e` as `c ↓ 0`, then `e₀ = e`. -/
theorem slopeZero_eq_of_tendsto (hE : IsEnergyDensity E) {e : ℝ}
    (h : Tendsto (fun c : ℝ => E c / c) (𝓝[>] 0) (𝓝 e)) : slopeZero E = (e : EReal) := by
  have t2 : Tendsto (fun c : ℝ => ((E c / c : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (e : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp h
  exact tendsto_nhds_unique hE.tendsto_quotient_zero t2

/-- If `E(c)/c → L` as `c → ∞`, then `E'_∞ = L`. -/
theorem slopeInf_eq_of_tendsto (hE : IsEnergyDensity E) {L : ℝ}
    (h : Tendsto (fun c : ℝ => E c / c) atTop (𝓝 L)) : slopeInf E = (L : EReal) := by
  have t2 : Tendsto (fun c : ℝ => ((E c / c : ℝ) : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp h
  exact tendsto_nhds_unique hE.tendsto_quotient_atTop t2

/-- If `E` is differentiable at `0` with derivative `e` (and `E 0 = 0`), then `e₀ = e`. -/
theorem slopeZero_eq_of_hasDerivAt (hE : IsEnergyDensity E) {e : ℝ} (h : HasDerivAt E e 0) :
    slopeZero E = (e : EReal) := by
  refine slopeZero_eq_of_tendsto hE ?_
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  have h2 : Tendsto (slope E 0) (𝓝[>] 0) (𝓝 e) :=
    h1.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
  refine h2.congr (fun c => ?_)
  rw [slope_def_field, hE.map_zero, sub_zero, sub_zero]

end EVIPaper.Sec4
