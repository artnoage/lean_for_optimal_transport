module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.IsometricFlow
public import EVIPaper.Sec8.SublevelRegularity

/-!
# Regularity for sublevel solutions and ordinary EVI solutions

At the energy level of the initial value, both solution notions give the base solution of
Lemma `sub:restrict`. Its local Lipschitz, quadratic action, and absolute continuity conclusions
therefore apply to both. For a generated family the initial energy can be written as `φ x`.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set MeasureTheory EVIPaper.Sec2 EVIPaper.Sec6
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {lamc : ℝ → ℝ} {u : ℝ → X}

namespace IsSublevelSolution

/-- A sublevel solution satisfies the base EVI at its finite initial energy level. -/
theorem isBaseSolution_initial (h : IsSublevelSolution φ lamc u) (hbot : NeverBot φ) :
    IsBaseSolution φ (φ (u 0)).toReal (lamc (φ (u 0)).toReal) u :=
  h.isBaseSolution (coe_toReal_of_mem_dom hbot h.init_mem_dom).symm.le

/-- Every sublevel solution is locally Lipschitz at positive times. -/
theorem locallyLipschitzOn (h : IsSublevelSolution φ lamc u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) : LocallyLipschitzOn (Ioi 0) u :=
  (h.isBaseSolution_initial hbot).sub_restrict_locallyLipschitzOn hbot hlsc

/-- The square-integrable metric speed has action bounded by the energy drop on `[s,T]`. -/
theorem action_le_energyDrop (h : IsSublevelSolution φ lamc u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    MemLp (metricSpeed u) 2 (volume.restrict (Ioc s T)) ∧
      ∫ r in s..T, metricSpeed u r ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal :=
  (h.isBaseSolution_initial hbot).sub_restrict_action hbot hlsc hs hsT

/-- A sublevel solution is absolutely continuous up to time zero, with its metric speed as
an `L²` upper gradient on every finite time interval. -/
theorem ac2 (h : IsSublevelSolution φ lamc u) (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval u 0 T ∧ MemLp (metricSpeed u) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, metricSpeed u r :=
  (h.isBaseSolution_initial hbot).sub_restrict_ac2 hbot hlsc hT

end IsSublevelSolution

/-- An ordinary EVI solution starting at its own finite-energy value satisfies the base EVI
with the same constant on its initial sublevel, including intervals starting at zero. -/
theorem isBaseSolution_of_finiteEnergyEVI (h : IsEVISolution φ lam u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (h₀ : StartsAt u (u 0)) (hu₀ : u 0 ∈ dom φ) :
    IsBaseSolution φ (φ (u 0)).toReal lam u := by
  let c := (φ (u 0)).toReal
  have hinit : u 0 ∈ sublevel φ c := (coe_toReal_of_mem_dom hbot hu₀).symm.le
  apply isBaseSolution_of_isEVISolution hbot hlsc _ h₀ hinit
  apply (isEVISolution_restrictTo_iff φ (sublevel φ c) lam u).2
  exact ⟨h.mono_set inter_subset_right, fun t ht ↦
    (h.energy_le_initial' hbot hlsc h₀ hu₀ ht).trans hinit⟩

/-- An ordinary EVI solution starting at its own finite-energy value is locally Lipschitz
at positive times. -/
theorem evi_locallyLipschitzOn (h : IsEVISolution φ lam u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (h₀ : StartsAt u (u 0)) (hu₀ : u 0 ∈ dom φ) :
    LocallyLipschitzOn (Ioi 0) u :=
  (isBaseSolution_of_finiteEnergyEVI h hbot hlsc h₀ hu₀).sub_restrict_locallyLipschitzOn hbot hlsc

/-- Quadratic action of an ordinary EVI solution is bounded by the energy drop, also from
the finite initial value. -/
theorem evi_action_le_energyDrop (h : IsEVISolution φ lam u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (h₀ : StartsAt u (u 0)) (hu₀ : u 0 ∈ dom φ)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    MemLp (metricSpeed u) 2 (volume.restrict (Ioc s T)) ∧
      ∫ r in s..T, metricSpeed u r ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal :=
  (isBaseSolution_of_finiteEnergyEVI h hbot hlsc h₀ hu₀).sub_restrict_action hbot hlsc hs hsT

/-- An ordinary EVI solution is absolutely continuous up to its finite initial value, with
its metric speed as an `L²` upper gradient. -/
theorem evi_ac2 (h : IsEVISolution φ lam u) (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (h₀ : StartsAt u (u 0)) (hu₀ : u 0 ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval u 0 T ∧ MemLp (metricSpeed u) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, metricSpeed u r :=
  (isBaseSolution_of_finiteEnergyEVI h hbot hlsc h₀ hu₀).sub_restrict_ac2 hbot hlsc hT

/-- The regularity clause of `sub:abstract`, `sub:powers-compact` and `sub:powers-unbdd` follows
for any family with their initial-value and sublevel-solution assertion (i). The action bound
uses the initial datum `x` itself and includes the zero-length horizon. -/
theorem sub_abstract_regularity {S : ℝ → X → X} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x)) :
    ∀ x ∈ dom φ, LocallyLipschitzOn (Ioi 0) (fun t ↦ S t x) ∧
      ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval (fun t ↦ S t x) 0 T ∧
        MemLp (metricSpeed (fun t ↦ S t x)) 2 (volume.restrict (Ioc 0 T)) ∧
        (∫ r in (0 : ℝ)..T, metricSpeed (fun t ↦ S t x) r ^ 2) ≤
          (φ x).toReal - (φ (S T x)).toReal := by
  intro x hx
  obtain ⟨h₀, h⟩ := hS x hx
  refine ⟨h.locallyLipschitzOn hbot hlsc, fun T hT ↦ ?_⟩
  have hAC := h.ac2 hbot hlsc hT
  refine ⟨hAC.1, hAC.2.1, ?_⟩
  simpa only [h₀] using (h.action_le_energyDrop hbot hlsc le_rfl hT).2

end EVIPaper.Sec8
