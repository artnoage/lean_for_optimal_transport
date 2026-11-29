/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec4.BernsteinRegularity

/-! codex. Boundary cases of the complete Bernstein theorem, including scales approaching zero. -/

open EVIPaper.Sec4 Set MeasureTheory

namespace BernsteinRegularityChecks

/-- In dimension one the zero mixture with negative β gives exactly the positive linear drift. -/
theorem empty_mixture :
    ContDiffOn ℝ 1 (bernstein 1 (-3) 0) (Ici 0) ∧
    HasDerivWithinAt (bernstein 1 (-3) 0) 3 (Ici 0) 0 ∧
    HasDerivWithinAt (bernsteinProfile (-3) 0) (-3) (Ici 0) 0 := by
  have hm : ∀ᵐ b : ℝ ∂(0 : Measure ℝ), 0 < b := by simp
  exact ⟨contDiffOn_bernstein one_ne_zero hm _,
    by simpa using hasDerivWithinAt_bernstein_zero one_ne_zero hm (-3),
    by simpa using hasDerivWithinAt_bernsteinProfile_zero hm (-3)⟩

/-- With unit atom at scale one, E(c) = −c/(1+c) in dimension one and E′(1) = −1/4. -/
theorem unit_atom :
    deriv (bernstein 1 0 (Measure.dirac 1)) 1 = -(1/4 : ℝ) := by
  have hm : ∀ᵐ b ∂(Measure.dirac (1 : ℝ)), 0 < b := by simp
  rw [(hasDerivAt_bernstein one_ne_zero hm 0 zero_lt_one).deriv]
  norm_num [bernsteinSlope, EVIPaper.Sec4.slope, root]

/-- Lebesgue mixing over (0,1) has no positive lower cutoff on its scales. -/
theorem scales_approaching_zero (β : ℝ) :
    let m := (volume : Measure ℝ).restrict (Ioo 0 1)
    ContDiffOn ℝ 1 (bernstein 2 β m) (Ici 0) ∧
    HasDerivWithinAt (bernstein 2 β m) (-β - 1) (Ici 0) 0 := by
  intro m
  have hm : ∀ᵐ b ∂m, 0 < b := (ae_restrict_mem measurableSet_Ioo).mono fun _ hb => hb.1
  have hmass : m.real univ = 1 := by simp [m, Measure.real, Real.volume_Ioo]
  exact ⟨contDiffOn_bernstein (by decide : 2 ≠ 0) hm β,
    hmass ▸ hasDerivWithinAt_bernstein_zero (by decide : 2 ≠ 0) hm β⟩

#print axioms empty_mixture
#print axioms unit_atom
#print axioms scales_approaching_zero

end BernsteinRegularityChecks
