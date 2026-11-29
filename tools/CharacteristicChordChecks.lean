/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxCharacteristicRotation
import EVIPaper.Found.E.HopfLaxCharacteristicPlan
import Mathlib.Tactic

/-! codex. Check the physical π cutoff, a collapsed endpoint, and zero displacement
at coincident times against actual characteristic formulas. -/

namespace EVIPaper.CharacteristicChordChecks

open Set

/-- With unit real part at both ends and imaginary parts −2 and 2, the base turns
by more than π/2. The actual physical squared cost is the squared chord length 16. -/
theorem obtuse_characteristic :
    Real.pi / 2 < dist (hopfLaxCharTarget (-1/2) 0 (4 : ℝ) 0)
      (hopfLaxCharTarget (1/2) 0 (4 : ℝ) 0) ∧
      dist (hopfLaxCharConePoint (-1/2) 0 (4 : ℝ) 0)
        (hopfLaxCharConePoint (1/2) 0 (4 : ℝ) 0) ^ 2 = 16 := by
  have h₀ : 0 < hopfLaxCharFactor (-1/2) 0 := by norm_num [hopfLaxCharFactor]
  have h₁ : 0 < hopfLaxCharFactor (1/2) 0 := by norm_num [hopfLaxCharFactor]
  constructor
  · rw [dist_hopfLaxCharTarget_eq_sub (4 : ℝ) 0 (by norm_num) h₀ h₁]
    have h := Real.arctan_strictMono (show (1 : ℝ) < 2 by norm_num)
    rw [Real.arctan_one] at h
    norm_num [hopfLaxCharAngle, hopfLaxCharFactor, Real.norm_eq_abs, Real.arctan_neg]
    linarith
  · rw [dist_sq_hopfLaxCharConePoint (4 : ℝ) 0 h₀.le h₁.le
      (fun h ↦ (h₀.ne' h).elim) (fun h ↦ (h₁.ne' h).elim)]
    norm_num [Real.norm_eq_abs]

/-- The endpoint with factor zero and gradient zero is the cone apex and is at
unit distance from the other point on its ray. -/
theorem collapsed_characteristic (x : ℝ) :
    hopfLaxCharConePoint (-1/2) 1 (0 : ℝ) x = PhysicalCone.apex ∧
      dist (hopfLaxCharConePoint (-1/2) 1 (0 : ℝ) x) (hopfLaxCharConePoint 0 1 (0 : ℝ) x) = 1 := by
  constructor
  · norm_num [hopfLaxCharConePoint, hopfLaxCharGrowth_zero_gradient, hopfLaxCharFactor,
      ConeCoordinates.project]
  · rw [dist_hopfLaxCharConePoint (0 : ℝ) x (by norm_num [hopfLaxCharFactor])
      (by norm_num [hopfLaxCharFactor]) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    norm_num

/-- The principal argument vanishes at coincident elapsed times, for every gradient
and interpolation parameter in the closed interval. -/
theorem coincident_rotated_argument (p : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (hopfLaxCharRotatedChord 0 0 0 p t).arg = 0 := by
  have hF : 0 < hopfLaxCharFactor 0 0 := by norm_num [hopfLaxCharFactor]
  simpa using (hopfLaxCharRotatedChord_polar p ht hF hF).2

/-- A single choice of potentials works for all interior labels and all *ordered or
reversed* endpoint pairs of an arbitrary real-line HK geodesic. -/
example {γ : ℝ → HKMeasure ℝ} (hγ : Sec2.IsGeodesic γ) :
    ∃ f : ℝ → EReal, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      let α := hopfLaxCharacteristicPlan (γ s) s a b (fun x ↦ dualSourcePotential 1 (f x))
      AdmissiblePlan (γ a) (γ b) α ∧ conePlanCost α = ENNReal.ofReal (hkDistance (γ a) (γ b) ^ 2) := by
  obtain ⟨f, g, h, _, _⟩ := LogEntropyTransport.exists_tightOptimalDualPair
    (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  exact ⟨f, fun _ hs _ ha _ hb ↦ h.characteristicPlan_optimal hγ hs.1 hs.2 ha hb⟩

end EVIPaper.CharacteristicChordChecks
