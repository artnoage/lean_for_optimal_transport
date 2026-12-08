module

public import EVIPaper.Sec8.RegularityApplications

/-!
# Positive-time regularity of EVI trajectories

A shift to half the left endpoint puts the initial value inside the effective domain.
The finite-energy Lipschitz estimate then covers the original closed observation interval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 MeasureTheory
open scoped NNReal

/-- The positive-time local Lipschitz and absolute continuity clause of MS-I Theorem 3.5.
The initial value can lie anywhere in the closure of the domain. -/
theorem evi_regular_positive {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {u : ℝ → X}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hu : IsEVISolution φ lam u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧ AbsolutelyContinuousOnInterval u a b := by
  let d := a / 2
  have hd : 0 < d := half_pos ha
  let v := fun t ↦ u (t + d)
  have hv : IsEVISolution φ lam v := hu.shift hd.le
  have hv0 : v 0 ∈ dom φ := by simpa [v] using hu.mem_dom d hd
  have hvstart : StartsAt v (v 0) := by simpa [v] using hu.startsAt_shift hd
  have hbase := EVIPaper.Sec8.isBaseSolution_of_finiteEnergyEVI hv hbot hlsc hvstart hv0
  have hvL := hbase.sub_restrict_lipschitzOn hbot hlsc (b := b - d) hd
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K v (Icc d (b - d)) := ⟨_, hvL⟩
  have hsub {t : ℝ} (ht : t ∈ Icc a b) : t - d ∈ Icc d (b - d) :=
    ⟨by dsimp [d]; linarith only [ht.1], sub_le_sub_right ht.2 d⟩
  have huL : LipschitzOnWith K u (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [v, sub_add_cancel, Real.dist_eq, sub_sub_sub_cancel_right] using
      hK.dist_le_mul (s - d) (hsub hs) (t - d) (hsub ht)
  exact ⟨⟨K, huL⟩, (uIcc_of_le hab ▸ huL :
    LipschitzOnWith K u (uIcc a b)).absolutelyContinuousOnInterval⟩

end CurvatureSign
