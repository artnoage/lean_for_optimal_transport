module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.DiniEnergyApproximation
public import EVIPaper.Sec2.MS.DiniMinorant
public import EVIPaper.Sec2.MS.DiniIntegralLimit
public import EVIPaper.Sec2.MS.DiniExtendedObservers

/-! codex. The pointwise Dini EVI yields the local integrability of the energy
and the integrated EVI for the same continuous, domain-valued trajectory. -/

@[expose] public section

namespace EVIPaper.Sec2

open MeasureTheory Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ} {u : ℝ → X}

/-- A finite-energy observer bounds the integrals of all continuous energy minorants.
Monotone convergence then gives both integrability and the inequality on the closed
time interval, including its degenerate case. -/
theorem IsEVISolutionDini.intervalIntegrable_and_evi (hu : IsEVISolutionDini φ lam u)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {w : X} (hw : w ∈ dom φ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r ↦ (φ (u r)).toReal) volume s t ∧ EVIInequality φ lam u w s t := by
  let f (r : ℝ) := (φ (u r)).toReal
  let μ := volume.restrict (Ioc s t)
  let B := (t - s) * (φ w).toReal -
    (1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2) -
    ∫ r in s..t, lam / 2 * dist (u r) w ^ 2
  obtain ⟨_, η, hη, _, hm, hminor, hlim⟩ :=
    exists_continuous_minorants_Icc hst (hu.lowerSemicontinuousOn_energy_toReal hbot hlsc hs)
  have hmem : ∀ᵐ r ∂μ, r ∈ Icc s t :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := t))).mono
      fun _ hr ↦ ⟨hr.1.le, hr.2⟩
  have hb (n : ℕ) : ∫ r, η n r ∂μ ≤ B := by
    simpa only [μ, B, intervalIntegral.integral_of_le hst] using
      hu.integral_minorant_le hw hs hst (hη n).continuousOn (hminor n)
  have hiη (n : ℕ) : Integrable (η n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp ((hη n).intervalIntegrable s t)
  obtain ⟨hi, hIntLim⟩ := integrable_and_tendsto_integral_of_monotone_bounded (f := f) hiη
    (Eventually.of_forall hm) (hmem.mono fun r hr ↦ hlim r hr) hb
  have hi' : IntervalIntegrable f volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi
  have hB : (∫ r in s..t, f r) ≤ B := by
    rw [intervalIntegral.integral_of_le hst]
    exact le_of_tendsto' hIntLim hb
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hs.trans_le hr.1
  have hd : ContinuousOn (fun r ↦ dist (u r) w ^ 2) (Icc s t) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hi₂ : IntervalIntegrable (fun r ↦ lam / 2 * dist (u r) w ^ 2) volume s t :=
    (hd.intervalIntegrable_of_Icc hst).const_mul _
  refine ⟨hi', ?_⟩
  unfold EVIInequality
  rw [intervalIntegral.integral_add hi' hi₂]
  dsimp only [B, f] at hB
  linarith

/-- The upper-right-Dini EVI implies the integrated EVI under the standing lower
semicontinuity and no-bottom hypotheses alone. The observer at the start of the
interval supplies energy integrability even before a comparison observer is fixed. -/
theorem IsEVISolutionDini.isEVISolution (hu : IsEVISolutionDini φ lam u)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) : IsEVISolution φ lam u :=
  ⟨hu.mem_dom, hu.continuousOn,
    fun s _ hs hst ↦ (hu.intervalIntegrable_and_evi hbot hlsc (hu.mem_dom s hs) hs hst).1,
    fun _ hw _ _ hs hst ↦ (hu.intervalIntegrable_and_evi hbot hlsc hw hs hst.le).2,
    Subset.rfl⟩

/-- Equivalence of the project's pointwise Dini and integrated predicates for
continuous trajectories with finite energy at positive times. -/
theorem isEVISolutionDini_iff_isEVISolution (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) :
    IsEVISolutionDini φ lam u ↔ IsEVISolution φ lam u :=
  ⟨fun h ↦ h.isEVISolution hbot hlsc, fun h ↦ h.isEVISolutionDini hbot hlsc⟩

/-- The semigroup, initial values and maps of a flow are the same for the
differential and integral definitions in the manuscript. -/
theorem isEVIFlow_iff_dini_trajectories (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {D : Set X} {F : ℝ → X → X} :
    IsEVIFlow φ lam D F ↔
      (∀ t : ℝ, 0 ≤ t → MapsTo (F t) D D) ∧ (∀ x ∈ D, F 0 x = x) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ D, F (s + t) x = F s (F t x)) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousOn (F t) D) ∧
      (∀ x ∈ D, IsEVISolutionDini φ lam (fun t ↦ F t x)) ∧
      ∀ x ∈ D, StartsAt (fun t ↦ F t x) x := by
  constructor
  · intro h
    exact ⟨h.mapsTo, h.map_zero, h.semigroup, h.continuousOn,
      fun x hx ↦ (h.solution x hx).isEVISolutionDini hbot hlsc, h.startsAt⟩
  · rintro ⟨hm, h₀, hsg, hc, hsol, hs⟩
    exact ⟨hm, h₀, hsg, hc, fun x hx ↦ (hsol x hx).isEVISolution hbot hlsc, hs⟩

/-- A positive-time Dini solution with the prescribed starting limit agrees
with the same trajectory of the integral EVI flow. -/
theorem IsEVIFlow.unique_dini {Y : Type*} [MetricSpace Y] {ψ : Y → EReal}
    {D : Set Y} {F : ℝ → Y → Y} (hF : IsEVIFlow ψ lam D F) (hbot : NeverBot ψ)
    (hlsc : LowerSemicontinuous ψ) {v : ℝ → Y} (hv : IsEVISolutionDini ψ lam v)
    {x : Y} (hx : x ∈ D) (hstart : StartsAt v x) {t : ℝ} (ht : 0 < t) : v t = F t x :=
  evi_unique (hv.isEVISolution hbot hlsc) (hF.solution x hx) hstart (hF.startsAt x hx) ht

end EVIPaper.Sec2
