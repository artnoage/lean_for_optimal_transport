/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec2.MS.IntegralContinuity
import EVIPaper.Inst.Sec5.ActualCompactFlow
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic

/-! codex. Endpoint, discontinuity and axiom checks for the Dini energy minorants. -/

open Set Filter Topology EVIPaper.Sec2

private noncomputable def jump (x : ℝ) : ℝ := if x = 0 then -7 else 2

private theorem jump_lsc : LowerSemicontinuous jump := by
  intro x b hb
  by_cases hx : x = 0
  · have hlow : b < -7 := by simpa [jump, hx] using hb
    exact Eventually.of_forall fun y ↦ by dsimp [jump]; split_ifs <;> linarith
  · filter_upwards [eventually_ne_nhds hx] with y hy
    simpa [jump, hx, hy] using hb

-- The same continuous approximation converges to two different values of a discontinuous energy.
example : ∃ η : ℕ → ℝ → ℝ, (∀ n, Continuous (η n)) ∧
    (∀ r, Monotone fun n ↦ η n r) ∧ (∀ n, η n 0 ≤ -7) ∧
    Tendsto (fun n ↦ η n 0) atTop (𝓝 (-7)) ∧ Tendsto (fun n ↦ η n 1) atTop (𝓝 2) := by
  obtain ⟨_, η, hc, _, hm, hle, hlim⟩ := exists_continuous_minorants_Icc
    (show (0 : ℝ) ≤ 1 by norm_num) (jump_lsc.lowerSemicontinuousOn _)
  exact ⟨η, hc, hm, fun n ↦ by simpa [jump] using hle n 0 (by norm_num),
    by simpa [jump] using hlim 0 (by norm_num), by simpa [jump] using hlim 1 (by norm_num)⟩

-- An arbitrary real function on a singleton satisfies all interval hypotheses.
example (f : ℝ → ℝ) (s : ℝ) : ∃ η : ℕ → ℝ → ℝ, (∀ n, Continuous (η n)) ∧
    Tendsto (fun n ↦ η n s) atTop (𝓝 (f s)) := by
  have hf : LowerSemicontinuousOn f (Icc s s) := by
    simpa using (continuousOn_singleton f s).lowerSemicontinuousOn
  obtain ⟨_, η, hc, _, _, _, hlim⟩ := exists_continuous_minorants_Icc (le_refl s) hf
  exact ⟨η, hc, hlim s (by simp)⟩

-- Even if the energy has infinite positive integral, all the minorants exist.
example : (∃ η : ℕ → ℝ → ℝ, (∀ n, Continuous (η n)) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ η n r) atTop (𝓝 r⁻¹)) ∧
    ¬ IntervalIntegrable (fun r : ℝ ↦ r⁻¹) MeasureTheory.volume 0 1 := by
  have hf : LowerSemicontinuousOn (fun r : ℝ ↦ r⁻¹) (Icc (0 : ℝ) 1) := by
    intro r _
    by_cases hr : r = 0
    · subst r
      intro b hb
      have hb₀ : b < 0 := by simpa using hb
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hb₀.trans_le (inv_nonneg.mpr hy.1)
    · exact (continuousAt_inv₀ hr).continuousWithinAt.lowerSemicontinuousWithinAt
  obtain ⟨_, η, hc, _, _, _, hlim⟩ := exists_continuous_minorants_Icc zero_le_one hf
  refine ⟨⟨η, hc, hlim⟩, ?_⟩
  rw [intervalIntegrable_inv_iff]
  norm_num [uIcc]

#print axioms EVIPaper.Sec2.exists_lipschitz_minorants_of_isCompact
#print axioms EVIPaper.Sec2.exists_continuous_minorants_Icc
#print axioms EVIPaper.Sec2.IsEVISolutionDini.lowerSemicontinuousOn_energy_toReal

/-! Author: codex. Infinite-derivative and right-endpoint regressions for §130. -/

namespace DiniMinorantChecks

open EVIPaper.Sec2 Set Filter Topology MeasureTheory

/-- An upper Dini derivative equal to negative infinity supplies every finite eventual
slope bound. No finite derivative, or lower bound on the slopes, is assumed. -/
theorem bottom_derivative_slopes {f : ℝ → ℝ} {x : ℝ}
    (h : upperRightDini f x = ⊥) (r : ℝ) :
    ∀ᶠ z in 𝓝[>] x, slope f x z < r := by
  apply eventually_slope_lt_of_upperRightDini_lt
  rw [h]
  exact EReal.bot_lt_coe r

/-- Equal endpoints need no continuity or derivative information away from that point. -/
theorem comparison_equal_times (f h : ℝ → ℝ) (a : ℝ) :
    f a ≤ f a + ∫ r in a..a, h r := by
  apply le_add_integral_of_upperRightDini le_rfl
    (by simpa only [Icc_self] using continuousOn_singleton f a)
    (by simpa only [Icc_self] using continuousOn_singleton h a)
  intro x hx
  exact False.elim (not_lt_of_ge hx.1 hx.2)

/-- The forcing term really may fail right continuity at the terminal endpoint. -/
theorem discontinuous_after_endpoint :
    let h : ℝ → ℝ := fun x ↦ if x ≤ 1 then 0 else 1
    ¬ ContinuousWithinAt h (Ioi 1) 1 ∧ (0 : ℝ) ≤ 0 + ∫ r in (0 : ℝ)..1, h r := by
  intro h
  have hr : Tendsto h (𝓝[>] 1) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [h, ite_eq_right (not_le.mpr (show 1 < x from hx))]
  refine ⟨?_, ?_⟩
  · intro hc
    have he := tendsto_nhds_unique hr hc
    norm_num [h] at he
  · have hc : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) := continuousOn_const
    have hh : ContinuousOn h (Icc (0 : ℝ) 1) :=
      hc.congr (fun x hx ↦ by simp only [h, ite_eq_left hx.2])
    apply le_add_integral_of_upperRightDini (by norm_num) continuousOn_const hh
    intro x hx
    simp [upperRightDini, h, hx.2.le]

#print axioms eventually_slope_lt_of_upperRightDini_lt
#print axioms le_add_integral_of_upperRightDini
#print axioms dini_le_twice_sub_of_half_mul_add_le
#print axioms IsEVISolutionDini.continuous_minorant_integral
#print axioms IsEVISolutionDini.integral_minorant_le
#print axioms bottom_derivative_slopes
#print axioms comparison_equal_times
#print axioms discontinuous_after_endpoint

end DiniMinorantChecks

/-! codex. The energy three at the origin and infinity elsewhere tests both
observer conventions against an actual stationary solution, including a zero-length
time interval and the assigned initial value. -/

namespace EVIPaper.Sec2.DiniIntegralChecks

open Filter Set MeasureTheory Topology

private noncomputable def wall (x : ℝ) : EReal := if x = 0 then ((3 : ℝ) : EReal) else ⊤

private theorem wall_neverBot : NeverBot wall := by
  intro x
  by_cases hx : x = 0 <;> simp [wall, hx]

private theorem wall_lsc : LowerSemicontinuous wall := by
  intro x b hbx
  by_cases hx : x = 0
  · have hb : b < ((3 : ℝ) : EReal) := by simpa only [wall, ite_eq_left hx] using hbx
    exact Eventually.of_forall fun y ↦ by
      by_cases hy : y = 0
      · simpa only [wall, ite_eq_left hy] using hb
      · simpa only [wall, ite_eq_right hy] using hb.trans (EReal.coe_lt_top _)
  · have hb : b < ⊤ := by simpa only [wall, ite_eq_right hx] using hbx
    have hN : ({0} : Set ℝ)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hx
    filter_upwards [hN] with y hy
    simpa only [wall, ite_eq_right (show y ≠ 0 from hy)] using hb

private theorem stationary : IsEVISolutionDini wall 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨fun _ _ ↦ ?_, continuousOn_const, fun w hw _ _ ↦ ?_⟩
  · simp [dom, wall]
  · have he : w = 0 := by
      by_contra hw'
      simp [dom, wall, hw'] at hw
    subst w
    simp [upperRightDini, wall]

/-- Genuine top-valued observers obey the extended EVI. Substituting their real
projection in the finite-observer inequality would be false, as the positive energy shows. -/
example :
    IsEVISolution wall 0 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      IntervalIntegrable (fun _ : ℝ ↦ (wall 0).toReal) volume 1 1 ∧
      upperRightDini (fun _ : ℝ ↦ 1 / 2 * dist (0 : ℝ) 1 ^ 2) 1 +
        ((0 / 2 * dist (0 : ℝ) 1 ^ 2 : ℝ) : EReal) ≤ wall 1 - wall 0 ∧
      ¬ EVIInequality wall 0 (fun _ : ℝ ↦ (0 : ℝ)) 1 1 2 := by
  have hi := stationary.isEVISolution wall_neverBot wall_lsc
  refine ⟨hi, hi.intervalIntegrable 1 1 zero_lt_one le_rfl,
    stationary.evi_all_observers wall_neverBot 1 zero_lt_one, ?_⟩
  norm_num [EVIInequality, wall, intervalIntegral.integral_const, smul_eq_mul]

/-- No curve can supply finite positive-time values for the identically top energy. -/
example (u : ℝ → ℝ) (lam : ℝ) : ¬ IsEVISolutionDini (fun _ : ℝ ↦ ⊤) lam u := by
  intro hu
  simpa [dom] using hu.mem_dom 1 zero_lt_one

/-- The positive-time limit at zero need not agree with a separately assigned value. -/
example :
    let u := fun t : ℝ ↦ if t = 0 then (1 : ℝ) else 0
    StartsAt u 0 ∧ ¬ ContinuousOn u (Ici (0 : ℝ)) := by
  intro u
  have he : u =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with r hr
    exact ite_eq_right (ne_of_gt hr)
  have hstart : StartsAt u 0 := (tendsto_congr' he).mpr tendsto_const_nhds
  refine ⟨hstart, fun hc ↦ ?_⟩
  have hc₀ : ContinuousWithinAt u (Ici (0 : ℝ)) 0 := hc 0 (Set.mem_Ici.mpr (le_refl 0))
  have hassign : StartsAt u (u 0) := continuousWithinAt_Ioi_iff_Ici.mpr hc₀
  have h := tendsto_nhds_unique hstart hassign
  norm_num [u] at h

#print axioms integrable_and_tendsto_integral_of_monotone_bounded
#print axioms upperRightDini_const_mul
#print axioms IsEVISolutionDini.evi_all_observers
#print axioms IsEVISolutionDini.continuousOn_Ici
#print axioms isEVISolutionDini_and_startsAt_iff_all_observers
#print axioms IsEVISolutionDini.intervalIntegrable_and_evi
#print axioms IsEVISolutionDini.isEVISolution
#print axioms isEVISolutionDini_iff_isEVISolution

end EVIPaper.Sec2.DiniIntegralChecks

namespace DiniCompactChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 Set MeasureTheory

/-- The original complete-trajectory EVI with every extended-real observer,
together with uniqueness starting from every point of the same flow. -/
private def HasDiniTrajectories {Y : Type*} [MetricSpace Y]
    (φ : Y → EReal) (lam : ℝ) (F : ℝ → Y → Y) : Prop :=
  (∀ x : Y, ContinuousOn (fun r ↦ F r x) (Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 < t → F t x ∈ dom φ) ∧
    ∀ (w : Y) (t : ℝ), 0 < t →
      upperRightDini (fun r ↦ 1 / 2 * dist (F r x) w ^ 2) t +
        ((lam / 2 * dist (F t x) w ^ 2 : ℝ) : EReal) ≤ φ w - φ (F t x)) ∧
  ∀ (x : Y) (u : ℝ → Y), IsEVISolutionDini φ lam u → StartsAt u x →
    ∀ t : ℝ, 0 < t → u t = F t x

private theorem sameFlowDini {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ}
    {F : ℝ → Y → Y} (hF : FiniteEnergyMMFlow φ lam F) (hb : NeverBot φ)
    (hl : LowerSemicontinuous φ) : HasDiniTrajectories φ lam F := by
  refine ⟨fun x ↦ ?_, fun x _ hu hs _ ht ↦ hF.flow.unique_dini hb hl hu (mem_univ x) hs ht⟩
  have h₀ : StartsAt (fun t ↦ F t x) (F 0 x) := by
    rw [hF.flow.map_zero x (mem_univ x)]
    exact hF.flow.startsAt x (mem_univ x)
  exact (isEVISolutionDini_and_startsAt_iff_all_observers hb).mp
    ⟨(hF.flow.solution x (mem_univ x)).isEVISolutionDini hb hl, h₀⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (reference : Measure K) [IsFiniteMeasure reference] [reference.IsOpenPosMeasure]
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) {lam : ℝ}

/-- The identical HK flow satisfies the complete Dini EVI and all 4cg estimates. -/
theorem actualHK :
    let φ := fun z : HKMeasure K ↦ relaxedEnergy E hE reference z
      (energyNegative_ne_top_of_finite_reference hE reference z)
    WeaklyGeodesicallyConvex φ lam → ∃ F, FiniteEnergyMMFlow φ lam F ∧
      HasDiniTrajectories φ lam F := by
  intro φ hw
  obtain ⟨⟨F, hF⟩, _⟩ := cp_main_hk_finite_energy reference hE hw
  exact ⟨F, hF, sameFlowDini hF (fun z ↦ relaxedEnergy_ne_bot E hE reference z _)
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference hE)⟩

/-- The identical SHK flow satisfies the complete Dini EVI and all 4cg estimates. -/
theorem actualSHK :
    let φ := fun z : SHKMeasure K ↦ relaxedEnergy E hE reference z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference z.toHKMeasure)
    WeaklyGeodesicallyConvex φ lam → ∃ F, FiniteEnergyMMFlow φ lam F ∧
      HasDiniTrajectories φ lam F := by
  intro φ hw
  obtain ⟨⟨F, hF⟩, _⟩ := cp_main_shk_finite_energy reference hE hw
  exact ⟨F, hF, sameFlowDini hF (fun z ↦ relaxedEnergy_ne_bot E hE reference z.toHKMeasure _)
    (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite reference hE)⟩

#print axioms actualHK
#print axioms actualSHK
#print axioms EVIPaper.Sec2.isEVIFlow_iff_dini_trajectories
#print axioms EVIPaper.Sec2.IsEVIFlow.unique_dini

end DiniCompactChecks

namespace EVIPaper.Sec2.DiniIntegralChecks

open Filter Set MeasureTheory Topology

/-- codex. Projecting infinite energies to zero without a.e. finiteness admits a discontinuous
curve. It stays one unit from the only observer at every time, including the isolated jump. -/
private theorem projected_integrals_admit_jump :
    ∃ (u : ℝ → ℝ), IsProperLSC wall ∧
      (∀ a b : ℝ, IntervalIntegrable (fun r ↦ (wall (u r)).toReal) volume a b) ∧
      (∀ w ∈ dom wall, ∀ a b : ℝ, IntervalIntegrable (fun r ↦ dist (u r) w ^ 2) volume a b) ∧
      (∀ w ∈ dom wall, ∀ {a b : ℝ}, a < b → EVIInequality wall 0 u w a b) ∧
      (¬ ∀ᵐ r : ℝ, 0 < r → u r ∈ dom wall) ∧ ¬ ContinuousOn u (Ioi 0) := by
  let u (r : ℝ) : ℝ := if r = 1 then -1 else 1
  have onlyObserver (w : ℝ) (hw : w ∈ dom wall) : w = 0 := by
    by_contra hn
    simp [dom, wall, hn] at hw
  have hne (r : ℝ) : u r ≠ 0 := by by_cases hr : r = 1 <;> simp [u, hr]
  have hproj (r : ℝ) : (wall (u r)).toReal = 0 := by simp [wall, hne]
  have hd (r : ℝ) : dist (u r) 0 ^ 2 = 1 := by
    by_cases hr : r = 1 <;> norm_num [u, hr, Real.dist_eq]
  refine ⟨u, ⟨wall_neverBot, ⟨0, by simp [dom, wall]⟩, wall_lsc⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [hproj]
    exact intervalIntegrable_const
  · intro w hw a b
    obtain rfl := onlyObserver w hw
    simp only [hd]
    exact intervalIntegrable_const
  · intro w hw a b hab
    obtain rfl := onlyObserver w hw
    simp only [EVIInequality, hd, hproj]
    norm_num [wall]
    linarith
  · intro h
    obtain ⟨r, hr, hrf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
      (s := Ioo (0 : ℝ) 1) (by simp) (ae_restrict_of_ae h)
    exact hne r (onlyObserver (u r) (hrf hr.1))
  · intro hc
    have he : u =ᶠ[𝓝[>] (1 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1)] with r hr
      exact ite_eq_right (ne_of_gt hr)
    have hplus : Tendsto u (𝓝[>] (1 : ℝ)) (𝓝 1) := (tendsto_congr' he).mpr tendsto_const_nhds
    have hc₁ := hc.continuousAt (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    have h := tendsto_nhds_unique hplus (hc₁.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [u] at h

#print axioms continuousOn_of_integrated_evi
#print axioms prelim_EVIprop_iff_integrated_evi
#print axioms projected_integrals_admit_jump

end EVIPaper.Sec2.DiniIntegralChecks
