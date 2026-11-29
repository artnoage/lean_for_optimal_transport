module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FarCut
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.M.FiniteProkhorov
public import EVIPaper.Found.R.EnergyDomination
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec6.Minimiser

/-! codex. Tightness of sequences of actual HK and SHK measures and existence of exact
HK minimisers on proper metric bases (Lemma `hk:minimiser`). -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

namespace HKMeasure

/-- Mass outside the open ball of radius `r` about `o`. -/
noncomputable def ballTail (o : X) (r : ℝ) (μ : HKMeasure X) : ℝ :=
  ((μ.toFiniteMeasure : Measure X) (Metric.ball o r)ᶜ).toReal

theorem ballTail_nonneg (o : X) (r : ℝ) (μ : HKMeasure X) : 0 ≤ ballTail o r μ :=
  ENNReal.toReal_nonneg

/-- Balls exhaust the base, so each fixed finite measure has vanishing tail. -/
theorem tendsto_ballTail [BorelSpace X] (o : X) (μ : HKMeasure X) :
    Tendsto (fun r ↦ ballTail o r μ) atTop (𝓝 0) := by
  let m : Measure X := μ.toFiniteMeasure
  have hempty : (⋂ r : ℝ, (Metric.ball o r)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_iInter.mp hx (dist x o + 1)) (Metric.mem_ball.mpr (lt_add_one _))
  have h := tendsto_measure_iInter_atTop (μ := m) (s := fun r : ℝ ↦ (Metric.ball o r)ᶜ)
    (fun _ ↦ Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet)
    (fun _ _ hrs ↦ compl_subset_compl.mpr (Metric.ball_subset_ball hrs))
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

variable [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]

/-- Bounded total mass and eventually small open-ball tails give an HK-convergent subsequence. -/
theorem exists_subseq_of_ballTail (o : X) (v : ℕ → HKMeasure X)
    (hmass : ∃ C : ℝ, ∀ j, hkSpace.mass (v j) ≤ C)
    (htight : ∀ η : ℝ, 0 < η → ∃ r : ℝ, ∀ᶠ j in atTop, ballTail o r (v j) ≤ η) :
    ∃ z : HKMeasure X, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j ↦ v (ψ j)) atTop (𝓝 z) := by
  let u (j : ℕ) := (v j).toFiniteMeasure
  obtain ⟨C, hC⟩ := hmass
  have hm : ∀ μ ∈ range u, μ.mass ≤ C.toNNReal := by
    rintro _ ⟨j, rfl⟩
    change ((u j).mass : ℝ) ≤ C.toNNReal
    exact (hC j).trans (Real.le_coe_toNNReal _)
  have hc := FiniteMeasureOps.isCompact_closure_of_closedBall_tails C.toNNReal hm o (by
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨0, fun _ _ ↦ htop ▸ le_top⟩
    have hpos := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨r₀, hr₀⟩ := htight ε.toReal hpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp hr₀
    have hfirst : ∀ᶠ r : ℝ in atTop, ∀ j ∈ Finset.range N, ballTail o r (v j) ≤ ε.toReal :=
      (eventually_all_finset _).mpr fun j _ ↦
        ((tendsto_ballTail o (v j)).eventually (gt_mem_nhds hpos)).mono fun _ hr ↦ hr.le
    obtain ⟨r, hfirst, hr⟩ := (hfirst.and (eventually_ge_atTop r₀)).exists
    refine ⟨r, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hbound {s : ℝ} (hs : s ≤ r) (hb : ballTail o s (v j) ≤ ε.toReal) :
        (u j).toMeasure (Metric.closedBall o r)ᶜ ≤ ε := by
      refine (measure_mono (compl_subset_compl.mpr
        ((Metric.ball_subset_ball hs).trans Metric.ball_subset_closedBall))).trans ?_
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp hb
    by_cases hj : j < N
    · exact hbound le_rfl (hfirst j (Finset.mem_range.mpr hj))
    · exact hbound hr (hN j (le_of_not_gt hj)))
  let _ := FiniteMeasureOps.metrizableSpace_finiteMeasure (X := X)
  obtain ⟨z, -, ψ, hψ, hlim⟩ := hc.isSeqCompact (fun j ↦ subset_closure (mem_range_self j))
  exact ⟨⟨z⟩, ψ, hψ, (narrowHomeomorph.symm.continuous.tendsto z).comp hlim⟩

end HKMeasure

namespace SHKMeasure

variable [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]

/-- Eventually small open-ball tails give an SHK-convergent subsequence of probabilities. -/
theorem exists_subseq_of_ballTail (o : X) (v : ℕ → SHKMeasure X)
    (htight : ∀ η : ℝ, 0 < η → ∃ r : ℝ,
      ∀ᶠ j in atTop, HKMeasure.ballTail o r (v j).toHKMeasure ≤ η) :
    ∃ z : SHKMeasure X, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j ↦ v (ψ j)) atTop (𝓝 z) := by
  obtain ⟨μ, ψ, hψ, hlim⟩ := HKMeasure.exists_subseq_of_ballTail o (fun j ↦ (v j).toHKMeasure)
    ⟨1, fun j ↦ (sphere.mass_toM (v j)).le⟩ htight
  obtain ⟨z, rfl⟩ := isClosed_range_toHKMeasure.mem_of_tendsto hlim
    (Eventually.of_forall fun j ↦ mem_range_self (v (ψ j)))
  exact ⟨z, ψ, hψ, isUniformEmbedding_toHKMeasure.isEmbedding.isInducing.tendsto_nhds_iff.mpr hlim⟩

end SHKMeasure

namespace Sec6

open Sec2

variable [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m] (hball : ∀ (x : X) (r : ℝ), m (Metric.closedBall x r) ≠ ⊤)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e0 : ℝ} (he0 : (e0 : EReal) ≤ slopeZero E)

/-- The tightness interface of Lemma `hk:minimiser` for actual measures. On a nonempty base
the cut restricts to an open ball. On an empty base all measures coincide. -/
noncomputable def tightInterface_measure :
    TightInterface HKMeasure.hkSpace (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he0)) e0 := by
  classical
  let φ (μ : HKMeasure X) := relaxedEnergy E hE m μ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he0)
  have hge (μ : HKMeasure X) : ((e0 * HKMeasure.hkSpace.mass μ : ℝ) : EReal) ≤ φ μ :=
    relaxedEnergy_mass_lower hE m μ _ he0
  have hlsc : LowerSemicontinuous φ :=
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_ball m hball hE he0).1
  by_cases hX : Nonempty X
  · let o := hX.some
    let cut (r : ℝ) (μ : HKMeasure X) : HKMeasure X :=
      ⟨μ.toFiniteMeasure.restrict (Metric.ball o r)⟩
    refine {
      far := HKMeasure.ballTail o
      cut := cut
      far_nonneg := HKMeasure.ballTail_nonneg o
      far_tendsto := HKMeasure.tendsto_ballTail o
      energy_ge := hge
      lsc := hlsc
      farcut := fun μ₀ μ r _ ↦ hkDistance_farCut_ball o r μ₀ μ
      cut_energy := ?_
      compact := HKMeasure.exists_subseq_of_ballTail o }
    intro r μ hμ
    have hcut : cut r μ ∈ dom φ :=
      relaxedEnergy_lt_top_of_dominated hE m (ν := cut r μ) (μ := μ) Measure.restrict_le_self he0 hμ
    refine ⟨hcut, ?_⟩
    have hreal (ν : HKMeasure X) (hν : ν ∈ dom φ) : ((φ ν).toReal : EReal) = φ ν :=
      EReal.coe_toReal hν.ne (relaxedEnergy_ne_bot E hE m ν _)
    change (φ (cut r μ)).toReal + e0 * HKMeasure.ballTail o r μ ≤ (φ μ).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, hreal _ hcut, hreal _ hμ]
    exact relaxedEnergy_restrict_add_le hE m μ Metric.isOpen_ball.measurableSet he0
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Subsingleton (HKMeasure X) :=
      ⟨fun μ ν ↦ HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective
        (Subsingleton.elim μ.toFiniteMeasure.toMeasure ν.toFiniteMeasure.toMeasure))⟩
    refine {
      far := fun _ _ ↦ 0
      cut := fun _ μ ↦ μ
      far_nonneg := fun _ _ ↦ le_rfl
      far_tendsto := fun _ ↦ tendsto_const_nhds
      energy_ge := hge
      lsc := hlsc
      farcut := by simp
      cut_energy := fun _ _ hμ ↦ ⟨hμ, by simp⟩
      compact := fun v _ _ ↦ ⟨v 0, id, strictMono_id, ?_⟩ }
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)

include hball in
/-- Lemma `hk:minimiser` on a proper metric base with ball-finite reference, for every
initial finite measure and every time step satisfying the coercivity inequality. -/
theorem hk_minimiser_measure {τ : ℝ} (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e0) (μ₀ : HKMeasure X) :
    ∃ μ : HKMeasure X, IsMMStep (fun ν ↦ relaxedEnergy E hE m ν
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν he0)) τ μ₀ μ :=
  hk_minimiser (tightInterface_measure m hball hE he0) hτ hκ μ₀

/-- Even when the initial energy is infinite, every HK minimiser has finite energy:
the zero measure is a competitor of finite cost. -/
theorem hk_minimiser_measure_mem_dom {τ : ℝ} {μ₀ μ : HKMeasure X}
    (hmin : IsMMStep (fun ν ↦ relaxedEnergy E hE m ν
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν he0)) τ μ₀ μ) :
    μ ∈ dom (fun ν ↦ relaxedEnergy E hE m ν
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν he0)) := by
  by_contra h
  change ¬relaxedEnergy E hE m μ _ < ⊤ at h
  have ht := not_lt_top_iff.mp h
  have hcomp := hmin (⟨0⟩ : HKMeasure X)
  simp only [mmFunctional, ht, EReal.top_add_coe, relaxedEnergy_zero m hE, zero_add] at hcomp
  exact (EReal.coe_lt_top _).not_ge hcomp

/-- Lemma `hk:minimiser` with the manuscript's initial slope and induced Lebesgue reference,
on every closed Euclidean subdomain, including the empty set. -/
theorem hk_minimiser_measure_subdomain {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (mV : Measure V)
    [mV.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω) (h₀ : slopeZero E ≠ ⊥)
    {τ : ℝ} (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * (slopeZero E).toReal) (μ₀ : HKMeasure Ω) :
    letI := ProperSpace.of_isClosed hΩ
    letI := sigmaFinite_subdomainReference hΩ.measurableSet mV
    ∃ μ : HKMeasure Ω, IsMMStep (fun ν ↦ relaxedEnergy E hE (mV.comap Subtype.val) ν
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ ν h₀)) τ μ₀ μ := by
  let _ := ProperSpace.of_isClosed hΩ
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet mV
  exact hk_minimiser_measure _ (subdomainReference_closedBall_ne_top mV hΩ) hE
    (EReal.coe_toReal_le h₀) hτ hκ μ₀

end Sec6

end EVIPaper
