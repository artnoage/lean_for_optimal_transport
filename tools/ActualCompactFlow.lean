/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.ActualCompactFlow
import EVIPaper.Inst.Sec4.ReactionEnergy
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! codex. Strict application check of the public compact flow and weak-to-strong results. -/

#print axioms EVIPaper.Sec5.HasCompactRegularFlow
#print axioms EVIPaper.Sec5.cp_invariance_hk_abstract
#print axioms EVIPaper.Sec5.cp_invariance_shk_abstract
#print axioms EVIPaper.Sec5.cp_main_hk_flow
#print axioms EVIPaper.Sec5.cp_main_shk_flow
#print axioms EVIPaper.Sec5.cp_weakstrong_hk
#print axioms EVIPaper.Sec5.cp_weakstrong_shk

namespace PrintedHKObserverCheck
open MeasureTheory Set Filter EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem reference_full_support {S : Set E} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hi : (interior S).Nonempty) (m : Measure E) [m.IsOpenPosMeasure] :
    (m.comap ((↑) : S → E)).IsOpenPosMeasure := by
  constructor
  intro U hu hU
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x, hx⟩ := hU
  have hcl : (x : E) ∈ closure (interior S) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure x.property
  have hne : (V ∩ interior S).Nonempty := (mem_closure_iff.mp hcl) V hv hx
  rw [(MeasurableEmbedding.subtype_coe hS.measurableSet).comap_apply, image_preimage_eq_inter_range,
    Subtype.range_coe]
  exact ((hv.inter isOpen_interior).measure_pos m hne).trans_le
    (measure_mono (inter_subset_inter_right _ interior_subset)) |>.ne'


/-- codex. Right continuity at zero under precisely the compact theorem's printed
lower semicontinuity and convexity assumptions on the closed half-line. -/
theorem energyDensity_of_printed {F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F)
    (hl : LowerSemicontinuousOn F (Ici 0)) (hz : F 0 = 0) : IsEnergyDensity F := by
  refine ⟨hc, hz, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    exact (lowerSemicontinuousWithinAt_iff.mp (hl 0 (by simp))) a ha
  · intro b hb
    have hb' : 0 < b := by simpa only [hz] using hb
    have hlim : Tendsto (fun t : ℝ ↦ t * F 1) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (0 * F 1)) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    have hu := hlim.eventually_lt_const (by simpa only [zero_mul] using hb')
    have hn : ∀ᶠ t : ℝ in 𝓝[Ici (0 : ℝ)] 0, t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hu, self_mem_nhdsWithin, hn] with t ht hzero hone
    have he := hc.2 (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (sub_nonneg.mpr hone.le) hzero
      (by ring : 1 - t + t = 1)
    exact (by simpa only [smul_eq_mul, hz, mul_zero, mul_one, zero_add] using he :
      F t ≤ t * F 1).trans_lt ht

/-- codex. Both compact flow and weak-to-strong implications under the literal
energy hypotheses and the restricted ambient Haar reference. -/
theorem printed_compact_flow {S : Set E} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hi : (interior S).Nonempty) (m : Measure E) [m.IsAddHaarMeasure]
    {F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F) (hl : LowerSemicontinuousOn F (Ici 0))
    (hz : F 0 = 0) (lam : ℝ) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let ref := m.comap ((↑) : S → E)
    letI : IsFiniteMeasure ref := EVIPaper.finiteMeasure_comap_compact m hS
    let hF := energyDensity_of_printed hc hl hz
    let φ := fun z : HKMeasure S ↦ relaxedEnergy F hF ref z
      (energyNegative_ne_top_of_finite_reference hF ref z)
    let ψ := fun z : SHKMeasure S ↦ φ z.toHKMeasure
    (WeaklyGeodesicallyConvex φ lam →
      HasCompactRegularFlow φ lam (regularSet φ (fun j ↦ {z | recoveryDensityClass ref j z})) ∧
      StronglyGeodesicallyConvex φ lam) ∧
    (WeaklyGeodesicallyConvex ψ lam →
      HasCompactRegularFlow ψ lam (regularSet ψ (fun j ↦ {z | recoveryDensityClass ref j z.toHKMeasure})) ∧
      StronglyGeodesicallyConvex ψ lam) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ref := m.comap ((↑) : S → E)
  let : IsFiniteMeasure ref := EVIPaper.finiteMeasure_comap_compact m hS
  let : ref.IsOpenPosMeasure := reference_full_support hS hcv hi m
  let hF := energyDensity_of_printed hc hl hz
  exact ⟨fun hw ↦ ⟨cp_main_hk_flow ref hF hw, cp_weakstrong_hk ref hF hw⟩,
    fun hw ↦ ⟨cp_main_shk_flow ref hF hw, cp_weakstrong_shk ref hF hw⟩⟩

#print axioms energyDensity_of_printed
#print axioms printed_compact_flow

/-- codex. Both finite-energy conclusions under the printed density and ambient reference. -/
theorem printed_finite_energy {S : Set E} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hi : (interior S).Nonempty) (m : Measure E) [m.IsAddHaarMeasure]
    {F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F) (hl : LowerSemicontinuousOn F (Ici 0))
    (hz : F 0 = 0) (lam : ℝ) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let ref := m.comap ((↑) : S → E)
    letI : IsFiniteMeasure ref := EVIPaper.finiteMeasure_comap_compact m hS
    let hF := energyDensity_of_printed hc hl hz
    let φ := fun z : HKMeasure S ↦ relaxedEnergy F hF ref z
      (energyNegative_ne_top_of_finite_reference hF ref z)
    let ψ := fun z : SHKMeasure S ↦ φ z.toHKMeasure
    (WeaklyGeodesicallyConvex φ lam →
      (∃ F, FiniteEnergyMMFlow φ lam F) ∧
      ∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom φ,
        ∃ U : ℕ → HKMeasure S, U 0 = x ∧ IsMMScheme φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u) ∧
    (WeaklyGeodesicallyConvex ψ lam →
      (∃ F, FiniteEnergyMMFlow ψ lam F) ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom ψ,
        ∃ U : ℕ → SHKMeasure S, U 0 = x ∧ IsMMScheme ψ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ref := m.comap ((↑) : S → E)
  let : IsFiniteMeasure ref := EVIPaper.finiteMeasure_comap_compact m hS
  let : ref.IsOpenPosMeasure := reference_full_support hS hcv hi m
  let hF := energyDensity_of_printed hc hl hz
  exact ⟨cp_main_hk_finite_energy ref hF, cp_main_shk_finite_energy ref hF⟩

#print axioms printed_finite_energy

end PrintedHKObserverCheck
