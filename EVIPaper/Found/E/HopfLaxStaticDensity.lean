module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxJacobianTime
public import EVIPaper.Found.E.HopfLaxMongeBorel
import Mathlib.Tactic

/-! codex. The critical contact fibre in LMS23 (4.42) and Corollary 5.5(2).
At its full-density differentiability points, the contact-gradient differential
vanishes and the interior characteristic Jacobian is identically one. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set `Ξ⁰ₛ` of contact points with zero common gradient. -/
def hopfLaxZeroGradientSet [CompleteSpace E] (s : ℝ) (u v : E → EReal) : Set E :=
  hopfLaxContactSet s u v ∩ {x | hopfLaxContactGradient s u x = 0}

variable [FiniteDimensional ℝ E] {s : ℝ} {u v : E → EReal}

/-- Both time-independent endpoint fibres belong to the interior critical set. -/
theorem hopfLax_staticSets_subset_zeroGradientSet (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hus : UpperSemicontinuous v)
    (huv : v ≤ forwardHopfLax 1 u) :
    hopfLaxCreationSet v ∪ hopfLaxAnnihilationSet u ⊆ hopfLaxZeroGradientSet s u v := by
  intro x hx
  refine ⟨?_, hopfLaxContactGradient_eq_zero_on_static hs hs' hu hus huv (hx.elim Or.inr Or.inl)⟩
  exact hx.elim (fun hz ↦ hopfLaxCreationSet_subset_contactSet ⟨hs.le, hs'.le⟩ hu huv hz)
    (fun hz ↦ hopfLaxAnnihilationSet_subset_contactSet ⟨hs.le, hs'.le⟩ hu huv hz)

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_hopfLaxZeroGradientSet (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    MeasurableSet (hopfLaxZeroGradientSet s u v) :=
  (measurable_hopfLaxContactSet hs hs' hu huv).inter
    ((measurable_hopfLaxContactGradient s u) (measurableSet_singleton 0))

variable {m : Measure E} [m.IsAddHaarMeasure] {x : E}

/-- At a critical density point in the relative differentiability set, `Dgₛ = 0`. -/
theorem hopfLaxContactDifferential_eq_zero_of_static_density
    (hx : x ∈ hopfLaxZeroGradientSet s u v) (hd : FullDensityAt m (hopfLaxZeroGradientSet s u v) x)
    (hD : x ∈ hopfLaxDifferentiabilitySet m s u v) : hopfLaxContactDifferential s u v x = 0 := by
  apply hd.uniqueDiffWithinAt.eq ((hasFDerivWithinAt_hopfLaxContactGradient hD).mono inter_subset_left)
  exact (hasFDerivWithinAt_const (0 : E) x (hopfLaxZeroGradientSet s u v)).congr'
    (fun _ hz ↦ hz.2) hx

/-- At each such point the Jacobian is one throughout the open physical interval.
Its one-sided endpoint limits follow from these interior values, including at a collapsed end. -/
theorem hopfLaxCharacteristicJacobian_eq_one_of_static_density (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hx : x ∈ hopfLaxZeroGradientSet s u v) (hd : FullDensityAt m (hopfLaxZeroGradientSet s u v) x)
    (hD : x ∈ hopfLaxDifferentiabilitySet m s u v) :
    (∀ t ∈ Ioo (0 : ℝ) 1, hopfLaxCharacteristicJacobian s t u v x = 1) ∧
      Tendsto (fun t ↦ hopfLaxCharacteristicJacobian s t u v x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t ↦ hopfLaxCharacteristicJacobian s t u v x) (𝓝[<] 1) (𝓝 1) := by
  have hzero := hopfLaxContactDifferential_eq_zero_of_static_density hx hd hD
  have hone (t : ℝ) (ht : t ∈ Ioo 0 1) : hopfLaxCharacteristicJacobian s t u v x = 1 := by
    have hj := hopfLaxCharacteristicDifferential_eq_jacobianOperator hs hs' hu huv hD
      (hopfLaxCharFactor_forward_pos hs hs' ht.1 ht.2 hu x).ne'
    rw [hopfLaxCharacteristicJacobian, hj, hzero, show hopfLaxContactGradient s u x = 0 from hx.2]
    simp [hopfLaxJacobianOperator]
    exact LinearMap.det_id
  have hlimit {l : Filter ℝ} (hl : Ioo (0 : ℝ) 1 ∈ l) :
      Tendsto (fun t ↦ hopfLaxCharacteristicJacobian s t u v x) l (𝓝 1) :=
    tendsto_const_nhds.congr' (mem_of_superset hl fun t ht ↦ (hone t ht).symm)
  exact ⟨hone, hlimit (Ioo_mem_nhdsGT zero_lt_one), hlimit (Ioo_mem_nhdsLT zero_lt_one)⟩

/-- A single Haar-full subset of the critical fibre has zero differential, unit interior
Jacobian at every time, and both endpoint limits equal to one. -/
theorem ae_hopfLaxStaticDensity (m : Measure E) [m.IsAddHaarMeasure] (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    ∀ᵐ x ∂m.restrict (hopfLaxZeroGradientSet s u v),
      hopfLaxContactDifferential s u v x = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, hopfLaxCharacteristicJacobian s t u v x = 1) ∧
      Tendsto (fun t ↦ hopfLaxCharacteristicJacobian s t u v x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t ↦ hopfLaxCharacteristicJacobian s t u v x) (𝓝[<] 1) (𝓝 1) := by
  have hreg := ae_le_set.mpr (measure_hopfLaxContactSet_sdiff_differentiabilitySet m hs hs' hu huv)
  filter_upwards [ae_restrict_mem (μ := m) (measurableSet_hopfLaxZeroGradientSet hs hs' hu huv),
    ae_fullDensityAt m (hopfLaxZeroGradientSet s u v), ae_restrict_of_ae hreg] with x hx hd hr
  exact ⟨hopfLaxContactDifferential_eq_zero_of_static_density hx hd (hr hx.1),
    hopfLaxCharacteristicJacobian_eq_one_of_static_density hs hs' hu huv hx hd (hr hx.1)⟩

end EVIPaper
