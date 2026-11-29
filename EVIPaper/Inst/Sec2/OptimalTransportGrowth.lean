module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETCompactMonge
public import EVIPaper.Found.E.LETMongeSubdomain
public import EVIPaper.Found.M.ConvexSupport

/-! codex. Optimal transport–growth maps on a compact convex body, Lemma 2.7(iii). -/

@[expose] public section

namespace EVIPaper.Sec2

open Filter MeasureTheory Set LogEntropyTransport
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

/-- Lemma `prelim:tg`(iii). A positive Haar density on a compact convex body admits
a Borel optimal transport–growth pair to every finite measure on that body. The integral
attains the squared intrinsic HK distance, including for a zero target. -/
theorem prelim_tg_optimal (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (m : Measure V) [m.IsAddHaarMeasure] (μ ν : FiniteMeasure K) {ρ : K → ℝ≥0∞}
    (hρ : AEMeasurable ρ (m.comap Subtype.val))
    (hpos : ∀ᵐ x ∂m.comap Subtype.val, 0 < ρ x)
    (hμ : μ.toMeasure = (m.comap Subtype.val).withDensity ρ) :
    ∃ (T : K → K) (q : K → ℝ≥0), Measurable T ∧ Measurable q ∧ IsOptimalMongePair μ ν T q := by
  let ref := m.comap (Subtype.val : K → V)
  have hKm := hK.isClosed.measurableSet
  have : ref.IsOpenPosMeasure := EVIPaper.isOpenPosMeasure_comap_convex m hKm hc hi
  have hrev : ref ≪ μ.toMeasure := by
    rw [hμ]
    exact withDensity_absolutelyContinuous' hρ (hpos.mono fun _ hx ↦ hx.ne')
  have hac : (μ.map Subtype.val).toMeasure ≪ m := by
    have h : μ.toMeasure ≪ ref := hμ ▸ withDensity_absolutelyContinuous ref ρ
    have hmap := h.map (measurable_subtype_coe (p := fun x ↦ x ∈ K))
    rw [show ref.map Subtype.val = m.restrict K from map_comap_subtype_coe hKm m] at hmap
    exact hmap.trans Measure.restrict_le_self.absolutelyContinuous
  have hsource : K ⊆ (μ.map Subtype.val).toMeasure.support := by
    rw [Measure.support_eq_forall_isOpen]
    intro x hx U hxU hU
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe hU.measurableSet]
    exact hrev.pos_mono ((hU.preimage continuous_subtype_val).measure_pos ref ⟨⟨x, hx⟩, hxU⟩)
  have htarget : (ν.map Subtype.val).toMeasure.support ⊆ K :=
    Measure.support_subset_of_isClosed hK.isClosed
      ((MeasurableEmbedding.subtype_coe hKm).ae_map_iff.mpr (.of_forall fun y ↦ y.property))
  obtain ⟨T, q, hT, hq, h⟩ := exists_borelOptimalMongePair_of_compactTarget m
    (μ.map Subtype.val) (ν.map Subtype.val) hac
    (hK.of_isClosed_subset Measure.isClosed_support htarget)
    ((htarget.trans hsource).trans (Metric.self_subset_thickening (half_pos Real.pi_pos) _))
  exact h.exists_subtype hKm (hi.mono interior_subset) hT hq

end EVIPaper.Sec2
