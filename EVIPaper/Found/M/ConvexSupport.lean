module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict

/-! codex. Full support of measures restricted to a convex body. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]

/-- Restriction of a measure positive on ambient open sets is positive on every relatively
open nonempty subset of a measurable convex body with nonempty interior. -/
theorem isOpenPosMeasure_comap_convex (m : Measure V) [m.IsOpenPosMeasure] {K : Set V}
    (hK : MeasurableSet K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    (m.comap (Subtype.val : K → V)).IsOpenPosMeasure := by
  constructor
  intro U hu hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x, hx⟩ := hU
  have hclosure : (x : V) ∈ closure (interior K) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure x.property
  have hne : (W ∩ interior K).Nonempty := (_root_.mem_closure_iff.mp hclosure) W hW hx
  rw [(MeasurableEmbedding.subtype_coe hK).comap_apply, image_preimage_eq_inter_range,
    Subtype.range_coe]
  exact ((hW.inter isOpen_interior).measure_pos m hne).trans_le
    (measure_mono (inter_subset_inter_right _ interior_subset)) |>.ne'

end EVIPaper
