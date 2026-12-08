module

public import CurvatureSign.HK.QuadraticGrowth
public import EVIPaper.Found.E.NoUphillPlan
public import EVIPaper.Sec2.MeasureGeometry

/-!
# Joint comparison for finite measures on a compact base

Squared Hellinger–Kantorovich distance is convex under ordinary mixtures by cone-plan
addition and mass homogeneity. A closed metric ball has bounded mass, so narrow
compactness supplies the compactness input to Lemma `l:hk-qg`.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set MeasureTheory EVIPaper EVIPaper.Sec2
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

private theorem hk_isCompact_closedBall (ζ : HKMeasure Ω) (R : ℝ) :
    IsCompact (Metric.closedBall ζ R) := by
  let o : HKMeasure Ω := ⟨0⟩
  let C := ((R + dist ζ o) ^ 2).toNNReal
  have hc := (HKMeasure.narrowHomeomorph (X := Ω)).isCompact_preimage.mpr
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Ω C)
  refine hc.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro μ hμ
  change μ.toFiniteMeasure.mass ≤ C
  have hd : dist μ o ≤ R + dist ζ o :=
    (dist_triangle μ ζ o).trans (add_le_add (Metric.mem_closedBall.mp hμ) le_rfl)
  apply NNReal.coe_le_coe.mp
  simpa only [C, Real.coe_toNNReal _ (sq_nonneg _), o, HKMeasure.dist_eq_hkDistance,
    hkDistance_zero_right_sq, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using
    pow_le_pow_left₀ dist_nonneg hd 2

/-- HK on a compact metric base is proper, since every closed ball is a
closed subset of a narrowly compact set of bounded mass. -/
theorem hk_proper_of_compact_base : ProperSpace (HKMeasure Ω) :=
  ⟨hk_isCompact_closedBall⟩

/-- Lemma `l:hk-qg` (b) for actual HK measures. The energy is proper, narrowly lower
semicontinuous, and convex under linear mixtures. The previous measure has finite energy. -/
theorem l_hk_qg_compact {E : FiniteMeasure Ω → EReal} (hbot : NeverBot E)
    (hlsc : LowerSemicontinuous E)
    (hconv : ∀ μ ∈ dom E, ∀ ν ∈ dom E, ∀ t ∈ Icc (0 : ℝ) 1,
      E ((1 - t).toNNReal • μ + t.toNNReal • ν) ≤
        (((1 - t) * (E μ).toReal + t * (E ν).toReal : ℝ) : EReal))
    {ζ : HKMeasure Ω} (hζ : ζ.toFiniteMeasure ∈ dom E)
    (hgrowth : ∀ τ > 0, ∃ u,
      NodeQuadraticGrowth (fun μ : HKMeasure Ω ↦ E μ.toFiniteMeasure) τ ζ u)
    {μ ν : HKMeasure Ω} (hμ : μ.toFiniteMeasure ∈ dom E) (hν : ν.toFiniteMeasure ∈ dom E)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ γ : HKMeasure Ω, γ.toFiniteMeasure ∈ dom E ∧
      hkDistance ζ γ ^ 2 ≤ (1 - t) * hkDistance ζ μ ^ 2 + t * hkDistance ζ ν ^ 2 -
        t * (1 - t) * hkDistance μ ν ^ 2 ∧
      E γ.toFiniteMeasure ≤ (((1 - t) * (E μ.toFiniteMeasure).toReal +
        t * (E ν.toFiniteMeasure).toReal : ℝ) : EReal) := by
  let φ (x : HKMeasure Ω) := E x.toFiniteMeasure
  have hφ : IsProperLSC φ :=
    ⟨fun x ↦ hbot x.toFiniteMeasure, ⟨ζ, hζ⟩, hlsc.comp
      (HKMeasure.narrowHomeomorph (X := Ω)).continuous⟩
  let mix (s : ℝ) (x y : HKMeasure Ω) : HKMeasure Ω :=
    ⟨(1 - s).toNNReal • x.toFiniteMeasure + s.toNNReal • y.toFiniteMeasure⟩
  apply l_hk_qg_b hφ hζ (hk_isCompact_closedBall ζ) mix _ hgrowth hμ hν ht
  intro x hx y hy s hs
  refine ⟨hconv _ hx _ hy s hs, ?_⟩
  have hpq : (1 - s).toNNReal + s.toNNReal = 1 := by
    apply NNReal.eq
    simp [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2), Real.coe_toNNReal _ hs.1]
  have h := hkDistance_sq_add_le
    ⟨(1 - s).toNNReal • ζ.toFiniteMeasure⟩ ⟨(1 - s).toNNReal • x.toFiniteMeasure⟩
    ⟨s.toNNReal • ζ.toFiniteMeasure⟩ ⟨s.toNNReal • y.toFiniteMeasure⟩
  dsimp only at h
  rw [← add_smul, hpq, one_smul, hkDistance_sq_smul_both, hkDistance_sq_smul_both] at h
  simpa only [mix, HKMeasure.dist_eq_hkDistance, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
    Real.coe_toNNReal _ hs.1] using h

end CurvatureSign
