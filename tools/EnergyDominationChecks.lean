/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Tests for signed mass removal, including proper parts of a single atom. -/

open EVIPaper MeasureTheory Set
open scoped ENNReal

private noncomputable def atom : HKMeasure ℕ := ⟨FiniteMeasureOps.pointMass 0⟩
private noncomputable def twiceAtom : HKMeasure ℕ := ⟨atom.toFiniteMeasure + atom.toFiniteMeasure⟩

-- No restriction of twice the point mass can have exactly half its mass.
example (s : Set ℕ) :
    (twiceAtom.toFiniteMeasure : Measure ℕ).restrict s ≠ atom.toFiniteMeasure := by
  intro h
  have hm := congrArg (fun m : Measure ℕ ↦ m univ) h
  change ((Measure.dirac 0 + Measure.dirac 0).restrict s) univ = Measure.dirac 0 univ at hm
  rw [Measure.restrict_apply_univ, Measure.add_apply, measure_univ] at hm
  rcases Measure.dirac_apply_eq_zero_or_one (a := 0) (s := s) with h0 | h1
  · simp [h0] at hm
  · norm_num [h1] at hm

-- The signed correction is +2 on keeping one unit of a two-unit atom at lower slope two.
example {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (reference : Measure ℕ)
    [SigmaFinite reference] (he : (2 : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE reference atom (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) +
        2 ≤ relaxedEnergy E hE reference twiceAtom
          (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) := by
  have hle : (atom.toFiniteMeasure : Measure ℕ) ≤ twiceAtom.toFiniteMeasure :=
    Measure.le_add_right le_rfl
  have hdiff : (twiceAtom.toFiniteMeasure : Measure ℕ) - (atom.toFiniteMeasure : Measure ℕ) =
      Measure.dirac 0 := Measure.add_sub_cancel
  have h := relaxedEnergy_dominated hE reference hle (e := 2) he
  norm_num [hdiff, ENNReal.toEReal_ofNat] at h
  exact h

-- With E(c) = -c, deleting the whole atom strictly raises the energy.
example : ∃ hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c),
    relaxedEnergy _ hE (0 : Measure ℕ) atom (by simp [energyNegative]) <
      relaxedEnergy _ hE (0 : Measure ℕ) ⟨0⟩ (by simp [energyNegative]) := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c) :=
    ⟨⟨convex_Ici _, fun _ _ _ _ _ _ _ _ _ ↦ by dsimp; simp [mul_neg]⟩,
      neg_zero, continuous_neg.continuousWithinAt⟩
  have hL : Sec2.slopeInf (fun c : ℝ ↦ -c) = (-1 : ℝ) := by
    apply le_antisymm
    · exact Sec2.slopeInf_le_coe_iff.mpr (fun c _ ↦ by simp)
    · simpa using Sec2.quotient_le_slopeInf (fun c ↦ -c) (c := 1) one_pos
  refine ⟨hE, ?_⟩
  norm_num [relaxedEnergy, energyPositive, energyNegative, singularMass, hL,
    Measure.singularPart_zero_right, atom, FiniteMeasureOps.pointMass]

-- Infinite energy of the smaller measure propagates across every domination.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] {ν μ : HKMeasure X}
    (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E)
    (hν : relaxedEnergy E hE reference ν
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) = ⊤) :
    relaxedEnergy E hE reference μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) =
      ⊤ := by
  have h := relaxedEnergy_dominated hE reference hle he
  rw [hν, EReal.top_add_coe] at h
  exact top_unique h

-- A ball with zero discarded mass gives zero distance and no energy increase.
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) (x : X) (r : ℝ) (hzero : Sec2.slopeZero E ≠ ⊥)
    (htail : (μ.toFiniteMeasure : Measure X) (Metric.closedBall x r)ᶜ = 0) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict (Metric.closedBall x r)⟩ = 0 ∧
      relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict (Metric.closedBall x r)⟩
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ≤
        relaxedEnergy E hE reference μ
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) := by
  obtain ⟨hd, henergy⟩ := Sec2.prelim_eq_truncHK hE reference μ
    (Metric.isClosed_closedBall (x := x) (ε := r)).measurableSet hzero
  rw [htail, ENNReal.toReal_zero] at hd henergy
  exact ⟨sq_eq_zero_iff.mp (hd.antisymm (sq_nonneg _)), by simpa using henergy⟩
