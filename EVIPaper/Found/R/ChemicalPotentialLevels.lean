module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DensityBoundEnergy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# One-sided chemical-potential levels of a convex energy density

The first density where the right derivative reaches a prescribed slope is
measurable in that slope. When the level is attained below a finite density,
this first density minimizes the linearly tilted energy. It may be zero.
An upper level of the left derivative controls every increment ending below it.
Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec2

open MeasureTheory Set
open scoped ENNReal

/-- The right derivative of the density energy, with its extended-real value at vacuum. -/
def rightEnergySlope (E : ℝ → ℝ) (r : ℝ) : EReal :=
  if r = 0 then slopeZero E else (derivWithin E (Ioi r) r : ℝ)

/-- A finite lower bound on the right derivative is equivalent to all
right secants lying above the line of that slope, including at zero. -/
theorem le_rightEnergySlope_iff {E : ℝ → ℝ} (hE : IsEnergyDensity E) {r e : ℝ} (hr : 0 ≤ r) :
    (e : EReal) ≤ rightEnergySlope E r ↔ ∀ s > r, E r + e * (s - r) ≤ E s := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rightEnergySlope, coe_le_slopeZero_iff, hE.map_zero]
  have hint : r ∈ interior (Ici (0 : ℝ)) := by simpa using hr
  rw [rightEnergySlope, ite_eq_right hr.ne', EReal.coe_le_coe_iff]
  constructor
  · intro he s hs
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs.le),
      hE.rightDeriv_supports hr s (hr.trans hs).le]
  · intro he
    rw [hE.convexOn.rightDeriv_eq_sInf_slope_of_mem_interior hint]
    apply le_csInf
    · exact ⟨_, ⟨r+1, ⟨by change 0 ≤ r+1; linarith, lt_add_one _⟩, rfl⟩⟩
    · rintro _ ⟨s, ⟨_, h : r < s⟩, rfl⟩
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)]
      linarith only [he s h]

/-- A supporting slope at a contact density bounds the right derivative
from below at every greater or equal density. -/
theorem IsEnergySubgradient.le_rightEnergySlope_of_le {E : ℝ → ℝ} {b r e : ℝ}
    (hs : IsEnergySubgradient E b e) (hE : IsEnergyDensity E) (hb : 0 ≤ b) (hbr : b ≤ r) :
    (e : EReal) ≤ rightEnergySlope E r := by
  apply (le_rightEnergySlope_iff hE (hb.trans hbr)).mpr
  intro s hrs
  have hbet : r ∈ uIcc s b := by rw [uIcc_of_ge (hbr.trans hrs.le)]; exact ⟨hbr, hrs.le⟩
  have h := hs.sub_linear_le_of_between hE hb (hb.trans (hbr.trans hrs.le)) hbet
  linarith only [h]

/-- The first nonnegative density reaching the given right-slope level.
Its value is infinity when the level is never reached. -/
def firstDensityAtRightSlope (E : ℝ → ℝ) (e : ℝ) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ // 0 ≤ r ∧ (e : EReal) ≤ rightEnergySlope E r}, ENNReal.ofReal r.val

theorem monotone_firstDensityAtRightSlope (E : ℝ → ℝ) : Monotone (firstDensityAtRightSlope E) := by
  intro e f hef
  apply le_iInf
  rintro ⟨r, hr, hf⟩
  exact iInf_le (fun z : {z : ℝ // 0 ≤ z ∧ (e : EReal) ≤ rightEnergySlope E z} ↦
    ENNReal.ofReal z.val) ⟨r, hr, (EReal.coe_le_coe_iff.mpr hef).trans hf⟩

/-- If a finite input density reaches the level, the first density reaching it is
finite, lies below the input, and has the prescribed slope as a subgradient. -/
theorem firstDensityAtRightSlope_spec {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e a : ℝ}
    (ha : 0 ≤ a) (hlevel : (e : EReal) ≤ rightEnergySlope E a) :
    let B := firstDensityAtRightSlope E e
    B ≠ ⊤ ∧ B.toReal ≤ a ∧ IsEnergySubgradient E B.toReal e := by
  let F := fun r ↦ E r - e*r
  have hc : ContinuousOn F (Icc 0 a) :=
    ((hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).mono Icc_subset_Ici_self).sub
      (continuous_const.mul continuous_id).continuousOn
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) hc
  have hg (z : ℝ) (hz : 0 ≤ z) : F y ≤ F z := by
    rcases le_or_gt z a with hza | haz
    · exact hmin ⟨hz, hza⟩
    · have hs := (le_rightEnergySlope_iff hE ha).mp hlevel z haz
      exact (hmin (right_mem_Icc.mpr ha)).trans (by dsimp [F]; linarith only [hs])
  let C := Icc 0 a ∩ F ⁻¹' Iic (F y)
  have hC : IsCompact C := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc _
  obtain ⟨b, hb, hleast⟩ := hC.exists_isMinOn (show C.Nonempty from ⟨y, hy, le_rfl⟩)
    continuous_id.continuousOn
  have hsub : IsEnergySubgradient E b e := by
    intro z hz
    have h : F b ≤ F z := hb.2.trans (hg z hz)
    dsimp [F] at h
    linarith only [h]
  have hright := hsub.le_rightEnergySlope_of_le hE hb.1.1 le_rfl
  have heq : firstDensityAtRightSlope E e = ENNReal.ofReal b := by
    apply le_antisymm
    · exact iInf_le (fun r : {r : ℝ // 0 ≤ r ∧ (e : EReal) ≤ rightEnergySlope E r} ↦
        ENNReal.ofReal r.val) ⟨b, hb.1.1, hright⟩
    · apply le_iInf
      rintro ⟨r, hr, hlevelr⟩
      apply ENNReal.ofReal_le_ofReal
      by_contra! hlt
      have hs := (le_rightEnergySlope_iff hE hr).mp hlevelr b hlt
      have hrb : F r ≤ F b := by dsimp [F]; linarith only [hs]
      have hrC : r ∈ C := ⟨⟨hr, hlt.le.trans hb.1.2⟩, hrb.trans hb.2⟩
      exact hlt.not_ge (hleast hrC)
  dsimp only
  rw [heq, ENNReal.toReal_ofReal hb.1.1]
  exact ⟨ENNReal.ofReal_ne_top, hb.1.2, hsub⟩

/-- For an upper bound only positive densities are tested. The left derivative at zero
is assigned the extended value minus infinity. -/
def leftEnergySlope (E : ℝ → ℝ) (r : ℝ) : EReal :=
  if r = 0 then ⊥ else (derivWithin E (Iio r) r : ℝ)

/-- A finite upper bound on the left derivative bounds every secant ending
at that density. At vacuum there are no such secants. -/
theorem leftEnergySlope_le_iff {E : ℝ → ℝ} (hE : IsEnergyDensity E) {b e : ℝ} (hb : 0 ≤ b) :
    leftEnergySlope E b ≤ (e : EReal) ↔ ∀ r ≥ 0, r < b → E b - E r ≤ e * (b-r) := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨fun _ r hr h ↦ (h.not_ge hr).elim, fun _ ↦ by simp [leftEnergySlope]⟩
  have hi : b ∈ interior (Ici (0 : ℝ)) := by simpa using hb
  rw [leftEnergySlope, ite_eq_right hb.ne', EReal.coe_le_coe_iff]
  constructor
  · intro he r hr hrb
    have h := (hE.convexOn.slope_le_leftDeriv_of_mem_interior hr hi hrb).trans he
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr hrb)] at h
  · intro h
    rw [hE.convexOn.leftDeriv_eq_sSup_slope_of_mem_interior hi]
    apply csSup_le
    · exact ⟨_, ⟨0, ⟨show (0 : ℝ) ∈ Ici 0 from le_rfl, hb⟩, rfl⟩⟩
    · rintro _ ⟨r, ⟨hr, hrb : r < b⟩, rfl⟩
      rw [slope_comm, slope_def_field, div_le_iff₀ (sub_pos.mpr hrb)]
      exact h r hr hrb

theorem IsEnergySubgradient.leftEnergySlope_le {E : ℝ → ℝ} {b e : ℝ}
    (hs : IsEnergySubgradient E b e) (hE : IsEnergyDensity E) (hb : 0 ≤ b) :
    leftEnergySlope E b ≤ (e : EReal) := by
  apply (leftEnergySlope_le_iff hE hb).mpr
  intro r hr _
  linarith only [hs r hr]

/-- An upper test at a positive density also bounds the right slope at zero. -/
theorem slopeZero_le_of_leftEnergySlope {E : ℝ → ℝ} (hE : IsEnergyDensity E) {b e : ℝ}
    (hb : 0 < b) (he : leftEnergySlope E b ≤ (e : EReal)) : slopeZero E ≤ (e : EReal) := by
  have h := (leftEnergySlope_le_iff hE hb.le).mp he 0 le_rfl hb
  rw [hE.map_zero, sub_zero, sub_zero] at h
  exact (slopeZero_le_quotient E hb).trans (EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hb).mpr h))

theorem monotoneOn_leftEnergySlope {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    MonotoneOn (leftEnergySlope E) (Ici 0) := by
  intro r hr b _ hrb
  rcases (show 0 ≤ r from hr).eq_or_lt with rfl | hr
  · simp [leftEnergySlope]
  have hb := hr.trans_le hrb
  simp only [leftEnergySlope, ite_eq_right hr.ne', ite_eq_right hb.ne', EReal.coe_le_coe_iff]
  exact hE.convexOn.monotoneOn_leftDeriv (by simpa using hr) (by simpa using hb) hrb

/-- Every nonnegative addition staying between the old density and the level tested
at the source costs at most the prescribed price per unit mass. -/
theorem increment_le_of_leftEnergySlope {E : ℝ → ℝ} (hE : IsEnergyDensity E) {r b y e : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hry : r ≤ y) (hy : y ∈ uIcc r b)
    (he : leftEnergySlope E b ≤ (e : EReal)) : E y - E r ≤ e * (y-r) := by
  rcases hry.eq_or_lt with rfl | hry
  · simp
  have hyb : y ≤ b := by
    by_contra! h
    exact hy.2.not_gt (max_lt hry h)
  exact (leftEnergySlope_le_iff hE (hr.trans hry.le)).mp
    ((monotoneOn_leftEnergySlope hE (hr.trans hry.le) hb hyb).trans he) r hr hry

end EVIPaper.Sec2
