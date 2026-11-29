module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! codex. Time analyticity of the characteristic in LMS23 (4.43)–(4.44),
including one-sided analyticity on the closed time interval at a collapsed radius. -/

@[expose] public section

namespace EVIPaper

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed scalar profile of the radial arctangent along a fixed line. -/
theorem radialArctan_real_smul (c : ℝ) (p : E) :
    radialArctan (c • p) = Real.arctan (c * ‖p‖) • (‖p‖⁻¹ • p) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hc : c = 0
  · simp [hc]
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  simp only [radialArctan, norm_smul, Real.norm_eq_abs, smul_smul]
  apply congrArg (fun z : ℝ ↦ z • p)
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [abs_of_neg hneg, neg_mul, Real.arctan_neg]
    field_simp [hc, hn]
  · rw [abs_of_pos hpos]
    field_simp [hc, hn]

private theorem analyticAt_charFactor (s t a : ℝ) :
    AnalyticAt ℝ (fun r : ℝ ↦ hopfLaxCharFactor (r - s) a) t := by
  unfold hopfLaxCharFactor
  fun_prop

/-- Ambient time analyticity of both coordinates wherever the characteristic factor is nonzero. -/
theorem analyticAt_hopfLaxCharTarget_growth {s t a : ℝ} (p x : E)
    (hf : hopfLaxCharFactor (t - s) a ≠ 0) :
    AnalyticAt ℝ (fun r ↦ hopfLaxCharTarget (r - s) a p x) t ∧
    AnalyticAt ℝ (fun r ↦ hopfLaxCharGrowth (r - s) a p) t := by
  have hs : AnalyticAt ℝ (fun r : ℝ ↦ r - s) t := analyticAt_id.sub analyticAt_const
  have hF := analyticAt_charFactor s t a
  constructor
  · simp only [hopfLaxCharTarget, radialArctan_real_smul]
    have hcoef : AnalyticAt ℝ (fun r : ℝ ↦ (r - s) / hopfLaxCharFactor (r - s) a * ‖p‖) t :=
      ((hs.div hF hf).mul analyticAt_const)
    have htan := (Real.contDiff_arctan (n := ω)).contDiffAt.analyticAt.comp hcoef
    exact analyticAt_const.add (htan.smul analyticAt_const)
  · have hpos : 0 < (hopfLaxCharFactor (t - s) a) ^ 2 + (t - s) ^ 2 * ‖p‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (by positivity)
    have hpoly := (hF.pow 2).add ((hs.pow 2).mul (analyticAt_const (v := ‖p‖ ^ 2)))
    exact (Real.contDiffAt_sqrt (n := ω) hpos.ne').analyticAt.comp
      (f := fun r : ℝ ↦ (hopfLaxCharFactor (r - s) a) ^ 2 + (r - s) ^ 2 * ‖p‖ ^ 2) hpoly

/-- On a time set where the factor is nonnegative and only vanishes on static
trajectories, the formulas are analytic within the set, even at a collapsed radius. -/
theorem analyticOn_hopfLaxCharTarget_growth {s a : ℝ} (p x : E) {T : Set ℝ}
    (hn : ∀ t ∈ T, 0 ≤ hopfLaxCharFactor (t - s) a)
    (hz : ∀ t ∈ T, hopfLaxCharFactor (t - s) a = 0 → p = 0) :
    AnalyticOn ℝ (fun r ↦ hopfLaxCharTarget (r - s) a p x) T ∧
    AnalyticOn ℝ (fun r ↦ hopfLaxCharGrowth (r - s) a p) T := by
  by_cases hp : p = 0
  · subst p
    constructor
    · simpa only [hopfLaxCharTarget_zero_gradient] using
        (analyticOn_const (v := x) (𝕜 := ℝ) (s := T))
    · have ha : AnalyticOn ℝ (fun r ↦ hopfLaxCharFactor (r - s) a) T :=
        fun t _ ↦ (analyticAt_charFactor s t a).analyticWithinAt
      exact ha.congr (fun t ht ↦ (hopfLaxCharGrowth_zero_gradient (E := E) (t - s) a).trans
        (abs_of_nonneg (hn t ht)))
  · have hboth (t : ℝ) (ht : t ∈ T) := analyticAt_hopfLaxCharTarget_growth (s := s)
        (t := t) (a := a) p x (fun h ↦ hp (hz t ht h))
    exact ⟨fun t ht ↦ (hboth t ht).1.analyticWithinAt,
      fun t ht ↦ (hboth t ht).2.analyticWithinAt⟩

end EVIPaper

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For each fixed point, both characteristic formulas are real analytic in a
neighborhood of every interior target time. -/
theorem analyticAt_hopfLaxCharacteristic [CompleteSpace E] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : E) :
    AnalyticAt ℝ (fun r ↦ hopfLaxCharacteristicMap s r u x) t ∧
    AnalyticAt ℝ (fun r ↦ hopfLaxCharacteristicGrowth s r u x) t :=
  analyticAt_hopfLaxCharTarget_growth (hopfLaxContactGradient s u x) x
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne'

variable [FiniteDimensional ℝ E]

/-- Ambient analyticity extends to the initial time off the creation set and to
the terminal time off the annihilation set. -/
theorem analyticAt_hopfLaxCharacteristic_of_noncollapsed {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) (hplus : t = 0 → x ∉ hopfLaxCreationSet v)
    (hminus : t = 1 → x ∉ hopfLaxAnnihilationSet u) :
    AnalyticAt ℝ (fun r ↦ hopfLaxCharacteristicMap s r u x) t ∧
    AnalyticAt ℝ (fun r ↦ hopfLaxCharacteristicGrowth s r u x) t := by
  apply analyticAt_hopfLaxCharTarget_growth
  intro hf
  rcases (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx).mp hf with h | h
  · exact hplus h.1 h.2
  · exact hminus h.1 h.2

/-- The characteristic of any contact is analytic within the closed time
interval, including the one-sided power series at a collapsed endpoint. -/
theorem analyticOn_hopfLaxCharacteristic {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    AnalyticOn ℝ (fun r ↦ hopfLaxCharacteristicMap s r u x) (Icc 0 1) ∧
    AnalyticOn ℝ (fun r ↦ hopfLaxCharacteristicGrowth s r u x) (Icc 0 1) :=
  analyticOn_hopfLaxCharTarget_growth (hopfLaxContactGradient s u x) x
    (fun _ ht ↦ hopfLaxCharFactor_forward_nonneg hs hs' ht hu x)
    (fun _ ht ↦ hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu hls hus huv hx)

/-- Both coordinates are continuous throughout the closed physical time interval. -/
theorem continuousOn_hopfLaxCharacteristic {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    ContinuousOn (fun r ↦ hopfLaxCharacteristicMap s r u x) (Icc 0 1) ∧
    ContinuousOn (fun r ↦ hopfLaxCharacteristicGrowth s r u x) (Icc 0 1) := by
  obtain ⟨hT, hq⟩ := analyticOn_hopfLaxCharacteristic hs hs' hu hls hus huv hx
  exact ⟨hT.continuousOn, hq.continuousOn⟩

end EVIPaper
