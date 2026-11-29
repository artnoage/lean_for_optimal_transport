module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxSemigroup
public import EVIPaper.Found.E.HopfLaxRadialContact
import Mathlib.Tactic

/-! Forward concatenation of contact points and multiplicativity of the squared radius. Author: codex. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal

private theorem ratio_den_pos {t v : ℝ} (ht : 0 < t) (hv : -1 / (2 * t) < v) :
    0 < 1 + 2 * t * v := by
  have h := (div_lt_iff₀ (show 0 < 2 * t by positivity)).mp hv
  linarith only [h, show v * (2 * t) = 2 * t * v by ring]

theorem hopfLaxRadialRatio_nonneg {t b : ℝ} (ht : 0 < t) {a : EReal}
    (ha : ((-1 / (2 * t) : ℝ) : EReal) < a) (hb : b ≤ 1 / (2 * t)) :
    0 ≤ hopfLaxRadialRatio t a b := by
  induction a using EReal.rec with
  | bot => exact False.elim (not_lt_of_ge bot_le ha)
  | top => simp
  | coe v =>
    rw [hopfLaxRadialRatio_coe]
    have hn := (le_div_iff₀ (show 0 < 2 * t by positivity)).mp hb
    apply div_nonneg _ (ratio_den_pos ht (EReal.coe_lt_coe_iff.mp ha)).le
    linarith only [hn, show b * (2 * t) = 2 * t * b by ring]

theorem hopfLaxRadialRatio_pos {t b : ℝ} (ht : 0 < t) {a : EReal}
    (ha : ((-1 / (2 * t) : ℝ) : EReal) < a) (hat : a ≠ ⊤) (hb : b < 1 / (2 * t)) :
    0 < hopfLaxRadialRatio t a b := by
  lift a to ℝ using ⟨hat, (EReal.bot_lt_coe _).trans ha |>.ne'⟩ with v
  rw [hopfLaxRadialRatio_coe]
  have hn := (lt_div_iff₀ (show 0 < 2 * t by positivity)).mp hb
  apply div_pos _ (ratio_den_pos ht (EReal.coe_lt_coe_iff.mp ha))
  linarith only [hn, show b * (2 * t) = 2 * t * b by ring]

/-- At a strictly interior destination, all starting values lie strictly above the critical input. -/
theorem forwardHopfLax_between_strict_floor {X : Type*} [MetricSpace X] {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) {u : X → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    ((-1 / (2 * (t - s)) : ℝ) : EReal) < forwardHopfLax s u x := by
  obtain ⟨hbot, hden⟩ := forwardHopfLax_between_posDenom hs hst ht hu x
  generalize forwardHopfLax s u x = a at *
  induction a using EReal.rec with
  | bot => exact False.elim (hbot rfl)
  | top => exact EReal.coe_lt_top _
  | coe a =>
    apply EReal.coe_lt_coe_iff.mpr
    apply (div_lt_iff₀ (show 0 < 2 * (t - s) by linarith only [hst])).mpr
    rw [EReal.toReal_coe] at hden
    linarith only [hden, show a * (2 * (t - s)) = 2 * (t - s) * a by ring]

/-- Cone contacts with positive target radius are exactly base contacts with the prescribed radial ratio. -/
theorem isMetricHopfLaxMinimizer_iff_argmin_and_sq {X : Type*} [MetricSpace X] {t b : ℝ} (ht : 0 < t)
    (u : X → EReal) (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y)
    (x y : X) {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) (hy : ((-1 / (2 * t) : ℝ) : EReal) < u y)
    (hb : forwardHopfLax t u x = (b : EReal)) :
    IsMetricHopfLaxMinimizer t (conePotentialLift u) (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) ↔
      y ∈ forwardHopfLaxArgmin t u x ∧ (s : ℝ) ^ 2 = hopfLaxRadialRatio t (u y) b * (r : ℝ) ^ 2 := by
  have h := coneHopfLaxCandidate_eq_action_iff_base_and_sq ht u hu x y hr s hy hb
  simpa only [IsMetricHopfLaxMinimizer, metricHopfLax, metricHopfLaxAction, PhysicalCone.dist_sq,
    coneHopfLaxCandidate, quadraticActionInf, mem_forwardHopfLaxArgmin_of_pos ht] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compose two regular time steps. The first minimizing radius may be zero. -/
theorem forwardHopfLaxArgmin_concat_steps {s t b₁ b₂ : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f g : E → EReal} (hg : g = forwardHopfLax s f)
    (hf₁ : ∀ y, ((-1 / (2 * s) : ℝ) : EReal) < f y)
    (hg₂ : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) < g y)
    (hf₂ : ∀ y, ((-1 / (2 * (s + t)) : ℝ) : EReal) < f y)
    {x₀ x₁ x₂ : E} (hb₁ : g x₁ = (b₁ : EReal)) (hb₂ : forwardHopfLax t g x₂ = (b₂ : EReal))
    (hgap : b₂ < 1 / (2 * t)) (h₀₁ : x₀ ∈ forwardHopfLaxArgmin s f x₁)
    (h₁₂ : x₁ ∈ forwardHopfLaxArgmin t g x₂) :
    x₀ ∈ forwardHopfLaxArgmin (s + t) f x₂ ∧
      hopfLaxRadialRatio (s + t) (f x₀) b₂ =
        hopfLaxRadialRatio s (f x₀) b₁ * hopfLaxRadialRatio t (g x₁) b₂ := by
  let z₁ := hopfLaxRadialRatio s (f x₀) b₁
  let z₂ := hopfLaxRadialRatio t (g x₁) b₂
  have hstep₁ : forwardHopfLax s f x₁ = (b₁ : EReal) := (congrFun hg.symm x₁).trans hb₁
  have hz₁ : 0 ≤ z₁ := hopfLaxRadialRatio_nonneg hs (hf₁ x₀)
    (EReal.coe_le_coe_iff.mp (hstep₁.symm.le.trans (forwardHopfLax_le_cap hs f x₁)))
  have hz₂ : 0 < z₂ := hopfLaxRadialRatio_pos ht (hg₂ x₁) (hb₁ ▸ EReal.coe_ne_top _) hgap
  let r₁ : ℝ≥0 := ⟨Real.sqrt z₂, Real.sqrt_nonneg _⟩
  let r₀ : ℝ≥0 := ⟨Real.sqrt z₁ * (r₁ : ℝ), mul_nonneg (Real.sqrt_nonneg _) r₁.coe_nonneg⟩
  have hr₁ : 0 < r₁ := NNReal.coe_pos.mp (Real.sqrt_pos.mpr hz₂)
  have hsq₁ : (r₁ : ℝ) ^ 2 = z₂ := Real.sq_sqrt hz₂.le
  have hsq₀ : (r₀ : ℝ) ^ 2 = z₁ * (r₁ : ℝ) ^ 2 := by
    change (Real.sqrt z₁ * (r₁ : ℝ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hz₁]
  have hc₁ := (isMetricHopfLaxMinimizer_iff_argmin_and_sq hs f (fun y ↦ (hf₁ y).le) x₁ x₀ hr₁ r₀
    (hf₁ x₀) hstep₁).mpr ⟨h₀₁, hsq₀⟩
  have hc₂ := (isMetricHopfLaxMinimizer_iff_argmin_and_sq ht g (fun y ↦ (hg₂ y).le) x₂ x₁
    (r := 1) zero_lt_one r₁ (hg₂ x₁) hb₂).mpr ⟨h₁₂, by simpa only [NNReal.coe_one, one_pow, mul_one] using hsq₁⟩
  rw [hg, conePotentialLift_forwardHopfLax hs f (fun y ↦ (hf₁ y).le) x₁] at hc₂
  have hc := IsMetricHopfLaxMinimizer.concat (fun p q θ h ↦ PhysicalCone.exists_dist_split (θ := θ) p q h)
    hs ht hc₁ hc₂
  have hfull : forwardHopfLax (s + t) f x₂ = (b₂ : EReal) := by
    rw [forwardHopfLax_semigroup hs ht f (fun y ↦ (hf₁ y).le), ← hg]
    exact hb₂
  obtain ⟨hbase, hsq⟩ := (isMetricHopfLaxMinimizer_iff_argmin_and_sq (add_pos hs ht) f
    (fun y ↦ (hf₂ y).le) x₂ x₀ (r := 1) zero_lt_one r₀ (hf₂ x₀) hfull).mp hc
  refine ⟨hbase, ?_⟩
  simpa only [NNReal.coe_one, one_pow, mul_one, hsq₀, hsq₁] using hsq.symm

/-- LMS23 (4.19) at three ordered times, including time-zero and infinite starting values. -/
theorem forwardHopfLaxArgmin_concat {t₀ t₁ t₂ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ < t₁)
    (h₁₂ : t₁ < t₂) (h₂ : t₂ < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    {x₀ x₁ x₂ : E}
    (hfirst : x₀ ∈ forwardHopfLaxArgmin (t₁ - t₀) (forwardHopfLax t₀ u) x₁)
    (hlast : x₁ ∈ forwardHopfLaxArgmin (t₂ - t₁) (forwardHopfLax t₁ u) x₂) :
    x₀ ∈ forwardHopfLaxArgmin (t₂ - t₀) (forwardHopfLax t₀ u) x₂ ∧
      hopfLaxRadialRatio (t₂ - t₀) (forwardHopfLax t₀ u x₀) (forwardHopfLax t₂ u x₂).toReal =
        hopfLaxRadialRatio (t₁ - t₀) (forwardHopfLax t₀ u x₀) (forwardHopfLax t₁ u x₁).toReal *
        hopfLaxRadialRatio (t₂ - t₁) (forwardHopfLax t₁ u x₁) (forwardHopfLax t₂ u x₂).toReal := by
  have ht₁ := h₀.trans_lt h₀₁
  have ht₂ := ht₁.trans h₁₂
  have hfin₁ := forwardHopfLax_ne_top_and_ne_bot ht₁ (h₁₂.trans h₂) hu x₁
  have hfin₂ := forwardHopfLax_ne_top_and_ne_bot ht₂ h₂ hu x₂
  have hval₁ := (EReal.coe_toReal hfin₁.1 hfin₁.2).symm
  have hval₂ := (EReal.coe_toReal hfin₂.1 hfin₂.2).symm
  have hb₂ := (congrFun (forwardHopfLax_between ht₁.le h₁₂ h₂.le u hu).symm x₂).trans hval₂
  have hcap := EReal.coe_le_coe_iff.mp (hval₂.symm.le.trans (forwardHopfLax_le_cap ht₂ u x₂))
  have hgap : (forwardHopfLax t₂ u x₂).toReal < 1 / (2 * (t₂ - t₁)) := by
    apply hcap.trans_lt
    apply one_div_lt_one_div_of_lt (by linarith only [h₁₂])
    linarith only [ht₁]
  have htime : t₁ - t₀ + (t₂ - t₁) = t₂ - t₀ := by ring
  have hfull : ∀ y, ((-1 / (2 * (t₁ - t₀ + (t₂ - t₁))) : ℝ) : EReal) < forwardHopfLax t₀ u y := by
    rw [htime]
    exact forwardHopfLax_between_strict_floor h₀ (h₀₁.trans h₁₂) h₂ hu
  have h := forwardHopfLaxArgmin_concat_steps (sub_pos.mpr h₀₁) (sub_pos.mpr h₁₂)
    (forwardHopfLax_between h₀ h₀₁ (h₁₂.trans h₂).le u hu)
    (forwardHopfLax_between_strict_floor h₀ h₀₁ (h₁₂.trans h₂) hu)
    (forwardHopfLax_between_strict_floor ht₁.le h₁₂ h₂ hu) hfull hval₁ hb₂ hgap hfirst hlast
  simpa only [htime] using h

end EVIPaper
