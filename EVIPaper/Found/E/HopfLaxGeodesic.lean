module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxConcat

/-! codex. A geodesic through a long minimizing physical cone pair supplies both
intermediate base contacts and their prescribed radii. -/

@[expose] public section

namespace EVIPaper

open ConeCoordinates (project)
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem real_forward_value {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : E) :
    (((forwardHopfLax t u x).toReal : ℝ) : EReal) = forwardHopfLax t u x := by
  have h := forwardHopfLax_ne_top_and_ne_bot ht ht' hu x
  exact EReal.coe_toReal h.1 h.2

private theorem between_metric_contact_iff {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x y : E) {r : ℝ≥0}
    (hr : 0 < r) (a : ℝ≥0) :
    IsMetricHopfLaxMinimizer (t - s) (conePotentialLift (forwardHopfLax s u)) (project (x, r))
        (project (y, a)) ↔ y ∈ forwardHopfLaxArgmin (t - s) (forwardHopfLax s u) x ∧
      (a : ℝ) ^ 2 = hopfLaxRadialRatio (t - s) (forwardHopfLax s u y)
        (forwardHopfLax t u x).toReal * (r : ℝ) ^ 2 := by
  have H := forwardHopfLax_between_strict_floor hs hst ht hu
  apply isMetricHopfLaxMinimizer_iff_argmin_and_sq (sub_pos.mpr hst) _ (fun z ↦ (H z).le)
    x y hr a (H y)
  rw [← forwardHopfLax_between hs hst ht.le u hu]
  exact (real_forward_value (hs.trans_lt hst) ht hu x).symm

private theorem radius_pos_of_sq_eq {r a : ℝ≥0} {v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (h : (a : ℝ) ^ 2 = v * (r : ℝ) ^ 2) : 0 < a := by
  apply pos_iff_ne_zero.mpr
  intro ha
  have hpos := mul_pos hv (sq_pos_of_pos (NNReal.coe_pos.mpr hr))
  exact hpos.ne' (h.symm.trans (by simp [ha]))

private theorem one_sub_time_fraction {a b c : ℝ} (hac : a < c) :
    1 - (c - b) / (c - a) = (b - a) / (c - a) := by
  field_simp [(sub_pos.mpr hac).ne']
  ring

/-- Splitting a long minimizing cone pair in the time proportions gives both base
contacts and both radius relations. A positive final radius forces the intermediate
radius to be positive, even when the first radius vanishes. -/
theorem forwardHopfLaxArgmin_of_dist_split {t₀ t₁ t₂ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ < t₁)
    (h₁₂ : t₁ < t₂) (h₂ : t₂ < 1) {u : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) {x₀ x₁ x₂ : E} {r₀ r₁ r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (harg : x₀ ∈ forwardHopfLaxArgmin (t₂ - t₀) (forwardHopfLax t₀ u) x₂)
    (hr₀sq : (r₀ : ℝ) ^ 2 = hopfLaxRadialRatio (t₂ - t₀) (forwardHopfLax t₀ u x₀)
      (forwardHopfLax t₂ u x₂).toReal * (r₂ : ℝ) ^ 2)
    (hd₀₁ : dist (project (x₀, r₀)) (project (x₁, r₁)) = (t₁ - t₀) / (t₂ - t₀) *
      dist (project (x₀, r₀)) (project (x₂, r₂)))
    (hd₁₂ : dist (project (x₁, r₁)) (project (x₂, r₂)) = (t₂ - t₁) / (t₂ - t₀) *
      dist (project (x₀, r₀)) (project (x₂, r₂))) :
    x₁ ∈ forwardHopfLaxArgmin (t₂ - t₁) (forwardHopfLax t₁ u) x₂ ∧
    x₀ ∈ forwardHopfLaxArgmin (t₁ - t₀) (forwardHopfLax t₀ u) x₁ ∧ 0 < r₁ ∧
    (r₁ : ℝ) ^ 2 = hopfLaxRadialRatio (t₂ - t₁) (forwardHopfLax t₁ u x₁)
      (forwardHopfLax t₂ u x₂).toReal * (r₂ : ℝ) ^ 2 ∧
    (r₀ : ℝ) ^ 2 = hopfLaxRadialRatio (t₁ - t₀) (forwardHopfLax t₀ u x₀)
      (forwardHopfLax t₁ u x₁).toReal * (r₁ : ℝ) ^ 2 := by
  have h₀₂ := h₀₁.trans h₁₂
  have ht₁ := h₀.trans_lt h₀₁
  have ht₂ := ht₁.trans h₁₂
  have hsum : (t₁ - t₀) + (t₂ - t₁) = t₂ - t₀ := by ring
  let p₀ := project (x₀, r₀)
  let p₁ := project (x₁, r₁)
  let p₂ := project (x₂, r₂)
  have hmin : IsMetricHopfLaxMinimizer ((t₁ - t₀) + (t₂ - t₁))
      (conePotentialLift (forwardHopfLax t₀ u)) p₂ p₀ := by
    rw [hsum]
    exact (between_metric_contact_iff h₀ h₀₂ h₂ hu x₂ x₀ hr₂ r₀).mpr ⟨harg, hr₀sq⟩
  have hfirst_dist : dist p₂ p₁ = (t₂ - t₁) / ((t₁ - t₀) + (t₂ - t₁)) * dist p₂ p₀ := by
    rw [hsum, dist_comm p₂ p₁, dist_comm p₂ p₀]
    exact hd₁₂
  have hlast_dist : dist p₁ p₀ = (1 - (t₂ - t₁) / ((t₁ - t₀) + (t₂ - t₁))) * dist p₂ p₀ := by
    rw [hsum, one_sub_time_fraction h₀₂, dist_comm p₁ p₀, dist_comm p₂ p₀]
    exact hd₀₁
  obtain ⟨hfirst, hlast⟩ := hmin.split (sub_pos.mpr h₀₁) (sub_pos.mpr h₁₂)
    hfirst_dist hlast_dist
  have hlift : conePotentialLift (forwardHopfLax t₁ u) =
      metricHopfLax (t₁ - t₀) (conePotentialLift (forwardHopfLax t₀ u)) := by
    rw [forwardHopfLax_between h₀ h₀₁ (h₁₂.trans h₂).le u hu]
    exact conePotentialLift_forwardHopfLax (sub_pos.mpr h₀₁) _
      (fun z ↦ (forwardHopfLax_between_strict_floor h₀ h₀₁ (h₁₂.trans h₂) hu z).le) x₁
  rw [← hlift] at hlast
  obtain ⟨harg₁, hr₁sq⟩ := (between_metric_contact_iff ht₁.le h₁₂ h₂ hu x₂ x₁ hr₂ r₁).mp hlast
  have hcap : (forwardHopfLax t₂ u x₂).toReal < 1 / (2 * (t₂ - t₁)) := by
    have hcap₀ := EReal.coe_le_coe_iff.mp ((real_forward_value ht₂ h₂ hu x₂).le.trans
      (forwardHopfLax_le_cap ht₂ u x₂))
    exact hcap₀.trans_lt (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have hratio := hopfLaxRadialRatio_pos (sub_pos.mpr h₁₂)
    (forwardHopfLax_between_strict_floor ht₁.le h₁₂ h₂ hu x₁)
    (forwardHopfLax_ne_top_and_ne_bot ht₁ (h₁₂.trans h₂) hu x₁).1 hcap
  have hr₁ := radius_pos_of_sq_eq hr₂ hratio hr₁sq
  obtain ⟨harg₀, hr₀sq'⟩ := (between_metric_contact_iff h₀ h₀₁ (h₁₂.trans h₂) hu x₁ x₀ hr₁ r₀).mp hfirst
  exact ⟨harg₁, harg₀, hr₁, hr₁sq, hr₀sq'⟩

/-- Positive target radius and strict inequality below the long cap force the
source value to be finite and its prescribed radius to be positive. -/
theorem forwardHopfLaxArgmin_radius_pos_of_lt_cap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    {x y : E} {r s : ℝ≥0} (hr : 0 < r)
    (harg : y ∈ forwardHopfLaxArgmin (b - a) (forwardHopfLax a u) x)
    (hgap : forwardHopfLax b u x < ((1 / (2 * (b - a)) : ℝ) : EReal))
    (hsq : (s : ℝ) ^ 2 = hopfLaxRadialRatio (b - a) (forwardHopfLax a u y)
      (forwardHopfLax b u x).toReal * (r : ℝ) ^ 2) :
    forwardHopfLax a u y ≠ ⊤ ∧ 0 < s := by
  have hfull := congrFun (forwardHopfLax_between ha hab hb.le u hu) x
  have hnot : forwardHopfLax a u y ≠ ⊤ := by
    intro htop
    rw [mem_forwardHopfLaxArgmin_of_pos (sub_pos.mpr hab)] at harg
    rw [htop, hopfLaxKernel_top, ← hfull] at harg
    exact hgap.ne harg.symm
  have hreal := EReal.coe_lt_coe_iff.mp ((real_forward_value (ha.trans_lt hab) hb hu x).le.trans_lt hgap)
  exact ⟨hnot, radius_pos_of_sq_eq hr (hopfLaxRadialRatio_pos (sub_pos.mpr hab)
    (forwardHopfLax_between_strict_floor ha hab hb hu y) hnot hreal) hsq⟩

/-- The repaired geodesic assertion of LMS23 Proposition 4.1(5). The time parameter is
measured from the initial point. As well as the two base contacts, the intermediate
point and the initial point both have strictly positive radius under the strict long cap. -/
theorem forwardHopfLaxArgmin_of_cone_geodesic {t₀ t₁ t₂ : ℝ} (h₀ : 0 ≤ t₀) (h₀₁ : t₀ < t₁)
    (h₁₂ : t₁ < t₂) (h₂ : t₂ < 1) {u : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) {x₀ x₁ x₂ : E} {r₀ r₁ r₂ : ℝ≥0} (hr₂ : 0 < r₂)
    (harg : x₀ ∈ forwardHopfLaxArgmin (t₂ - t₀) (forwardHopfLax t₀ u) x₂)
    (hgap : forwardHopfLax t₂ u x₂ < ((1 / (2 * (t₂ - t₀)) : ℝ) : EReal))
    (hr₀sq : (r₀ : ℝ) ^ 2 = hopfLaxRadialRatio (t₂ - t₀) (forwardHopfLax t₀ u x₀)
      (forwardHopfLax t₂ u x₂).toReal * (r₂ : ℝ) ^ 2)
    {γ : ℝ → PhysicalCone E} (hγ : Sec2.IsGeodesicBetween γ (project (x₀, r₀)) (project (x₂, r₂)))
    (hmid : γ ((t₁ - t₀) / (t₂ - t₀)) = project (x₁, r₁)) :
    x₁ ∈ forwardHopfLaxArgmin (t₂ - t₁) (forwardHopfLax t₁ u) x₂ ∧
    x₀ ∈ forwardHopfLaxArgmin (t₁ - t₀) (forwardHopfLax t₀ u) x₁ ∧ 0 < r₀ ∧ 0 < r₁ ∧
    (r₁ : ℝ) ^ 2 = hopfLaxRadialRatio (t₂ - t₁) (forwardHopfLax t₁ u x₁)
      (forwardHopfLax t₂ u x₂).toReal * (r₂ : ℝ) ^ 2 ∧
    (r₀ : ℝ) ^ 2 = hopfLaxRadialRatio (t₁ - t₀) (forwardHopfLax t₀ u x₀)
      (forwardHopfLax t₁ u x₁).toReal * (r₁ : ℝ) ^ 2 := by
  have h₀₂ := h₀₁.trans h₁₂
  have hθ : (t₁ - t₀) / (t₂ - t₀) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₀₁.le) (sub_nonneg.mpr h₀₂.le),
      (div_le_one (sub_pos.mpr h₀₂)).mpr (sub_le_sub_right h₁₂.le t₀)⟩
  have hrest : 1 - (t₁ - t₀) / (t₂ - t₀) = (t₂ - t₁) / (t₂ - t₀) := by
    linarith only [one_sub_time_fraction (b := t₁) h₀₂]
  have hleft := hγ.1.dist_zero_left hθ
  have hright := hγ.1.dist_one_right hθ
  rw [hγ.2.1, hγ.2.2, hmid] at hleft hright
  rw [hrest] at hright
  obtain ⟨h₁, h₀', hr₁, hs₁, hs₀⟩ :=
    forwardHopfLaxArgmin_of_dist_split h₀ h₀₁ h₁₂ h₂ hu hr₂ harg hr₀sq hleft hright
  exact ⟨h₁, h₀', (forwardHopfLaxArgmin_radius_pos_of_lt_cap h₀ h₀₂ h₂ hu hr₂ harg hgap hr₀sq).2,
    hr₁, hs₁, hs₀⟩

end EVIPaper
