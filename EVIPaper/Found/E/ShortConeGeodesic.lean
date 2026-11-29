module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.AngularCutoff
public import EVIPaper.Found.E.LETFromCone
public import EVIPaper.Found.G.PhysicalScaling
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! codex. A jointly measurable physical cone interpolation along short pairs of base
points and radial legs. The endpoint maps are exact on the entire cone-pair space. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Real Sec2 Sec3

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- Straight planar chord between the two radii at angular separation `δ`. -/
def shortPlanarChord (δ r₀ r₁ t : ℝ) : ℂ := seg (polar 0 r₀) (polar δ r₁) t

/-- Transport the chord through the selected base geodesic, interpolating the radii
linearly when its two base endpoints coincide. -/
def shortGeodesicRayEval (g : (X × X) × ℝ → X) (x y : X) (r₀ r₁ t : ℝ) : PhysicalCone X :=
  if dist x y = 0 then scale ((1 - t) * r₀ + t * r₁) (unitLift x) else
    let w := shortPlanarChord (dist x y) r₀ r₁ t
    scale ‖w‖ (unitLift (g ((x, y), w.arg / dist x y)))

/-- The radial creation and destruction branches, together with interpolation on positive rays. -/
def shortGeodesicCore (g : (X × X) × ℝ → X) (t : ℝ)
    (z : PhysicalCone X × PhysicalCone X) : PhysicalCone X := by
  classical
  exact if z.1 = apex then scale t z.2 else if z.2 = apex then scale (1 - t) z.1 else
    if h : Nonempty X then
      shortGeodesicRayEval g (baseWithDefault (Classical.choice h) z.1)
        (baseWithDefault (Classical.choice h) z.2) (radius z.1) (radius z.2) t
    else apex

/-- Cone interpolation for completed transport plans. The two endpoint values extend
constantly outside the unit time interval. The base selector is used on positive rays. -/
def shortGeodesicEval (g : (X × X) × ℝ → X) (t : ℝ)
    (z : PhysicalCone X × PhysicalCone X) : PhysicalCone X :=
  if t ≤ 0 then z.1 else if 1 ≤ t then z.2 else shortGeodesicCore g t z

@[simp] theorem shortGeodesicEval_zero (g : (X × X) × ℝ → X)
    (z : PhysicalCone X × PhysicalCone X) : shortGeodesicEval g 0 z = z.1 := by
  simp [shortGeodesicEval]

@[simp] theorem shortGeodesicEval_one (g : (X × X) × ℝ → X)
    (z : PhysicalCone X × PhysicalCone X) : shortGeodesicEval g 1 z = z.2 := by
  simp [shortGeodesicEval]

omit [MetricSpace X] in
private theorem scale_radius_unit (q : X × Ioi (0 : ℝ)) :
    scale (q.2 : ℝ) (unitLift q.1) = positive q := by
  rw [unitLift, scale_positive q.2.2]
  exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

private theorem ray_dist_polar {x y : X} {r s α β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hxy : min (dist x y) π = |α - β|) :
    dist (scale r (unitLift x)) (scale s (unitLift y)) = dist (polar α r) (polar β s) := by
  apply eq_of_sq_eq_sq dist_nonneg dist_nonneg
  rw [dist_polar_sq, ← cos_abs (α - β), ← hxy]
  rcases hr.eq_or_lt with rfl | hr
  · simp [radius_scale hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [radius_scale hr.le]
  rw [unitLift, unitLift, scale_positive hr, scale_positive hs, dist_sq]
  change (r * 1) ^ 2 + (s * 1) ^ 2 -
    2 * (r * 1) * (s * 1) * cos (min (dist x y) π) = _
  simp only [mul_one]

private theorem shortPlanarChord_arg_mem {δ r₀ r₁ t : ℝ} (hδ : 0 < δ) (hπ : δ ≤ π)
    (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (ht : t ∈ Icc (0 : ℝ) 1) :
    (shortPlanarChord δ r₀ r₁ t).arg ∈ Icc 0 δ :=
  arg_mem_of_mem_closedSector hδ
    (convex_closedSector δ (polar_mem_closedSector hπ h₀ ⟨le_rfl, hδ.le⟩)
      (polar_mem_closedSector hπ h₁ ⟨hδ.le, le_rfl⟩) (sub_nonneg.mpr ht.2) ht.1 (by ring))

private theorem shortGeodesicRayEval_between (g : (X × X) × ℝ → X) (x y : X)
    {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) (hπ : dist x y < π / 2)
    (hg : IsGeodesicBetween (fun t ↦ g ((x,y),t)) x y) :
    IsGeodesicBetween (shortGeodesicRayEval g x y r₀ r₁) (scale r₀ (unitLift x)) (scale r₁ (unitLift y)) := by
  by_cases hxy : dist x y = 0
  · have e := dist_eq_zero.mp hxy
    subst y
    have hfun : shortGeodesicRayEval g x x r₀ r₁ = fun t ↦ scale ((1-t)*r₀+t*r₁) (unitLift x) := by
      funext t
      simp [shortGeodesicRayEval]
    rw [hfun]
    refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp, by simp⟩
    have hpos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ (1-u)*r₀+u*r₁ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) h₀.le) (mul_nonneg hu.1 h₁.le)
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
    rw [dist_scale_same_point (hpos s hs) (hpos t ht), dist_scale_same_point h₀.le h₁.le,
      radius_unitLift, mul_one, mul_one, ← abs_mul]
    congr 1
    ring
  let δ := dist x y
  let w := shortPlanarChord δ r₀ r₁
  have hδ : 0 < δ := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  have hδπ : δ ≤ π := by dsimp [δ]; linarith only [hπ, pi_pos]
  have hg₀ : g ((x,y),0) = x := hg.2.1
  have hg₁ : g ((x,y),1) = y := hg.2.2
  have harg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (w t).arg ∈ Icc 0 δ :=
    shortPlanarChord_arg_mem hδ hδπ h₀.le h₁.le ht
  have hfrac (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (w t).arg / δ ∈ Icc 0 1 :=
    ⟨div_nonneg (harg t ht).1 hδ.le, (div_le_one hδ).mpr (harg t ht).2⟩
  have hdist (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (shortGeodesicRayEval g x y r₀ r₁ s) (shortGeodesicRayEval g x y r₀ r₁ t) = dist (w s) (w t) := by
    have hb := hg.1.dist_eq _ (hfrac s hs) _ (hfrac t ht)
    rw [hg₀, hg₁] at hb
    change dist (g ((x,y),(w s).arg / δ)) (g ((x,y),(w t).arg / δ)) =
      |(w t).arg / δ - (w s).arg / δ| * δ at hb
    rw [← sub_div, abs_div, abs_of_pos hδ, div_mul_cancel₀ _ hδ.ne', abs_sub_comm] at hb
    have habs : |(w s).arg - (w t).arg| ≤ π :=
      abs_le.mpr ⟨by linarith [(harg s hs).1, (harg t ht).2],
        by linarith [(harg s hs).2, (harg t ht).1]⟩
    simp only [shortGeodesicRayEval, ite_eq_right hxy]
    exact (ray_dist_polar (norm_nonneg (w s)) (norm_nonneg (w t))
      (by rw [hb]; exact min_eq_left habs)).trans
      (congrArg₂ dist (eq_polar_arg_norm (w s)).symm (eq_polar_arg_norm (w t)).symm)
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
  · rw [hdist s hs t ht, hdist 0 (by simp) 1 (by simp)]
    exact (isGeodesic_seg (polar 0 r₀) (polar δ r₁)).dist_eq s hs t ht
  · simp [shortGeodesicRayEval, hxy, shortPlanarChord, norm_polar _ h₀.le, arg_polar h₀ le_rfl pi_pos.le, hg₀]
  · have ha : (polar (dist x y) r₁).arg = dist x y := arg_polar h₁ dist_nonneg hδπ
    simp [shortGeodesicRayEval, hxy, shortPlanarChord, norm_polar _ h₁.le, ha, hg₁]

private theorem radial_from_apex (p : PhysicalCone X) :
    IsGeodesicBetween (fun t ↦ scale t p) apex p := by
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, scale_zero _, scale_one _⟩
  simp only [scale_zero, scale_one, dist_apex_left, dist_scale_same_point hs.1 ht.1,
    abs_sub_comm s t]

private theorem radial_to_apex (p : PhysicalCone X) :
    IsGeodesicBetween (fun t ↦ scale (1 - t) p) p apex := by
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp, by simp⟩
  simp only [sub_zero, sub_self, scale_zero, scale_one, dist_apex_right,
    dist_scale_same_point (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]
  rw [show 1 - s - (1 - t) = t - s by ring]

private theorem shortGeodesicCore_between {g : (X × X) × ℝ → X}
    (hg : ∀ x y : X, dist x y < π / 2 → IsGeodesicBetween (fun t ↦ g ((x,y),t)) x y)
    {z : PhysicalCone X × PhysicalCone X}
    (hz : z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X) :
    IsGeodesicBetween (fun t ↦ shortGeodesicCore g t z) z.1 z.2 := by
  classical
  rcases z with ⟨p,q⟩
  by_cases hp : p = apex
  · subst p
    simpa [shortGeodesicCore] using radial_from_apex q
  by_cases hq : q = apex
  · subst q
    simpa [shortGeodesicCore, hp] using radial_to_apex p
  have hshort := (hz.resolve_left hp).resolve_left hq
  rcases p with ⟨u | a⟩
  · cases u
    exact (hp rfl).elim
  rcases q with ⟨u | b⟩
  · cases u
    exact (hq rfl).elim
  have hbase := (ConePair.positive_mem_shortPairs_iff a b).mp hshort
  have hx : Nonempty X := ⟨a.1⟩
  have h := shortGeodesicRayEval_between g a.1 b.1 a.2.2 b.2.2 hbase (hg _ _ hbase)
  rw [scale_radius_unit, scale_radius_unit] at h
  change IsGeodesicBetween (fun t ↦ shortGeodesicCore g t (positive a, positive b)) (positive a) (positive b)
  have ea : positive a ≠ apex := hp
  have eb : positive b ≠ apex := hq
  have hfun : (fun t ↦ shortGeodesicCore g t (positive a, positive b)) =
      shortGeodesicRayEval g a.1 b.1 a.2 b.2 := by
    funext t
    rw [shortGeodesicCore, ite_eq_right ea, ite_eq_right eb, dite_eq_left hx]
    rfl
  rwa [hfun]

/-- Every active short pair and every radial leg follows a literal constant-speed
physical cone geodesic. -/
theorem isGeodesicBetween_shortGeodesicEval {g : (X × X) × ℝ → X}
    (hg : ∀ x y : X, dist x y < π / 2 → IsGeodesicBetween (fun t ↦ g ((x,y),t)) x y)
    {z : PhysicalCone X × PhysicalCone X}
    (hz : z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X) :
    IsGeodesicBetween (fun t ↦ shortGeodesicEval g t z) z.1 z.2 := by
  have hc := shortGeodesicCore_between hg hz
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : shortGeodesicEval g t z = shortGeodesicCore g t z := by
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact (shortGeodesicEval_zero g z).trans hc.2.1.symm
    rcases ht.2.eq_or_lt with rfl | ht₁
    · exact (shortGeodesicEval_one g z).trans hc.2.2.symm
    simp [shortGeodesicEval, ht₀.not_ge, ht₁.not_ge]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, shortGeodesicEval_zero g z, shortGeodesicEval_one g z⟩
  rw [he s hs, he t ht, he 0 (by simp), he 1 (by simp)]
  exact hc.1.dist_eq s hs t ht

section Measurable

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private theorem measurable_shortGeodesicRayEval {Ω : Type*} [MeasurableSpace Ω]
    {g : (X × X) × ℝ → X} (hg : Measurable g) {x y : Ω → X} {r₀ r₁ t : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (h₀ : Measurable r₀) (h₁ : Measurable r₁)
    (ht : Measurable t) : Measurable (fun u ↦ shortGeodesicRayEval g (x u) (y u) (r₀ u) (r₁ u) (t u)) := by
  have hd : Measurable fun u ↦ dist (x u) (y u) := measurable_dist.comp (hx.prodMk hy)
  have hw : Measurable fun u ↦ shortPlanarChord (dist (x u) (y u)) (r₀ u) (r₁ u) (t u) := by
    simp only [shortPlanarChord, seg, polar_eq_mul_exp]
    fun_prop
  apply Measurable.ite (measurableSet_eq_fun hd measurable_const)
  · exact measurable_scale.comp ((((measurable_const.sub ht).mul h₀).add (ht.mul h₁)).prodMk
      (measurable_unitLift.comp hx))
  · exact measurable_scale.comp (hw.norm.prodMk (measurable_unitLift.comp
      (hg.comp ((hx.prodMk hy).prodMk ((Complex.measurable_arg.comp hw).div hd)))))

/-- The cone-pair interpolation is jointly measurable in the two endpoints and time. -/
theorem measurable_shortGeodesicEval_joint {g : (X × X) × ℝ → X} (hg : Measurable g) :
    Measurable (fun w : (PhysicalCone X × PhysicalCone X) × ℝ ↦ shortGeodesicEval g w.2 w.1) := by
  classical
  let Ω := (PhysicalCone X × PhysicalCone X) × ℝ
  have hp : Measurable (fun w : Ω ↦ w.1.1) := measurable_fst.comp measurable_fst
  have hq : Measurable (fun w : Ω ↦ w.1.2) := measurable_snd.comp measurable_fst
  have ht : Measurable (fun w : Ω ↦ w.2) := measurable_snd
  apply Measurable.ite (measurableSet_le ht measurable_const) hp
  apply Measurable.ite (measurableSet_le measurable_const ht) hq
  unfold shortGeodesicCore
  apply Measurable.ite (measurableSet_eq_fun hp measurable_const) (measurable_scale.comp (ht.prodMk hq))
  apply Measurable.ite (measurableSet_eq_fun hq measurable_const)
    (measurable_scale.comp ((measurable_const.sub ht).prodMk hp))
  by_cases hX : Nonempty X
  · simp only [hX]
    exact measurable_shortGeodesicRayEval hg ((LogEntropyTransport.measurable_baseWithDefault _).comp hp)
      ((LogEntropyTransport.measurable_baseWithDefault _).comp hq) (measurable_radius.comp hp)
      (measurable_radius.comp hq) ht
  · simp [hX]

/-- The endpoint-pair evaluation at each fixed real time is measurable. -/
theorem measurable_shortGeodesicEval {g : (X × X) × ℝ → X} (hg : Measurable g) (t : ℝ) :
    Measurable (shortGeodesicEval g t) :=
  (measurable_shortGeodesicEval_joint hg).comp (measurable_id.prodMk measurable_const)

end Measurable

end

end EVIPaper.PhysicalCone
