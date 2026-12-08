module

public import CurvatureSign.Rates.GirthDetection

/-!
# The downward derivative jump at the angular cut

On each of the two shorter angular routes the observer's radial
projection is affine along the developed cone chord. The strict midpoint
failure therefore gives strict one-sided derivative inequalities.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows EVIPaper.PhysicalCone
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ]

private theorem inward_frame (c z : Γ) (p : PhysicalCone Γ) (hL : dist c z < π)
    (he : dist c (baseWithDefault c p) + dist z (baseWithDefault c p) = dist c z) :
    radialCoord c p = cos (dist c z)*radialCoord z p + sin (dist c z)*normalCoord z p := by
  rcases p with ⟨_ | ⟨u, r⟩⟩
  · simp [radialCoord, normalCoord, radius]
  change dist c u + dist z u = dist c z at he
  change (r : ℝ)*cos (min (dist c u) π) = cos (dist c z)*((r : ℝ)*cos (min (dist z u) π)) +
    sin (dist c z)*((r : ℝ)*sin (min (dist z u) π))
  rw [min_eq_left (by linarith only [he, hL, dist_nonneg (x := z) (y := u)]),
    min_eq_left (by linarith only [he, hL, dist_nonneg (x := c) (y := u)]),
    show dist c u = dist c z - dist z u by linarith only [he], cos_sub]
  ring

/-- Along a ray of angular descent, the observer's radial projection is
exactly affine on the whole cone chord between the two supplied points. -/
theorem radialCoord_on_inward_chord (c : Γ) {z p : Γ × Ioi (0 : ℝ)}
    {g : ℝ → PhysicalCone Γ} (hg : IsGeodesicBetween g (positive z) (positive p))
    (hL : dist c z.1 < π) (he : dist c p.1 + dist p.1 z.1 = dist c z.1)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    radialCoord c (g s) = (1-s)*radialCoord c (positive z) + s*radialCoord c (positive p) := by
  have hθ : dist z.1 p.1 < π := by
    rw [dist_comm]
    linarith only [he, hL, dist_nonneg (x := c) (y := p.1)]
  obtain ⟨_, _, hleft, hright⟩ := geodesic_centeredChord_distances c hg.1
    (hg.2.1 ▸ z.2.2) (hg.2.2 ▸ p.2.2) (by rwa [hg.2.1, hg.2.2]) hs
  simp only [hg.2.1, hg.2.2] at hleft hright
  let b := baseWithDefault c (g s)
  change dist z.1 b = _ at hleft
  change dist b p.1 = dist z.1 p.1 - _ at hright
  rw [← hleft, dist_comm z.1 p.1, dist_comm b p.1] at hright
  have hb : dist c b + dist z.1 b = dist c z.1 := by
    apply le_antisymm
    · linarith only [dist_triangle c p.1 b, hright, he]
    · simpa only [dist_comm b z.1] using dist_triangle c b z.1
  have hlin := inward_frame c z.1 (g s) hL hb
  have hp := inward_frame c z.1 (positive p) hL (by rwa [dist_comm p.1 z.1] at he)
  have hz : radialCoord c (positive z) = z.2 * cos (dist c z.1) := by
    change (z.2 : ℝ)*cos (min (dist c z.1) π) = _
    rw [min_eq_left hL.le]
  obtain ⟨hr, hn⟩ := frame_on_chord z hg hs
  rw [hlin, hr, hn, hz, hp]
  ring

private theorem deriv_of_affine_arm {f : ℝ → ℝ} {S : Set ℝ} {t d : ℝ} (hd : d ≠ 0)
    (hne : ∀ᶠ s in 𝓝[S] t, (s-t)/d ∈ Icc 0 1)
    (hf : ∀ v ∈ Icc (0 : ℝ) 1, f (t+v*d) = (1-v)*f t + v*f (t+d)) :
    HasDerivWithinAt f ((f (t+d)-f t)/d) S t := by
  let k := (f (t+d)-f t)/d
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ f t + (s-t)*k) k S t := by
    simpa using ((((hasDerivAt_id t).sub_const t).mul_const k).const_add (f t)).hasDerivWithinAt (s := S)
  apply hlin.congr_of_eventuallyEq
  · filter_upwards [hne] with s hs
    have h := hf ((s-t)/d) hs
    rw [div_mul_cancel₀ _ hd, add_sub_cancel] at h
    rw [h]
    dsimp [k]
    ring
  · simp

/-- Squared distance has a strict downward derivative jump at the same
interior time as the two opposite angular descents. -/
theorem ChordDescents.downward_jump {a : Γ × Ioi (0 : ℝ)} {γ : ℝ → PhysicalCone Γ}
    (W : ChordDescents a.1 γ) (hγ : IsGeodesic γ) :
    ∃ dl dr : ℝ, HasDerivWithinAt (fun s ↦ Fsq (positive a) (γ s)) dl (Iio W.t) W.t ∧
      HasDerivWithinAt (fun s ↦ Fsq (positive a) (γ s)) dr (Ioi W.t) W.t ∧ dr < dl := by
  let f (s : ℝ) := radialCoord a.1 (γ s)
  have ht := Ioo_subset_Icc_self W.interior
  have arm {d : ℝ} (hI : W.t+d ∈ Icc 0 1) (p : Γ × Ioi (0 : ℝ)) (hp : γ (W.t+d) = positive p)
      (hd : dist a.1 p.1 + dist p.1 W.center.1 = dist a.1 W.center.1) :
      ∀ v ∈ Icc (0 : ℝ) 1, f (W.t+v*d) = (1-v)*f W.t + v*f (W.t+d) := by
    intro v hv
    have hg := (IsGeodesicBetween.of_isGeodesic hγ).restrict ht hI
    rw [W.at_center, hp] at hg
    have hs := radialCoord_on_inward_chord a.1 hg W.below_cutoff hd hv
    dsimp only [f]
    rw [W.at_center, hp]
    simpa only [add_sub_cancel_left] using hs
  have hL : HasDerivWithinAt f ((f (W.t + -W.h)-f W.t)/(-W.h)) (Iio W.t) W.t := by
    apply deriv_of_affine_arm (neg_ne_zero.mpr W.h_pos.ne') _ (arm W.left_mem W.left W.at_left W.descents.left)
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self W.t W.h_pos)] with s hs
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hs.2.le) (neg_nonpos.mpr W.h_pos.le),
      (div_le_one_of_neg (neg_neg_of_pos W.h_pos)).mpr (by linarith only [hs.1])⟩
  have hR : HasDerivWithinAt f ((f (W.t+W.h)-f W.t)/W.h) (Ioi W.t) W.t := by
    apply deriv_of_affine_arm W.h_pos.ne' _ (arm W.right_mem W.right W.at_right W.descents.right)
    filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right W.t W.h_pos)] with s hs
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1.le) W.h_pos.le, (div_le_one W.h_pos).mpr (by linarith only [hs.2])⟩
  have hstrict : (f (W.t + -W.h)-f W.t)/(-W.h) < (f (W.t+W.h)-f W.t)/W.h := by
    rw [div_neg, ← neg_div, div_lt_div_iff_of_pos_right W.h_pos]
    change -(radialCoord a.1 (γ (W.t-W.h))-radialCoord a.1 (γ W.t)) < _
    dsimp only [f]
    linarith only [W.violation]
  let v := radius (γ 1)^2 - radius (γ 0)^2 - dist (γ 0) (γ 1)^2 + (2*dist (γ 0) (γ 1)^2)*W.t
  have hr : HasDerivAt (fun s ↦ radius (γ s)^2) v W.t :=
    (has_derivWithin_radius_sq hγ ht).hasDerivAt (Icc_mem_nhds W.interior.1 W.interior.2)
  have cost {S : Set ℝ} {k : ℝ} (hk : HasDerivWithinAt f k S W.t) :
      HasDerivWithinAt (fun s ↦ Fsq (positive a) (γ s)) ((v-2*a.2*k)/2) S W.t := by
    have hd := ((hr.hasDerivWithinAt.const_add ((a.2 : ℝ)^2)).sub (hk.const_mul (2*(a.2 : ℝ)))).div_const 2
    apply hd.congr (fun s _ ↦ ?_) ?_ <;>
      simp only [Pi.sub_apply, Fsq, dist_comm _ (positive a), dist_sq_frame, f] <;> ring
  exact ⟨_, _, cost hL, cost hR, by linarith only [mul_lt_mul_of_pos_left hstrict a.2.2]⟩

/-- Equations (e:confine) and (e:hull) from the ordinary positive defect,
including the strict downward derivative jump at the same interior cut. -/
theorem ArclengthGraph.confinement_of_positive_defect (G : ArclengthGraph Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {φ : PhysicalCone Γ → EReal} {lam ell : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hell : 0 ≤ ell) (hmod : 0 ≤ lam + ell) {a x w : PhysicalCone Γ}
    (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x w)
    (hadm : EndpointInequality φ lam γ) (hD : 0 < ordinaryDefect a γ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ A Z : Γ × Ioi (0 : ℝ),
      a = positive A ∧ γ t = positive Z ∧ IsAngularCut A.1 Z.1 ∧
      (∃ dl dr : ℝ, HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dl (Iio t) t ∧
        HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dr (Ioi t) t ∧ dr < dl) ∧
      max (radius a) (radius (γ t)) ≤ dist a x + dist x w ∧
      max (max (radius a) (radius x)) (radius w) ≤ 2*(dist a x + dist x w) ∧
      φ apex ≤ ((max (max (φ a).toReal (φ x).toReal) (φ w).toReal +
        2*ell*(dist a x + dist x w)^2 : ℝ) : EReal) := by
  rcases a with ⟨k | A⟩
  · cases k
    exact (hD.not_ge (ordinaryDefect_apex_anchor hγ.1).le).elim
  obtain ⟨F, _, _⟩ := G.exists_short_presentation pi_pos
  obtain ⟨W⟩ := F.descents_of_positive_defect A hγ.1 hD
  have hcut : IsAngularCut A.1 W.center.1 := ⟨W.below_cutoff, W.descents.distinct_paths F.geodesic⟩
  have ht := Ioo_subset_Icc_self W.interior
  have hrad := radius_bounds_of_angular_cut A.1 hg (a := positive A) hγ ht
    (by rw [W.at_center]; exact hcut)
  refine ⟨W.t, W.interior, A, W.center, rfl, W.at_center, hcut, W.downward_jump hγ.1, hrad.1, hrad.2, ?_⟩
  let C := threePointShiftLevel φ ell (positive A) x w
  let K := {p | radialShift φ ell p ≤ (C : EReal)}
  have haK : positive A ∈ K := (threePointShiftLevel_contains hbot ha hx hw ell).1
  have inK {s : ℝ} (hs : s ∈ Icc 0 1) : γ s ∈ K :=
    threePointShiftLevel_contains_chord hbot hmod ha hx hw hγ hadm hs
  have ho : apex ∈ K := F.apex_mem_of_opposite_descents hg
    ((radialShift_lsc hlsc).isClosed_preimage (C : EReal)) ⟨positive A, haK⟩
    (radialShift_sublevel_hasChords hbot hφ hmod) ⟨A.2, haK⟩
    ⟨W.center.2, W.at_center ▸ inK ht⟩ ⟨W.left.2, W.at_left ▸ inK W.left_mem⟩
    ⟨W.right.2, W.at_right ▸ inK W.right_mem⟩ W.descents
  exact apex_energy_of_shiftLevel hell ho hrad.2

/-- The angular cut, the downward jump and both radius bounds depend only on
the chord and its anchor, even when the anchor has infinite energy. -/
theorem ArclengthGraph.geometric_confinement (G : ArclengthGraph Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {a x w : PhysicalCone Γ}
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x w) (hD : 0 < ordinaryDefect a γ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ A Z : Γ × Ioi (0 : ℝ),
      a = positive A ∧ γ t = positive Z ∧ IsAngularCut A.1 Z.1 ∧
      (∃ dl dr : ℝ, HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dl (Iio t) t ∧
        HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dr (Ioi t) t ∧ dr < dl) ∧
      max (radius a) (radius (γ t)) ≤ dist a x + dist x w ∧
      max (max (radius a) (radius x)) (radius w) ≤ 2*(dist a x + dist x w) := by
  rcases a with ⟨k | A⟩
  · cases k
    exact (hD.not_ge (ordinaryDefect_apex_anchor hγ.1).le).elim
  obtain ⟨F, _, _⟩ := G.exists_short_presentation pi_pos
  obtain ⟨W⟩ := F.descents_of_positive_defect A hγ.1 hD
  have hcut : IsAngularCut A.1 W.center.1 := ⟨W.below_cutoff, W.descents.distinct_paths F.geodesic⟩
  exact ⟨W.t, W.interior, A, W.center, rfl, W.at_center, hcut, W.downward_jump hγ.1,
    radius_bounds_of_angular_cut A.1 hg hγ (Ioo_subset_Icc_self W.interior)
      (by rw [W.at_center]; exact hcut)⟩

/-- The extended-energy form of Lemma `l:confine` allows an arbitrary anchor. The
apex estimate is an inequality in the extended reals throughout. -/
theorem ArclengthGraph.confinement_extended_anchor (G : ArclengthGraph Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {φ : PhysicalCone Γ → EReal} {lam ell : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hell : 0 ≤ ell) (hmod : 0 ≤ lam + ell) {a x w : PhysicalCone Γ}
    (hx : x ∈ dom φ) (hw : w ∈ dom φ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ x w) (hadm : EndpointInequality φ lam γ)
    (hD : 0 < ordinaryDefect a γ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ A Z : Γ × Ioi (0 : ℝ),
      a = positive A ∧ γ t = positive Z ∧ IsAngularCut A.1 Z.1 ∧
      (∃ dl dr : ℝ, HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dl (Iio t) t ∧
        HasDerivWithinAt (fun s ↦ Fsq a (γ s)) dr (Ioi t) t ∧ dr < dl) ∧
      max (radius a) (radius (γ t)) ≤ dist a x + dist x w ∧
      max (max (radius a) (radius x)) (radius w) ≤ 2*(dist a x + dist x w) ∧
      φ apex ≤ max (max (φ a) (φ x)) (φ w) + ((2*ell*(dist a x + dist x w)^2 : ℝ) : EReal) := by
  by_cases ha : a ∈ dom φ
  · obtain ⟨t, ht, A, Z, eA, eZ, hcut, hjump, hr, hR, hE⟩ :=
      G.confinement_of_positive_defect hg hbot hlsc hφ hell hmod ha hx hw hγ hadm hD
    refine ⟨t, ht, A, Z, eA, eZ, hcut, hjump, hr, hR, ?_⟩
    have hmax (u v : ℝ) : ((max u v : ℝ) : EReal) = max (u : EReal) (v : EReal) :=
      EReal.coe_strictMono.monotone.map_max
    simpa only [EReal.coe_add, hmax, coe_toReal_of_mem_dom hbot ha, coe_toReal_of_mem_dom hbot hx,
      coe_toReal_of_mem_dom hbot hw] using hE
  · obtain ⟨t, ht, A, Z, eA, eZ, hcut, hjump, hr, hR⟩ := G.geometric_confinement hg hγ hD
    refine ⟨t, ht, A, Z, eA, eZ, hcut, hjump, hr, hR, ?_⟩
    have htop : φ a = ⊤ := top_le_iff.mp (le_of_not_gt ha)
    rw [htop, max_eq_left le_top, max_eq_left le_top, EReal.top_add_coe]
    exact le_top

end CurvatureSign.GraphCone
