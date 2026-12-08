module

public import CurvatureSign.GraphCones.FrameAngle

/-!
# Angle pairings in the interior of a page

Each geodesic arm develops straight for an initial interval. Its planar velocity computes
the up-product with any other arm and supplies a common linear support for the incoming
function. The argument includes stationary arms and remote observers.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone
open scoped InnerProductSpace

variable {Γ : Type*} [MetricSpace Γ]

/-- Development of the initial interval of an ambient chord in a single page. -/
structure PageVelocity (E : LinkEdge Γ) (γ : ℝ → PhysicalCone Γ) (V : ℂ) : Prop where
  initial : E.inPage (γ 0)
  germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), E.inPage (γ t) ∧ E.planar (γ t) = E.planar (γ 0) + t • V
  speed : ‖V‖ = dist (γ 0) (γ 1)

theorem FiniteMetricLink.exists_pageVelocity (G : FiniteMetricLink Γ) (i : G.Edge)
    (hπ : (G.edge i).length ≤ π) (q : Γ × Ioi (0 : ℝ)) (hi : q.1 ∈ (G.edge i).interiorPoints)
    {γ : ℝ → PhysicalCone Γ} {p : PhysicalCone Γ} (hγ : IsGeodesicBetween γ (positive q) p) :
    ∃ V, PageVelocity (G.edge i) γ V := by
  let E := G.edge i
  have h₀ : E.inPage (γ 0) := by rw [hγ.2.1]; exact E.interior_subset hi
  have he := (tendsto_chord_start hγ).eventually (G.eventually_inPage i q hi)
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < δ at hδ
  let b := min (δ / 2) (1 / 2)
  have hb : 0 < b := lt_min (half_pos hδ) (by norm_num)
  have hbu : b ∈ Icc 0 1 := ⟨hb.le, (min_le_right _ _).trans (by norm_num)⟩
  have hbd : b < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hbpage : E.inPage (γ b) := hnear ⟨hb, hbd⟩
  let z := E.planar (γ 0)
  let v := E.planar (γ b)
  let V := b⁻¹ • (v - z)
  refine ⟨V, h₀, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    have htpage : E.inPage (γ t) := hnear ⟨ht.1, ht.2.trans hbd⟩
    let g := fun u : ℝ ↦ γ (0 + u * (b - 0))
    have hg : IsGeodesicBetween g (γ 0) (γ b) := hγ.restrict zero_mem_unit hbu
    have ht' : t / b ∈ Icc 0 1 := ⟨div_nonneg ht.1.le hb.le, (div_le_one hb).2 ht.2.le⟩
    have heq : g (t / b) = γ t := by simp [g, div_mul_cancel₀ _ hb.ne']
    have hline := E.planar_on_chord hπ hg.1 ht' (hg.2.1 ▸ h₀) (hg.2.2 ▸ hbpage) (heq ▸ htpage)
    rw [heq, hg.2.1, hg.2.2] at hline
    refine ⟨htpage, hline.trans ?_⟩
    change (1 - t / b) • z + (t / b) • v = z + t • (b⁻¹ • (v - z))
    rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
    abel
  · have hdist := (E.dist_planar hπ hbpage h₀).trans (dist_comm _ _)
    rw [hγ.1.dist_zero_left hbu] at hdist
    change dist v z = _ at hdist
    change ‖b⁻¹ • (v - z)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), ← dist_eq_norm, hdist,
      inv_mul_cancel_left₀ hb.ne']

private theorem affine_dist_sq (z u v : ℂ) (a b : ℝ) :
    dist (z + a • u) (z + b • v) ^ 2 =
      (a * ‖u‖) ^ 2 + (b * ‖v‖) ^ 2 - 2 * a * b * ⟪u, v⟫_ℝ := by
  rw [dist_add_left, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem PageVelocity.upProd_eq {E : LinkEdge Γ} (hπ : E.length ≤ π) {γ η : ℝ → PhysicalCone Γ}
    {u v : ℂ} (hu : PageVelocity E γ u) (hv : PageVelocity E η v) (hc : γ 0 = η 0)
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) : upProd γ η = ⟪u, v⟫_ℝ := by
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hu.germ.prod_mk hv.germ, eventually_dbl_mem] with x h ht
  have hd := E.dist_planar hπ h.1.1 h.2.1
  rw [h.1.2, h.2.2, hc] at hd
  change _ = Theta γ η x.1 x.2
  rw [Theta, eq_div_iff (mul_pos (mul_pos (by norm_num) ht.1.1) ht.2.1).ne',
    hγ.dist_zero_left ⟨ht.1.1.le, ht.1.2⟩, hη.dist_zero_left ⟨ht.2.1.le, ht.2.2⟩,
    ← hu.speed, ← hv.speed, ← hd, affine_dist_sq]
  ring

theorem PageVelocity.norm_add_eq_turn {E : LinkEdge Γ} (hπ : E.length ≤ π)
    {γ ζ : ℝ → PhysicalCone Γ} {u v : ℂ} (hu : PageVelocity E γ u) (hv : PageVelocity E ζ v)
    (hc : γ 0 = ζ 0) (hγ : IsGeodesic γ) (hζ : IsGeodesic ζ) :
    ‖u + v‖ = sqrt (DeltaSq γ ζ) := by
  rw [DeltaSq, ← hu.speed, ← hv.speed, hu.upProd_eq hπ hv hc hγ hζ,
    show ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * ⟪u, v⟫_ℝ = ‖u + v‖ ^ 2 by rw [norm_add_sq_real]; ring,
    sqrt_sq (norm_nonneg _)]

theorem abs_component_le (θ : ℝ) (z : ℂ) : |component θ z| ≤ ‖z‖ := by
  calc _ = |component θ (polar z.arg ‖z‖)| := congrArg (fun w ↦ |component θ w|) (eq_polar_arg_norm z)
    _ ≤ _ := by
      rw [component_polar, abs_mul, abs_of_nonneg (norm_nonneg _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg z)

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

private theorem page_support_deriv (i : G.Edge) (hπ : (G.edge i).length < π)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {u : ℂ} (hu : PageVelocity (G.edge i) γ u)
    (w : PhysicalCone Γ) {L : ℝ} (H : SpatialChord w (G.incoming w) (G.outgoing w) L 0 1 γ) :
    radius w * (component ((G.edge i).planar (γ 0)).arg u +
      G.coefficient * edgeCorrection (G.edge i).length u) ≤ chordRightDeriv (G.incoming w) γ := by
  let E := G.edge i
  let z := E.planar (γ 0)
  have h₀ := E.planar_spec hπ.le hu.initial
  have hz : component z.arg z = ‖z‖ := by
    calc _ = component z.arg (polar z.arg ‖z‖) := congrArg (component z.arg) (eq_polar_arg_norm z)
      _ = _ := by rw [component_polar, sub_self, cos_zero, mul_one]
  have hdz := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (H.hasDerivWithinAt_incoming hγ le_rfl)
  apply ge_of_tendsto hdz
  filter_upwards [hu.germ, Ioc_mem_nhdsGT zero_lt_one] with t hg ht
  obtain ⟨hpage, hpt, _⟩ := E.planar_spec hπ.le hg.1
  have hI₀ := G.incoming_chart i hπ w h₀.1
  have hIt := G.incoming_chart i hπ w hpage
  rw [h₀.2.1] at hI₀
  rw [hpt, hg.2] at hIt
  change G.incoming w (γ 0) = pageIncoming E.length G.coefficient (radius w) z at hI₀
  change G.incoming w (γ t) = pageIncoming E.length G.coefficient (radius w) (z + t • u) at hIt
  have hu' := (le_abs_self _).trans (abs_component_le z.arg (z + t • u))
  have hc : component z.arg (z + t • u) = ‖z‖ + t * component z.arg u := by
    simpa only [one_smul, one_mul, hz] using component_comb z.arg 1 t z u
  have he : edgeCorrection E.length (z + t • u) =
      edgeCorrection E.length z + t * edgeCorrection E.length u := by
    simpa only [one_smul, one_mul] using edgeCorrection_comb E.length 1 t z u
  rw [hc] at hu'
  rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
  change _ ≤ G.incoming w (γ t) - G.incoming w (γ 0)
  rw [hIt, hI₀]
  simp only [pageIncoming, he]
  change radius w * (component z.arg u + G.coefficient * edgeCorrection E.length u) * t ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu' (radius_nonneg w)]

theorem angle_in_page (hshort : ∀ i, (G.edge i).length < π) (i : G.Edge)
    (q : Γ × Ioi (0 : ℝ)) (hi : q.1 ∈ (G.edge i).interiorPoints) {p r w : PhysicalCone Γ}
    {γ ζ η : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ (positive q) p)
    (hζ : IsGeodesicBetween ζ (positive q) r) (hη : IsGeodesicBetween η (positive q) w)
    {R : ℝ} (hx : (q.2 : ℝ) ≤ R) (hw : radius w ≤ R) (hp : radius p ≤ R) (hr : radius r ≤ R) :
    -(R * (3 + G.coefficient * G.profileBound) * sqrt (DeltaSq γ ζ)) ≤
      upProd γ η + upProd ζ η + chordRightDeriv (G.incoming w) γ + chordRightDeriv (G.incoming w) ζ := by
  let E := G.edge i
  obtain ⟨u, hu⟩ := G.exists_pageVelocity i (hshort i).le q hi hγ
  obtain ⟨v, hv⟩ := G.exists_pageVelocity i (hshort i).le q hi hζ
  obtain ⟨n, hn⟩ := G.exists_pageVelocity i (hshort i).le q hi hη
  have hR := (radius_nonneg _).trans hw
  obtain ⟨L, _, H⟩ := G.spatialChord_ball hshort hR
  have hA := G.page_support_deriv i (hshort i) hγ.1 hu w (H w γ hγ.1 hw
    (by simpa only [hγ.2.1, radius_positive] using hx) (by simpa only [hγ.2.2] using hp))
  have hB := G.page_support_deriv i (hshort i) hζ.1 hv w (H w ζ hζ.1 hw
    (by simpa only [hζ.2.1, radius_positive] using hx) (by simpa only [hζ.2.2] using hr))
  rw [hγ.2.1] at hA
  rw [hζ.2.1] at hB
  let θ := (E.planar (positive q)).arg
  have hnR : ‖n‖ ≤ 2 * R := by
    have h := dist_triangle (positive q) apex w
    rw [dist_apex_right, dist_apex_left, radius_positive] at h
    rw [hn.speed, hη.2.1, hη.2.2]
    linarith only [h, hx, hw]
  have hi' := (abs_le.mp (abs_real_inner_le_norm (u + v) n)).1
  rw [inner_add_left] at hi'
  have hc := (abs_le.mp (abs_component_le θ (u + v))).1
  have hccomb : component θ (u + v) = component θ u + component θ v := by
    simpa only [one_smul, one_mul] using component_comb θ 1 1 u v
  rw [hccomb] at hc
  have hcos : 0 < cos (E.length / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [E.positive, pi_pos], by linarith [hshort i]⟩
  have hE : |edgeCorrection E.length (u + v)| ≤ G.profileBound * ‖u + v‖ := by
    rw [edgeCorrection, abs_div, abs_of_pos hcos, div_eq_inv_mul]
    exact mul_le_mul (G.inv_cos_le_profileBound i) (abs_component_le _ _) (abs_nonneg _)
      (zero_le_one.trans G.one_le_profileBound)
  have hecomb : edgeCorrection E.length (u + v) = edgeCorrection E.length u + edgeCorrection E.length v := by
    simpa only [one_smul, one_mul] using edgeCorrection_comb E.length 1 1 u v
  rw [hecomb] at hE
  rw [hu.upProd_eq (hshort i).le hn (hγ.2.1.trans hη.2.1.symm) hγ.1 hη.1,
    hv.upProd_eq (hshort i).le hn (hζ.2.1.trans hη.2.1.symm) hζ.1 hη.1,
    ← hu.norm_add_eq_turn (hshort i).le hv (hγ.2.1.trans hζ.2.1.symm) hγ.1 hζ.1]
  have hm := G.coefficient_nonneg
  have hscale : radius w * (1 + G.coefficient * G.profileBound) ≤ R * (1 + G.coefficient * G.profileBound) :=
    mul_le_mul_of_nonneg_right hw (add_nonneg zero_le_one (mul_nonneg hm (zero_le_one.trans G.one_le_profileBound)))
  change radius w * (component θ u + G.coefficient * edgeCorrection E.length u) ≤ _ at hA
  change radius w * (component θ v + G.coefficient * edgeCorrection E.length v) ≤ _ at hB
  linarith only [hA, hB, hi', mul_le_mul_of_nonneg_left hnR (norm_nonneg (u + v)),
    mul_le_mul_of_nonneg_left hc (radius_nonneg w),
    mul_le_mul_of_nonneg_left (abs_le.mp hE).1 (mul_nonneg (radius_nonneg w) hm),
    mul_le_mul_of_nonneg_right hscale (norm_nonneg (u + v))]

end FiniteMetricLink

end CurvatureSign.GraphCone
