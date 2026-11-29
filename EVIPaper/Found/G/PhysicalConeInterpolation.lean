module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalScaling

/-! codex. Prescribed distance subdivisions of the physical cone over a real normed space. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Sec2 Sec3

variable {X : Type*}

private noncomputable def onRay (x : X) (r : ℝ) : PhysicalCone X := scale r (unitLift x)

private theorem onRay_coords (o : X) (p : PhysicalCone X) :
    onRay (baseWithDefault o p) (radius p) = p := by
  rcases p with ⟨u | q⟩
  · cases u
    exact scale_zero _
  · change scale (q.2 : ℝ) (unitLift q.1) = positive q
    rw [unitLift, scale_positive q.2.2]
    exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

variable [MetricSpace X]

private theorem dist_sq_onRay (x y : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (onRay x r) (onRay y s) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (dist x y) Real.pi) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [onRay, radius_scale hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [onRay, radius_scale hr.le]
  simp only [dist_sq, onRay, unitLift, scale_positive hr, scale_positive hs]
  change (r * 1) ^ 2 + (s * 1) ^ 2 - 2 * (r * 1) * (s * 1) * Real.cos (min (dist x y) Real.pi) = _
  simp

private theorem dist_onRay_same (x : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (onRay x r) (onRay x s) = |r - s| := by
  simpa [onRay] using dist_scale_same_point hr hs (unitLift x)

private theorem dist_onRay_far {x y : X} (hxy : Real.pi ≤ dist x y)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (onRay x r) (onRay y s) = r + s := by
  apply eq_of_sq_eq_sq dist_nonneg (add_nonneg hr hs)
  rw [dist_sq_onRay _ _ hr hs, min_eq_right hxy, Real.cos_pi]
  ring

private theorem dist_onRay_eq_polar {x y : X} {r s α β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hxy : min (dist x y) Real.pi = |α - β|) :
    dist (onRay x r) (onRay y s) = dist (polar α r) (polar β s) := by
  apply eq_of_sq_eq_sq dist_nonneg dist_nonneg
  rw [dist_sq_onRay _ _ hr hs, dist_polar_sq, hxy, Real.cos_abs]

private theorem seg_dist_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    dist a (seg a b θ) = θ * dist a b ∧ dist (seg a b θ) b = (1 - θ) * dist a b := by
  have hg := isGeodesic_seg a b
  exact ⟨by simpa only [seg_zero, seg_one] using hg.dist_zero_left hθ,
    by simpa only [seg_zero, seg_one] using hg.dist_one_right hθ⟩

private theorem split_same (x : X) {r s θ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ z, dist (onRay x r) z = θ * dist (onRay x r) (onRay x s) ∧
      dist z (onRay x s) = (1 - θ) * dist (onRay x r) (onRay x s) := by
  let c := (1 - θ) * r + θ * s
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hr) (mul_nonneg hθ.1 hs)
  refine ⟨onRay x c, ?_, ?_⟩
  · rw [dist_onRay_same x hr hc, dist_onRay_same x hr hs, show r - c = θ * (r - s) by dsimp [c]; ring,
      abs_mul, abs_of_nonneg hθ.1]
  · rw [dist_onRay_same x hc hs, dist_onRay_same x hr hs, show c - s = (1 - θ) * (r - s) by
      dsimp [c]; ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]

private theorem split_far {x y : X} (hxy : Real.pi ≤ dist x y)
    {r s θ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ z, dist (onRay x r) z = θ * dist (onRay x r) (onRay y s) ∧
      dist z (onRay y s) = (1 - θ) * dist (onRay x r) (onRay y s) := by
  rw [dist_onRay_far hxy hr hs]
  have htravel : 0 ≤ θ * (r + s) := mul_nonneg hθ.1 (add_nonneg hr hs)
  have hleft : 0 ≤ (1 - θ) * (r + s) := mul_nonneg (sub_nonneg.mpr hθ.2) (add_nonneg hr hs)
  by_cases h : θ * (r + s) ≤ r
  · refine ⟨onRay x (r - θ * (r + s)), ?_, ?_⟩
    · rw [dist_onRay_same x hr (sub_nonneg.mpr h), sub_sub_cancel, abs_of_nonneg htravel]
    · rw [dist_onRay_far hxy (sub_nonneg.mpr h) hs]
      ring
  · have h' : 0 ≤ θ * (r + s) - r := sub_nonneg.mpr (le_of_not_ge h)
    refine ⟨onRay y (θ * (r + s) - r), ?_, ?_⟩
    · rw [dist_onRay_far hxy hr h']
      ring
    · rw [dist_onRay_same y h' hs, abs_of_nonpos (by nlinarith)]
      ring

/-- Inside the angular cutoff a planar chord gives the prescribed subdivision. -/
private theorem split_near {x y : X} (hxy : 0 < dist x y) (hπ : dist x y ≤ Real.pi)
    (hbase : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b : X, dist x b = t * dist x y ∧
      dist b y = (1 - t) * dist x y) {r s θ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ z, dist (onRay x r) z = θ * dist (onRay x r) (onRay y s) ∧
      dist z (onRay y s) = (1 - θ) * dist (onRay x r) (onRay y s) := by
  let δ := dist x y
  let a := polar 0 r
  let b := polar δ s
  let w := seg a b θ
  have ha : a ∈ closedSector δ := polar_mem_closedSector hπ hr ⟨le_rfl, hxy.le⟩
  have hb : b ∈ closedSector δ := polar_mem_closedSector hπ hs ⟨hxy.le, le_rfl⟩
  have hw : w ∈ closedSector δ := convex_closedSector δ ha hb (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  obtain ⟨harg₀, hargδ⟩ := arg_mem_of_mem_closedSector hxy hw
  obtain ⟨c, hc₀, hc₁⟩ := hbase (w.arg / δ)
    ⟨div_nonneg harg₀ hxy.le, (div_le_one hxy).mpr hargδ⟩
  have hd₀ : dist x c = w.arg := by rw [hc₀]; exact div_mul_cancel₀ _ hxy.ne'
  have hd₁ : dist c y = δ - w.arg := by
    rw [hc₁, sub_mul, one_mul, div_mul_cancel₀ _ hxy.ne']
  have h₀ : min (dist x c) Real.pi = |0 - w.arg| := by
    rw [hd₀, min_eq_left (hargδ.trans hπ), zero_sub, abs_neg, abs_of_nonneg harg₀]
  have h₁ : min (dist c y) Real.pi = |w.arg - δ| := by
    rw [hd₁, min_eq_left (by linarith : δ - w.arg ≤ Real.pi), abs_of_nonpos (sub_nonpos.mpr hargδ)]
    ring
  have hxy' : min (dist x y) Real.pi = |0 - δ| := by
    rw [min_eq_left hπ, zero_sub, abs_neg, abs_of_nonneg hxy.le]
  have hp : dist (onRay x r) (onRay c ‖w‖) = dist a w := by
    calc
      _ = dist a (polar w.arg ‖w‖) := dist_onRay_eq_polar hr (norm_nonneg _) h₀
      _ = _ := congrArg (dist a) (eq_polar_arg_norm w).symm
  have hq : dist (onRay c ‖w‖) (onRay y s) = dist w b := by
    calc
      _ = dist (polar w.arg ‖w‖) b := dist_onRay_eq_polar (norm_nonneg _) hs h₁
      _ = _ := congrArg (fun p ↦ dist p b) (eq_polar_arg_norm w).symm
  have hd : dist (onRay x r) (onRay y s) = dist a b := dist_onRay_eq_polar hr hs hxy'
  refine ⟨onRay c ‖w‖, ?_⟩
  rw [hp, hq, hd]
  exact seg_dist_split a b hθ

/-- The physical cone inherits exact distance subdivisions from its base. -/
theorem exists_dist_split_of_base (o : X)
    (hbase : ∀ (x y : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∃ b : X, dist x b = t * dist x y ∧ dist b y = (1 - t) * dist x y)
    (p q : PhysicalCone X) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ z, dist p z = θ * dist p q ∧ dist z q = (1 - θ) * dist p q := by
  obtain ⟨x, r, hr, hp⟩ : ∃ (x : X) (r : ℝ), 0 ≤ r ∧ onRay x r = p :=
    ⟨_, _, radius_nonneg p, onRay_coords o p⟩
  obtain ⟨y, s, hs, hq⟩ : ∃ (y : X) (s : ℝ), 0 ≤ s ∧ onRay y s = q :=
    ⟨_, _, radius_nonneg q, onRay_coords o q⟩
  rw [← hp, ← hq]
  by_cases h : x = y
  · subst y
    exact split_same x hr hs hθ
  by_cases hπ : Real.pi ≤ dist x y
  · exact split_far hπ hr hs hθ
  · exact split_near (dist_pos.mpr h) (le_of_not_ge hπ) (hbase x y) hr hs hθ

/-- Every pair of points of the physical cone over a real normed space admits a
prescribed distance subdivision, even for long pairs and at the apex. -/
theorem exists_dist_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : PhysicalCone E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃ z, dist p z = θ * dist p q ∧ dist z q = (1 - θ) * dist p q := by
  exact exists_dist_split_of_base (0 : E) (fun x y t ht ↦ ⟨seg x y t, seg_dist_split x y ht⟩) p q hθ

end EVIPaper.PhysicalCone
