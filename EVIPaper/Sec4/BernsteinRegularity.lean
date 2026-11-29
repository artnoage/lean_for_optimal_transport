module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Bernstein

/-!
# The derivative of the Bernstein density on the closed half-line

Theorem 4.11 (`ex:bernstein`), codex. Each dilated kernel has derivative
bounded in absolute value by one, independently of its scale. This gives
differentiation and continuity up to zero under a finite mixture.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology MeasureTheory

/-- The scale mixture of the explicit kernel slopes, including its value at zero. -/
noncomputable def bernsteinSlope (n : ℕ) (β : ℝ) (m : Measure ℝ) (c : ℝ) : ℝ :=
  -β + ∫ b, slope n (c / b ^ n) ∂m

private theorem slope_mem_Icc {d c : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) :
    slope d c ∈ Icc (-1 : ℝ) 0 := by
  rcases hc.eq_or_lt with rfl | hp
  · simp [slope, root_zero (show 0 < d by linarith)]
  · exact ⟨(slope_bounds hd hp).1, (slope_bounds hd hp).2.le⟩

private theorem measurable_scaledSlope (n : ℕ) (c : ℝ) :
    Measurable (fun b : ℝ => slope n (c / b ^ n)) := by
  unfold slope root
  fun_prop

private theorem norm_scaledSlope_le {n : ℕ} (hn : n ≠ 0) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ‖slope n (c / b ^ n)‖ ≤ 1 := by
  have hd : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  obtain ⟨hl, hu⟩ := slope_mem_Icc hd (div_nonneg hc (pow_nonneg hb.le n))
  rw [Real.norm_eq_abs, abs_of_nonpos hu]
  linarith

private theorem continuousAt_scaledSlope {n : ℕ} (hn : n ≠ 0) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) : ContinuousAt (fun x : ℝ => slope n (x / b ^ n)) c := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hr : ContinuousAt (fun x : ℝ => root n (x / b ^ n)) c :=
    (continuousAt_root hd).comp (continuousAt_id.div_const _)
  have hs := root_nonneg (d := (n : ℝ)) (div_nonneg hc (pow_nonneg hb.le n))
  exact ((continuousAt_const.add (continuousAt_const.mul hr)).neg).div
    ((continuousAt_const.add hr).pow 2) (pow_ne_zero 2 (by linarith))

private theorem hasDerivAt_dilatedKernel {n : ℕ} (hn : n ≠ 0) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (dilation (b ^ n) (kernel n)) (slope n (c / b ^ n)) c := by
  have ha := pow_pos hb n
  have hk := hasDerivAt_kernel n _ (Nat.cast_ne_zero.mpr hn) (div_pos hc ha)
  convert (hk.comp c ((hasDerivAt_id c).div_const (b ^ n))).const_mul (b ^ n) using 1
  · rfl
  · field_simp [ha.ne']

variable {n : ℕ} {m : Measure ℝ} [IsFiniteMeasure m]

/-- Differentiation under the integral at each positive density. -/
theorem hasDerivAt_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ)
    {c : ℝ} (hc : 0 < c) : HasDerivAt (bernstein n β m) (bernsteinSlope n β m c) c := by
  have hInt := integrable_dilation_of_linear_bound (μ := m) (a := fun b : ℝ => b ^ n) hc.le
    (fun x hx => abs_kernel_le n hx) (hm.mono fun b hb => pow_pos hb n)
    (measurable_dilation_kernel n c).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun x b : ℝ => dilation (b ^ n) (kernel n) x)
    (F' := fun x b : ℝ => slope n (x / b ^ n)) (bound := fun _ => (1 : ℝ))
    (s := Ioi 0) (Ioi_mem_nhds hc)
    (Eventually.of_forall fun x => (measurable_dilation_kernel n x).aestronglyMeasurable) hInt
    (measurable_scaledSlope n c).aestronglyMeasurable
    (hm.mono fun b hb x hx => norm_scaledSlope_le hn hb hx.le) (integrable_const 1)
    (hm.mono fun b hb _ hx => hasDerivAt_dilatedKernel hn hb hx)
  change HasDerivAt ((fun x : ℝ => -β * id x) + fun x => ∫ b, dilation (b ^ n) (kernel n) x ∂m)
    (-β + ∫ b, slope n (c / b ^ n) ∂m) c
  simpa only [mul_one] using (((hasDerivAt_id c).const_mul (-β)).add h.2)

/-- Dominated continuity of the explicit derivative, also at the right endpoint. -/
theorem continuousOn_bernsteinSlope (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    ContinuousOn (bernsteinSlope n β m) (Ici 0) := by
  refine continuousOn_const.add (continuousOn_of_dominated (μ := m)
    (F := fun x b : ℝ => slope n (x / b ^ n)) (bound := fun _ => (1 : ℝ))
    (fun x _ => (measurable_scaledSlope n x).aestronglyMeasurable)
    (fun _ hx => hm.mono fun _ hb => norm_scaledSlope_le hn hb hx)
    (integrable_const 1) ?_)
  exact hm.mono fun _ hb _ hx => (continuousAt_scaledSlope hn hb hx).continuousWithinAt

/-- The same integral formula is the right derivative at zero. -/
theorem hasDerivWithinAt_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    HasDerivWithinAt (bernstein n β m) (bernsteinSlope n β m c) (Ici 0) c := by
  rcases hc.eq_or_lt with rfl | hp
  · have h := isEnergyDensity_bernstein hn hm β
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun x hx => (hasDerivAt_bernstein hn hm β hx).differentiableAt.differentiableWithinAt)
      (h.continuousWithinAt_zero.mono Ioi_subset_Ici_self) self_mem_nhdsWithin
    refine (((continuousOn_bernsteinSlope hn hm β) 0 le_rfl).mono Ioi_subset_Ici_self).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hasDerivAt_bernstein hn hm β hx).deriv.symm
  · exact (hasDerivAt_bernstein hn hm β hp).hasDerivWithinAt

/-- The Bernstein density belongs to C¹ on the closed positive half-line. -/
theorem contDiffOn_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    ContDiffOn ℝ 1 (bernstein n β m) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  exact ⟨fun _ hc => (hasDerivWithinAt_bernstein hn hm β hc).differentiableWithinAt,
    (continuousOn_bernsteinSlope hn hm β).congr fun c hc =>
      (hasDerivWithinAt_bernstein hn hm β hc).derivWithin (uniqueDiffOn_Ici 0 c hc)⟩

/-- The bounds for the actual derivative on the half-line, including zero. -/
theorem derivWithin_bernstein_bounds (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    derivWithin (bernstein n β m) (Ici 0) c ∈ Icc (-β - m.real univ) (-β) := by
  have hd : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hbounds := hm.mono fun b hb => slope_mem_Icc hd (div_nonneg hc (pow_nonneg hb.le n))
  have hi : Integrable (fun b : ℝ => slope n (c / b ^ n)) m :=
    (integrable_const (1 : ℝ)).mono' (measurable_scaledSlope n c).aestronglyMeasurable
      (hm.mono fun _ hb => norm_scaledSlope_le hn hb hc)
  have hl := integral_mono_ae (integrable_const (-1 : ℝ)) hi (hbounds.mono fun _ h => h.1)
  have hu := integral_nonpos_of_ae (hbounds.mono fun _ h => h.2)
  rw [(hasDerivWithinAt_bernstein hn hm β hc).derivWithin (uniqueDiffOn_Ici 0 c hc)]
  simp only [integral_const, smul_eq_mul, mul_neg, mul_one] at hl
  exact ⟨by dsimp [bernsteinSlope]; linarith, by dsimp [bernsteinSlope]; linarith⟩

/-- The ordinary derivative satisfies the same pointwise bounds at every positive density. -/
theorem deriv_bernstein_bounds (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ)
    {c : ℝ} (hc : 0 < c) :
    deriv (bernstein n β m) c ∈ Icc (-β - m.real univ) (-β) := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hc)]
  exact derivWithin_bernstein_bounds hn hm β hc.le

/-- The endpoint derivative of the density is exactly the drift minus the total scale mass. -/
theorem hasDerivWithinAt_bernstein_zero (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    HasDerivWithinAt (bernstein n β m) (-β - m.real univ) (Ici 0) 0 := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  simpa [bernsteinSlope, slope, root_zero hd, sub_eq_add_neg] using
    hasDerivWithinAt_bernstein hn hm β (le_refl 0)

private theorem tendsto_scaledSlope_atTop {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun c : ℝ => slope n (c / b ^ n)) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hr : Tendsto (fun c : ℝ => root n (c / b ^ n)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hd)).comp
      (tendsto_id.atTop_div_const (pow_pos hb n))
  have hu := (tendsto_atTop_add_const_left _ 1 hr).const_div_atTop (1 : ℝ)
  have hlim := (((hu.pow 2).const_mul (1 / (n : ℝ))).add
    (hu.const_mul (1 - 1 / (n : ℝ)))).neg
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  have hs := root_nonneg (d := (n : ℝ)) (div_nonneg hc (pow_nonneg hb.le n))
  have hden : 1 + root n (c / b ^ n) ≠ 0 := by linarith
  unfold slope
  field_simp [hden]
  ring

/-- The derivative itself converges to the recession slope at infinity. -/
theorem tendsto_deriv_bernstein_atTop (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    Tendsto (deriv (bernstein n β m)) atTop (𝓝 (-β)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := (atTop : Filter ℝ))
    (F := fun c b : ℝ => slope n (c / b ^ n)) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun c => (measurable_scaledSlope n c).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hc => hm.mono fun _ hb => norm_scaledSlope_le hn hb hc)
    (integrable_const 1) (hm.mono fun _ hb => tendsto_scaledSlope_atTop hn hb)
  simp only [integral_zero] at h
  have hh := h.const_add (-β)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact (hasDerivAt_bernstein hn hm β hc).deriv.symm

/-- The function `f(s) = βs + ∫ bs/(b+s) dm` in equation (4.11). -/
noncomputable def bernsteinProfile (β : ℝ) (m : Measure ℝ) (s : ℝ) : ℝ :=
  β * s + ∫ b, b * s / (b + s) ∂m

/-- The quotient of the profile is the Stieltjes integral in the one-dimensional density. -/
theorem bernsteinProfile_eq (β : ℝ) (m : Measure ℝ) (s : ℝ) :
    bernsteinProfile β m s = (β + bernI 1 m s) * s := by
  have h (b : ℝ) : b * s / (b + s) = (b / (b + s)) * s := by ring
  simp only [bernsteinProfile, h, integral_mul_const, bernI, Nat.cast_one, root, div_one,
    Real.rpow_one, add_mul]

/-- The right derivative of the profile is β plus the full mass, with no moment condition. -/
theorem hasDerivWithinAt_bernsteinProfile_zero (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    HasDerivWithinAt (bernsteinProfile β m) (β + m.real univ) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine ((tendsto_bernI_zero (n := 1) one_ne_zero hm).const_add β).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hp : 0 < c := hc
  rw [slope_def_field, bernsteinProfile_eq, bernsteinProfile_eq, mul_zero, sub_zero, sub_zero,
    mul_div_cancel_right₀ _ hp.ne']

omit [IsFiniteMeasure m] in
/-- The canonical mixture agrees with the displayed definition of E, including dimension one
and the zero-density endpoint. -/
theorem bernstein_eq_profile (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    bernstein n β m c = -c ^ (((n : ℝ) - 1) / n) * bernsteinProfile β m (root n c) := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hI : bernI 1 m (root n c) = bernI n m c := by
    simp [bernI, root]
  rw [bernstein_eq hn hm β hc, bernsteinProfile_eq, hI]
  rcases hc.eq_or_lt with rfl | hp
  · simp [root_zero hd]
  · have hr : c ^ (((n : ℝ) - 1) / n) * root n c = c := by
      unfold root
      rw [← Real.rpow_add hp, show (((n : ℝ) - 1) / n + 1 / n) = 1 by field_simp; ring, Real.rpow_one]
    linear_combination (β + bernI n m c) * hr

/-- The endpoint slopes of the density and its Stieltjes profile agree up to sign. -/
theorem slopeZero_bernstein_eq_neg_profile_deriv (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    EVIPaper.Sec2.slopeZero (bernstein n β m) =
      ((-derivWithin (bernsteinProfile β m) (Ici 0) 0 : ℝ) : EReal) := by
  rw [slopeZero_bernstein hn hm β,
    (hasDerivWithinAt_bernsteinProfile_zero hm β).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]

end EVIPaper.Sec4
