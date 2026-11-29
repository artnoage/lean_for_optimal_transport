module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.Energy

/-!
# Convexity along scalar LMS trajectories

codex, 2026-11-21. This is the real-valued case of antigravity's §§81 and 87.
Along the constant-density curve `(s ^ (1 + 2 / d) * r, s * g)`, the auxiliary
function scales by `s ^ 2`. Testing an affine support on that curve gives its
curvature inequality without differentiating the energy. Condition (7.3) gives
a twice differentiable lower support along each trajectory with nonnegative second derivative
at the contact point.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace EVIPaper.Sec2.LMSCurvature

/-- The affine function with slopes `a` and `b` supports `F` at `(r, g)`. -/
private def SupportsOnQuadrant (F : ℝ × ℝ → ℝ) (r g a b : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v →
    F (r, g) + a * (u - r) + b * (v - g) ≤ F (u, v)

/-- Separating the strict epigraph gives an affine support at every interior point. -/
private theorem exists_supportOnQuadrant {F : ℝ × ℝ → ℝ} (hf : ConvexOn ℝ positiveQuadrant F)
    {r g : ℝ} (hr : 0 < r) (hg : 0 < g) :
    ∃ a b : ℝ, SupportsOnQuadrant F r g a b := by
  have hQ : IsOpen positiveQuadrant := isOpen_Ioi.prod isOpen_Ioi
  have hp : (r, g) ∈ positiveQuadrant := ⟨hr, hg⟩
  let W := {p : (ℝ × ℝ) × ℝ | p.1 ∈ positiveQuadrant ∧ F p.1 < p.2}
  have hopen : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun p h ↦ ?_
    have hF : ContinuousAt F p.1 := (hf.continuousOn hQ p.1 h.1).continuousAt (hQ.mem_nhds h.1)
    exact inter_mem ((hQ.preimage continuous_fst).mem_nhds h.1)
      ((hF.comp continuousAt_fst).eventually_lt continuousAt_snd h.2)
  have hnot : ((r, g), F (r, g)) ∉ W := fun h ↦ (lt_irrefl _) h.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hf.convex_strict_epigraph hopen hnot
  let A := L ((1, 0), 0)
  let B := L ((0, 1), 0)
  let C := L ((0, 0), 1)
  have repr (x y z : ℝ) : L ((x, y), z) = x * A + y * B + z * C := by
    have hxyz : ((x, y), z) = x • (((1, 0), 0) : (ℝ × ℝ) × ℝ) +
        y • (((0, 1), 0) : (ℝ × ℝ) × ℝ) + z • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
      ext <;> simp
    rw [hxyz, map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  have hC : 0 < C := by
    have h := hL ((r, g), F (r, g) + 1) ⟨hp, by linarith⟩
    rw [repr, repr] at h
    linarith
  refine ⟨-A / C, -B / C, fun u v hu hv ↦ ?_⟩
  have hlim : Tendsto (fun z : ℝ ↦ L ((u, v), z)) (𝓝[>] (F (u, v)))
      (𝓝 (L ((u, v), F (u, v)))) :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  have habove : ∀ᶠ z in 𝓝[>] (F (u, v)), F (u, v) < z := self_mem_nhdsWithin
  have hbound : L ((r, g), F (r, g)) ≤ L ((u, v), F (u, v)) :=
    ge_of_tendsto hlim (habove.mono fun z hz ↦ (hL ((u, v), z) ⟨⟨hu, hv⟩, hz⟩).le)
  rw [repr, repr] at hbound
  calc
    _ = (F (r, g) * C - A * (u - r) - B * (v - g)) / C := by field_simp; ring
    _ ≤ F (u, v) := (div_le_iff₀ hC).mpr (by linarith)

private theorem second_nonneg_at_min {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x)
    (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ ↦ f x) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hm hmax
  have hz := heq.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hz
  linarith

private theorem second_nonpos_at_max {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ ↦ f x) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hm
  have hz := heq.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hz
  linarith

private theorem Nfun_constant_density {d : ℕ} (hd : 1 ≤ d) (lam : ℝ) (E : ℝ → ℝ)
    {r g s : ℝ} (hr : 0 < r) (hg : 0 < g) (hs : 0 < s) :
    Nfun d lam E (s ^ (1 + 2 / (d : ℝ)) * r, s * g) = s ^ 2 * Nfun d lam E (r, g) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : (s ^ (1 + 2 / (d : ℝ))) ^ d = s ^ (d + 2) := by
    rw [← Real.rpow_mul_natCast hs.le, show (1 + 2 / (d : ℝ)) * d = ((d + 2 : ℕ) : ℝ) by
      push_cast; field_simp]
    exact Real.rpow_natCast _ _
  unfold Nfun
  change (s ^ (1 + 2 / (d : ℝ)) * r / (s * g)) ^ d *
    E ((s * g) ^ (d + 2) / (s ^ (1 + 2 / (d : ℝ)) * r) ^ d) -
    lam / 2 * (s * g) ^ 2 = s ^ 2 * ((r / g) ^ d * E (g ^ (d + 2) / r ^ d) -
    lam / 2 * g ^ 2)
  rw [div_pow, mul_pow, mul_pow, mul_pow, hpow]
  have harg : s ^ (d + 2) * g ^ (d + 2) / (s ^ (d + 2) * r ^ d) = g ^ (d + 2) / r ^ d := by
    field_simp
  rw [harg, div_pow, pow_add]
  field_simp

/-- A supporting plane is below the known quadratic scaling of the auxiliary function
along the curve on which its density argument stays constant. -/
private theorem supports_curvature_sign {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    {r g a b : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hsup : SupportsOnQuadrant (Nfun d lam E) r g a b) :
    0 ≤ b * g + (1 - 4 / (d : ℝ) ^ 2) * a * r := by
  let k : ℝ := 1 + 2 / (d : ℝ)
  let n := Nfun d lam E (r, g)
  let F (s : ℝ) := s ^ 2 * n - n - (a * r) * (s ^ k - 1) - (b * g) * (s - 1)
  let D (s : ℝ) := 2 * s * n - (a * r) * (k * s ^ (k - 1)) - b * g
  have hmin : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have H := hsup (s ^ k * r) (s * g) (mul_pos (Real.rpow_pos_of_pos hs _) hr) (mul_pos hs hg)
    rw [Nfun_constant_density hd lam E hr hg hs] at H
    change n + a * (s ^ k * r - r) + b * (s * g - g) ≤ s ^ 2 * n at H
    simpa only [F, one_pow, Real.one_rpow, sub_self, mul_zero, sub_zero, one_mul] using
      (show (0 : ℝ) ≤ s ^ 2 * n - n - a * r * (s ^ k - 1) - b * g * (s - 1) by linarith only [H])
  have hD {s : ℝ} (hs : 0 < s) : HasDerivAt F (D s) s := by
    have hs1 := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hs.ne')).sub_const 1
    have hs2 := (hasDerivAt_id' s).sub_const 1
    convert (((((hasDerivAt_pow 2 s).mul_const n).sub_const n).sub
      (hs1.const_mul (a * r))).sub (hs2.const_mul (b * g))) using 1
    simp [D]
  have hDD : HasDerivAt D (2 * n - a * r * k * (k - 1)) 1 := by
    have hh := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := k - 1) (Or.inl one_ne_zero)
    convert ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).mul_const n).sub
      ((hh.const_mul k).const_mul (a * r)) |>.sub_const (b * g)) using 1
    simp
    ring
  have hEq : deriv F =ᶠ[𝓝 1] D := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    exact (hD hs).deriv
  have h1 := hmin.hasDerivAt_eq_zero (hD zero_lt_one)
  simp only [D, Real.one_rpow, mul_one] at h1
  have h2 := second_nonneg_at_min hmin (hD zero_lt_one).continuousAt
  rw [hEq.deriv_eq, hDD.deriv] at h2
  have hk : k - k * (k - 1) = 1 - 4 / (d : ℝ) ^ 2 := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    dsimp [k]
    field_simp
    ring
  rw [← hk]
  linarith only [h1, h2]

/-- A continuous function on an open interval is convex if at every point it admits a lower
support twice differentiable there whose second derivative at contact is nonnegative. -/
theorem convexOn_of_lowerSupports {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I)
    {f : ℝ → ℝ} (hcontinuous : ContinuousOn f I)
    (hsupport : ∀ x ∈ I, ∃ (g g' : ℝ → ℝ) (g'' : ℝ), g x = f x ∧
      (∀ y ∈ I, g y ≤ f y) ∧ (∀ y ∈ I, HasDerivAt g (g' y) y) ∧
      HasDerivAt g' g'' x ∧ 0 ≤ g'') : ConvexOn ℝ I f := by
  apply convexOn_of_slope_mono_adjacent hc
  intro x y z hx hz hxy hyz
  have hxz := hxy.trans hyz
  have hsub : Icc x z ⊆ I := hc.ordConnected.out hx hz
  let chord (t : ℝ) := (z - t) * f x + (t - x) * f z
  have hchord (t : ℝ) : HasDerivAt chord (f z - f x) t := by
    convert (((hasDerivAt_id' t).const_sub z).mul_const (f x)).add
      (((hasDerivAt_id' t).sub_const x).mul_const (f z)) using 1
    ring
  have hpert (ε : ℝ) (hε : 0 < ε) :
      (z - x) * f y + (ε * (y - x) * (y - z) - chord y) ≤ 0 := by
    let B (t : ℝ) := ε * (t - x) * (t - z) - chord t
    let B' (t : ℝ) := ε * (t - z) + ε * (t - x) - (f z - f x)
    have dB (t : ℝ) : HasDerivAt B (B' t) t := by
      convert ((((hasDerivAt_id' t).sub_const x).const_mul ε).mul
        ((hasDerivAt_id' t).sub_const z)).sub (hchord t) using 1
      dsimp [B']
      ring
    have dB' (t : ℝ) : HasDerivAt B' (2 * ε) t := by
      convert ((((hasDerivAt_id' t).sub_const z).const_mul ε).add
        (((hasDerivAt_id' t).sub_const x).const_mul ε)).sub_const (f z - f x) using 1
      ring
    let F (t : ℝ) := (z - x) * f t + B t
    have hcontF : ContinuousOn F (Icc x z) :=
      (continuousOn_const.mul (hcontinuous.mono hsub)).add
        (fun t _ ↦ (dB t).continuousAt.continuousWithinAt)
    have hFx : F x = 0 := by dsimp [F, B, chord]; ring
    have hFz : F z = 0 := by dsimp [F, B, chord]; ring
    change F y ≤ 0
    by_contra! hypos
    obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxz.le) hcontF
    have hpos := hypos.trans_le (isMaxOn_iff.mp hmax y ⟨hxy.le, hyz.le⟩)
    have hwx : x < w := lt_of_le_of_ne hw.1 fun e ↦ hpos.ne' (e ▸ hFx)
    have hwz : w < z := lt_of_le_of_ne hw.2 fun e ↦ hpos.ne' (e.symm ▸ hFz)
    obtain ⟨g, g', g'', htouch, hbelow, hg, hg', hcurv⟩ := hsupport w (hsub hw)
    let G (t : ℝ) := (z - x) * g t + B t
    let G' (t : ℝ) := (z - x) * g' t + B' t
    have hgmax : IsLocalMax G w := by
      filter_upwards [Ioo_mem_nhds hwx hwz] with t ht
      have hle := mul_le_mul_of_nonneg_left (hbelow t (hsub (Ioo_subset_Icc_self ht)))
        (sub_nonneg.mpr hxz.le)
      change (z - x) * g t + B t ≤ (z - x) * g w + B w
      rw [htouch]
      exact (add_le_add hle (le_refl (B t))).trans
        (isMaxOn_iff.mp hmax t (Ioo_subset_Icc_self ht))
    have dG (t : ℝ) (ht : t ∈ I) : HasDerivAt G (G' t) t :=
      ((hg t ht).const_mul (z - x)).add (dB t)
    have heq : deriv G =ᶠ[𝓝 w] G' := by
      filter_upwards [ho.mem_nhds (hsub hw)] with t ht using (dG t ht).deriv
    have dG' : HasDerivAt G' ((z - x) * g'' + 2 * ε) w := (hg'.const_mul _).add (dB' w)
    have hn := second_nonpos_at_max hgmax (dG w (hsub hw)).continuousAt
    rw [heq.deriv_eq, dG'.deriv] at hn
    linarith [mul_nonneg (sub_nonneg.mpr hxz.le) hcurv]
  have hlim : Tendsto (fun ε : ℝ ↦ (z - x) * f y + (ε * (y - x) * (y - z) - chord y))
      (𝓝[>] 0) (𝓝 ((z - x) * f y - chord y)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (z - x) * f y + (ε * (y - x) * (y - z) - chord y)) :=
      by fun_prop
    simpa only [ContinuousWithinAt, zero_mul, zero_sub, ← sub_eq_add_neg] using
      (hcont.continuousWithinAt (s := Ioi 0) (x := 0))
  have hle : (z - x) * f y - chord y ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε using hpert ε hε
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  dsimp [chord] at hle
  linarith

/-- A continuous function increases if it has a differentiable lower support with
nonnegative derivative at each point. -/
private theorem monotoneOn_of_increasing_supports {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hs : ∀ x : ℝ, 0 < x → ∃ (g : ℝ → ℝ) (v : ℝ), HasDerivAt g v x ∧ 0 ≤ v ∧
      ∀ y : ℝ, 0 < y → g y - g x ≤ f y - f x) :
    MonotoneOn f (Ioi 0) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hneg : ∀ ⦃x : ℝ⦄, x ∈ Icc a b → -f x ≤ -f a := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary (f := fun x ↦ -f x)
      (B := fun _ ↦ -f a) (B' := fun _ ↦ 0) ((hf.mono hsub).neg) le_rfl continuousOn_const
    · intro x _
      exact (hasDerivAt_const x (-f a)).hasDerivWithinAt
    · intro x hx r hr
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      obtain ⟨g, v, hg, hv, hgf⟩ := hs x hx0
      have hg' := (hasDerivAt_iff_tendsto_slope_left_right.mp hg.neg).2
      have her := hg' (Iio_mem_nhds (show -v < r by linarith))
      apply Filter.Eventually.frequently
      filter_upwards [self_mem_nhdsWithin, her] with y hxy hlt
      have hy : 0 < y := lt_trans hx0 hxy
      apply lt_of_le_of_lt _ hlt
      rw [slope_def_field, slope_def_field]
      apply (div_le_div_iff_of_pos_right (sub_pos.mpr hxy)).mpr
      dsimp
      linarith [hgf y hy]
  exact neg_le_neg_iff.mp (hneg (right_mem_Icc.mpr hab))

/-- Section 81. The LMS auxiliary function restricted to a power curve is the density
weighted by the exponent `-2 / (d + 2)`. The signed planes give increasing lower supports. -/
private theorem weighted_monotone_of_supports {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hN : ConvexOn ℝ positiveQuadrant (Nfun d 0 E))
    (hs : ∀ r g : ℝ, 0 < r → 0 < g → ∃ a b : ℝ, SupportsOnQuadrant (Nfun d 0 E) r g a b ∧
      0 ≤ b * g + (1 - 4 / (d : ℝ)^2) * a * r) :
    MonotoneOn (fun c : ℝ ↦ c ^ (-(2 / ((d : ℝ) + 2))) * E c) (Ioi 0) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by linarith
  let p : ℝ := 1 / 2 - 1 / (d : ℝ)
  let q : ℝ := d / (2 * ((d : ℝ) + 2))
  have hq : 0 < q := by dsimp [q]; positivity
  have hpq : p = (1 - 4 / (d : ℝ)^2) * q := by
    dsimp [p, q]
    field_simp [ne_of_gt hd0, hd2]
    ring
  have coord (c : ℝ) (hc : 0 < c) :
      Nfun d 0 E (c ^ p, c ^ q) = c ^ (-(2 / ((d : ℝ) + 2))) * E c := by
    have hscale : (p - q) * d = -(2 / ((d : ℝ) + 2)) := by
      dsimp [p, q]
      field_simp [ne_of_gt hd0, hd2]
      ring
    have harg : q * (d + 2) - p * d = 1 := by
      dsimp [p, q]
      field_simp [ne_of_gt hd0, hd2]
      ring
    simp only [Nfun, zero_div, zero_mul, sub_zero, ← Real.rpow_mul_natCast hc.le,
      ← Real.rpow_sub hc, Nat.cast_add, Nat.cast_ofNat, hscale, harg, Real.rpow_one]
  apply monotoneOn_of_increasing_supports
  · have hopen : IsOpen positiveQuadrant := isOpen_Ioi.prod isOpen_Ioi
    have hc : ContinuousOn (fun c : ℝ ↦ (c ^ p, c ^ q)) (Ioi 0) := by
      intro c hc
      exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hc.ne')).continuousAt.prodMk
        (Real.hasDerivAt_rpow_const (p := q) (Or.inl hc.ne')).continuousAt).continuousWithinAt
    apply ((hN.continuousOn hopen).comp hc (fun c hc ↦
      ⟨Real.rpow_pos_of_pos hc p, Real.rpow_pos_of_pos hc q⟩)).congr
    exact fun c hc ↦ (coord c hc).symm
  · intro x hx
    obtain ⟨a, b, hsup, hsign⟩ := hs (x ^ p) (x ^ q) (Real.rpow_pos_of_pos hx _)
      (Real.rpow_pos_of_pos hx _)
    have h₁ := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul a
    have h₂ := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')).const_mul b
    refine ⟨fun y ↦ a * y ^ p + b * y ^ q, _, h₁.add h₂, ?_, ?_⟩
    · have heq : a * (p * x ^ (p - 1)) + b * (q * x ^ (q - 1)) =
          (q / x) * (b * x ^ q + (1 - 4 / (d : ℝ)^2) * a * x ^ p) := by
        rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx.ne']
        nth_rw 1 [hpq]
        ring
      rw [heq]
      exact mul_nonneg (div_pos hq hx).le hsign
    · intro y hy
      have hy' := hsup (y ^ p) (y ^ q) (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hy _)
      rw [coord x hx, coord y hy] at hy'
      dsimp
      linarith

/-- The two-point form of the nonsmooth monotonicity estimate. -/
private theorem le_ratio_rpow_mul_of_weighted_monotone {E : ℝ → ℝ} {α : ℝ}
    (hmono : MonotoneOn (fun c : ℝ ↦ c ^ (-α) * E c) (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    E x ≤ (x / y) ^ α * E y := by
  have hy := hx.trans_le hxy
  have h := hmono hx hy hxy
  change x ^ (-α) * E x ≤ y ^ (-α) * E y at h
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le] at h
  rw [Real.div_rpow hx.le hy.le]
  have hxα := Real.rpow_pos_of_pos hx α
  have hyα := Real.rpow_pos_of_pos hy α
  field_simp [ne_of_gt hxα, ne_of_gt hyα] at h ⊢
  linarith

/-- The two-point estimate with exponent less than one bounds the recession slope from below. -/
private theorem slopeInf_nonneg_of_weighted_monotone {E : ℝ → ℝ} {α : ℝ} (hα : α < 1)
    (hmono : MonotoneOn (fun c : ℝ ↦ c ^ (-α) * E c) (Ioi 0)) : 0 ≤ slopeInf E := by
  have hlim : Tendsto (fun c : ℝ ↦ ((c ^ (-(1 - α)) * E 1 : ℝ) : EReal)) atTop (𝓝 0) := by
    apply EReal.tendsto_coe.mpr
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).mul_const (E 1)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  have hc0 := one_pos.trans_le hc
  have h := hmono (show (0 : ℝ) < 1 by norm_num) hc0 hc
  change 1 ^ (-α) * E 1 ≤ c ^ (-α) * E c at h
  rw [Real.one_rpow, one_mul] at h
  apply le_trans _ (quotient_le_slopeInf E hc0)
  apply EReal.coe_le_coe_iff.mpr
  calc
    c ^ (-(1 - α)) * E 1 ≤ c ^ (-(1 - α)) * (c ^ (-α) * E c) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc0.le _)
    _ = E c / c := by
      rw [← mul_assoc, ← Real.rpow_add hc0, show -(1 - α) + -α = -(1 : ℝ) by ring,
        Real.rpow_neg hc0.le, Real.rpow_one]
      ring

private theorem support_fst_nonpos {d : ℕ} (hd : 1 < d) {lam : ℝ} {E : ℝ → ℝ}
    (hLMS : LMSCondition d lam E) {r g a b : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hsup : SupportsOnQuadrant (Nfun d lam E) r g a b) : a ≤ 0 := by
  have hu : 0 < r + 1 := by linarith
  have hd' : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd)
  have hmono := hLMS.2 g hg (show r ∈ Ioi 0 from hr) (show r + 1 ∈ Ioi 0 from hu)
    (show r ≤ r + 1 by linarith)
  have hle : Nfun d lam E (r + 1, g) ≤ Nfun d lam E (r, g) :=
    le_of_mul_le_mul_left hmono hd'
  have hs := hsup (r + 1) g hu hg
  linarith only [hs, hle]

/-- The scalar nonsmooth form of LMS23 Proposition 7.1. The time functions have two
derivatives pointwise on an open interval. The curve satisfies the equality in (7.3)
in dimension one and the upper bound in higher dimensions. -/
theorem convexOn_curve {d : ℕ} {lam : ℝ} {E : ℝ → ℝ} (hd : 1 ≤ d)
    (hLMS : LMSCondition d lam E) {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I)
    {ρ γ v w A B : ℝ → ℝ} (hpos : ∀ t ∈ I, 0 < ρ t ∧ 0 < γ t)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (v t) t) (hγ : ∀ t ∈ I, HasDerivAt γ (w t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (A t) t) (hw : ∀ t ∈ I, HasDerivAt w (B t) t)
    (hB : ∀ t ∈ I, 0 ≤ B t)
    (hcurv : ∀ t ∈ I, if d = 1 then A t / ρ t = (1 - 4 / (d : ℝ) ^ 2) * (B t / γ t)
      else A t / ρ t ≤ (1 - 4 / (d : ℝ) ^ 2) * (B t / γ t)) :
    ConvexOn ℝ I (fun t ↦ Nfun d lam E (ρ t, γ t)) := by
  have hopen : IsOpen positiveQuadrant := isOpen_Ioi.prod isOpen_Ioi
  have hcont : ContinuousOn (fun t ↦ (ρ t, γ t)) I := fun t ht ↦
    ((hρ t ht).continuousAt.prodMk (hγ t ht).continuousAt).continuousWithinAt
  apply convexOn_of_lowerSupports ho hc ((hLMS.1.continuousOn hopen).comp hcont (fun t ht ↦ hpos t ht))
  intro x hx
  obtain ⟨hr, hg⟩ := hpos x hx
  obtain ⟨a, b, hs⟩ := exists_supportOnQuadrant hLMS.1 hr hg
  have hsign := supports_curvature_sign hd hr hg hs
  let k : ℝ := 1 - 4 / (d : ℝ) ^ 2
  have hfirst : 0 ≤ (-a * ρ x) * (k * (B x / γ x) - A x / ρ x) := by
    by_cases hdim : d = 1
    · have heq : A x / ρ x = k * (B x / γ x) := by simpa [hdim, k] using hcurv x hx
      rw [heq, sub_self, mul_zero]
    · have hle : A x / ρ x ≤ k * (B x / γ x) := by simpa [hdim, k] using hcurv x hx
      have ha := support_fst_nonpos (by omega : 1 < d) hLMS hr hg hs
      exact mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) hr.le) (sub_nonneg.mpr hle)
  have hacc : 0 ≤ a * A x + b * B x := by
    have hid : a * A x + b * B x = (-a * ρ x) * (k * (B x / γ x) - A x / ρ x) +
        (b * γ x + k * a * ρ x) * (B x / γ x) := by
      field_simp [hr.ne', hg.ne']
      ring
    rw [hid]
    exact add_nonneg hfirst (mul_nonneg hsign (div_nonneg (hB x hx) hg.le))
  let n := Nfun d lam E (ρ x, γ x)
  let g (t : ℝ) := n + a * (ρ t - ρ x) + b * (γ t - γ x)
  let g' (t : ℝ) := a * v t + b * w t
  refine ⟨g, g', a * A x + b * B x, by simp [g, n], ?_, ?_, ?_, hacc⟩
  · intro y hy
    exact hs _ _ (hpos y hy).1 (hpos y hy).2
  · intro y hy
    simpa only [g, g', Pi.add_def] using ((((hρ y hy).sub_const (ρ x)).const_mul a).const_add n |>.add
      (((hγ y hy).sub_const (γ x)).const_mul b))
  · exact ((hv x hx).const_mul a).add ((hw x hx).const_mul b)

/-- The weighted density is nondecreasing (LMS23 Proposition 6.2(A)) for a real-valued
energy density. Convexity of the auxiliary function on the quadrant suffices. -/
theorem weightedDensity_monotoneOn {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hN : ConvexOn ℝ positiveQuadrant (Nfun d 0 E)) :
    MonotoneOn (fun c : ℝ ↦ c ^ (-(2 / ((d : ℝ) + 2))) * E c) (Ioi 0) := by
  apply weighted_monotone_of_supports hd hN
  intro r g hr hg
  obtain ⟨a, b, h⟩ := exists_supportOnQuadrant hN hr hg
  exact ⟨a, b, h, supports_curvature_sign hd hr hg h⟩

/-- The two-point form of the weighted density estimate, including equal arguments. -/
theorem energy_le_ratio_rpow {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hN : ConvexOn ℝ positiveQuadrant (Nfun d 0 E)) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    E x ≤ (x / y) ^ (2 / ((d : ℝ) + 2)) * E y :=
  le_ratio_rpow_mul_of_weighted_monotone (weightedDensity_monotoneOn hd hN) hx hxy

/-- The recession slope in the scalar LMS sufficiency argument is nonnegative. -/
theorem slopeInf_nonneg {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ}
    (hN : ConvexOn ℝ positiveQuadrant (Nfun d 0 E)) : 0 ≤ slopeInf E := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply slopeInf_nonneg_of_weighted_monotone _ (weightedDensity_monotoneOn hd hN)
  exact (div_lt_one (by positivity)).2 (by linarith)

end EVIPaper.Sec2.LMSCurvature
