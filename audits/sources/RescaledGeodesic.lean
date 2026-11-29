/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec2.HKMeasure

/-! codex. LaM19 Proposition 2.8, two-time proof including zero scale factors. -/

namespace Codex.ConeRescaling

open Set EVIPaper.Sec2

section Cone

variable {P C : Type*} [PseudoMetricSpace P] [MetricSpace C] [Nonempty P]
variable (K : MetricCone P C)

private theorem hasDirection (z : C) : ∃ p, K.scale (K.radius z) p = z := by
  obtain ⟨r, p, hr, rfl⟩ := K.exists_rep z
  exact ⟨p, by rw [K.radius_scale p hr]⟩

noncomputable def dilate (a : ℝ) (z : C) : C :=
  K.scale (a * K.radius z) (Classical.choose (hasDirection K z))

theorem dilate_zero (z : C) : dilate K 0 z = K.apex := by
  unfold dilate MetricCone.apex
  rw [zero_mul]
  exact dist_eq_zero.mp (K.dist_scale_zero_zero _ _)

theorem dilate_dist_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : C) :
    dist (dilate K a x) (dilate K b y) ^ 2 =
      a * b * dist x y ^ 2 + (a ^ 2 - a * b) * K.radius x ^ 2 +
        (b ^ 2 - a * b) * K.radius y ^ 2 := by
  have h := K.dist_sq (K.radius x) (K.radius y) (Classical.choose (hasDirection K x))
    (Classical.choose (hasDirection K y)) (K.radius_nonneg x) (K.radius_nonneg y)
  rw [Classical.choose_spec (hasDirection K x), Classical.choose_spec (hasDirection K y)] at h
  unfold dilate
  rw [K.dist_sq _ _ _ _ (mul_nonneg ha (K.radius_nonneg x)) (mul_nonneg hb (K.radius_nonneg y)), h]
  ring

/-- Dilation agrees with multiplying the radius of every representative. -/
theorem dilate_ray {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (p : P) :
    dilate K a (K.scale r p) = K.scale (a * r) p := by
  let q := Classical.choose (hasDirection K (K.scale r p))
  have hq : K.scale r q = K.scale r p := by
    simpa only [K.radius_scale p hr, q] using Classical.choose_spec (hasDirection K (K.scale r p))
  have hz := K.dist_sq r r q p hr hr
  rw [hq, dist_self] at hz
  apply dist_eq_zero.mp
  change dist (K.scale (a * K.radius (K.scale r p)) q) (K.scale (a * r) p) = 0
  rw [K.radius_scale p hr]
  apply (sq_eq_zero_iff).mp
  rw [K.dist_sq _ _ _ _ (mul_nonneg ha hr) (mul_nonneg ha hr)]
  linear_combination -a^2 * hz

def weight (a b t : ℝ) : ℝ := (1 - t) * a + t * b
noncomputable def clock (a b t : ℝ) : ℝ := t * b / weight a b t

private theorem clock_facts {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ weight a b t ∧ clock a b t ∈ Icc (0 : ℝ) 1 ∧
      weight a b t * clock a b t = t * b ∧
      weight a b t * (1 - clock a b t) = (1 - t) * a := by
  have h₀ := mul_nonneg (sub_nonneg.mpr ht.2) ha
  have h₁ := mul_nonneg ht.1 hb
  have hw : 0 ≤ weight a b t := add_nonneg h₀ h₁
  have hle : t * b ≤ weight a b t := le_add_of_nonneg_left h₀
  obtain he | hp := hw.eq_or_lt
  · have ht0 : t * b = 0 := le_antisymm (hle.trans he.symm.le) h₁
    have hleft : (1 - t) * a = 0 := by
      unfold weight at he
      linarith
    simp [clock, he.symm, ht0, hleft]
  · have hmul : weight a b t * clock a b t = t * b := by
      unfold clock
      field_simp
    refine ⟨hw, ⟨div_nonneg h₁ hw, (div_le_one hp).mpr hle⟩, hmul, ?_⟩
    rw [mul_sub, mul_one, hmul]
    unfold weight
    ring

/-- The nonconstant ray of radii one to two becomes the constant ray of radius two,
even though both rescaling factors are strictly positive. -/
theorem positive_factors_collapse {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    weight 2 1 t * (1 + clock 2 1 t) = 2 := by
  obtain ⟨_, _, ht', _⟩ := clock_facts (a := 2) (b := 1) (by norm_num) zero_le_one ht
  rw [mul_add, mul_one, ht']
  unfold weight
  ring

theorem no_positive_speed_loop {γ : ℝ → C} (he : γ 0 = γ 1) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = c * |t - s| := by
  rintro ⟨c, hc, hd⟩
  have h := hd 0 zero_mem_unit 1 one_mem_unit
  rw [he, dist_self] at h
  norm_num at h
  linarith

noncomputable def rescaled (γ : ℝ → C) (a b t : ℝ) : C :=
  dilate K (weight a b t) (γ (clock a b t))

private def form (m n d x y : ℝ) := (x + y) * (x * m + y * n) - x * y * d

private theorem polarization (m n d A B u v : ℝ) :
    A * B * ((v - u) ^ 2 * d) +
      (A ^ 2 - A * B) * ((1 - u) * m + u * n - u * (1 - u) * d) +
      (B ^ 2 - A * B) * ((1 - v) * m + v * n - v * (1 - v) * d) =
    form m n d (A * (1 - u) - B * (1 - v)) (A * u - B * v) := by
  unfold form
  ring

/-- Distances between arbitrary times of the rescaled geodesic. -/
theorem two_time {γ : ℝ → C} (hγ : IsGeodesic γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (rescaled K γ a b s) (rescaled K γ a b t) =
      |t - s| * dist (dilate K a (γ 0)) (dilate K b (γ 1)) := by
  obtain ⟨has, hus, hsu, hsc⟩ := clock_facts ha hb hs
  obtain ⟨hat, hut, htv, htc⟩ := clock_facts ha hb ht
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  unfold rescaled
  rw [dilate_dist_sq K has hat, hγ.dist_eq _ hus _ hut, mul_pow, sq_abs,
    K.radius_sq_of_isGeodesic hγ hus, K.radius_sq_of_isGeodesic hγ hut, polarization,
    hsu, htv, hsc, htc, mul_pow, sq_abs, dilate_dist_sq K ha hb]
  unfold form
  ring

/-- Proposition 2.8, for every given geodesic including rescaling to one or two apex endpoints.
At zero weight the value of the quotient in the clock is immaterial. -/
theorem rescaled_geodesic {γ : ℝ → C} (hγ : IsGeodesic γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGeodesicBetween (rescaled K γ a b) (dilate K a (γ 0)) (dilate K b (γ 1)) := by
  have h0 : rescaled K γ a b 0 = dilate K a (γ 0) := by simp [rescaled, clock, weight]
  have h1 : rescaled K γ a b 1 = dilate K b (γ 1) := by
    by_cases h : b = 0
    · simp [h, rescaled, clock, weight, dilate_zero]
    · simp [rescaled, clock, weight, h]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h0, h1⟩
  rw [h0, h1]
  exact two_time K hγ ha hb hs ht

/-- Radius at the midpoint of every cone geodesic with the given unit-radius endpoints. -/
theorem midpoint_radius {p q : P} {γ : ℝ → C}
    (hγ : IsGeodesicBetween γ (K.scale 1 p) (K.scale 1 q)) :
    K.radius (γ (1 / 2)) = Real.cos (dist p q / 2) := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := K.radius_sq_of_isGeodesic hγ.1 half
  rw [hγ.2.1, hγ.2.2, K.radius_scale p zero_le_one, K.radius_scale q zero_le_one,
    K.dist_sq _ _ _ _ zero_le_one zero_le_one] at h
  have hc : 0 ≤ Real.cos (dist p q / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, dist_nonneg (x := p) (y := q)], by linarith [K.dist_le_pi p q]⟩
  have hc₂ := Real.cos_two_mul (dist p q / 2)
  rw [show 2 * (dist p q / 2) = dist p q by ring] at hc₂
  apply (sq_eq_sq₀ (K.radius_nonneg _) hc).mp
  nlinarith

end Cone

section Measures

open EVIPaper

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

theorem dilate_hk (μ : HKMeasure X) {a : ℝ} (ha : 0 ≤ a) :
    dilate SHKMeasure.metricCone a μ = HKMeasure.hkSpace.scale a μ := by
  obtain ⟨r, ν, hr, rfl⟩ := (SHKMeasure.metricCone (X := X)).exists_rep μ
  rw [dilate_ray SHKMeasure.metricCone ha hr ν]
  exact (HKMeasure.hkSpace.scale_scale ν.toHKMeasure ha hr).symm

/-- Two-radius rescaling of an actual given HK geodesic of finite Borel measures.
The scale operation multiplies each measure by the square of its argument. -/
theorem rescaled_hk {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGeodesicBetween
      (fun t ↦ HKMeasure.hkSpace.scale (weight a b t) (γ (clock a b t)))
      (HKMeasure.hkSpace.scale a (γ 0)) (HKMeasure.hkSpace.scale b (γ 1)) := by
  have h := rescaled_geodesic SHKMeasure.metricCone hγ ha hb
  have heq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      rescaled SHKMeasure.metricCone γ a b u =
        HKMeasure.hkSpace.scale (weight a b u) (γ (clock a b u)) :=
    dilate_hk _ (clock_facts ha hb hu).1
  refine ⟨⟨fun s hs t ht ↦ ?_⟩,
    (heq zero_mem_unit).symm.trans (h.2.1.trans (dilate_hk _ ha)),
    (heq one_mem_unit).symm.trans (h.2.2.trans (dilate_hk _ hb))⟩
  simpa only [heq hs, heq ht, heq zero_mem_unit, heq one_mem_unit] using h.1.dist_eq s hs t ht

end Measures

/-- A continuous curve in the sup-norm plane which passes both endpoint tests. -/
private noncomputable def bump (u : ℝ) : ℝ :=
  min (min u (1 - u)) (max 0 (3 * (u - 1 / 3)))

noncomputable def bent (u : ℝ) : ℝ × ℝ := (u, bump u)

theorem continuous_bent : Continuous bent := by
  unfold bent bump
  fun_prop

theorem endpoint_tests {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (bent u) (bent 0) = u ∧ dist (bent u) (bent 1) = 1 - u := by
  have hl : 0 ≤ bump u := le_min (le_min hu.1 (sub_nonneg.mpr hu.2)) (le_max_left ..)
  have h₀ : bump u ≤ u := (min_le_left ..).trans (min_le_left ..)
  have h₁ : bump u ≤ 1 - u := (min_le_left ..).trans (min_le_right ..)
  have b₀ : bump 0 = 0 := by norm_num [bump, min_def, max_def]
  have b₁ : bump 1 = 0 := by norm_num [bump, min_def, max_def]
  simp only [bent, Prod.dist_eq, Real.dist_eq, b₀, b₁, sub_zero, abs_of_nonneg hl,
    abs_of_nonneg hu.1, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub,
    max_eq_left h₀, max_eq_left h₁, and_self]

theorem fails_two_time : dist (bent (1 / 3)) (bent (1 / 2)) = 1 / 2 ∧ ¬ IsGeodesic bent := by
  have h : dist (bent (1 / 3)) (bent (1 / 2)) = 1 / 2 := by
    norm_num [bent, bump, Prod.dist_eq, Real.dist_eq, min_def, max_def, abs_of_nonpos]
  refine ⟨h, fun hg ↦ ?_⟩
  have hv := hg.dist_eq (1/3) ⟨by norm_num, by norm_num⟩ (1/2) ⟨by norm_num, by norm_num⟩
  have endDist := (endpoint_tests (u := 0) ⟨le_rfl, zero_le_one⟩).2
  rw [h, endDist] at hv
  norm_num at hv

#print axioms dilate_ray
#print axioms positive_factors_collapse
#print axioms no_positive_speed_loop
#print axioms two_time
#print axioms rescaled_geodesic
#print axioms midpoint_radius
#print axioms dilate_hk
#print axioms rescaled_hk
#print axioms continuous_bent
#print axioms endpoint_tests
#print axioms fails_two_time

end Codex.ConeRescaling
