module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.R.DensityBandVariation

/-!
# HK and spherical HK convexity on a single base point

A singleton supports a unique probability. If the reference has mass `b > 0`, the
finite measures form one ray. The point with density `r²` has energy `b E(r²)`,
and the distance between two parameters is `√b |r-s|`. The scalar LMS condition
in dimension zero gives convexity up to the cone apex.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A singleton base has at most one probability, independently of its normalization. -/
theorem subsingleton_shkMeasure {X : Type*} [MeasurableSpace X] [Subsingleton X] :
    Subsingleton (SHKMeasure X) := by
  constructor
  intro x y
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  ext1 s _
  exact Subsingleton.set_cases (by simp) (by simp) s

/-- Every geodesic on a singleton is constant, so every extended energy satisfies
the strong geodesic inequality for every curvature parameter. -/
theorem stronglyGeodesicallyConvex_of_subsingleton {X : Type*} [PseudoMetricSpace X]
    [Subsingleton X] (φ : X → EReal) (lam : ℝ) : StronglyGeodesicallyConvex φ lam := by
  apply prelim_rem_convexity_i_endpoint_iff.mpr
  intro γ _ hx _ t _
  rw [Subsingleton.elim (γ t) (γ 0), Subsingleton.elim (γ 1) (γ 0), dist_self]
  convert! EReal.le_coe_toReal (show φ (γ 0) ≠ ⊤ from hx.ne) using 2
  ring

/-- Every extended energy on a singleton metric space is weakly convex with any constant. -/
theorem weaklyGeodesicallyConvex_of_subsingleton {X : Type*} [PseudoMetricSpace X]
    [Subsingleton X] (φ : X → EReal) (lam : ℝ) : WeaklyGeodesicallyConvex φ lam := by
  intro x hx y _
  obtain rfl := Subsingleton.elim x y
  exact ⟨fun _ ↦ x, ⟨isGeodesic_const x, rfl, rfl⟩,
    stronglyGeodesicallyConvex_of_subsingleton φ lam _ (isGeodesic_const x) hx hx⟩

/-- Convexity of the LMS auxiliary function in dimension zero gives the shifted radius
energy on the entire closed half-line. -/
theorem convexOn_sq_energyDensity_zeroDim {E : ℝ → ℝ} {lam : ℝ}
    (hE : IsEnergyDensity E) (hLMS : LMSCondition 0 lam E) :
    ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ E (r ^ 2) - lam / 2 * r ^ 2) := by
  let G := fun c : ℝ ↦ E c - lam / 2 * c
  have hG : IsEnergyDensity G := by
    refine ⟨⟨convex_Ici 0, ?_⟩, by simp [G, hE.map_zero], ?_⟩
    · intro x hx y hy a b ha hb hab
      have h := hE.convexOn.2 hx hy ha hb hab
      simp only [G, smul_eq_mul] at h ⊢
      linarith only [h]
    · exact hE.continuousWithinAt_zero.sub (continuous_const.mul continuous_id).continuousWithinAt
  apply convexOn_sq_energyDensity (d := 0) hG
  apply hLMS.1.congr
  intro z _
  simp [Nfun, G]

/-- Strong spherical convexity in dimension zero applies to every extended energy. -/
theorem stronglyGeodesicallyConvex_shk_of_subsingleton {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    [Subsingleton X] (φ : SHKMeasure X → EReal) (lam : ℝ) : StronglyGeodesicallyConvex φ lam := by
  let : Subsingleton (SHKMeasure X) := subsingleton_shkMeasure
  exact stronglyGeodesicallyConvex_of_subsingleton φ lam

/-- In dimension zero the spherical EVI construction permits every curvature constant
for every extended energy on probabilities. -/
theorem weaklyGeodesicallyConvex_shk_of_subsingleton {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    [Subsingleton X] (φ : SHKMeasure X → EReal) (lam : ℝ) : WeaklyGeodesicallyConvex φ lam := by
  let : Subsingleton (SHKMeasure X) := subsingleton_shkMeasure
  exact weaklyGeodesicallyConvex_of_subsingleton φ lam

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]

private noncomputable def referenceHK : HKMeasure X := ⟨⟨m, inferInstance⟩⟩

private theorem referenceHK_scaled_energy {E : ℝ → ℝ} (hE : IsEnergyDensity E) (r : ℝ≥0) :
    let μ := (referenceHK m).scaleRadius r
    relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) =
      ((m.real univ * E ((r : ℝ) ^ 2) : ℝ) : EReal) := by
  intro μ
  have hac : μ.toFiniteMeasure.toMeasure ≪ m := by
    change (r ^ 2) • m ≪ m
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hd : measureDensity μ m =ᵐ[m] fun _ ↦ (r : ℝ) ^ 2 := by
    filter_upwards [measureDensity_scaleRadius m (referenceHK m) r, Measure.rnDeriv_self m]
      with x hx hself
    change measureDensity μ m x = (r : ℝ) ^ 2 * (m.rnDeriv m x).toReal at hx
    simpa only [hself, ENNReal.toReal_one, mul_one] using hx
  have hfun : (fun x ↦ E (measureDensity μ m x)) =ᵐ[m] fun _ ↦ E ((r : ℝ) ^ 2) := hd.fun_comp E
  have hi : Integrable (fun x ↦ E (measureDensity μ m x)) m :=
    (integrable_const _).congr hfun.symm
  rw [relaxedEnergy_ac_eq_integral hE m μ hac hi, integral_congr_ae hfun]
  simp [smul_eq_mul]

private theorem referenceHK_ray_surjective [Subsingleton X] (hm : m ≠ 0) (μ : HKMeasure X) :
    ∃ r : ℝ≥0, (referenceHK m).scaleRadius r = μ := by
  let B := (referenceHK m).toFiniteMeasure
  have hB : B.mass ≠ 0 := B.mass_nonzero_iff.mpr fun heq ↦ hm
    (congrArg (fun ν : FiniteMeasure X ↦ ν.toMeasure) heq)
  let r := NNReal.sqrt (μ.toFiniteMeasure.mass / B.mass)
  refine ⟨r, HKMeasure.equiv.injective ?_⟩
  apply DFunLike.ext
  intro s
  change (r ^ 2 • B) s = μ.toFiniteMeasure s
  refine Subsingleton.set_cases (p := fun s ↦ (r ^ 2 • B) s = μ.toFiniteMeasure s)
    (by simp [FiniteMeasure.coeFn_def]) ?_ s
  rw [FiniteMeasure.smul_apply, smul_eq_mul]
  change r ^ 2 * B.mass = μ.toFiniteMeasure.mass
  rw [NNReal.sq_sqrt, div_mul_cancel₀ _ hB]

private theorem referenceHK_scaled_mass (r : ℝ≥0) :
    (((referenceHK m).scaleRadius r).toFiniteMeasure.toMeasure univ).toReal =
      (r : ℝ) ^ 2 * m.real univ := by
  rw [HKMeasure.scaleRadius_mass, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow]
  rfl

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

private theorem referenceHK_scaled_dist_sq (a b : ℝ≥0) :
    dist ((referenceHK m).scaleRadius a) ((referenceHK m).scaleRadius b) ^ 2 =
      ((a : ℝ) - b) ^ 2 * m.real univ := by
  change hkDistance _ _ ^ 2 = _
  rw [hkDistance_scaleRadius_same, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
  rfl

private theorem referenceHK_geodesic_radius (hm : m ≠ 0) {γ : ℝ → HKMeasure X}
    (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b c : ℝ≥0}
    (ha : (referenceHK m).scaleRadius a = γ 0) (hb : (referenceHK m).scaleRadius b = γ 1)
    (hc : (referenceHK m).scaleRadius c = γ t) :
    (c : ℝ) = (1 - t) * (a : ℝ) + t * (b : ℝ) := by
  have hmass : 0 < m.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hm).ne' (measure_ne_top _ _)
  have h := prelim_eq_mass_measures hγ ht
  change ((γ t).toFiniteMeasure.toMeasure univ).toReal = _ +
    _ - t * (1 - t) * dist (γ 0) (γ 1) ^ 2 at h
  rw [← ha, ← hb, ← hc, referenceHK_scaled_dist_sq, referenceHK_scaled_mass,
    referenceHK_scaled_mass, referenceHK_scaled_mass] at h
  have hsq : (c : ℝ) ^ 2 = ((1 - t) * (a : ℝ) + t * (b : ℝ)) ^ 2 := by
    apply mul_right_cancel₀ hmass.ne'
    linarith only [h]
  exact (sq_eq_sq₀ c.coe_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) a.coe_nonneg) (mul_nonneg ht.1 b.coe_nonneg))).mp hsq

/-- The genuine guarded HK energy is strongly geodesically convex on a singleton for any
nonzero finite reference. The reference can have arbitrary total mass. -/
theorem stronglyGeodesicallyConvex_hk_of_subsingleton [Subsingleton X] (hm : m ≠ 0)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {lam : ℝ} (hLMS : LMSCondition 0 lam E) :
    StronglyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_finite_reference hE m μ)) lam := by
  have hmass : 0 < m.real univ :=
    (ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hm).ne' (measure_ne_top _ _))
  apply prelim_rem_convexity_i_endpoint_iff.mpr
  intro γ hγ _ _ t ht
  obtain ⟨a, ha⟩ := referenceHK_ray_surjective m hm (γ 0)
  obtain ⟨b, hb⟩ := referenceHK_ray_surjective m hm (γ 1)
  obtain ⟨c, hc⟩ := referenceHK_ray_surjective m hm (γ t)
  have hrad := referenceHK_geodesic_radius m hm hγ ht ha hb hc
  have hconv := (convexOn_sq_energyDensity_zeroDim hE hLMS).2 (x := (a : ℝ)) (y := (b : ℝ))
    a.coe_nonneg b.coe_nonneg (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  change E (((1 - t) * (a : ℝ) + t * (b : ℝ)) ^ 2) -
    lam / 2 * ((1 - t) * (a : ℝ) + t * (b : ℝ)) ^ 2 ≤
    (1 - t) * (E ((a : ℝ) ^ 2) - lam / 2 * (a : ℝ) ^ 2) +
      t * (E ((b : ℝ) ^ 2) - lam / 2 * (b : ℝ) ^ 2) at hconv
  dsimp only
  rw [← ha, ← hb, ← hc, referenceHK_scaled_dist_sq,
    referenceHK_scaled_energy, referenceHK_scaled_energy, referenceHK_scaled_energy,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff, hrad]
  linarith only [mul_le_mul_of_nonneg_left hconv hmass.le]

/-- Weak convexity of the actual relaxed energy gives convexity of the shifted radius energy. -/
theorem convexOn_shifted_radius_of_weakHK_subsingleton [Subsingleton X] (hm : m ≠ 0)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_finite_reference hE m μ)) lam) :
    ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ E (r ^ 2) - lam / 2 * r ^ 2) := by
  have hmass : 0 < m.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hm).ne' (measure_ne_top _ _)
  let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
    (energyNegative_ne_top_of_finite_reference hE m μ)
  have hdom (k : ℝ≥0) : (referenceHK m).scaleRadius k ∈ dom φ := by
    change relaxedEnergy E hE m _ _ < ⊤
    rw [referenceHK_scaled_energy]
    exact EReal.coe_lt_top _
  refine ⟨convex_Ici 0, ?_⟩
  intro r hr s hs a b ha hb hab
  have hab' : a = 1 - b := by linarith only [hab]
  subst a
  let rr : ℝ≥0 := ⟨r, hr⟩
  let ss : ℝ≥0 := ⟨s, hs⟩
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith only [ha]⟩
  obtain ⟨γ, ⟨hg, h0, h1⟩, hconv⟩ := hw _ (hdom rr) _ (hdom ss)
  obtain ⟨c, hc⟩ := referenceHK_ray_surjective m hm (γ b)
  have hrad := referenceHK_geodesic_radius m hm hg ht h0.symm h1.symm hc
  have h0d : γ 0 ∈ dom φ := h0 ▸ hdom rr
  have h1d : γ 1 ∈ dom φ := h1 ▸ hdom ss
  have hchord := hconv.endpointInequality h0d h1d b ht
  rw [h0, h1, ← hc, referenceHK_scaled_dist_sq, referenceHK_scaled_energy,
    referenceHK_scaled_energy, referenceHK_scaled_energy, EReal.toReal_coe, EReal.toReal_coe,
    EReal.coe_le_coe_iff, hrad] at hchord
  change m.real univ * E (((1 - b) * r + b * s) ^ 2) ≤
    (1 - b) * (m.real univ * E (r ^ 2)) + b * (m.real univ * E (s ^ 2)) -
      lam / 2 * b * (1 - b) * ((r - s) ^ 2 * m.real univ) at hchord
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left (a := m.real univ) ?_ hmass
  linarith only [hchord]

/-- Dimension-zero necessity of Theorem 2.11 on actual HK measures. -/
theorem prelim_lms_necessity_zeroDim [Subsingleton X] (hm : m ≠ 0)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_finite_reference hE m μ)) lam) :
    LMSCondition 0 lam E := by
  have h := convexOn_shifted_radius_of_weakHK_subsingleton m hm hE hw
  refine ⟨⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩, ?_⟩
  · intro u hu v hv a b ha hb hab
    have hseg := h.2 (x := u.2) (y := v.2) hu.2.le hv.2.le ha hb hab
    simpa [Nfun] using hseg
  · intro g _ r _ s _ _
    simp [Nfun]

end EVIPaper.Sec2
