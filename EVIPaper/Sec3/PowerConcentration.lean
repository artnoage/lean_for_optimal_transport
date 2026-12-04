module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.PowerDivergence

/-! Smooth concentrating probabilities below the Mielke–Zhu threshold. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec3.PowerConcentration

open MeasureTheory Metric Filter Set Real Topology
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth unit bump, equal to one on the half-radius ball. -/
noncomputable def unitBump : ContDiffBump (0 : V) := ⟨1/2,1,by norm_num,by norm_num⟩

/-- The positive smooth pressure variable at radius `ε`, before mass normalisation. -/
noncomputable def profile (γ ε : ℝ) (x : V) : ℝ :=
  ε + ε ^ (-(Module.finrank ℝ V : ℝ)*γ/2) * (unitBump (V := V)) (ε⁻¹ • x)

/-- The reference probability is Haar measure restricted to its unit closed ball and
normalised to have mass one. The ambient Haar measure may be chosen at that scale. -/
abbrev unitBall (V : Type*) [NormedAddCommGroup V] := Metric.closedBall (0 : V) 1

private theorem profile_pos {γ ε : ℝ} (hε : 0 < ε) (x : V) : 0 < profile γ ε x :=
  add_pos_of_pos_of_nonneg hε (mul_nonneg (Real.rpow_nonneg hε.le _) (unitBump (V := V)).nonneg)

private theorem profile_smooth (γ ε : ℝ) : ContDiff ℝ ∞ (profile (V := V) γ ε) := by
  unfold profile
  exact contDiff_const.add (contDiff_const.mul ((unitBump (V := V)).contDiff.comp (contDiff_const.smul contDiff_id)))

variable [MeasurableSpace V] [BorelSpace V]

private noncomputable abbrev moment (m : Measure V) (γ ε k : ℝ) : ℝ :=
  ∫ x in unitBall V, (profile γ ε x)^k ∂m

private theorem integral_bump_scale (m : Measure V) [m.IsAddHaarMeasure] {ε a : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (ha : 0 < a) :
    ∫ x in unitBall V, ((unitBump (V := V)) (ε⁻¹ • x))^a ∂m =
      ε^(Module.finrank ℝ V) * ∫ x : V, ((unitBump (V := V)) x)^a ∂m := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (m.integral_comp_inv_smul (fun x : V ↦ ((unitBump (V := V)) x)^a) ε).trans (by
      rw [abs_of_nonneg (pow_nonneg he.le _)]; rfl)
  · intro x hx
    have hx' : 1 < ‖x‖ := by simpa [unitBall, mem_closedBall, dist_zero_right, not_le] using hx
    have hdist : (unitBump (V := V)).rOut ≤ dist (ε⁻¹ • x) (0 : V) := by
      change 1 ≤ dist (ε⁻¹ • x) (0 : V)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), ← div_eq_inv_mul]
      exact (one_le_div he).mpr (he₁.trans hx'.le)
    simp [(unitBump (V := V)).zero_of_le_dist hdist, Real.zero_rpow ha.ne']

private theorem bump_mass_pos (m : Measure V) [m.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) :
    0 < ∫ x : V, ((unitBump (V := V)) x)^a ∂m := by
  have hcont : Continuous (fun x : V ↦ (unitBump (V := V)) x ^ a) := (unitBump (V := V)).continuous.rpow_const (fun _ ↦ Or.inr ha.le)
  have hs : HasCompactSupport (fun x : V ↦ (unitBump (V := V)) x^a) :=
    (unitBump (V := V)).hasCompactSupport.comp_left (g := fun z : ℝ ↦ z^a) (Real.zero_rpow ha.ne')
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.rpow_nonneg (unitBump (V := V)).nonneg _) (hcont.integrable_of_hasCompactSupport hs)).2
  apply lt_of_lt_of_le (measure_ball_pos m (0 : V) (r := 1/2) (by norm_num)) (measure_mono ?_)
  intro x hx
  change ((unitBump (V := V)) x)^a ≠ 0
  exact (Real.rpow_pos_of_pos ((unitBump (V := V)).pos_of_mem_ball (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1) hx)) _).ne'

private theorem profile_integrable (m : Measure V) [m.IsAddHaarMeasure] {γ ε a : ℝ}
    (he : 0 < ε) : IntegrableOn (fun x : V ↦ profile γ ε x ^ a) (unitBall V) m :=
  (((profile_smooth γ ε).continuous.rpow_const (fun x ↦ Or.inl (profile_pos he x).ne')).continuousOn).integrableOn_compact (isCompact_closedBall _ _)

private theorem scaled_bump_integrable (m : Measure V) [m.IsAddHaarMeasure] (ε : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : IntegrableOn (fun x : V ↦ ((unitBump (V := V)) (ε⁻¹ • x))^a) (unitBall V) m := by
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact (((unitBump (V := V)).continuous.comp (continuous_const.smul continuous_id)).rpow_const (fun _ ↦ Or.inr ha)).continuousOn

private theorem scaled_bump_moment (m : Measure V) [m.IsAddHaarMeasure] {γ ε a : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (ha : 0 < a) :
    ∫ x in unitBall V, (ε ^ (-(Module.finrank ℝ V : ℝ)*γ/2)*(unitBump (V := V)) (ε⁻¹ • x))^a ∂m =
      ε^((Module.finrank ℝ V : ℝ)*(1-γ*a/2))*(∫ x : V, ((unitBump (V := V)) x)^a ∂m) := by
  simp_rw [Real.mul_rpow (Real.rpow_nonneg he.le _) (unitBump (V := V)).nonneg]
  rw [integral_const_mul, integral_bump_scale m he he₁ ha, ← mul_assoc, ← Real.rpow_mul he.le,
    ← Real.rpow_natCast ε, ← Real.rpow_add he]
  congr 2; ring

private theorem moment_mass_lower (m : Measure V) [m.IsAddHaarMeasure] {γ ε : ℝ}
    (hγ : 0 < γ) (he : 0 < ε) (he₁ : ε ≤ 1) :
    (∫ x : V, ((unitBump (V := V)) x)^(2/γ) ∂m) ≤ moment m γ ε (2/γ) := by
  have ha := div_pos (by norm_num : (0 : ℝ) < 2) hγ
  have hleft := scaled_bump_moment m (γ := γ) he he₁ ha
  rw [show (1-γ*(2/γ)/2) = 0 by field_simp; ring] at hleft
  simp only [mul_zero, Real.rpow_zero, one_mul] at hleft
  rw [← hleft]
  apply integral_mono _ (profile_integrable m he) (fun x ↦ Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg he.le _) (unitBump (V := V)).nonneg) (le_add_of_nonneg_left he.le) ha.le)
  simp_rw [Real.mul_rpow (Real.rpow_nonneg he.le _) (unitBump (V := V)).nonneg]
  exact (scaled_bump_integrable m ε ha.le).const_mul _

private theorem sum_rpow_bound {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^a ≤ 2^a*(x^a+y^a) := by
  have h := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*max x y by
    linarith [le_max_left x y, le_max_right x y]) ha
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _))
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx a]
  · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy a]

private theorem moment_upper (m : Measure V) [m.IsAddHaarMeasure] {γ ε a : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (ha : 0 < a) :
    moment m γ ε a ≤ 2^a*(m.real (unitBall V)*ε^a +
      ε^((Module.finrank ℝ V : ℝ)*(1-γ*a/2))*(∫ x : V, ((unitBump (V := V)) x)^a ∂m)) := by
  let β := -(Module.finrank ℝ V : ℝ)*γ/2
  have hi : IntegrableOn (fun x : V ↦ (ε^β*(unitBump (V := V)) (ε⁻¹ • x))^a) (unitBall V) m := by
    simp_rw [Real.mul_rpow (Real.rpow_nonneg he.le _) (unitBump (V := V)).nonneg]
    exact (scaled_bump_integrable m ε ha.le).const_mul _
  let _ : IsFiniteMeasure (m.restrict (unitBall V)) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have h := integral_mono (profile_integrable (γ := γ) m he (a := a))
    (((integrable_const (ε^a)).add hi).const_mul (2^a)) (fun x ↦
      sum_rpow_bound ha.le he.le (mul_nonneg (Real.rpow_nonneg he.le β) ((unitBump (V := V)).nonneg (x := ε⁻¹ • x))))
  change moment m γ ε a ≤ ∫ x in unitBall V, 2^a*(ε^a+(ε^β*(unitBump (V := V)) (ε⁻¹ • x))^a) ∂m at h
  rw [integral_const_mul, integral_add (integrable_const (ε^a)) hi, setIntegral_const,
    smul_eq_mul, scaled_bump_moment m he he₁ ha] at h
  exact h

/-- The probability density obtained by normalising the positive smooth profile. -/
noncomputable def density (m : Measure V) (γ ε : ℝ) (x : V) : ℝ :=
  profile γ ε x ^ (2/γ) / (∫ y in closedBall (0 : V) 1, profile γ ε y ^ (2/γ) ∂m)

private theorem mass_pos (m : Measure V) [m.IsAddHaarMeasure] {γ ε : ℝ}
    (hγ : 0 < γ) (he : 0 < ε) (he₁ : ε ≤ 1) : 0 < moment m γ ε (2/γ) :=
  (bump_mass_pos m (div_pos (by norm_num) hγ)).trans_le (moment_mass_lower m hγ he he₁)

/-- The density is everywhere positive and smooth, and has exactly unit integral. -/
theorem density_probability (m : Measure V) [m.IsAddHaarMeasure] {γ ε : ℝ}
    (hγ : 0 < γ) (he : 0 < ε) (he₁ : ε ≤ 1) :
    ContDiff ℝ ∞ (density m γ ε) ∧ (∀ x, 0 < density m γ ε x) ∧
      ∫ x in closedBall (0 : V) 1, density m γ ε x ∂m = 1 := by
  have hZ := mass_pos m hγ he he₁
  refine ⟨((profile_smooth γ ε).rpow_const_of_ne (fun x ↦ (profile_pos he x).ne')).div_const _,
    fun x ↦ div_pos (Real.rpow_pos_of_pos (profile_pos he x) _) hZ, ?_⟩
  unfold density
  rw [integral_div, div_self hZ.ne']

private theorem rpow_zero_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ε^a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne'] using
    ((Real.continuous_rpow_const ha.le).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- Every subunit positive moment tends to zero for the smooth, mass-one family. -/
theorem density_moment_tendsto_zero (m : Measure V) [m.IsAddHaarMeasure] {γ k : ℝ}
    (hγ : 0 < γ) (hd : 0 < Module.finrank ℝ V) (hk : 0 < k) (hk' : k < 1) :
    Tendsto (fun ε ↦ ∫ x in closedBall (0 : V) 1, (density m γ ε x)^k ∂m) (𝓝[>] 0) (𝓝 0) := by
  let B := ∫ x : V, (unitBump (V := V) x)^(2/γ) ∂m
  let a := (2/γ)*k
  let d : ℝ := Module.finrank ℝ V
  have hB : 0 < B := bump_mass_pos m (div_pos (by norm_num) hγ)
  have ha : 0 < a := mul_pos (div_pos (by norm_num) hγ) hk
  have hex : 1-γ*a/2 = 1-k := by dsimp [a]; field_simp
  have hdk : 0 < d*(1-k) := mul_pos (Nat.cast_pos.mpr hd) (sub_pos.mpr hk')
  let C := ∫ x : V, (unitBump (V := V) x)^a ∂m
  have hlim := ((((rpow_zero_limit ha).const_mul (m.real (unitBall V))).add
    ((rpow_zero_limit hdk).mul_const C)).const_mul (2^a)).div_const (B^k)
  simp only [mul_zero, zero_mul, add_zero, zero_div] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε (he : 0 < ε) (he₁ : ε < 1)
    exact integral_nonneg fun x ↦ Real.rpow_nonneg ((density_probability m hγ he he₁.le).2.1 x).le _
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε (he : 0 < ε) (he₁ : ε < 1)
    have hZ := mass_pos m hγ he he₁.le
    change (∫ x in unitBall V, (profile γ ε x^(2/γ)/moment m γ ε (2/γ))^k ∂m) ≤ _
    simp_rw [Real.div_rpow (Real.rpow_nonneg (profile_pos he _).le _) hZ.le, ← Real.rpow_mul (profile_pos he _).le]
    rw [integral_div]
    have hupper := moment_upper m (γ := γ) he he₁.le ha
    rw [hex] at hupper
    have hnn : 0 ≤ moment m γ ε a := integral_nonneg fun x ↦ Real.rpow_nonneg (profile_pos he x).le _
    exact div_le_div₀ (hnn.trans hupper) hupper (Real.rpow_pos_of_pos hB _)
      (Real.rpow_le_rpow hB.le (moment_mass_lower m hγ he he₁.le) hk.le)

private theorem pressure_action_upper (m : Measure V) [m.IsAddHaarMeasure] {γ ε : ℝ}
    (he : 0 < ε) :
    ∫ x in unitBall V, ‖fderiv ℝ (profile γ ε) x‖^2 ∂m ≤
      ε^((Module.finrank ℝ V : ℝ)*(1-γ)-2)*∫ x : V, ‖fderiv ℝ (unitBump (V := V)) x‖^2 ∂m := by
  let ψ := unitBump (V := V)
  let A := ε^(-(Module.finrank ℝ V : ℝ)*γ/2)
  have hs : ContDiff ℝ ∞ (fun x : V ↦ ψ (ε⁻¹ • x)) := ψ.contDiff.comp (contDiff_const.smul contDiff_id)
  have hder (x : V) : fderiv ℝ (profile γ ε) x = (A*ε⁻¹) • (fderiv ℝ ψ (ε⁻¹ • x)) := by
    change fderiv ℝ (fun x : V ↦ ε + A*ψ (ε⁻¹ • x)) x = _
    rw [fderiv_const_add, fderiv_const_mul (hs.differentiable (by simp) x), fderiv_comp_smul, smul_smul]
  let f (x : V) := ‖fderiv ℝ ψ x‖^2
  have hfcont : Continuous f := ((ψ.contDiff : ContDiff ℝ ∞ (ψ : V → ℝ)).continuous_fderiv (by simp)).norm.pow 2
  have hfsupp : HasCompactSupport f := (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun z ↦ ‖z‖^2) (by simp)
  have hmass := (hfcont.integrable_of_hasCompactSupport hfsupp (μ := m)).comp_smul (inv_ne_zero he.ne')
  have hup := setIntegral_le_integral (s := unitBall V) hmass (.of_forall fun x ↦ sq_nonneg _)
  change (∫ x in unitBall V, f (ε⁻¹ • x) ∂m) ≤ ∫ x, f (ε⁻¹ • x) ∂m at hup
  rw [m.integral_comp_inv_smul f ε, abs_of_nonneg (pow_nonneg he.le _), smul_eq_mul] at hup
  simp_rw [hder, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change (∫ x in unitBall V, (A*ε⁻¹)^2*f (ε⁻¹ • x) ∂m) ≤ _
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hup (sq_nonneg (A*ε⁻¹))).trans_eq
  rw [← mul_assoc]
  congr 1
  dsimp [A]
  rw [mul_pow, ← Real.rpow_mul_natCast he.le, inv_pow, ← Real.rpow_natCast ε 2, ← Real.rpow_neg he.le,
    ← Real.rpow_add he, ← Real.rpow_natCast ε (Module.finrank ℝ V), ← Real.rpow_add he]
  congr 1; push_cast; ring

/-- The Otto–Wasserstein part of the dissipation is the weighted Dirichlet integral
of the probability density, with the exponent from (3.3) of Mielke–Zhu. -/
theorem transport_tendsto_zero (m : Measure V) [m.IsAddHaarMeasure] {p : ℝ}
    (hd : 3 ≤ Module.finrank ℝ V) (hp : 1/2 < p) (hsub : p < 1-1/(Module.finrank ℝ V : ℝ)) :
    let γ := 2*p-1
    let r := density m γ
    Tendsto (fun ε ↦ ∫ x in unitBall V, (r ε x)^(2*p-3)*‖fderiv ℝ (r ε) x‖^2 ∂m)
      (𝓝[>] 0) (𝓝 0) := by
  intro γ r
  let d : ℝ := Module.finrank ℝ V
  have hd' : 0 < d := Nat.cast_pos.mpr (by omega)
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hexc : 0 < d*(1-γ)-2 := by
    change p < 1-1/d at hsub
    have H := (div_lt_iff₀ hd').mp (show (1 : ℝ)/d < 1-p by linarith)
    dsimp [γ]; nlinarith only [H]
  let B := ∫ x : V, (unitBump (V := V) x)^(2/γ) ∂m
  have hB : 0 < B := bump_mass_pos m (div_pos (by norm_num) hγ)
  let J := ∫ x : V, ‖fderiv ℝ (unitBump (V := V)) x‖^2 ∂m
  have hlim := ((rpow_zero_limit hexc).mul_const J).const_mul ((2/γ)^2/B^γ)
  simp only [zero_mul, mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε (he : 0<ε) (he₁ : ε<1)
    exact integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg ((density_probability m hγ he he₁.le).2.1 x).le _) (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε (he : 0<ε) (he₁ : ε<1)
    let Z := moment m γ ε (2/γ)
    have hZ : 0 < Z := mass_pos m hγ he he₁.le
    have hρ := density_probability m hγ he he₁.le
    have hfun : (fun x ↦ (r ε x)^(γ/2)) = fun x ↦ (Z^(γ/2))⁻¹*profile γ ε x := by
      funext x
      change (profile γ ε x^(2/γ)/Z)^(γ/2) = _
      rw [Real.div_rpow (Real.rpow_nonneg (profile_pos he x).le _) hZ.le, ← Real.rpow_mul (profile_pos he x).le,
        show 2/γ*(γ/2)=1 by field_simp, Real.rpow_one, div_eq_inv_mul]
    have hpoint (x : V) : (r ε x)^(2*p-3)*‖fderiv ℝ (r ε) x‖^2 =
        ((2/γ)^2/Z^γ)*‖fderiv ℝ (profile γ ε) x‖^2 := by
      have hx : 0 < r ε x := hρ.2.1 x
      have hR := ((hρ.1.differentiable (by simp) x).hasFDerivAt.rpow_const (p := γ/2) (Or.inl hx.ne')).fderiv
      change fderiv ℝ (fun z ↦ (r ε z)^(γ/2)) x = _ at hR
      rw [hfun, fderiv_const_mul ((profile_smooth γ ε).differentiable (by simp) x)] at hR
      have hn := congrArg (fun z : V →L[ℝ] ℝ ↦ ‖z‖^2) hR
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hn
      change (Z^(γ/2))⁻¹^2*‖fderiv ℝ (profile γ ε) x‖^2 = (γ/2)^2*((r ε x)^(γ/2-1))^2*‖fderiv ℝ (r ε) x‖^2 at hn
      rw [← Real.rpow_mul_natCast hx.le, show (γ/2-1)*((2:ℕ):ℝ) = 2*p-3 by dsimp [γ]; ring] at hn
      rw [inv_pow, ← Real.rpow_mul_natCast hZ.le, show γ/2*((2:ℕ):ℝ)=γ by push_cast; ring] at hn
      have hc : (2/γ)^2*(γ/2)^2=1 := by rw [← mul_pow]; field_simp
      calc _ = ((2/γ)^2*(γ/2)^2)*((r ε x)^(2*p-3)*‖fderiv ℝ (r ε) x‖^2) := by rw [hc, one_mul]
           _ = _ := by rw [div_eq_mul_inv]; linear_combination - (2/γ)^2 * hn
    simp_rw [hpoint]
    rw [integral_const_mul]
    have hleZ : B^γ ≤ Z^γ := Real.rpow_le_rpow hB.le (moment_mass_lower m hγ he he₁.le) hγ.le
    have hJ : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hB _) hleZ)
      (pressure_action_upper m (γ := γ) he) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)

/-- For a positive density the reaction term in SHK is the variance of the first
variation with respect to the transported probability. Centering cancels its constant. -/
noncomputable def reaction (m : Measure V) (p : ℝ) (r : V → ℝ) : ℝ :=
  let v (x : V) := (r x ^ (p-1)-1)/(p-1)
  ∫ x in unitBall V, r x * (v x - ∫ y in unitBall V, r y * v y ∂m)^2 ∂m

private theorem reaction_moments (m : Measure V) [m.IsAddHaarMeasure] {p : ℝ} {r : V → ℝ}
    (hc : Continuous r) (hr : ∀ x, 0 < r x) (hmass : ∫ x in unitBall V, r x ∂m = 1) :
    reaction m p r =
      ((∫ x in unitBall V, r x^(2*p-1) ∂m) - (∫ x in unitBall V, r x^p ∂m)^2)/(p-1)^2 := by
  let meanPower := ∫ x in unitBall V, r x^p ∂m
  have hi (a : ℝ) : IntegrableOn (fun x ↦ r x ^ a) (unitBall V) m :=
    (hc.rpow_const (fun x ↦ Or.inl (hr x).ne')).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hrint := hc.continuousOn.integrableOn_compact (μ := m) (isCompact_closedBall (0 : V) 1)
  have hfirst (x : V) : r x * r x ^ (p-1) = r x ^ p := by
    conv_lhs => lhs; rw [← Real.rpow_one (r x)]
    rw [← Real.rpow_add (hr x), show 1+(p-1)=p by ring]
  have hsecond (x : V) : r x * (r x ^ (p-1))^2 = r x^(2*p-1) := by
    rw [← Real.rpow_mul_natCast (hr x).le]
    conv_lhs => lhs; rw [← Real.rpow_one (r x)]
    rw [← Real.rpow_add (hr x)]
    congr 1; push_cast; ring
  have havg : (∫ x in unitBall V, r x*((r x^(p-1)-1)/(p-1)) ∂m) = (meanPower-1)/(p-1) := by
    simp_rw [← mul_div_assoc, mul_sub, mul_one, hfirst]
    rw [integral_div, integral_sub (hi p) hrint, hmass]
  have he (x : V) : r x * ((r x^(p-1)-1)/(p-1) - (meanPower-1)/(p-1))^2 =
      (r x^(2*p-1)-2*meanPower*r x^p+meanPower^2*r x)/(p-1)^2 := by
    rw [← hsecond, ← hfirst]; simp only [div_eq_mul_inv, ← inv_pow]; ring
  have hsub : IntegrableOn (fun x ↦ r x^(2*p-1)-2*meanPower*r x^p) (unitBall V) m :=
    (hi _).sub ((hi _).const_mul _)
  dsimp only [reaction]
  rw [havg]
  simp_rw [he]
  rw [integral_div, integral_add hsub (hrint.const_mul _), integral_sub (hi _) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul, hmass]
  dsimp only [meanPower]; ring

/-- The probability mass outside every fixed neighborhood ball of the origin tends to zero. -/
theorem concentrates_at_zero (m : Measure V) [m.IsAddHaarMeasure] {γ R : ℝ}
    (hγ : 0 < γ) (hR : 0 < R) :
    Tendsto (fun ε ↦ ∫ x in unitBall V \ ball 0 R, density m γ ε x ∂m) (𝓝[>] 0) (𝓝 0) := by
  let B := ∫ x : V, (unitBump (V := V) x)^(2/γ) ∂m
  have ha := div_pos (by norm_num : (0:ℝ)<2) hγ
  have hB : 0 < B := bump_mass_pos m ha
  have hlim := ((rpow_zero_limit ha).const_mul (m.real (unitBall V \ ball 0 R))).div_const B
  simp only [mul_zero, zero_div] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε (he : 0<ε) (he₁ : ε<1)
    exact integral_nonneg fun x ↦ ((density_probability m hγ he he₁.le).2.1 x).le
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (by norm_num : (0:ℝ)<1) hR))] with ε (he : 0<ε) (hε : ε < min 1 R)
    have hZ := moment_mass_lower m hγ he (lt_min_iff.mp hε).1.le
    have hx (x : V) (hx : x ∈ unitBall V \ ball 0 R) : profile γ ε x = ε := by
      have hRx : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx.2
      have hg : (unitBump (V := V)).rOut ≤ dist (ε⁻¹ • x) (0 : V) := by
        change 1 ≤ dist (ε⁻¹ • x) (0 : V)
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), ← div_eq_inv_mul]
        exact (one_le_div he).mpr ((lt_min_iff.mp hε).2.le.trans hRx)
      simp [profile, (unitBump (V := V)).zero_of_le_dist hg]
    rw [setIntegral_congr_fun ((isClosed_closedBall.measurableSet).diff isOpen_ball.measurableSet)
      (g := fun _ ↦ ε^(2/γ)/moment m γ ε (2/γ)) (fun x hx' ↦ by change profile γ ε x^(2/γ)/_ = _; rw [hx x hx']),
      setIntegral_const, smul_eq_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg he.le _)) hB hZ

/-- All three limits on the closed unit ball. The variance uses the genuine centered
first variation. The reference is uniform probability on the ball. -/
theorem counterexample (m : Measure V) [m.IsAddHaarMeasure] [IsProbabilityMeasure (m.restrict (unitBall V))]
    {p : ℝ} (hd : 3 ≤ Module.finrank ℝ V) (hp : 1/2 < p)
    (hsub : p < 1-1/(Module.finrank ℝ V : ℝ)) :
    let r := density m (2*p-1)
    (∀ ε ∈ Ioc (0:ℝ) 1, ContDiff ℝ ∞ (r ε) ∧ (∀ x, 0 < r ε x) ∧
      ∫ x in unitBall V, r ε x ∂m = 1) ∧
    Tendsto (fun ε ↦ ∫ x in unitBall V, r ε x ^ (2*p-3)*‖fderiv ℝ (r ε) x‖^2 ∂m) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ reaction m p (r ε)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ ∫ x in unitBall V, PowerDivergence.phi p (r ε x) ∂m)
      (𝓝[>] 0) (𝓝 (1/(p*(1-p)))) := by
  intro r
  have hd' : 0 < Module.finrank ℝ V := by omega
  have hp' : p < 1 := by linarith [one_div_pos.mpr (Nat.cast_pos.mpr hd' : (0:ℝ) < Module.finrank ℝ V)]
  have hγ : 0 < 2*p-1 := by linarith
  have hi := density_moment_tendsto_zero m hγ hd' (k := p) (by linarith) hp'
  have hj := density_moment_tendsto_zero m hγ hd' (k := 2*p-1) hγ (by linarith)
  refine ⟨fun ε hε ↦ density_probability m hγ hε.1 hε.2, transport_tendsto_zero m hd hp hsub, ?_, ?_⟩
  · have hlim := (hj.sub (hi.pow 2)).div_const ((p-1)^2)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, zero_div] at hlim
    apply hlim.congr' _
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε (he : 0<ε) (he₁ : ε<1)
    obtain ⟨hC,hpos,hm⟩ := density_probability m hγ he he₁.le
    exact (reaction_moments m hC.continuous hpos hm).symm
  · have hlim := (hi.sub_const 1).div_const (p*(p-1))
    have hh : ((0:ℝ)-1)/(p*(p-1)) = 1/(p*(1-p)) := by rw [show 1-p = -(p-1) by ring, mul_neg, div_neg, zero_sub, neg_div]
    rw [hh] at hlim
    apply hlim.congr' _
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε (he : 0<ε) (he₁ : ε<1)
    obtain ⟨hC,hpos,hm⟩ := density_probability m hγ he he₁.le
    exact (PowerDivergence.integral_phi_probability (m.restrict (unitBall V))
      (hC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) hm
      ((hC.continuous.rpow_const (fun x ↦ Or.inl (hpos x).ne')).continuousOn.integrableOn_compact (isCompact_closedBall _ _))).symm

/-- Choose the Haar normalization canonically from the unit ball itself. -/
noncomputable def normalizedHaar (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure V :=
  Measure.addHaarMeasure (⟨⟨unitBall V, isCompact_closedBall _ _⟩,
    ⟨0, ball_subset_interior_closedBall (mem_ball_self (by norm_num : (0:ℝ)<1))⟩⟩ :
    TopologicalSpace.PositiveCompacts V)

instance : (normalizedHaar V).IsAddHaarMeasure := by unfold normalizedHaar; infer_instance

instance : IsProbabilityMeasure ((normalizedHaar V).restrict (unitBall V)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact Measure.addHaarMeasure_self

end EVIPaper.Sec3.PowerConcentration
