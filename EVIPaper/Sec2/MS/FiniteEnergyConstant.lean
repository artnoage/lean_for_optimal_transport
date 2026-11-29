module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.Error
import Mathlib.Tactic

/-! codex. The integrated Moreau envelope, grid and step bounds for arbitrary finite-energy initial data. -/

@[expose] public section
namespace EVIPaper.Sec2

open Set Filter Topology Real

noncomputable section

/-- Integrated time scale of the Moreau–Yosida envelope in (2.30). -/
def mmIntegratedTime (lam R : ℝ) : ℝ := ∫ r in (0 : ℝ)..R, exp (lam * r)

/-- The common envelope scale for all grid times bounded by `H`. -/
def mmEnvelopeScale (lam H τ : ℝ) : ℝ := mmIntegratedTime lam (3 * √(τ * H))

/-- The time- and scheme-independent factor in the constant-interpolant estimate. -/
def mmEnvelopeCoeff (lam H : ℝ) : ℝ := 10 * H ^ (1 / 4 : ℝ) * exp (-6 * lam * H)

variable {X : Type*} [MetricSpace X]

/-- Defect of the integrated envelope at the common grid horizon. -/
def mmEnvelopeGap (φ : X → EReal) (x : X) (lam H τ : ℝ) : ℝ :=
  (φ x).toReal - (moreauYosida φ (mmEnvelopeScale lam H τ) x).toReal

/-- Maximum displacement of the continuous trajectory on the enlarged time interval. -/
def mmFlowDisplacement (S : ℝ → X → X) (x : X) (T : ℝ) : ℝ :=
  sSup ((fun r ↦ dist x (S r x)) '' Icc 0 (T + 1))

/-- Upper bound for the envelope defect when the step is at most one. -/
def mmFlowEnergyDrop (φ : X → EReal) (S : ℝ → X → X) (x : X) (T : ℝ) : ℝ :=
  (φ x).toReal - (φ (S (3 * √(T + 1)) x)).toReal

/-- Uniform distance of all relevant scheme nodes from their initial datum. -/
def mmNodeRadius (φ : X → EReal) (S : ℝ → X → X) (x : X) (lam T : ℝ) : ℝ :=
  mmFlowDisplacement S x T + mmEnvelopeCoeff lam (T + 1) * √(mmFlowEnergyDrop φ S x T)

/-- Uniform upper bound for the energy lost at every relevant scheme node. -/
def mmStepBudget (φ : X → EReal) (S : ℝ → X → X) (x : X) (lam T : ℝ) : ℝ :=
  (φ x).toReal - (φ (S 1 x)).toReal + mmNodeRadius φ S x lam T ^ 2 / (2 * mmIntegratedTime lam 1)

theorem mmIntegratedTime_pos (lam : ℝ) {R : ℝ} (hR : 0 < R) : 0 < mmIntegratedTime lam R :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ ↦ exp_pos _) hR

theorem mmEnvelopeScale_bounds {lam H τ : ℝ} (hlam : lam ≤ 0) (hH : 0 < H) (hτ : 0 < τ) :
    0 < mmEnvelopeScale lam H τ ∧ mmEnvelopeScale lam H τ ≤ 3 * √(τ * H) :=
  ⟨mmIntegratedTime_pos lam (by positivity), integral_exp_mul_le hlam (by positivity)⟩

theorem mmEnvelopeCoeff_pos (lam : ℝ) {H : ℝ} (hH : 0 < H) : 0 < mmEnvelopeCoeff lam H := by
  unfold mmEnvelopeCoeff
  positivity

variable {φ : X → EReal} {lam : ℝ} {D : Set X} {S : ℝ → X → X} {x : X}

/-- All energies in the envelope comparison are finite for every positive integrated time. -/
theorem mm_flow_envelope_bounds (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ) {R : ℝ} (hR : 0 < R) :
    ⊥ < φ (S R x) ∧ φ (S R x) ≤ moreauYosida φ (mmIntegratedTime lam R) x ∧
      moreauYosida φ (mmIntegratedTime lam R) x ≤ φ x ∧ φ x < ⊤ :=
  ⟨bot_lt_iff_ne_bot.mpr (hbot _),
    ms_envelope_ge hbot hlsc (hS.solution x (hD hx)) (hS.startsAt x (hD hx)) hR,
    moreauYosida_le _ _ _, hx⟩

theorem mmEnvelopeGap_nonneg (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) : 0 ≤ mmEnvelopeGap φ x lam H τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mm_flow_envelope_bounds hbot hlsc hS hD hx
    (R := 3 * √(τ * H)) (by positivity)
  exact sub_nonneg.mpr (EReal.toReal_le_toReal h₃ (h₁.trans_le h₂).ne' h₄.ne)

theorem mmEnvelopeGap_le_flowEnergyDrop (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    mmEnvelopeGap φ x lam (T + 1) τ ≤ mmFlowEnergyDrop φ S x T := by
  have hH : 0 < T + 1 := by linarith
  obtain ⟨_, hR, _, _⟩ := mm_flow_envelope_bounds hbot hlsc hS hD hx
    (R := 3 * √(T + 1)) (by positivity)
  have hscale : mmEnvelopeScale lam (T + 1) τ ≤ mmIntegratedTime lam (3 * √(T + 1)) := by
    apply integral_exp_mul_mono
    gcongr
    exact mul_le_of_le_one_left hH.le hτ1
  have hmono := moreauYosida_antitone φ x
    (mmIntegratedTime_pos lam (R := 3 * √(τ * (T + 1))) (by positivity)) hscale
  exact sub_le_sub_left (EReal.toReal_le_toReal (hR.trans hmono) (hbot _)
    ((moreauYosida_le φ _ x).trans_lt hx).ne) _

/-- The real envelope defects tend to zero from positive step size. -/
theorem mmEnvelopeGap_tendsto (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {H : ℝ} (hH : 0 < H) :
    Tendsto (mmEnvelopeGap φ x lam H) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  have hR : Tendsto (fun τ : ℝ ↦ 3 * √(τ * H)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ ↦ 3 * √(τ * H)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
  have hscale : Tendsto (mmEnvelopeScale lam H) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono (fun _ h ↦
      (mmEnvelopeScale_bounds hlam hH h).1)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (hpos.mono fun _ h ↦ (mmEnvelopeScale_bounds hlam hH h).1.le)
      (hpos.mono fun _ h ↦ (mmEnvelopeScale_bounds hlam hH h).2)
  have henv := (ms_envelope_tendsto hbot hlsc (hS.solution x (hD hx))
    (hS.startsAt x (hD hx))).comp hscale
  have hreal := (EReal.tendsto_toReal (ne_of_lt hx) (hbot x)).comp henv
  change Tendsto (fun τ ↦ (φ x).toReal - (moreauYosida φ (mmEnvelopeScale lam H τ) x).toReal) _ _
  simpa only [Function.comp_def, sub_self] using
    (tendsto_const_nhds (x := (φ x).toReal)).sub hreal

theorem mmFlowDisplacement_ge (hS : IsEVIFlow φ lam D S) (hxD : x ∈ D) {T r : ℝ}
    (hr : r ∈ Icc 0 (T + 1)) : dist x (S r x) ≤ mmFlowDisplacement S x T := by
  have hstart : StartsAt (fun r ↦ S r x) (S 0 x) := by
    simpa only [hS.map_zero x hxD] using hS.startsAt x hxD
  have hc := (hS.solution x hxD).continuousOn_Ici hstart
  have hdist : ContinuousOn (fun r ↦ dist x (S r x)) (Icc 0 (T + 1)) :=
    continuousOn_dist continuousOn_const (hc.mono Icc_subset_Ici_self)
  exact le_csSup (isCompact_Icc.bddAbove_image hdist) ⟨r, hr, rfl⟩

theorem mmFlowDisplacement_nonneg (hS : IsEVIFlow φ lam D S) (hxD : x ∈ D)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ mmFlowDisplacement S x T :=
  (dist_nonneg (x := x) (y := S 0 x)).trans (mmFlowDisplacement_ge hS hxD ⟨le_rfl, by linarith⟩)

theorem mmFlowEnergyDrop_nonneg (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ mmFlowEnergyDrop φ S x T := by
  have hH : 0 < T + 1 := by linarith
  exact (mmEnvelopeGap_nonneg hbot hlsc hS hD hx hH one_pos).trans
    (mmEnvelopeGap_le_flowEnergyDrop hbot hlsc hS hD hx hT one_pos le_rfl)

theorem mmNodeRadius_nonneg (hS : IsEVIFlow φ lam D S) (hxD : x ∈ D)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ mmNodeRadius φ S x lam T := by
  have hH : 0 < T + 1 := by linarith
  exact add_nonneg (mmFlowDisplacement_nonneg hS hxD hT)
    (mul_nonneg (mmEnvelopeCoeff_pos lam hH).le (sqrt_nonneg _))

theorem mmStepBudget_nonneg (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ mmStepBudget φ S x lam T := by
  obtain ⟨_, h₁, h₂, h₃⟩ := mm_flow_envelope_bounds hbot hlsc hS hD hx one_pos
  exact add_nonneg (sub_nonneg.mpr (EReal.toReal_le_toReal (h₁.trans h₂) (hbot _) h₃.ne))
    (div_nonneg (pow_nonneg (mmNodeRadius_nonneg hS (hD hx) hT) 2)
      (mul_nonneg (by norm_num) (mmIntegratedTime_pos lam one_pos).le))

/-- Bound on the rounded grid time with no restriction on the time step. -/
theorem mm_grid_time_le {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    (⌈t / τ⌉₊ : ℝ) * τ ≤ t + τ := by
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)).le hτ.le
  simpa only [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] using h

/-- The right side of (2.30) for coincident initial data, before taking any supremum in time. -/
def mmGridError (φ : X → EReal) (x : X) (lam τ t : ℝ) : ℝ :=
  let k := (⌈t / τ⌉₊ : ℝ) * τ
  10 * (τ * k) ^ (1 / 4 : ℝ) * exp (-6 * lam * k) * √(mmEnvelopeGap φ x lam k τ)

/-- The numerical right side of (2.30) is bounded uniformly on all grid times below H. -/
theorem mmGridError_le_of_grid_le (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {H τ t : ℝ} (hH : 0 < H) (hτ : 0 < τ) (ht : 0 ≤ t) (hgrid : (⌈t / τ⌉₊ : ℝ) * τ ≤ H) :
    mmGridError φ x lam τ t ≤
      mmEnvelopeCoeff lam H * √(mmEnvelopeGap φ x lam H τ) * τ ^ (1 / 4 : ℝ) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [mmGridError, zero_div, Nat.ceil_zero, Nat.cast_zero, zero_mul, mul_zero,
      Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (mmEnvelopeCoeff_pos lam hH).le (sqrt_nonneg _)) (rpow_nonneg hτ.le _)
  let k := (⌈t / τ⌉₊ : ℝ) * τ
  have hceil : 0 < ⌈t / τ⌉₊ := Nat.ceil_pos.mpr (div_pos ht hτ)
  have hk : 0 < k := mul_pos (Nat.cast_pos.mpr hceil) hτ
  have hkH : k ≤ H := hgrid
  have hR : 0 < 3 * √(τ * k) := by positivity
  have hσ : mmEnvelopeScale lam k τ ≤ mmEnvelopeScale lam H τ := by
    apply integral_exp_mul_mono
    gcongr
  have he := moreauYosida_antitone φ x (mmIntegratedTime_pos lam hR) hσ
  obtain ⟨h₁, h₂, _, _⟩ := mm_flow_envelope_bounds hbot hlsc hS hD hx
    (R := 3 * √(τ * H)) (by positivity)
  have hgap : mmEnvelopeGap φ x lam k τ ≤ mmEnvelopeGap φ x lam H τ :=
    sub_le_sub_left (EReal.toReal_le_toReal he (h₁.trans_le h₂).ne'
      ((moreauYosida_le φ _ x).trans_lt hx).ne) _
  have hpow : (τ * k) ^ (1 / 4 : ℝ) ≤ (τ * H) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg hτ.le hk.le) (mul_le_mul_of_nonneg_left hkH hτ.le) (by norm_num)
  have hexp : exp (-6 * lam * k) ≤ exp (-6 * lam * H) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkH (by linarith))
  calc
    mmGridError φ x lam τ t =
      10 * (τ * k) ^ (1 / 4 : ℝ) * exp (-6 * lam * k) * √(mmEnvelopeGap φ x lam k τ) := rfl
    _ ≤ 10 * (τ * H) ^ (1 / 4 : ℝ) * exp (-6 * lam * H) * √(mmEnvelopeGap φ x lam H τ) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hexp (exp_pos _).le
        (by positivity)) (sqrt_le_sqrt hgap) (sqrt_nonneg _) (by positivity)
    _ = _ := by rw [Real.mul_rpow hτ.le hH.le, mmEnvelopeCoeff]; ring

/-- The uniform error estimate holds whenever the rounded grid time lies below `H`.
This covers grid nodes on the enlarged interval with the same coefficient. -/
theorem finiteEnergy_constant_error_of_grid_le (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U)
    {t : ℝ} (ht : 0 ≤ t) (hgrid : (⌈t / τ⌉₊ : ℝ) * τ ≤ H) :
    dist (S t x) (piecewiseConstant τ U t) ≤
      mmEnvelopeCoeff lam H * √(mmEnvelopeGap φ x lam H τ) * τ ^ (1 / 4 : ℝ) := by
  have herr := prelim_eq_MSerror hbot hlsc hlam hw hS hD hτ hsmall hU (hD hx) ht
  rw [hU₀, dist_self, mul_zero, zero_add] at herr
  exact herr.trans (mmGridError_le_of_grid_le hbot hlsc hlam hS hD hx hH hτ ht hgrid)

/-- Section 129.2, (2), for every exact scheme and every time on the closed horizon. -/
theorem finiteEnergy_constant_error (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (S t x) (piecewiseConstant τ U t) ≤
      mmEnvelopeCoeff lam (T + 1) * √(mmEnvelopeGap φ x lam (T + 1) τ) * τ ^ (1 / 4 : ℝ) :=
  finiteEnergy_constant_error_of_grid_le hbot hlsc hlam hw hS hD hx (by linarith) hτ hsmall
    hU₀ hU ht.1 ((mm_grid_time_le hτ ht.1).trans (add_le_add ht.2 hτ1))

/-- With horizon `T + τ` the same estimate holds for every admissible positive step size. -/
theorem finiteEnergy_constant_error_any_step (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (S t x) (piecewiseConstant τ U t) ≤
      mmEnvelopeCoeff lam (T + τ) * √(mmEnvelopeGap φ x lam (T + τ) τ) * τ ^ (1 / 4 : ℝ) :=
  finiteEnergy_constant_error_of_grid_le hbot hlsc hlam hw hS hD hx (by linarith) hτ hsmall
    hU₀ hU ht.1 ((mm_grid_time_le hτ ht.1).trans (add_le_add ht.2 (le_refl τ)))

/-- All nodes through grid time `T + 1` lie in the same ball, uniformly in the step and scheme. -/
theorem finiteEnergy_node_radius (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) (n : ℕ) (hn : (n : ℝ) * τ ≤ T + 1) :
    dist x (U n) ≤ mmNodeRadius φ S x lam T := by
  have hH : 0 < T + 1 := by linarith
  have ht : 0 ≤ (n : ℝ) * τ := by positivity
  have hgrid : (⌈(n : ℝ) * τ / τ⌉₊ : ℝ) * τ ≤ T + 1 := by
    simpa only [mul_div_cancel_right₀ _ hτ.ne', Nat.ceil_natCast] using hn
  have he := finiteEnergy_constant_error_of_grid_le hbot hlsc hlam hw hS hD hx hH hτ hsmall
    hU₀ hU ht hgrid
  rw [piecewiseConstant_node hτ U n] at he
  have hgap := mmEnvelopeGap_le_flowEnergyDrop hbot hlsc hS hD hx hT hτ hτ1
  have hpow := Real.rpow_le_one hτ.le hτ1 (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have herr := mul_le_mul
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hgap) (mmEnvelopeCoeff_pos lam hH).le)
    hpow (Real.rpow_nonneg hτ.le _) (mul_nonneg (mmEnvelopeCoeff_pos lam hH).le (sqrt_nonneg _))
  rw [mul_one] at herr
  exact (dist_triangle x (S ((n : ℝ) * τ) x) (U n)).trans
    (add_le_add (mmFlowDisplacement_ge hS (hD hx) ⟨ht, hn⟩) (he.trans herr))

/-- The integrated envelope at time one gives the common energy-drop bound for every grid node. -/
theorem finiteEnergy_node_energy_loss (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) (n : ℕ) (hn : (n : ℝ) * τ ≤ T + 1) :
    (φ x).toReal - (φ (U n)).toReal ≤ mmStepBudget φ S x lam T := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mm_flow_envelope_bounds hbot hlsc hS hD hx one_pos
  have hflow := EReal.toReal_le_toReal h₂ (hbot _) (h₃.trans_lt h₄).ne
  have hσ := mmIntegratedTime_pos lam one_pos
  have hnode := moreauYosida_toReal_le hbot (h₁.trans_le h₂).ne' hx (hU.mem_dom hτ n) hσ.ne'
  have hR := finiteEnergy_node_radius hbot hlsc hlam hw hS hD hx hT hτ hτ1 hsmall hU₀ hU n hn
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hR 2)
    (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hσ.le)
  unfold mmStepBudget
  linarith only [hflow, hnode, hsq]

/-- Every full step through time `T + 1` has the explicit Section 129.2 uniform length bound. -/
theorem finiteEnergy_step_length (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) (n : ℕ)
    (hn : ((n + 1 : ℕ) : ℝ) * τ ≤ T + 1) :
    dist (U n) (U (n + 1)) ≤ √(2 * mmStepBudget φ S x lam T) * √τ := by
  have hsq := hU.dist_sq_le_init hτ hbot n
  rw [hU₀] at hsq
  have hb := finiteEnergy_node_energy_loss hbot hlsc hlam hw hS hD hx hT hτ hτ1 hsmall
    hU₀ hU (n + 1) hn
  have hs := hsq.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_right_comm (2 : ℝ) τ] at hs
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_mul
    (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (mmStepBudget_nonneg hbot hlsc hS hD hx hT))]
    using Real.sqrt_le_sqrt hs

/-- The multiplier of `τ^(1/4)` in the constant-interpolant estimate tends to zero. -/
theorem mmEnvelopeCoeff_sqrt_gap_tendsto (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {H : ℝ} (hH : 0 < H) :
    Tendsto (fun τ ↦ mmEnvelopeCoeff lam H * √(mmEnvelopeGap φ x lam H τ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hg := mmEnvelopeGap_tendsto hbot hlsc hlam hS hD hx hH
  simpa only [Real.sqrt_zero, mul_zero] using
    (tendsto_const_nhds (x := mmEnvelopeCoeff lam H)).mul hg.sqrt

/-- In Theorem 2.18(a) the displayed right side itself tends uniformly to zero on [0,T]. -/
theorem tendstoUniformlyOn_mmGridError (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun τ t ↦ mmGridError φ x lam τ t) (fun _ ↦ (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hH : 0 < T + 1 := by linarith
  have hlim := mmEnvelopeCoeff_sqrt_gap_tendsto hbot hlsc hlam hS hD hx hH
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    hlim.eventually (eventually_lt_nhds hε)] with τ hτ hc
  intro t ht
  have hk := (mm_grid_time_le hτ.1 ht.1).trans (add_le_add ht.2 hτ.2)
  have he := mmGridError_le_of_grid_le hbot hlsc hlam hS hD hx hH hτ.1 ht.1 hk
  have hp : τ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
  have hcoef := mul_nonneg (mmEnvelopeCoeff_pos lam hH).le
    (sqrt_nonneg (mmEnvelopeGap φ x lam (T + 1) τ))
  have hn : 0 ≤ mmGridError φ x lam τ t := by
    unfold mmGridError
    dsimp only
    have hτpos := hτ.1
    positivity
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using
    (he.trans (mul_le_of_le_one_right hcoef hp)).trans_lt hc

/-- Every exact scheme from the datum satisfies the same little-o estimate on the entire
closed horizon, including the degenerate horizon `T = 0`. -/
theorem finiteEnergy_piecewise_uniform_littleO (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ U : ℕ → X, U 0 = x → IsMMScheme φ τ U →
      ∀ t ∈ Icc (0 : ℝ) T, dist (S t x) (piecewiseConstant τ U t) ≤ ε * τ ^ (1 / 4 : ℝ) := by
  have h0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun τ : ℝ ↦ -12 * lam * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := -12 * lam)).mul h0
  have hcoeff := mmEnvelopeCoeff_sqrt_gap_tendsto hbot hlsc hlam hS hD hx
    (H := T + 1) (by linarith)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (tendsto_order.mp h0).2 1 one_pos, (tendsto_order.mp hs).2 1 one_pos,
    (tendsto_order.mp hcoeff).2 ε hε] with τ hτ hτ1 hsmall he
  intro U hU₀ hU t ht
  exact (finiteEnergy_constant_error hbot hlsc hlam hw hS hD hx hT hτ hτ1.le hsmall.le
    hU₀ hU ht).trans (mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg hτ.le _))

/-- Local uniform convergence of the constant interpolants for any choice of exact schemes
defined for all sufficiently small positive steps. -/
theorem tendstoUniformlyOn_piecewiseConstant_of_finiteEnergy (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ) {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → ℕ → X) (hU : ∀ᶠ τ : ℝ in 𝓝[>] 0, U τ 0 = x ∧ IsMMScheme φ τ (U τ)) :
    TendstoUniformlyOn (fun τ ↦ piecewiseConstant τ (U τ)) (fun t ↦ S t x)
      (𝓝[>] (0 : ℝ)) (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have h := finiteEnergy_piecewise_uniform_littleO hbot hlsc hlam hw hS hD hx hT (half_pos hε)
  have h0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [hU, h, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (tendsto_order.mp h0).2 1 one_pos] with τ hUτ hτerr hτ hτ1
  intro t ht
  have hp := Real.rpow_le_one hτ.le hτ1.le (by norm_num : 0 ≤ (1 / 4 : ℝ))
  exact (hτerr _ hUτ.1 hUτ.2 t ht).trans_lt
    ((mul_le_of_le_one_right (half_pos hε).le hp).trans_lt (half_lt_self hε))

end

end EVIPaper.Sec2
