module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.EnergyCutoffs
public import EVIPaper.Found.R.EnergyShift

/-! Narrow lower semicontinuity of the guarded relaxed energy in both reference-measure regimes.
Proofs by claude. Integrated by codex. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction BigOperators

namespace EVIPaper.LSC

section Bridge
variable {G : ℝ → ℝ} {p q : ℕ → ℝ}
/-- The slope read off from the minorants is the recession slope. -/
theorem slopeHat_eq_slopeInf (h : Minorants G p q) (h0 : G 0 = 0) :
    ((slopeHat p : ℝ≥0∞) : EReal) = Sec2.slopeInf G := by
  apply le_antisymm
  · rw [coe_slopeHat]
    refine iSup_le fun i ↦ max_le ?_ ?_
    · have ht : Tendsto (fun c : ℝ ↦ ((p i + q i / c : ℝ) : EReal)) atTop
          (𝓝 ((p i : ℝ) : EReal)) := by
        have : Tendsto (fun c : ℝ ↦ p i + q i / c) atTop (𝓝 (p i + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at this
        exact (continuous_coe_real_ereal.tendsto _).comp this
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (Sec2.quotient_le_slopeInf G hc)
      rw [le_div_iff₀ hc]
      have h1 := h.le i hc.le
      have h2 : (p i + q i / c) * c = p i * c + q i := by field_simp
      linarith
    · have h1 := Sec2.quotient_le_slopeInf G one_pos
      refine le_trans ?_ h1
      rw [div_one]
      exact EReal.coe_nonneg.mpr (h.nonneg zero_le_one)
  · unfold Sec2.slopeInf
    refine iSup_le fun c ↦ ?_
    by_cases htop : slopeHat p = ⊤
    · rw [htop]; simp
    · have hP : ∀ i, p i ≤ (slopeHat p).toReal := fun i ↦
        (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun i ↦ ENNReal.ofReal (p i)) i)
      have hq : ∀ i, q i ≤ 0 := fun i ↦ by
        have := h.le i (le_refl 0)
        simpa [h0] using this
      have hc : (0 : ℝ) < c := c.2
      have hG : G c ≤ (slopeHat p).toReal * c := (h.lub c hc.le).2 (by
        rintro _ ⟨i, rfl⟩
        nlinarith [hP i, hq i, mul_le_mul_of_nonneg_right (hP i) hc.le])
      rw [← EReal.coe_ennreal_toReal htop]
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hc).mpr hG)

theorem slopeInf_sub_linear (E : ℝ → ℝ) (e : ℝ) :
    Sec2.slopeInf (fun c ↦ E c - e * c) = Sec2.slopeInf E - (e : EReal) := by
  apply le_antisymm
  · unfold Sec2.slopeInf
    refine iSup_le fun c ↦ ?_
    have hc : (0 : ℝ) < c := c.2
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot e)) (Or.inl (EReal.coe_ne_top e)),
      ← EReal.coe_add]
    have : (E c - e * c) / c + e = E c / c := by field_simp; ring
    rw [this]
    exact Sec2.quotient_le_slopeInf E hc
  · rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot e)) (Or.inl (EReal.coe_ne_top e))]
    refine iSup_le fun c ↦ ?_
    have hc : (0 : ℝ) < c := c.2
    have : E c / c = (E c - e * c) / c + e := by field_simp; ring
    rw [this, EReal.coe_add]
    exact add_le_add (Sec2.quotient_le_slopeInf (fun c ↦ E c - e * c) hc) le_rfl

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem coe_Fhat (h : Minorants G p q) (h0 : G 0 = 0) (μ : HKMeasure X) :
    ((Fhat G ν p (μ.toFiniteMeasure : Measure X) : ℝ≥0∞) : EReal) =
      (energyPositive G ν μ : EReal) + Sec2.slopeInf G * (singularMass ν μ : EReal) := by
  rw [← slopeHat_eq_slopeInf h h0]
  unfold Fhat
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul]
  rfl

/-- **P2.2 on finite measures.** For a finite reference measure and an energy density with
finite slope at zero, the guarded relaxed energy is narrowly lower semicontinuous. -/
theorem lowerSemicontinuous_relaxedEnergy_narrow {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ν ⟨μ⟩ he) := by
  have hGcv : ConvexOn ℝ (Ici 0) (fun c ↦ E c - e * c) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      have := hE.convexOn.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      linarith⟩
  have hGc : ContinuousOn (fun c ↦ E c - e * c) (Ici 0) :=
    (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).sub
      (continuous_const.mul continuous_id).continuousOn
  have hGnn : ∀ c, 0 ≤ c → 0 ≤ E c - e * c := fun c hc ↦
    sub_nonneg.mpr (Sec2.mul_le_of_le_slopeZero hE.map_zero he hc)
  have hG0 : (fun c ↦ E c - e * c) 0 = 0 := by simp [hE.map_zero]
  obtain ⟨p, q, h⟩ := exists_minorants hGcv hGc hGnn
  have key : ∀ μ : FiniteMeasure X, relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ν ⟨μ⟩ he) =
      ((Fhat (fun c ↦ E c - e * c) ν p (μ : Measure X) : ℝ≥0∞) : EReal) +
        ((e * (μ.mass : ℝ) : ℝ) : EReal) := by
    intro μ
    rw [relaxedEnergy_shift hE ν ⟨μ⟩ _ he, coe_Fhat ν h hG0 ⟨μ⟩, slopeInf_sub_linear,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [funext key]
  refine LowerSemicontinuous.add'
    (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous (lowerSemicontinuous_Fhat ν h)
      fun _ _ hab ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    (continuous_coe_real_ereal.comp (continuous_const.mul
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass))).lowerSemicontinuous
    fun μ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))


end Bridge

section General

variable {G : ℝ → ℝ} {p q : ℕ → ℝ}

/-- The slope read off from the minorants is the recession slope of `G - G 0`. -/
theorem slopeHat_eq_slopeInf_sub (h : Minorants G p q) :
    ((slopeHat p : ℝ≥0∞) : EReal) = Sec2.slopeInf (fun c ↦ G c - G 0) := by
  apply le_antisymm
  · rw [coe_slopeHat]
    refine iSup_le fun i ↦ max_le ?_ ?_
    · have ht : Tendsto (fun c : ℝ ↦ ((p i + (q i - G 0) / c : ℝ) : EReal)) atTop
          (𝓝 ((p i : ℝ) : EReal)) := by
        have : Tendsto (fun c : ℝ ↦ p i + (q i - G 0) / c) atTop (𝓝 (p i + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at this
        exact (continuous_coe_real_ereal.tendsto _).comp this
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
        (Sec2.quotient_le_slopeInf (fun c ↦ G c - G 0) hc)
      rw [le_div_iff₀ hc]
      have h1 := h.le i hc.le
      have h2 : (p i + (q i - G 0) / c) * c = p i * c + (q i - G 0) := by field_simp
      linarith
    · have ht : Tendsto (fun c : ℝ ↦ ((-G 0 / c : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.div_atTop tendsto_id)
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
        (Sec2.quotient_le_slopeInf (fun c ↦ G c - G 0) hc)
      exact div_le_div_of_nonneg_right (by linarith [h.nonneg hc.le]) hc.le
  · unfold Sec2.slopeInf
    refine iSup_le fun c ↦ ?_
    by_cases htop : slopeHat p = ⊤
    · rw [htop]; simp
    · have hP : ∀ i, p i ≤ (slopeHat p).toReal := fun i ↦
        (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun i ↦ ENNReal.ofReal (p i)) i)
      have hq : ∀ i, q i ≤ G 0 := fun i ↦ by
        have := h.le i (le_refl 0)
        simpa using this
      have hc : (0 : ℝ) < c := c.2
      have hG : G c ≤ (slopeHat p).toReal * c + G 0 := (h.lub c hc.le).2 (by
        rintro _ ⟨i, rfl⟩
        nlinarith [hP i, hq i, mul_le_mul_of_nonneg_right (hP i) hc.le])
      rw [← EReal.coe_ennreal_toReal htop]
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hc).mpr (by linarith))

theorem ofReal_balance {E r a b : ℝ} (hr : 0 ≤ r) (ha : a ≤ 0) (hb : b ≤ 0)
    (hlow : a * r + b ≤ E) :
    ENNReal.ofReal E + (ENNReal.ofReal (-a) * ENNReal.ofReal r + ENNReal.ofReal (-b)) =
      ENNReal.ofReal (E - a * r - b) + ENNReal.ofReal (-E) := by
  have h1 : 0 ≤ -a * r := mul_nonneg (neg_nonneg.mpr ha) hr
  rw [← ENNReal.ofReal_mul (neg_nonneg.mpr ha), ← ENNReal.ofReal_add h1 (neg_nonneg.mpr hb)]
  rcases le_total 0 E with hE | hE
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hE), add_zero,
      ← ENNReal.ofReal_add hE (by linarith)]
    congr 1; ring
  · rw [ENNReal.ofReal_of_nonpos hE, zero_add,
      ← ENNReal.ofReal_add (by linarith) (neg_nonneg.mpr hE)]
    congr 1; ring

theorem ereal_balance {P N g K : ℝ≥0∞} (hN : N ≠ ⊤) (hK : K ≠ ⊤) (h : P + K = g + N) :
    (P : EReal) - (N : EReal) = (g : EReal) + ((-K.toReal : ℝ) : EReal) := by
  have hb := congrArg (fun a : ℝ≥0∞ ↦ (a : EReal)) h
  simp only [EReal.coe_ennreal_add] at hb
  rw [← EReal.coe_ennreal_toReal hN, ← EReal.coe_ennreal_toReal hK] at hb
  rw [← EReal.coe_ennreal_toReal hN]
  have hp : (P : EReal) = (g : EReal) + ((N.toReal - K.toReal : ℝ) : EReal) := by
    calc (P : EReal) = (P : EReal) + (K.toReal : ℝ) - (K.toReal : ℝ) :=
          EReal.add_sub_cancel_right.symm
      _ = (g : EReal) + (N.toReal : ℝ) - (K.toReal : ℝ) := by rw [hb]
      _ = _ := by rw [add_sub_assoc, ← EReal.coe_sub]
  rw [hp, add_sub_assoc, ← EReal.coe_sub]
  congr 2
  ring

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]

omit [PseudoMetricSpace X] [BorelSpace X] in
/-- Exact shift of the relaxed energy by an affine minorant with a constant term. -/
theorem relaxedEnergy_eq_Fhat {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hlow : ∀ c : ℝ, 0 ≤ c → a * c + b ≤ E c)
    (h : Minorants (fun c ↦ E c - a * c - b) p q) (μ : HKMeasure X)
    (hneg : energyNegative E ν μ ≠ ⊤) :
    relaxedEnergy E hE ν μ hneg =
      ((Fhat (fun c ↦ E c - a * c - b) ν p (μ.toFiniteMeasure : Measure X) : ℝ≥0∞) : EReal) +
        ((a * ((μ.toFiniteMeasure : Measure X) univ).toReal + b * (ν univ).toReal : ℝ) :
          EReal) := by
  have hmE := energyDensity_measurable hE μ ν
  have hd := measureDensity_measurable μ ν
  set D := ∫⁻ x, ENNReal.ofReal (measureDensity μ ν x) ∂ν with hD
  have hDtop : D ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (measureDensity_lintegral_le μ ν)
  set K := ENNReal.ofReal (-a) * D + ENNReal.ofReal (-b) * ν univ with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDtop,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  set g := ∫⁻ x, ENNReal.ofReal (E (measureDensity μ ν x) - a * measureDensity μ ν x - b) ∂ν
    with hg
  have hbal : energyPositive E ν μ + K = g + energyNegative E ν μ := by
    have hm1 : Measurable fun x ↦ ENNReal.ofReal (-a) * ENNReal.ofReal (measureDensity μ ν x) :=
      measurable_const.mul hd.ennreal_ofReal
    have hKint : K = ∫⁻ x, (ENNReal.ofReal (-a) * ENNReal.ofReal (measureDensity μ ν x) +
        ENNReal.ofReal (-b)) ∂ν := by
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const]
    rw [hKint, hg]
    unfold energyPositive energyNegative
    have hmG : Measurable fun x ↦
        ENNReal.ofReal (E (measureDensity μ ν x) - a * measureDensity μ ν x - b) :=
      ((hmE.sub (measurable_const.mul hd)).sub measurable_const).ennreal_ofReal
    rw [← lintegral_add_left hmE.ennreal_ofReal, ← lintegral_add_left hmG]
    exact lintegral_congr fun x ↦ ofReal_balance (measureDensity_nonneg μ ν x) ha hb
      (hlow _ (measureDensity_nonneg μ ν x))
  have hs := singularMass_ne_top ν μ
  have hmass : ((μ.toFiniteMeasure : Measure X) univ).toReal =
      D.toReal + (singularMass ν μ).toReal := by
    rw [← measureDensity_mass_decomposition μ ν, ENNReal.toReal_add hDtop hs]
  have hKreal : K.toReal = -a * D.toReal + -b * (ν univ).toReal := by
    rw [hK, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDtop)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr ha),
      ENNReal.toReal_ofReal (neg_nonneg.mpr hb)]
  have hG0 : (fun c ↦ (fun c ↦ E c - a * c - b) c - (fun c ↦ E c - a * c - b) 0) =
      fun c ↦ E c - a * c := by
    funext c; simp [hE.map_zero]
  have hslope : ((slopeHat p : ℝ≥0∞) : EReal) = Sec2.slopeInf E - (a : EReal) := by
    rw [slopeHat_eq_slopeInf_sub h, hG0, slopeInf_sub_linear]
  have hF : ((Fhat (fun c ↦ E c - a * c - b) ν p (μ.toFiniteMeasure : Measure X) : ℝ≥0∞) :
      EReal) = (g : EReal) + (Sec2.slopeInf E - (a : EReal)) * (singularMass ν μ : EReal) := by
    rw [← hslope]
    unfold Fhat
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul]
    rfl
  rw [hF, relaxedEnergy, ereal_balance hneg hKtop hbal, hmass, hKreal,
    ← EReal.coe_ennreal_toReal hs]
  rw [EReal.sub_mul_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _), ← EReal.coe_mul]
  set s : ℝ := (singularMass ν μ).toReal
  set d : ℝ := D.toReal
  set m : ℝ := (ν univ).toReal
  calc (g : EReal) + ((-(-a * d + -b * m) : ℝ) : EReal) + Sec2.slopeInf E * (s : EReal)
      = (g : EReal) + (Sec2.slopeInf E * (s : EReal) + ((-(-a * d + -b * m) : ℝ) : EReal)) := by
        ac_rfl
    _ = (g : EReal) + ((Sec2.slopeInf E * (s : EReal) - ((a * s : ℝ) : EReal)) +
          ((a * (d + s) + b * m : ℝ) : EReal)) := by
        congr 1
        rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
        congr 2
        ring
    _ = _ := (add_assoc _ _ _).symm

/-- **P2.2 on finite measures, finite reference, arbitrary energy density.** The slope at
zero may be `-∞`. -/
theorem lowerSemicontinuous_relaxedEnergy_narrow_finite {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_finite_reference hE ν ⟨μ⟩) := by
  obtain ⟨a, b, ha, hb, hlow⟩ := hE.exists_nonpos_affine_minorant
  have hGcv : ConvexOn ℝ (Ici 0) (fun c ↦ E c - a * c - b) :=
    ⟨convex_Ici 0, fun x hx y hy s t hs ht hst ↦ by
      have := hE.convexOn.2 hx hy hs ht hst
      simp only [smul_eq_mul] at this ⊢
      have e : s * (E x - a * x - b) + t * (E y - a * y - b) =
          s * E x + t * E y - a * (s * x + t * y) - (s + t) * b := by ring
      rw [e, hst]
      linarith⟩
  have hGc : ContinuousOn (fun c ↦ E c - a * c - b) (Ici 0) :=
    ((hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).sub
      (continuous_const.mul continuous_id).continuousOn).sub continuousOn_const
  have hGnn : ∀ c, 0 ≤ c → 0 ≤ E c - a * c - b := fun c hc ↦ by linarith [hlow c hc]
  obtain ⟨p, q, h⟩ := exists_minorants hGcv hGc hGnn
  have key : ∀ μ : FiniteMeasure X, relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_finite_reference hE ν ⟨μ⟩) =
      ((Fhat (fun c ↦ E c - a * c - b) ν p (μ : Measure X) : ℝ≥0∞) : EReal) +
        ((a * (μ.mass : ℝ) + b * (ν univ).toReal : ℝ) : EReal) := by
    intro μ
    rw [relaxedEnergy_eq_Fhat ν hE ha hb hlow h ⟨μ⟩, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal]
  rw [funext key]
  refine LowerSemicontinuous.add'
    (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous (lowerSemicontinuous_Fhat ν h)
      fun _ _ hab ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    (continuous_coe_real_ereal.comp ((continuous_const.mul
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).add
        continuous_const)).lowerSemicontinuous
    fun μ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end General

section BallFinite
variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable {G : ℝ → ℝ} {p q : ℕ → ℝ}
/-- **P2.2 on finite measures, reference measure finite on closed balls.** Finite slope at
zero; the reference measure may be infinite. -/
theorem lowerSemicontinuous_relaxedEnergy_narrow_ball (ν : Measure X) [SigmaFinite ν]
    (hball : ∀ (x : X) (R : ℝ), ν (Metric.closedBall x R) ≠ ⊤)
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ν ⟨μ⟩ he) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsFiniteMeasure ν := ⟨by simp [univ_eq_empty_iff.mpr hX]⟩
    exact lowerSemicontinuous_relaxedEnergy_narrow ν hE he
  have hGcv : ConvexOn ℝ (Ici 0) (fun c ↦ E c - e * c) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      have := hE.convexOn.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      linarith⟩
  have hGc : ContinuousOn (fun c ↦ E c - e * c) (Ici 0) :=
    (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).sub
      (continuous_const.mul continuous_id).continuousOn
  have hGnn : ∀ c, 0 ≤ c → 0 ≤ E c - e * c := fun c hc ↦
    sub_nonneg.mpr (Sec2.mul_le_of_le_slopeZero hE.map_zero he hc)
  have hG0 : (fun c ↦ E c - e * c) 0 = 0 := by simp [hE.map_zero]
  obtain ⟨p, q, h⟩ := exists_minorants hGcv hGc hGnn
  have key : ∀ μ : FiniteMeasure X, relaxedEnergy E hE ν ⟨μ⟩
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero ν ⟨μ⟩ he) =
      ((Fhat (fun c ↦ E c - e * c) ν p (μ : Measure X) : ℝ≥0∞) : EReal) +
        ((e * (μ.mass : ℝ) : ℝ) : EReal) := by
    intro μ
    have hF : ((Fhat (fun c ↦ E c - e * c) ν p (μ : Measure X) : ℝ≥0∞) : EReal) =
        (energyPositive (fun c ↦ E c - e * c) ν ⟨μ⟩ : EReal) +
          Sec2.slopeInf (fun c ↦ E c - e * c) * (singularMass ν ⟨μ⟩ : EReal) := by
      rw [← slopeHat_eq_slopeInf h hG0]
      unfold Fhat
      rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul]
      rfl
    rw [relaxedEnergy_shift hE ν ⟨μ⟩ _ he, hF, slopeInf_sub_linear,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [funext key]
  refine LowerSemicontinuous.add'
    (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_Fhat_of_cutoffs ν h hGc (tent x₀) (tent_nonneg x₀) (tent_mono x₀)
        (tent_iSup x₀) (tent_lintegral_ne_top ν hball x₀))
      fun _ _ hab ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    (continuous_coe_real_ereal.comp (continuous_const.mul
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass))).lowerSemicontinuous
    fun μ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- Narrow lower semicontinuity with the manuscript's initial-slope hypothesis. -/
theorem lowerSemicontinuous_relaxedEnergy_narrow_of_slopeZero_ne_bot (reference : Measure X)
    [SigmaFinite reference] (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (h₀ : Sec2.slopeZero E ≠ ⊥) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ relaxedEnergy E hE reference ⟨μ⟩
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference ⟨μ⟩ h₀) :=
  lowerSemicontinuous_relaxedEnergy_narrow_ball reference hball hE (EReal.coe_toReal_le h₀)

end BallFinite

end EVIPaper.LSC
