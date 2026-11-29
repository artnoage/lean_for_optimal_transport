module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.DiniToIntegral
public import EVIPaper.Found.R.EnergyNegative
public import EVIPaper.Found.R.BoundedDensityEnergy
public import EVIPaper.Sec5.FiniteEnergyError

/-! codex. Finite normalization, the exact vacuum-jump identity and its midpoint test
for Laschos–Mielke Theorem 6.6. -/

@[expose] public section

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 Filter Topology MeasureTheory Set
open scoped ENNReal

namespace LaM22Normalization

section EnergyTranslation

variable {X : Type*} {φ : X → EReal}

theorem dom_sub_real (φ : X → EReal) (c : ℝ) :
    dom (fun x ↦ φ x - (c : EReal)) = dom φ := by
  ext x
  change φ x - (c : EReal) < ⊤ ↔ φ x < ⊤
  generalize φ x = v
  induction v using EReal.rec <;> simp [← EReal.coe_sub]

private theorem real_sub_at_finite (hbot : NeverBot φ) {x : X} (hx : x ∈ dom φ) (c : ℝ) :
    (φ x - (c : EReal)).toReal = (φ x).toReal - c := by
  calc
    _ = ((((φ x).toReal : ℝ) : EReal) - (c : EReal)).toReal :=
      congrArg (fun v : EReal ↦ (v - c).toReal) (coe_toReal_of_mem_dom hbot hx).symm
    _ = _ := by rw [← EReal.coe_sub, EReal.toReal_coe]

theorem neverBot_sub_real (hbot : NeverBot φ) (c : ℝ) : NeverBot (fun x ↦ φ x - (c : EReal)) := by
  intro x
  change φ x - (c : EReal) ≠ ⊥
  have hx := hbot x
  generalize φ x = v at hx ⊢
  induction v using EReal.rec <;> simp_all [← EReal.coe_sub]

theorem lowerSemicontinuous_sub_real {A : Type*} [TopologicalSpace A] {ψ : A → EReal}
    (hl : LowerSemicontinuous ψ) (c : ℝ) : LowerSemicontinuous (fun x ↦ ψ x - (c : EReal)) := by
  intro x a ha
  have he (v : EReal) : a < v - (c : EReal) ↔ a + (c : EReal) < v :=
    EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))
  filter_upwards [hl x (a + (c : EReal)) ((he _).mp ha)] with y hy
  exact (he _).mpr hy

private theorem unshift (a : EReal) (c : ℝ) : a - (c : EReal) - ((-c : ℝ) : EReal) = a := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_sub, ← EReal.coe_sub, sub_neg_eq_add, sub_add_cancel]

theorem closure_dom_sub_real [TopologicalSpace X] (φ : X → EReal) (c : ℝ) :
    closure (dom (fun x ↦ φ x - (c : EReal))) = closure (dom φ) :=
  congrArg closure (dom_sub_real φ c)

theorem neverBot_sub_real_iff (φ : X → EReal) (c : ℝ) :
    NeverBot (fun x ↦ φ x - (c : EReal)) ↔ NeverBot φ := by
  constructor
  · intro h
    simpa only [unshift] using neverBot_sub_real h (-c)
  · exact fun h ↦ neverBot_sub_real h c

theorem lowerSemicontinuous_sub_real_iff {A : Type*} [TopologicalSpace A] (ψ : A → EReal) (c : ℝ) :
    LowerSemicontinuous (fun x ↦ ψ x - (c : EReal)) ↔ LowerSemicontinuous ψ := by
  constructor
  · intro h
    simpa only [unshift] using lowerSemicontinuous_sub_real h (-c)
  · exact fun h ↦ lowerSemicontinuous_sub_real h c

variable [PseudoMetricSpace X] {lam : ℝ} {u : ℝ → X}

theorem dini_sub_real_iff (hbot : NeverBot φ) (c : ℝ) :
    IsEVISolutionDini (fun x ↦ φ x - (c : EReal)) lam u ↔ IsEVISolutionDini φ lam u := by
  have hdom := dom_sub_real φ c
  constructor
  · intro h
    have hd : ∀ t : ℝ, 0 < t → u t ∈ dom φ := by simpa only [hdom] using h.mem_dom
    refine ⟨hd, h.continuousOn, ?_⟩
    intro w hw t ht
    have hw' : w ∈ dom (fun x ↦ φ x - (c : EReal)) := hdom.symm ▸ hw
    simpa only [real_sub_at_finite hbot hw, real_sub_at_finite hbot (hd t ht), sub_sub_sub_cancel_right]
      using h.evi w hw' t ht
  · intro h
    refine ⟨by simpa only [hdom] using h.mem_dom, h.continuousOn, ?_⟩
    intro w hw t ht
    have hw' : w ∈ dom φ := hdom ▸ hw
    simpa only [real_sub_at_finite hbot hw', real_sub_at_finite hbot (h.mem_dom t ht),
      sub_sub_sub_cancel_right] using h.evi w hw' t ht

/-- The guards apply to the full integrand and finite energy at both kinds of states. -/
theorem raw_evi_sub_real_iff (hb : NeverBot φ) (c : ℝ) {w : X} (hw : w ∈ dom φ)
    {s t : ℝ} (hd : ∀ r ∈ uIcc s t, u r ∈ dom φ)
    (hi : IntervalIntegrable (fun r ↦ (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2)
      volume s t) :
    EVIInequality (fun x ↦ φ x - (c : EReal)) lam u w s t ↔ EVIInequality φ lam u w s t := by
  let f (r : ℝ) := (φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2
  have he : (∫ r in s..t, ((φ (u r) - (c : EReal)).toReal + lam / 2 * dist (u r) w ^ 2))
      = ∫ r in s..t, (f r - c) := by
    apply intervalIntegral.integral_congr
    intro r hr
    change (φ (u r) - (c : EReal)).toReal + _ = f r - c
    rw [real_sub_at_finite hb (hd r hr)]
    dsimp only [f]
    ring
  unfold EVIInequality
  rw [he, intervalIntegral.integral_sub (f := f) hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, real_sub_at_finite hb hw]
  dsimp only [f]
  constructor <;> intro h <;> nlinarith

private theorem solOn_sub_real (hb : NeverBot φ) (c : ℝ) {W : Set X}
    (hu : IsEVISolutionOn φ lam W u) : IsEVISolutionOn (fun x ↦ φ x - (c : EReal)) lam W u := by
  refine ⟨by simpa only [dom_sub_real] using hu.mem_dom, hu.continuousOn, ?_, ?_,
    by simpa only [dom_sub_real] using hu.observer_mem_dom⟩
  · intro s t hs hst
    have hi := (hu.intervalIntegrable s t hs hst).sub (intervalIntegrable_const (c := c))
    refine (intervalIntegrable_congr ?_).mp hi
    intro r hr
    rw [uIoc_of_le hst] at hr
    exact (real_sub_at_finite hb (hu.mem_dom r (hs.trans hr.1)) c).symm
  · intro w hw s t hs hst
    apply (raw_evi_sub_real_iff hb c (hu.observer_mem_dom hw) _
      (hu.intervalIntegrable_integrand lam w hs hst.le)).mpr (hu.evi w hw s t hs hst)
    intro r hr
    rw [uIcc_of_le hst.le] at hr
    exact hu.mem_dom r (hs.trans_le hr.1)

theorem solOn_sub_real_iff (hb : NeverBot φ) (c : ℝ) {W : Set X} :
    IsEVISolutionOn (fun x ↦ φ x - (c : EReal)) lam W u ↔ IsEVISolutionOn φ lam W u := by
  constructor
  · intro h
    simpa only [unshift] using solOn_sub_real (neverBot_sub_real hb c) (-c) h
  · exact solOn_sub_real hb c

theorem integral_sub_real_iff (hb : NeverBot φ) (c : ℝ) :
    IsEVISolution (fun x ↦ φ x - (c : EReal)) lam u ↔ IsEVISolution φ lam u := by
  unfold IsEVISolution
  rw [dom_sub_real]
  exact solOn_sub_real_iff hb c

theorem flow_sub_real_iff (hb : NeverBot φ) (c : ℝ) {D : Set X} {F : ℝ → X → X} :
    IsEVIFlow (fun x ↦ φ x - (c : EReal)) lam D F ↔ IsEVIFlow φ lam D F := by
  constructor
  · intro h
    exact ⟨h.mapsTo, h.map_zero, h.semigroup, h.continuousOn,
      fun x hx ↦ (integral_sub_real_iff hb c).mp (h.solution x hx), h.startsAt⟩
  · intro h
    exact ⟨h.mapsTo, h.map_zero, h.semigroup, h.continuousOn,
      fun x hx ↦ (integral_sub_real_iff hb c).mpr (h.solution x hx), h.startsAt⟩

theorem along_sub_real_iff (hb : NeverBot φ) (c : ℝ) {γ : ℝ → X} :
    IsLamConvexAlong (fun x ↦ φ x - (c : EReal)) lam γ ↔ IsLamConvexAlong φ lam γ := by
  simpa only [add_zero, EReal.coe_neg, sub_eq_add_neg] using
    (isLamConvexAlong_add_coe_iff (g := fun _ ↦ -c) (κ := 0) (lam := lam)
      (fun t _ ↦ hb (γ t)) (by intros; ring))

theorem weaklyConvex_sub_real_iff (hb : NeverBot φ) (c : ℝ) :
    WeaklyGeodesicallyConvex (fun x ↦ φ x - (c : EReal)) lam ↔ WeaklyGeodesicallyConvex φ lam := by
  simp only [WeaklyGeodesicallyConvex, dom_sub_real, along_sub_real_iff hb c]

theorem stronglyConvex_sub_real_iff (hb : NeverBot φ) (c : ℝ) :
    StronglyGeodesicallyConvex (fun x ↦ φ x - (c : EReal)) lam ↔ StronglyGeodesicallyConvex φ lam := by
  simp only [StronglyGeodesicallyConvex, IsLamConvexBetween, dom_sub_real, along_sub_real_iff hb c]

private theorem sub_real_order (a b : EReal) (c : ℝ) :
    a - (c : EReal) ≤ b - (c : EReal) ↔ a ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [← EReal.coe_sub]

private theorem mmFunctional_sub_real (φ : X → EReal) (c τ : ℝ) (x y : X) :
    mmFunctional (fun z ↦ φ z - (c : EReal)) τ x y = mmFunctional φ τ x y - (c : EReal) := by
  unfold mmFunctional
  exact add_right_comm _ _ _

theorem step_sub_real_iff (φ : X → EReal) (c τ : ℝ) (x y : X) :
    IsMMStep (fun z ↦ φ z - (c : EReal)) τ x y ↔ IsMMStep φ τ x y := by
  simp only [IsMMStep, mmFunctional_sub_real, sub_real_order]

theorem scheme_sub_real_iff (φ : X → EReal) (c τ : ℝ) (U : ℕ → X) :
    IsMMScheme (fun z ↦ φ z - (c : EReal)) τ U ↔ IsMMScheme φ τ U := by
  constructor
  · intro h
    exact ⟨by simpa only [dom_sub_real] using h.init_mem_dom,
      fun n ↦ (step_sub_real_iff φ c τ _ _).mp (h.step n)⟩
  · intro h
    exact ⟨by simpa only [dom_sub_real] using h.init_mem_dom,
      fun n ↦ (step_sub_real_iff φ c τ _ _).mpr (h.step n)⟩

theorem normalizedDensity {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E)
    (h₀ : ContinuousWithinAt E (Ici 0) 0) : IsEnergyDensity (fun r ↦ E r - E 0) := by
  refine ⟨?_, sub_self _, h₀.sub continuousWithinAt_const⟩
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith [congrArg (fun z : ℝ ↦ z * E 0) hab]

end EnergyTranslation

section InternalEnergy

noncomputable def originalRecession (E : ℝ → ℝ) : EReal :=
  limUnder atTop (fun r : ℝ ↦ (((E r - E 1) / (r - 1) : ℝ) : EReal))

private theorem tendsto_anchoredQuotient {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0))
    (b : ℝ) : Tendsto (fun r : ℝ ↦ (((E r - b) / r : ℝ) : EReal))
      atTop (𝓝 (slopeInf (fun r ↦ E r - E 0))) := by
  have hi : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ha : Tendsto (fun r : ℝ ↦ (E 0 - b) * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hi.const_mul (E 0 - b)
  have hadd := (EReal.continuousAt_add
    (p := (slopeInf (fun r ↦ E r - E 0), (0 : EReal))) (.inr (by simp)) (.inr (by simp))).tendsto.comp
      (hF.tendsto_quotient_atTop.prodMk_nhds ((continuous_coe_real_ereal.tendsto _).comp ha))
  have hs : Tendsto (fun r : ℝ ↦ (((E r - E 0) / r : ℝ) : EReal) + (((E 0 - b) * r⁻¹ : ℝ) : EReal))
      atTop (𝓝 (slopeInf (fun r ↦ E r - E 0))) := by
    simpa only [Function.comp_def, add_zero] using hadd
  apply hs.congr
  intro r
  rw [← EReal.coe_add]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem tendsto_originalQuotient {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0)) :
    Tendsto (fun r : ℝ ↦ ((E r / r : ℝ) : EReal)) atTop
      (𝓝 (slopeInf (fun r ↦ E r - E 0))) := by
  simpa only [sub_zero] using tendsto_anchoredQuotient hF 0

theorem tendsto_originalSecant {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0)) :
    Tendsto (fun r : ℝ ↦ (((E r - E 1) / (r - 1) : ℝ) : EReal)) atTop
      (𝓝 (slopeInf (fun r ↦ E r - E 0))) := by
  have hi : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto (fun r : ℝ ↦ 1 - r⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hc : Tendsto (fun r : ℝ ↦ (1 - r⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hb.inv₀ one_ne_zero
  have ht : Tendsto (fun r : ℝ ↦ (((1 - r⁻¹)⁻¹ : ℝ) : EReal)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, EReal.coe_one] using (continuous_coe_real_ereal.tendsto _).comp hc
  have hprod := EReal.Tendsto.mul (tendsto_anchoredQuotient hF (E 1)) ht
    (.inr (EReal.coe_ne_bot 1)) (.inr (EReal.coe_ne_top 1)) (.inr one_ne_zero) (.inr one_ne_zero)
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  rw [← EReal.coe_mul]
  congr 1
  have hr₀ : r ≠ 0 := by linarith
  have hr₁ : r - 1 ≠ 0 := by linarith
  have hden : 1 - r⁻¹ ≠ 0 := by
    apply (sub_pos.mpr _).ne'
    rw [← one_div]
    exact (div_lt_one (by linarith : 0 < r)).mpr hr
  field_simp [hr₀, hr₁, hden]

theorem originalRecession_eq {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0)) :
    originalRecession E = slopeInf (fun r ↦ E r - E 0) :=
  (tendsto_originalSecant hF).limUnder_eq

variable {X : Type*} [MeasurableSpace X]

theorem original_negative_finite {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0))
    (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) : energyNegative E m μ ≠ ⊤ := by
  obtain ⟨a, b, ha, _, hlow⟩ := hF.exists_nonpos_affine_minorant
  have hnonneg := abs_nonneg (-b - E 0)
  have h := energyNegative_le_of_linear_bound E m μ (neg_nonneg.mpr ha) hnonneg
    (fun r hr ↦ by
      have hl := hlow r hr
      linarith [le_abs_self (-b - E 0)])
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩) h

private noncomputable def signedDensity (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) : EReal :=
  (energyPositive E m μ : EReal) - (energyNegative E m μ : EReal)

private theorem signedDensity_eq_of_integrable (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m]
    (μ : HKMeasure X) (h : Integrable (fun x ↦ E (measureDensity μ m x)) m) :
    signedDensity E m μ = ((∫ x, E (measureDensity μ m x) ∂m : ℝ) : EReal) := by
  have hp : energyPositive E m μ ≠ ⊤ := ne_top_of_le_ne_top h.hasFiniteIntegral.ne
    (lintegral_mono fun x ↦ Real.ofReal_le_enorm _)
  have hn : energyNegative E m μ ≠ ⊤ := ne_top_of_le_ne_top h.neg.hasFiniteIntegral.ne
    (lintegral_mono fun x ↦ Real.ofReal_le_enorm _)
  rw [signedDensity, ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h]
  rfl

private theorem signedDensity_eq_top_of_not_integrable (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m]
    (μ : HKMeasure X) (hm : Measurable (fun x ↦ E (measureDensity μ m x)))
    (hn : energyNegative E m μ ≠ ⊤) (hi : ¬ Integrable (fun x ↦ E (measureDensity μ m x)) m) :
    signedDensity E m μ = ⊤ := by
  have ht : energyPositive E m μ = ⊤ := by
    by_contra hp
    apply hi
    have hpos := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hp
    have hneg := integrable_toReal_of_lintegral_ne_top hm.neg.ennreal_ofReal.aemeasurable hn
    apply (hpos.sub hneg).congr
    filter_upwards with x
    let y := E (measureDensity μ m x)
    change (ENNReal.ofReal y).toReal - (ENNReal.ofReal (-y)).toReal = y
    rcases le_total 0 y with h | h
    · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    · simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_of_nonpos h]
  rw [signedDensity, ht, ← EReal.coe_ennreal_toReal hn]
  simp

/-- Equation (1.1) on a finite reference measure. Negative-part finiteness follows
from the normalized density hypotheses and is proved above. -/
noncomputable def originalEnergy (E : ℝ → ℝ) (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) : EReal :=
  (energyPositive E m μ : EReal) - (energyNegative E m μ : EReal) +
    originalRecession E * (singularMass m μ : EReal)

theorem normalized_relaxedEnergy_eq {E : ℝ → ℝ} (hF : IsEnergyDensity (fun r ↦ E r - E 0))
    (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) :
    relaxedEnergy (fun r ↦ E r - E 0) hF m μ (energyNegative_ne_top_of_finite_reference hF m μ) =
      originalEnergy E m μ - ((E 0 * m.real univ : ℝ) : EReal) := by
  let F := fun r ↦ E r - E 0
  have hshift : signedDensity F m μ = signedDensity E m μ - ((E 0 * m.real univ : ℝ) : EReal) := by
    by_cases hi : Integrable (fun x ↦ E (measureDensity μ m x)) m
    · have hj : Integrable (fun x ↦ F (measureDensity μ m x)) m := hi.sub (integrable_const (E 0))
      rw [signedDensity_eq_of_integrable _ _ _ hi, signedDensity_eq_of_integrable _ _ _ hj, ← EReal.coe_sub]
      congr 1
      change ∫ x, E (measureDensity μ m x) - E 0 ∂m = _
      rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, mul_comm (m.real univ)]
    · have hj : ¬ Integrable (fun x ↦ F (measureDensity μ m x)) m := by
        intro hj
        exact hi (by simpa only [F, Pi.add_def, sub_add_cancel] using hj.add (integrable_const (E 0)))
      have hm := energyDensity_measurable hF μ m
      have hmo : Measurable (fun x ↦ E (measureDensity μ m x)) := by
        simpa only [Pi.add_def, sub_add_cancel] using hm.add (measurable_const (a := E 0))
      rw [signedDensity_eq_top_of_not_integrable _ _ _ hmo (original_negative_finite hF m μ) hi,
        signedDensity_eq_top_of_not_integrable _ _ _ hm (energyNegative_ne_top_of_finite_reference hF m μ) hj]
      exact (EReal.top_sub_coe _).symm
  change signedDensity F m μ + slopeInf F * (singularMass m μ : EReal) =
    (signedDensity E m μ + originalRecession E * (singularMass m μ : EReal)) - _
  rw [hshift, originalRecession_eq hF]
  exact add_right_comm _ _ _

/-- The bounded densities of Theorem 6.6 have finite original energy. -/
theorem originalEnergy_mem_dom_of_bounded_density {E : ℝ → ℝ}
    (hF : IsEnergyDensity (fun r ↦ E r - E 0)) (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X)
    (hac : μ.toFiniteMeasure.toMeasure ≪ m) {b : ℝ} (hb : ∀ᵐ x ∂m, measureDensity μ m x ≤ b) :
    μ ∈ dom (originalEnergy E m) := by
  rw [← dom_sub_real (originalEnergy E m) (E 0 * m.real univ)]
  change originalEnergy E m μ - ((E 0 * m.real univ : ℝ) : EReal) < ⊤
  rw [← normalized_relaxedEnergy_eq hF m μ]
  exact relaxedEnergy_lt_top_of_bounded_density m hF μ hac hb

/-- A constant density contributes the reference mass even for the zero measure
or a measure supported on a reference-null set. -/
theorem originalEnergy_const (c : ℝ) (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) :
    originalEnergy (fun _ ↦ c) m μ = ((c * m.real univ : ℝ) : EReal) := by
  have hr : originalRecession (fun _ ↦ c) = 0 := by
    unfold originalRecession
    apply Tendsto.limUnder_eq
    simpa only [sub_self, zero_div, EReal.coe_zero] using
      (tendsto_const_nhds (f := (atTop : Filter ℝ)) (x := (0 : EReal)))
  change signedDensity (fun _ ↦ c) m μ + originalRecession (fun _ ↦ c) * _ = _
  rw [hr, zero_mul, add_zero, signedDensity_eq_of_integrable _ _ _ (integrable_const c),
    integral_const, smul_eq_mul, mul_comm]

end InternalEnergy

/-- In particular the restriction of Euclidean Lebesgue measure to the domain in
LaM22 Theorem 6.6 is finite and positive on every nonempty relatively open set. -/
theorem compactReference_conditions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (m : Measure V) [IsFiniteMeasureOnCompacts m]
    [m.IsOpenPosMeasure] {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) :
    IsFiniteMeasure (m.comap ((↑) : K → V)) ∧ (m.comap ((↑) : K → V)).IsOpenPosMeasure := by
  have hm := hK.isClosed.measurableSet
  constructor
  · constructor
    rw [comap_subtype_coe_apply hm, Set.image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  · constructor
    rintro U hU ⟨u, hu⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    rw [comap_subtype_coe_apply hm]
    have hcl : (u : V) ∈ closure (interior K) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure u.property
    have hn := (mem_closure_iff_nhds.mp hcl) O (hO.mem_nhds hu)
    apply ne_of_gt <| lt_of_lt_of_le ((hO.inter isOpen_interior).measure_pos (μ := m) hn) (measure_mono ?_)
    intro x hx
    exact ⟨⟨x, interior_subset hx.2⟩, hx.1, rfl⟩

theorem compactLebesgue_conditions {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty) :
    IsFiniteMeasure (volume.comap ((↑) : K → EuclideanSpace ℝ (Fin d))) ∧
      (volume.comap ((↑) : K → EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure :=
  compactReference_conditions volume hK hc hint

section CompactFlow

/-- The same flow obeys the finite-energy approximation estimates and the complete
differential inequality (1.3) with every observer. -/
structure OriginalCompactFlow {Y : Type*} [MetricSpace Y] (φ : Y → EReal) (lam : ℝ)
    (F : ℝ → Y → Y) : Prop where
  finiteEnergy : FiniteEnergyMMFlow φ lam F
  trajectories : ∀ x : Y, ContinuousOn (fun r ↦ F r x) (Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 < t → F t x ∈ dom φ) ∧ ∀ (w : Y) (t : ℝ), 0 < t →
      upperRightDini (fun r ↦ 1 / 2 * dist (F r x) w ^ 2) t +
        ((lam / 2 * dist (F t x) w ^ 2 : ℝ) : EReal) ≤ φ w - φ (F t x)
  uniqueDini : ∀ (x : Y) (u : ℝ → Y), IsEVISolutionDini φ lam u → StartsAt u x →
    ∀ t : ℝ, 0 < t → u t = F t x

/-- Uniqueness at every time in the original closed-half-line convention. -/
theorem OriginalCompactFlow.unique_complete {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ}
    {F : ℝ → Y → Y} (h : OriginalCompactFlow φ lam F) (hb : NeverBot φ) {u : ℝ → Y}
    (hc : ContinuousOn u (Ici (0 : ℝ))) (hd : ∀ t : ℝ, 0 < t → u t ∈ dom φ)
    (he : ∀ (w : Y) (t : ℝ), 0 < t → upperRightDini (fun r ↦ 1 / 2 * dist (u r) w ^ 2) t +
      ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) ≤ φ w - φ (u t)) :
    ∀ t : ℝ, 0 ≤ t → u t = F t (u 0) := by
  obtain ⟨hu, hs⟩ := (isEVISolutionDini_and_startsAt_iff_all_observers hb).mpr ⟨hc, hd, he⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact (h.finiteEnergy.flow.map_zero (u 0) (mem_univ _)).symm
  · exact h.uniqueDini (u 0) u hu hs t ht

/-- Transfer the full finite-energy flow across a finite additive energy shift. -/
theorem transfer_compact_flow {Y : Type*} [MetricSpace Y] {φ ψ : Y → EReal} {lam c : ℝ}
    (henergy : ψ = fun x ↦ φ x - (c : EReal)) (hbψ : NeverBot ψ) (hlψ : LowerSemicontinuous ψ)
    (hw : WeaklyGeodesicallyConvex φ lam) :
    WeaklyGeodesicallyConvex ψ lam ∧
      ∀ F : ℝ → Y → Y, FiniteEnergyMMFlow ψ lam F → OriginalCompactFlow φ lam F := by
  subst ψ
  have hb := (neverBot_sub_real_iff φ c).mp hbψ
  have hl := (lowerSemicontinuous_sub_real_iff φ c).mp hlψ
  refine ⟨(weaklyConvex_sub_real_iff hb c).mpr hw, ?_⟩
  intro F hF
  have hflow := (flow_sub_real_iff hb c).mp hF.flow
  refine ⟨finiteEnergyMMFlow_of_flow hb hl hw hflow, fun x ↦ ?_,
    fun x _ hu hs _ ht ↦ hflow.unique_dini hb hl hu (mem_univ x) hs ht⟩
  have h₀ : StartsAt (fun t ↦ F t x) (F 0 x) := by
    rw [hflow.map_zero x (mem_univ x)]
    exact hflow.startsAt x (mem_univ x)
  exact (isEVISolutionDini_and_startsAt_iff_all_observers hb).mp
    ⟨(hflow.solution x (mem_univ x)).isEVISolutionDini hb hl, h₀⟩

end CompactFlow

end LaM22Normalization


namespace LaM22Normalization

/-! codex. The endpoint decomposition in §131.2(1), before imposing geodesic convexity. -/

/-- A finite convex function on the closed half-line has a finite right limit at zero.
The value assigned at zero bounds that limit from above. -/
theorem exists_right_limit_le {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E) :
    ∃ l : ℝ, Tendsto E (𝓝[>] 0) (𝓝 l) ∧ l ≤ E 0 := by
  let S := slope E 1 '' Ioo (0 : ℝ) 1
  have hmono := hc.monotoneOn_slope_lt (show (1 : ℝ) ∈ Ici 0 by norm_num)
  have hlower : ∀ a ∈ S, slope E 1 0 ≤ a := by
    rintro _ ⟨r, hr, rfl⟩
    exact hmono ⟨by norm_num, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1.le
  have hne : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by constructor <;> norm_num⟩
  have hs : Tendsto (slope E 1) (𝓝[>] 0) (𝓝 (sInf S)) :=
    (hmono.mono fun _ hr ↦ ⟨hr.1.le, hr.2⟩).tendsto_nhdsWithin_Ioo_right
      hne ⟨slope E 1 0, hlower⟩
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨(0 - 1) * sInf S + E 1, ?_, ?_⟩
  · apply (((hid.sub_const 1).mul hs).add_const (E 1)).congr
    intro r
    exact sub_smul_slope_vadd E 1 r
  · have h := le_csInf (hne.image (slope E 1)) hlower
    rw [show slope E 1 0 = E 1 - E 0 by rw [slope_def_field]; ring] at h
    linarith

/-- Replacing the value at zero by the right limit preserves convexity on the closed
half-line, including chords with a zero endpoint. -/
theorem convexOn_update_zero {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E) {l : ℝ}
    (hl : Tendsto E (𝓝[>] 0) (𝓝 l)) :
    ConvexOn ℝ (Ici 0) (Function.update E 0 l) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx hz hxy hyz
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  have hz' := hy.trans hyz
  rw [Function.update_of_ne hy.ne', Function.update_of_ne hz'.ne']
  rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx'
  · rw [Function.update_self]
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply le_of_tendsto (((tendsto_const_nhds.sub hl).div (tendsto_const_nhds.sub hid)
      (sub_ne_zero.mpr hy.ne')))
    filter_upwards [Ioo_mem_nhdsGT hy] with r hr
    exact hc.slope_mono_adjacent hr.1.le hz hr.2 hyz
  · rw [Function.update_of_ne hx'.ne']
    exact hc.slope_mono_adjacent hx hz hxy hyz

/-- Continuous normalized representative and exact jump of the scalar integrand. -/
theorem exists_normalized_density_and_jump {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E) :
    ∃ (l : ℝ) (F : ℝ → ℝ), Tendsto E (𝓝[>] 0) (𝓝 l) ∧ l ≤ E 0 ∧
      IsEnergyDensity F ∧ ∀ r : ℝ, E r = F r + l + (if r = 0 then E 0 - l else 0) := by
  obtain ⟨l, hl, hle⟩ := exists_right_limit_le hc
  let G := Function.update E 0 l
  have hG : G 0 = l := Function.update_self ..
  have ht : Tendsto G (𝓝[>] 0) (𝓝 l) := by
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Function.update_of_ne (show 0 < r from hr).ne' l E).symm
  have hg : ContinuousWithinAt G (Ici 0) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp (by simpa only [ContinuousWithinAt, hG] using ht)
  refine ⟨l, fun r ↦ G r - G 0, hl, hle, normalizedDensity (convexOn_update_zero hc hl) hg, ?_⟩
  intro r
  by_cases hr : r = 0
  · simp [hr, hG]
  · simp [G, hr]

/-- Restoring an upward jump in the density at zero adds the jump times the vacuum
volume to (1.1). The formula includes infinite density energy and infinite recession. -/
theorem originalEnergy_eq_relaxed_add_vacuum {E F : ℝ → ℝ} {l J : ℝ} (hF : IsEnergyDensity F)
    (hJ : 0 ≤ J) (hEF : ∀ r : ℝ, 0 ≤ r → E r = F r + l + (if r = 0 then J else 0))
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) :
    originalEnergy E m μ =
      relaxedEnergy F hF m μ (energyNegative_ne_top_of_finite_reference hF m μ) +
        ((l * m.real univ + J * m.real {x | measureDensity μ m x = 0} : ℝ) : EReal) := by
  let G := fun r ↦ F r + l
  have hG : IsEnergyDensity (fun r ↦ G r - G 0) := by simpa [G, hF.map_zero] using hF
  have hpos (r : ℝ) (hr : 0 < r) : E r = G r := by
    simpa [G, hr.ne'] using hEF r hr.le
  have hr : originalRecession E = slopeInf F := by
    have h := (tendsto_originalSecant hG).congr' (f₂ := fun r : ℝ ↦
      (((E r - E 1) / (r - 1) : ℝ) : EReal)) (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [hpos r hr, hpos 1 zero_lt_one])
    simpa only [originalRecession, G, hF.map_zero, zero_add, add_sub_cancel_right] using h.limUnder_eq
  have hn : energyNegative E m μ ≠ ⊤ := by
    apply ne_top_of_le_ne_top (original_negative_finite hG m μ)
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [hEF _ (measureDensity_nonneg μ m x)]
    exact neg_le_neg (le_add_of_nonneg_right (ite_nonneg hJ le_rfl))
  let A := {x | measureDensity μ m x = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (measureDensity_measurable μ m) measurable_const
  let a := fun x : X ↦ l + A.indicator (fun _ ↦ J) x
  have ha : Integrable a m := (integrable_const l).add ((integrable_const J).indicator hA)
  have hva : (∫ x, a x ∂m) = l * m.real univ + J * m.real A := by
    rw [show (∫ x, a x ∂m) = _ from integral_add (integrable_const l) ((integrable_const J).indicator hA),
      integral_const, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul]
    ring
  have hs : (fun x ↦ E (measureDensity μ m x)) = (fun x ↦ F (measureDensity μ m x)) + a := by
    funext x
    rw [hEF _ (measureDensity_nonneg μ m x)]
    by_cases hx : measureDensity μ m x = 0 <;> simp [A, a, hx, add_assoc]
  have hsigned : signedDensity E m μ = signedDensity F m μ + ((∫ x, a x ∂m : ℝ) : EReal) := by
    by_cases hf : Integrable (fun x ↦ F (measureDensity μ m x)) m
    · have he : Integrable (fun x ↦ E (measureDensity μ m x)) m := hs ▸ hf.add ha
      rw [signedDensity_eq_of_integrable _ _ _ he, signedDensity_eq_of_integrable _ _ _ hf, hs]
      change ((∫ x, F (measureDensity μ m x) + a x ∂m : ℝ) : EReal) = _
      rw [integral_add hf ha, EReal.coe_add]
    · have he : ¬ Integrable (fun x ↦ E (measureDensity μ m x)) m := by
        intro hint
        rw [hs] at hint
        exact hf (by simpa only [add_sub_cancel_right] using hint.sub ha)
      have hmF := energyDensity_measurable hF μ m
      have hmE : Measurable (fun x ↦ E (measureDensity μ m x)) := by
        rw [hs]
        exact hmF.add (measurable_const.add (measurable_const.indicator hA))
      rw [signedDensity_eq_top_of_not_integrable _ _ _ hmE hn he,
        signedDensity_eq_top_of_not_integrable _ _ _ hmF (energyNegative_ne_top_of_finite_reference hF m μ) hf,
        EReal.top_add_coe]
  change signedDensity E m μ + originalRecession E * (singularMass m μ : EReal) =
    (signedDensity F m μ + slopeInf F * (singularMass m μ : EReal)) + _
  rw [hsigned, hr, hva, add_right_comm]

/-- For every finite convex density, the same continuous representative and jump
work for all finite measures on every finite reference measure space. -/
theorem exists_relaxedEnergy_vacuum_decomposition {E : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) E) :
    ∃ (l : ℝ) (F : ℝ → ℝ) (hF : IsEnergyDensity F), Tendsto E (𝓝[>] 0) (𝓝 l) ∧ l ≤ E 0 ∧
      ∀ {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X),
        originalEnergy E m μ =
          relaxedEnergy F hF m μ (energyNegative_ne_top_of_finite_reference hF m μ) +
            ((l * m.real univ + (E 0 - l) * m.real {x | measureDensity μ m x = 0} : ℝ) : EReal) := by
  obtain ⟨l, F, ht, hle, hF, hEF⟩ := exists_normalized_density_and_jump hc
  refine ⟨l, F, hF, ht, hle, ?_⟩
  intro X _ m _ μ
  exact originalEnergy_eq_relaxed_add_vacuum hF (sub_nonneg.mpr hle) (fun r _ ↦ hEF r) m μ

/-- For the density equal to one at zero and zero elsewhere, (1.1) measures exactly
the reference volume of the vacuum, including when the input has a singular part. -/
theorem originalEnergy_vacuum_indicator {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) :
    originalEnergy (fun r ↦ if r = 0 then 1 else 0) m μ =
      (m.real {x | measureDensity μ m x = 0} : EReal) := by
  have hzero : IsEnergyDensity (fun _ : ℝ ↦ 0) :=
    ⟨convexOn_const _ (convex_Ici _), rfl, continuousWithinAt_const⟩
  have hz := normalized_relaxedEnergy_eq (E := fun _ : ℝ ↦ 0) (by simpa using hzero) m μ
  rw [originalEnergy_const] at hz
  have h := originalEnergy_eq_relaxed_add_vacuum (E := fun r ↦ if r = 0 then 1 else 0)
    (l := 0) hzero (J := 1) zero_le_one (by intros; simp) m μ
  simpa [show relaxedEnergy (fun _ : ℝ ↦ 0) hzero m μ
    (energyNegative_ne_top_of_finite_reference hzero m μ) = 0 by simpa using hz] using h

/-- The limiting contradiction in §131.2(1). Two sequences approach the same finite-energy
background with convergent regular energies. If every metric midpoint has uniformly more
vacuum than the endpoint average, weak convexity of the full energy rules out a positive jump. -/
theorem jump_eq_zero_of_midpoint_vacuum_gap {Y : Type*} [PseudoMetricSpace Y]
    {φ ψ : Y → EReal} {vac : Y → ℝ} {J lam δ e : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ)
    (hsplit : ∀ y, φ y = ψ y + ((J * vac y : ℝ) : EReal))
    (hw : WeaklyGeodesicallyConvex φ lam) {w : Y} (hlsc : LowerSemicontinuousAt ψ w)
    (hbase : ψ w = (e : EReal)) {x y : ℕ → Y} (hx : Tendsto x atTop (𝓝 w))
    (hy : Tendsto y atTop (𝓝 w)) {f g : ℕ → ℝ} (hf : ∀ n, ψ (x n) = (f n : EReal))
    (hg : ∀ n, ψ (y n) = (g n : EReal)) (htf : Tendsto f atTop (𝓝 e))
    (htg : Tendsto g atTop (𝓝 e))
    (hgap : ∀ n z, dist (x n) z = dist (x n) (y n) / 2 →
      dist z (y n) = dist (x n) (y n) / 2 → δ + (vac (x n) + vac (y n)) / 2 ≤ vac z) :
    J = 0 := by
  by_contra hJ'
  have hb : 0 < J * δ / 2 := half_pos (mul_pos (lt_of_le_of_ne hJ (Ne.symm hJ')) hδ)
  have hvalx (n : ℕ) : φ (x n) = ((f n + J * vac (x n) : ℝ) : EReal) := by
    rw [hsplit, hf, EReal.coe_add]
  have hvaly (n : ℕ) : φ (y n) = ((g n + J * vac (y n) : ℝ) : EReal) := by
    rw [hsplit, hg, EReal.coe_add]
  have hdomx (n : ℕ) : x n ∈ dom φ := by change φ (x n) < ⊤; rw [hvalx]; exact EReal.coe_lt_top _
  have hdomy (n : ℕ) : y n ∈ dom φ := by change φ (y n) < ⊤; rw [hvaly]; exact EReal.coe_lt_top _
  choose γ hγ hconv using fun n ↦ hw (x n) (hdomx n) (y n) (hdomy n)
  let z := fun n ↦ γ n (1 / 2)
  have hh : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hleft (n : ℕ) : dist (x n) (z n) = dist (x n) (y n) / 2 := by
    simpa only [z, (hγ n).2.1, (hγ n).2.2, one_div, inv_mul_eq_div] using
      (hγ n).1.dist_zero_left hh
  have hright (n : ℕ) : dist (z n) (y n) = dist (x n) (y n) / 2 := by
    have h := (hγ n).1.dist_one_right hh
    rw [(hγ n).2.1, (hγ n).2.2] at h
    change dist (γ n (1 / 2)) (y n) = _
    linarith
  have hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) := by simpa using hx.dist hy
  have hz : Tendsto z atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (z n) (y n) w) ?_
    simpa only [hright, zero_div, zero_add] using (hdist.div_const 2).add
      (tendsto_iff_dist_tendsto_zero.mp hy)
  have hthreshold : ((e - J * δ / 2 : ℝ) : EReal) < ψ w := by
    rw [hbase]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hb)
  have hlow : ∀ᶠ n in atTop, ((e - J * δ / 2 : ℝ) : EReal) < ψ (z n) :=
    hz.eventually (hlsc _ hthreshold)
  have hlim : Tendsto (fun n ↦ (f n + g n) / 2 - lam / 8 * dist (x n) (y n) ^ 2) atTop (𝓝 e) := by
    convert ((htf.add htg).div_const 2).sub ((hdist.pow 2).const_mul (lam / 8)) using 1
    ring_nf
  obtain ⟨n, hn, hu⟩ := (hlow.and (hlim.eventually_lt_const (lt_add_of_pos_right e hb))).exists
  have hmid := (hconv n).endpointInequality ((hγ n).2.1 ▸ hdomx n) ((hγ n).2.2 ▸ hdomy n) _ hh
  rw [(hγ n).2.1, (hγ n).2.2, hvalx, hvaly, EReal.toReal_coe, EReal.toReal_coe] at hmid
  have hstrict := EReal.add_lt_add_right_coe hn (J * vac (z n))
  rw [← EReal.coe_add, ← hsplit] at hstrict
  have hreal := EReal.coe_lt_coe_iff.mp (hstrict.trans_le hmid)
  have hv := mul_le_mul_of_nonneg_left (hgap n (z n) (hleft n) (hright n)) hJ
  linarith only [hreal, hu, hv]

end LaM22Normalization
