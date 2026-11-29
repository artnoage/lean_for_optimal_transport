module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyDomination

/-! codex. Equal-mass transfers from higher to lower densities in Lemma 5.4. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The right derivative supports a convex density on the whole nonnegative half-line. -/
theorem Sec2.IsEnergyDensity.rightDeriv_supports {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {c : ℝ} (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    E c + derivWithin E (Ioi c) c * (r - c) ≤ E r := by
  have hci : c ∈ interior (Ici (0 : ℝ)) := by simpa using hc
  rcases lt_trichotomy r c with h | rfl | h
  · have hs := (hE.convexOn.slope_le_leftDeriv_of_mem_interior hr hci h).trans
      (hE.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hci)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hE.convexOn.rightDeriv_le_slope_of_mem_interior hci hr h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

private theorem exists_supporting_slope {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {c : ℝ} (hc : 0 < c) : ∃ e : ℝ, ∀ r ≥ 0, E c - e * c ≤ E r - e * r := by
  exact ⟨derivWithin E (Ioi c) c, fun r hr ↦ by linarith only [hE.rightDeriv_supports hc r hr]⟩

variable {X : Type*} [MeasurableSpace X]

/-- On a sigma-finite reference, the relaxed energy of an absolutely continuous
measure with integrable density energy is the corresponding real integral. -/
theorem relaxedEnergy_ac_eq_integral_of_guard {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F) (m : Measure X) [SigmaFinite m]
    (μ : HKMeasure X) (hn : energyNegative F m μ ≠ ⊤) (hac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hi : Integrable (fun x ↦ F (measureDensity μ m x)) m) :
    relaxedEnergy F hF m μ hn = ((∫ x, F (measureDensity μ m x) ∂m : ℝ) : EReal) := by
  have hp : energyPositive F m μ ≠ ⊤ :=
    ne_top_of_le_ne_top hi.hasFiniteIntegral.ne
      (lintegral_mono fun x ↦ Real.ofReal_le_enorm _)
  have hs : singularMass m μ = 0 := by
    simp [singularMass, Measure.singularPart_eq_zero_of_ac hac]
  rw [relaxedEnergy_of_singularMass_zero _ _ _ _ hn hs, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  rfl

/-- The relaxed energy of an absolutely continuous finite measure is its Bochner integral
when its density energy is integrable. -/
theorem relaxedEnergy_ac_eq_integral {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] (μ : HKMeasure X) (hμ : μ.toFiniteMeasure.toMeasure ≪ m)
    (hi : Integrable (fun x ↦ E (measureDensity μ m x)) m) :
    relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) =
      ((∫ x, E (measureDensity μ m x) ∂m : ℝ) : EReal) :=
  relaxedEnergy_ac_eq_integral_of_guard hE m μ _ hμ hi

/-- Adding a finite scalar multiple of a finite measure adds the same multiple of its
real Radon–Nikodym density almost everywhere. -/
theorem toReal_rnDeriv_add_smul (m σ τ : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure σ] [IsFiniteMeasure τ] (t : ℝ≥0) :
    ∀ᵐ x ∂m, ((σ + t • τ).rnDeriv m x).toReal =
      (σ.rnDeriv m x).toReal + (t : ℝ) * (τ.rnDeriv m x).toReal := by
  filter_upwards [Measure.rnDeriv_add σ (t • τ) m, Measure.rnDeriv_smul_left τ m t,
    Measure.rnDeriv_lt_top σ m, Measure.rnDeriv_lt_top (t • τ) m] with x hsum ht hσ hτ
  rw [hsum, Pi.add_apply, ENNReal.toReal_add hσ.ne hτ.ne, ht]
  simp [ENNReal.smul_def]

/-- A bound by a scaled restriction gives the same bound for its real density, with
the indicator of the restriction set. -/
theorem toReal_rnDeriv_le_smul_restrict (m σ τ : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure σ] [IsFiniteMeasure τ] (K : ℝ≥0)
    {s : Set X} (hs : MeasurableSet s) (hle : σ ≤ K • τ.restrict s) :
    ∀ᵐ x ∂m, (σ.rnDeriv m x).toReal ≤ (K : ℝ) * s.indicator (fun y ↦ (τ.rnDeriv m y).toReal) x := by
  have h := measureDensity_mono_ae m (ν := ⟨⟨σ, inferInstance⟩⟩)
    (μ := ⟨⟨K • τ.restrict s, inferInstance⟩⟩) hle
  filter_upwards [h, Measure.rnDeriv_smul_left (τ.restrict s) m K,
    Measure.rnDeriv_restrict τ m hs] with x hx hK hr
  change (σ.rnDeriv m x).toReal ≤ ((K • τ.restrict s).rnDeriv m x).toReal at hx
  rw [hK, Pi.smul_apply, hr] at hx
  by_cases hxs : x ∈ s <;> simpa [hxs, ENNReal.smul_def] using hx

/-- On a finite reference measure, moving every density towards the same level and preserving
total mass decreases every convex relaxed internal energy of absolutely continuous measures. -/
theorem relaxedEnergy_le_of_density_between {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν η : HKMeasure X}
    (hν : ν.toFiniteMeasure.toMeasure ≪ m) (hη : η.toFiniteMeasure.toMeasure ≪ m)
    (hmass : η.toFiniteMeasure.toMeasure univ = ν.toFiniteMeasure.toMeasure univ)
    {c : ℝ} (hc : 0 < c)
    (hband : ∀ᵐ x ∂m, measureDensity η m x ∈ uIcc (measureDensity ν m x) c) :
    relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
      relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) := by
  by_cases hp : energyPositive E m ν = ⊤
  · have hs : singularMass m ν = 0 := by
      simp [singularMass, Measure.singularPart_eq_zero_of_ac hν]
    rw [relaxedEnergy_of_singularMass_zero _ _ _ _ _ hs, hp, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal (energyNegative_ne_top_of_finite_reference hE m ν),
      EReal.top_sub_coe]
    exact le_top
  obtain ⟨e, he⟩ := exists_supporting_slope hE hc
  let G := fun z ↦ E z - e * z
  have hG : ConvexOn ℝ (Ici 0) G := by
    refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hE.convexOn.2 hx hy ha hb hab
    simp only [G, smul_eq_mul] at *
    linarith
  have hpoint : ∀ᵐ x ∂m, G (measureDensity η m x) ≤ G (measureDensity ν m x) := by
    filter_upwards [hband] with x hx
    have hconv := (hG.quasiconvexOn (G (measureDensity ν m x))).ordConnected
    exact (hconv.uIcc_subset ⟨measureDensity_nonneg ν m x, le_rfl⟩
      ⟨hc.le, he _ (measureDensity_nonneg ν m x)⟩ hx).2
  have hintDensity (θ : HKMeasure X) : Integrable (measureDensity θ m) m :=
    Measure.integrable_toReal_rnDeriv
  have hlinear (θ : HKMeasure X) : Integrable (fun x ↦ e * measureDensity θ m x) m :=
    (hintDensity θ).const_mul e
  have hlower (θ : HKMeasure X) : ∀ᵐ x ∂m, G c + e * measureDensity θ m x ≤
      E (measureDensity θ m x) := ae_of_all _ fun x ↦ by
    have := he _ (measureDensity_nonneg θ m x)
    dsimp [G]
    linarith
  have hνint : Integrable (fun x ↦ E (measureDensity ν m x)) m := by
    have hm := energyDensity_measurable hE ν m
    refine integrable_of_le_of_le hm.aestronglyMeasurable (hlower ν) ?_
      ((integrable_const _).add (hlinear ν))
      (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hp)
    exact ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal']
  have hupper : ∀ᵐ x ∂m, E (measureDensity η m x) ≤
      G (measureDensity ν m x) + e * measureDensity η m x := by
    filter_upwards [hpoint] with x hx
    dsimp only [G] at hx ⊢
    linarith
  have hGνint : Integrable (fun x ↦ G (measureDensity ν m x)) m := hνint.sub (hlinear ν)
  have hηint : Integrable (fun x ↦ E (measureDensity η m x)) m :=
    integrable_of_le_of_le (energyDensity_measurable hE η m).aestronglyMeasurable
      (hlower η) hupper ((integrable_const _).add (hlinear η)) (hGνint.add (hlinear η))
  have hi := integral_mono_ae (μ := m) (hηint.sub (hlinear η)) hGνint hpoint
  change (∫ x, E (measureDensity η m x) - e * measureDensity η m x ∂m) ≤
    ∫ x, E (measureDensity ν m x) - e * measureDensity ν m x ∂m at hi
  have hmass' : (∫ x, measureDensity η m x ∂m) = ∫ x, measureDensity ν m x ∂m := by
    simp only [measureDensity, Measure.integral_toReal_rnDeriv hη,
      Measure.integral_toReal_rnDeriv hν, measureReal_def, hmass]
  rw [integral_sub hηint (hlinear η), integral_sub hνint (hlinear ν), integral_const_mul,
    integral_const_mul, hmass'] at hi
  rw [relaxedEnergy_ac_eq_integral hE m η hη hηint,
    relaxedEnergy_ac_eq_integral hE m ν hν hνint, EReal.coe_le_coe_iff]
  exact (sub_le_sub_iff_right _).mp hi

/-- Balanced transfer at a specified fraction. The added measure has a bounded density on the
low band, and the removed measure is dominated by the original target on the high band. -/
theorem relaxedEnergy_le_of_density_band_transfer {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν η : HKMeasure X} (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] {a b c : ℝ} (K t : ℝ≥0)
    (hα : α ≤ K • m.restrict {x | measureDensity ν m x ≤ a})
    (hβ : β ≤ ν.toFiniteMeasure.toMeasure.restrict {x | b ≤ measureDensity ν m x})
    (hmass : α univ = β univ) (hc : 0 < c) (hac : a < c) (hcb : c < b)
    (ht : t ≤ 1) (hlow : a + (t : ℝ) * K ≤ c) (hhigh : c ≤ (1 - (t : ℝ)) * b)
    (hbalance : η.toFiniteMeasure.toMeasure + t • β = ν.toFiniteMeasure.toMeasure + t • α) :
    relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
      relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) := by
  have hαac : α ≪ m :=
    hα.absolutelyContinuous.trans (Measure.restrict_le_self.absolutelyContinuous.smul_left K)
  have hsum : η.toFiniteMeasure.toMeasure + t • β ≪ m := hbalance ▸ hν.add_left (hαac.smul_left t)
  have hη := (Measure.AbsolutelyContinuous.add_left_iff.mp hsum).1
  have hm := congrArg (fun γ : Measure X ↦ γ univ) hbalance
  simp only [Measure.add_apply, Measure.smul_apply, hmass] at hm
  apply relaxedEnergy_le_of_density_between hE m hν hη
    ((ENNReal.add_left_inj (measure_ne_top (t • β) univ)).mp hm) hc
  let A := {x | measureDensity ν m x ≤ a}
  let B := {x | b ≤ measureDensity ν m x}
  have hA : MeasurableSet A := measurableSet_le (measureDensity_measurable ν m) measurable_const
  have hB : MeasurableSet B := measurableSet_le measurable_const (measureDensity_measurable ν m)
  have hda := toReal_rnDeriv_le_smul_restrict m α m K hA hα
  have hdb := toReal_rnDeriv_le_smul_restrict m β ν.toFiniteMeasure.toMeasure 1 hB (by simpa using hβ)
  have hbal := toReal_rnDeriv_add_smul m η.toFiniteMeasure.toMeasure β t
  rw [hbalance] at hbal
  have hρ := toReal_rnDeriv_add_smul m ν.toFiniteMeasure.toMeasure α t
  filter_upwards [hda, hdb, Measure.rnDeriv_self m, hbal, hρ] with x hax hbx hself hx hy
  have hden : measureDensity η m x + (t : ℝ) * (β.rnDeriv m x).toReal =
      measureDensity ν m x + (t : ℝ) * (α.rnDeriv m x).toReal := hx.symm.trans hy
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  by_cases hxA : x ∈ A
  · have hxa : measureDensity ν m x ≤ a := hxA
    have hxB : x ∉ B := fun h ↦ (lt_irrefl b) ((show b ≤ measureDensity ν m x from h).trans_lt
      (hxa.trans_lt (hac.trans hcb)))
    have ha : (α.rnDeriv m x).toReal ≤ K := by simpa [hxA, hself] using hax
    have hb : (β.rnDeriv m x).toReal = 0 :=
      le_antisymm (by simpa [hxB] using hbx) ENNReal.toReal_nonneg
    rw [hb, mul_zero, add_zero] at hden
    rw [uIcc_of_le (hxa.trans hac.le), mem_Icc, hden]
    exact ⟨le_add_of_nonneg_right (mul_nonneg t.coe_nonneg ENNReal.toReal_nonneg),
      (add_le_add hxa (mul_le_mul_of_nonneg_left ha t.coe_nonneg)).trans hlow⟩
  · have ha : (α.rnDeriv m x).toReal = 0 :=
      le_antisymm (by simpa [hxA] using hax) ENNReal.toReal_nonneg
    rw [ha, mul_zero, add_zero] at hden
    by_cases hxB : x ∈ B
    · have hxb : b ≤ measureDensity ν m x := hxB
      have hb : (β.rnDeriv m x).toReal ≤ measureDensity ν m x := by
        simpa [hxB, measureDensity] using hbx
      rw [uIcc_of_ge (hcb.le.trans hxb), mem_Icc]
      have hbound := mul_le_mul_of_nonneg_left hb t.coe_nonneg
      have hscale := mul_le_mul_of_nonneg_left hxb (sub_nonneg.mpr ht')
      constructor
      · nlinarith only [hhigh, hscale, hbound, hden]
      · linarith only [hden, mul_nonneg t.coe_nonneg (ENNReal.toReal_nonneg
          (a := β.rnDeriv m x))]
    · have hb : (β.rnDeriv m x).toReal = 0 :=
        le_antisymm (by simpa [hxB] using hbx) ENNReal.toReal_nonneg
      rw [hb, mul_zero, add_zero] at hden
      rw [hden]
      exact left_mem_uIcc

/-- Two separated density bands admit a strictly positive transfer fraction below one. Any
competitor with the prescribed signed measure variation decreases the relaxed energy. -/
theorem exists_relaxedEnergy_le_of_density_band_transfer {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν : HKMeasure X} (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] {a b : ℝ} (K : ℝ≥0)
    (hα : α ≤ K • m.restrict {x | measureDensity ν m x ≤ a})
    (hβ : β ≤ ν.toFiniteMeasure.toMeasure.restrict {x | b ≤ measureDensity ν m x})
    (hmass : α univ = β univ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ t : ℝ≥0, 0 < t ∧ t < 1 ∧ ∀ η : HKMeasure X,
      η.toFiniteMeasure.toMeasure + t • β = ν.toFiniteMeasure.toMeasure + t • α →
      relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
        relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hb : 0 < b := ha.trans_lt hab
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hδ : 0 < min 1 (min ((c - a) / ((K : ℝ) + 1)) ((b - c) / b)) :=
    lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hac) hK) (div_pos (sub_pos.mpr hcb) hb))
  obtain ⟨t, ht, htδ⟩ := exists_between hδ
  obtain ⟨ht1, ht'⟩ := lt_min_iff.mp htδ
  obtain ⟨hl, hh⟩ := lt_min_iff.mp ht'
  have hlow := (lt_div_iff₀ hK).mp hl
  have hhigh := (lt_div_iff₀ hb).mp hh
  refine ⟨⟨t, ht.le⟩, ht, ht1, fun η hη ↦ ?_⟩
  exact relaxedEnergy_le_of_density_band_transfer hE m hν α β K ⟨t, ht.le⟩ hα hβ hmass
    (ha.trans_lt hac) hac hcb ht1.le (show a + t * (K : ℝ) ≤ c by linarith)
    (show c ≤ (1 - t) * b by linarith) hη

/-- A convex energy density has a supporting slope at every positive density. -/
theorem Sec2.IsEnergyDensity.exists_supporting_slope_at {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {c : ℝ} (hc : 0 < c) : ∃ e : ℝ, ∀ r ≥ 0, E c + e * (r - c) ≤ E r := by
  obtain ⟨e, he⟩ := exists_supporting_slope hE hc
  exact ⟨e, fun r hr ↦ by linarith only [he r hr]⟩

end EVIPaper
