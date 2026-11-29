module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.DiniToIntegral

/-! codex. Positive-time continuity in Proposition 2.15 follows from the integrated EVI
and local integrability. The starting time used as the observer may avoid a null set. -/

@[expose] public section

namespace EVIPaper.Sec2

open Filter MeasureTheory Set Topology

/-- A small integral on an interval gives a point of controlled size outside a null set. -/
private theorem exists_start_of_small_integral {p : ℝ → ℝ} {good : ℝ → Prop} {a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hgood : ∀ᵐ s : ℝ, 0 < s → good s)
    (hp : IntervalIntegrable p volume a b) (hsmall : (∫ r in a..b, p r) < η) :
    ∃ s ∈ Icc a b, good s ∧ (b - a) * p s ≤ η := by
  by_contra! h
  have hcomp : (fun _ : ℝ ↦ η / (b - a)) ≤ᵐ[volume.restrict (Icc a b)] p := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hgood] with s hs
    intro hsab
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    simpa only [mul_comm] using (h s hsab (hs (ha.trans_le hsab.1))).le
  have hint := intervalIntegral.integral_mono_ae_restrict hab.le intervalIntegrable_const hp hcomp
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (b - a) * (η / (b - a)) = η by field_simp [sub_ne_zero.mpr hab.ne']] at hint
  exact hsmall.not_ge hint

/-- The integral of a locally integrable function on a window shrinking to an interior time
can be made arbitrarily small. -/
private theorem exists_small_window {p : ℝ → ℝ}
    (hint : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntervalIntegrable p volume a b)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ h > 0, 0 < t - 2 * h ∧ (∫ r in (t - 2 * h)..(t + h), p r) < η := by
  have hab : t / 2 ≤ t + 1 := by linarith
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (hint (half_pos ht) hab) (a := t) (by rw [uIcc_of_le hab]; constructor <;> linarith)
  rw [uIcc_of_le hab] at hcont
  have hat := hcont.continuousAt (x := t) (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hat (η / 2) (half_pos hη)
  let h := min (δ / 4) (t / 4)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hδ' : h ≤ δ / 4 := min_le_left _ _
  have ht' : h ≤ t / 4 := min_le_right _ _
  have hlo : 0 < t - 2 * h := by linarith
  refine ⟨h, hh, hlo, ?_⟩
  have near (x : ℝ) (hx : |x - t| < δ) : |∫ r in t..x, p r| < η / 2 := by
    simpa only [Real.dist_eq, intervalIntegral.integral_same, sub_zero] using
      hnear (x := x) (by rwa [Real.dist_eq])
  have hr := near (t + h) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hl := near (t - 2 * h) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [← intervalIntegral.integral_interval_sub_left
    (hint ht (by linarith : t ≤ t + h)) (hint hlo (by linarith : t - 2 * h ≤ t)).symm]
  linarith [(abs_lt.mp hr).2, (abs_lt.mp hl).1]

/-- A uniform bound relative to one well-chosen earlier time controls the oscillation
on a whole neighborhood of each positive time. -/
private theorem continuousOn_of_integral_increment {X : Type*} [PseudoMetricSpace X]
    {u : ℝ → X} {p : ℝ → ℝ} {good : ℝ → Prop} (hp : ∀ r, 0 ≤ p r)
    (hint : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntervalIntegrable p volume a b)
    (hgood : ∀ᵐ s : ℝ, 0 < s → good s)
    (hinc : ∀ {s r : ℝ}, 0 < s → s < r → good s →
      dist (u r) (u s) ^ 2 / 2 ≤ (r - s) * p s + ∫ x in s..r, p x) :
    ContinuousOn u (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  apply ContinuousAt.continuousWithinAt
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let η := ε ^ 2 / 64
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h, hh, hpos, hsmall⟩ := exists_small_window hint ht hη
  have hab : t - 2 * h < t - h := by linarith
  have hwhole := hint hpos (by linarith : t - 2 * h ≤ t + h)
  have hmono {a b : ℝ} (ha : t - 2 * h ≤ a) (hab' : a ≤ b) (hb : b ≤ t + h) :=
    intervalIntegral.integral_mono_interval ha hab' hb (.of_forall hp) hwhole
  obtain ⟨s, hs, hgs, hps⟩ := exists_start_of_small_integral hpos hab hgood
    (hint hpos hab.le) ((hmono le_rfl hab.le (by linarith)).trans_lt hsmall)
  rcases hs with ⟨hs₁, hs₂⟩
  have hps' : h * p s ≤ η := by
    convert hps using 1
    ring
  have close (r : ℝ) (hr₁ : t - h < r) (hr₂ : r < t + h) : dist (u r) (u s) < ε / 2 := by
    have hsr := hs₂.trans_lt hr₁
    have hstep := hinc (hpos.trans_le hs₁) hsr hgs
    have hcoef := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ 3 * h) (hp s)
    have harea := (hmono hs₁ hsr.le hr₂.le).trans_lt hsmall
    apply (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp
    dsimp [η] at hps' harea
    nlinarith only [hps', hstep, hcoef, harea, sq_nonneg ε]
  refine ⟨h, hh, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hx
  have hx' := close x (by linarith [hx.1]) (by linarith [hx.2])
  have ht' := close t (by linarith) (by linarith)
  linarith [dist_triangle_right (u x) (u t) (u s)]

/-- **Proposition 2.15, continuity from (2.25).** For a proper energy with values in
(-∞, +∞], local integrability of the energy means a.e. finiteness together with local
integrability of its real value. The inequality is tested against every finite-energy
observer. Neither continuity of the trajectory nor a bound on the energy is assumed. -/
theorem continuousOn_of_integrated_evi {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {u : ℝ → X} (hne : (dom φ).Nonempty)
    (hfinite : ∀ᵐ r : ℝ, 0 < r → u r ∈ dom φ)
    (henergy : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun r ↦ (φ (u r)).toReal) volume a b)
    (hdist : ∀ w ∈ dom φ, ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun r ↦ dist (u r) w ^ 2) volume a b)
    (hevi : ∀ w ∈ dom φ, ∀ {a b : ℝ}, 0 < a → a < b → EVIInequality φ lam u w a b) :
    ContinuousOn u (Ioi 0) := by
  obtain ⟨w, hw⟩ := hne
  let p (r : ℝ) := |(φ (u r)).toReal| + |lam| * dist (u r) w ^ 2
  have hp (r : ℝ) : 0 ≤ p r := by dsimp [p]; positivity
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable p volume a b :=
    (henergy ha hab).abs.add ((hdist w hw ha hab).const_mul _)
  apply continuousOn_of_integral_increment hp (fun ha hab ↦ hint ha hab) hfinite
  intro s t hs hst hsdom
  have raw := hevi (u s) hsdom hs hst
  unfold EVIInequality at raw
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at raw
  have point (r : ℝ) :
      -((φ (u r)).toReal + lam / 2 * dist (u r) (u s) ^ 2) ≤
        p r + |lam| * dist (u s) w ^ 2 := by
    have hsq := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr
      (dist_triangle_right (u r) (u s) w)
    have hbound : dist (u r) (u s) ^ 2 ≤ 2 * (dist (u r) w ^ 2 + dist (u s) w ^ 2) := by
      nlinarith only [hsq, sq_nonneg (dist (u r) w - dist (u s) w)]
    have h₁ := mul_le_mul_of_nonneg_left hbound (abs_nonneg lam)
    have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le lam) (sq_nonneg (dist (u r) (u s)))
    dsimp [p]
    nlinarith only [h₁, h₂, neg_abs_le (φ (u r)).toReal]
  have hi := (henergy hs hst.le).add ((hdist (u s) hsdom hs hst.le).const_mul (lam / 2))
  have hc := intervalIntegral.integral_mono_on hst.le hi.neg
    ((hint hs hst.le).add (intervalIntegrable_const (c := |lam| * dist (u s) w ^ 2)))
    (fun r _ ↦ point r)
  simp only [Pi.neg_apply] at hc
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hint hs hst.le)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hc
  have hsenergy := mul_le_mul_of_nonneg_left (le_abs_self (φ (u s)).toReal) (sub_nonneg.mpr hst.le)
  dsimp only [p]
  linarith

/-- The attained minimum of the energy on a compact interval is an admissible observer
as soon as one value there is finite. The EVI and homogeneous Gronwall inequality then
force zero distance to that minimizer for the rest of the interval. -/
private theorem mem_dom_of_integrated_evi {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {u : ℝ → X} (hφ : IsProperLSC φ)
    (hu : ContinuousOn u (Ioi 0)) (hfinite : ∀ᵐ r : ℝ, 0 < r → u r ∈ dom φ)
    (henergy : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun r ↦ (φ (u r)).toReal) volume a b)
    (hevi : ∀ w ∈ dom φ, ∀ {a b : ℝ}, 0 < a → a < b → EVIInequality φ lam u w a b)
    {t : ℝ} (ht : 0 < t) : u t ∈ dom φ := by
  obtain ⟨s, hs, hsfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (s := Ioo 0 t)
    (by simp [Real.volume_Ioo, ht]) (ae_restrict_of_ae hfinite)
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun _ hr ↦ hs.1.trans_le hr.1
  have hlsc : LowerSemicontinuousOn (φ ∘ u) (Icc s t) :=
    (hφ.lsc.lowerSemicontinuousOn univ).comp (hu.mono hsub) (mapsTo_univ _ _)
  obtain ⟨m, hm, hmin⟩ :=
    hlsc.exists_isMinOn (nonempty_Icc.mpr hs.2.le) isCompact_Icc
  have hmf : u m ∈ dom φ :=
    (isMinOn_iff.mp hmin s (left_mem_Icc.mpr hs.2.le)).trans_lt (hsfin hs.1)
  let G (r : ℝ) := dist (u r) (u m) ^ 2
  have hG : ContinuousOn G (Icc m t) :=
    (continuousOn_dist (hu.mono (fun _ hr ↦ (hs.1.trans_le hm.1).trans_le hr.1))
      continuousOn_const).pow 2
  have zero := le_exp_mul_of_integral_le (c := lam) hm.2 hG (by
    intro a b ha hab hb
    have ha₀ := (hs.1.trans_le hm.1).trans_le ha
    have habint : IntervalIntegrable G volume a b :=
      (hG.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab.le
    have hlo : (fun _ : ℝ ↦ (φ (u m)).toReal) ≤ᵐ[volume.restrict (Icc a b)]
        (fun r ↦ (φ (u r)).toReal) := by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hfinite] with r hr
      intro hrab
      apply EReal.coe_le_coe_iff.mp
      rw [coe_toReal_of_mem_dom hφ.neverBot hmf,
        coe_toReal_of_mem_dom hφ.neverBot (hr (ha₀.trans_le hrab.1))]
      exact isMinOn_iff.mp hmin r ⟨hm.1.trans (ha.trans hrab.1), hrab.2.trans hb⟩
    have low := intervalIntegral.integral_mono_ae_restrict hab.le intervalIntegrable_const
      (henergy ha₀ hab.le) hlo
    rw [intervalIntegral.integral_const, smul_eq_mul] at low
    have raw := hevi (u m) hmf ha₀ hab
    change 1 / 2 * G b - 1 / 2 * G a +
      (∫ r in a..b, (φ (u r)).toReal + lam / 2 * G r) ≤ (b - a) * (φ (u m)).toReal at raw
    rw [intervalIntegral.integral_add (henergy ha₀ hab.le) (habint.const_mul _),
      intervalIntegral.integral_const_mul] at raw
    linarith)
  have hz : dist (u t) (u m) = 0 := by
    dsimp [G] at zero
    simp only [dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at zero
    nlinarith only [zero, dist_nonneg (x := u t) (y := u m)]
  have hle : φ (u t) ≤ φ (u m) := by
    by_contra! h
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp (hφ.lsc (u t) _ h)
    have hball : u m ∈ Metric.ball (u t) δ := by rwa [Metric.mem_ball, dist_comm, hz]
    have himpossible : φ (u m) < φ (u m) := hnear hball
    exact (lt_irrefl _) himpossible
  exact hle.trans_lt hmf

/-- **Proposition 2.15 (prelim:EVIprop).** A positive-time Dini EVI solution is exactly
a curve with locally integrable energy and squared distances that satisfies (2.25).
The integral side only requires finite energy almost everywhere. -/
theorem prelim_EVIprop_iff_integrated_evi {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {u : ℝ → X} (hφ : IsProperLSC φ) :
    IsEVISolutionDini φ lam u ↔
      (∀ᵐ r : ℝ, 0 < r → u r ∈ dom φ) ∧
      (∀ {a b : ℝ}, 0 < a → a ≤ b →
        IntervalIntegrable (fun r ↦ (φ (u r)).toReal) volume a b) ∧
      (∀ w ∈ dom φ, ∀ {a b : ℝ}, 0 < a → a ≤ b →
        IntervalIntegrable (fun r ↦ dist (u r) w ^ 2) volume a b) ∧
      ∀ w ∈ dom φ, ∀ {a b : ℝ}, 0 < a → a < b → EVIInequality φ lam u w a b := by
  constructor
  · intro hd
    have hi := hd.isEVISolution hφ.neverBot hφ.lsc
    refine ⟨.of_forall hd.mem_dom, fun ha hab ↦ hi.intervalIntegrable _ _ ha hab, ?_,
      fun w hw _ _ ha hab ↦ hi.evi w hw _ _ ha hab⟩
    intro w _ a b ha hab
    have hc := hd.continuousOn.mono (show Icc a b ⊆ Ioi (0 : ℝ) from
      fun _ hr ↦ ha.trans_le hr.1)
    exact ((continuousOn_dist hc continuousOn_const).pow 2).intervalIntegrable_of_Icc hab
  · rintro ⟨hfinite, henergy, hdist, hevi⟩
    have hc := continuousOn_of_integrated_evi hφ.dom_nonempty hfinite henergy hdist hevi
    have hi : IsEVISolution φ lam u :=
      ⟨fun _ ht ↦ mem_dom_of_integrated_evi hφ hc hfinite henergy hevi ht, hc,
        fun _ _ ha hab ↦ henergy ha hab, fun w hw _ _ ha hab ↦ hevi w hw ha hab, Subset.rfl⟩
    exact hi.isEVISolutionDini hφ.neverBot hφ.lsc

end EVIPaper.Sec2
