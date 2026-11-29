module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.MS.Contraction

/-!
# From time increments to Lipschitz continuity and quadratic action

The real-variable estimates used in the regularity clause of Lemma `sub:restrict` apply to
curves with values in an arbitrary metric space.  The Fatou argument is on `(s,T]`, which
allows it to treat the initial time directly.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

variable {X : Type*} [MetricSpace X]

private theorem continuousOn_dist_add {u : ℝ → X} (hu : ContinuousOn u (Ici 0))
    {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ContinuousOn (fun s ↦ dist (u (s + d)) (u s)) (Icc a b) :=
  EVIPaper.Sec2.continuousOn_dist (hu.comp (continuous_id.add continuous_const).continuousOn
    (fun s (hs : s ∈ Icc a b) ↦ add_nonneg (ha.trans hs.1) hd))
    (hu.mono (fun _ hs ↦ ha.trans hs.1))

/-- A uniform Lipschitz bound on forward steps of length at most `δ` holds on the full
interval, by subdividing the segment between the two times. -/
private theorem lipschitzOnWith_of_short_steps {u : ℝ → X} {a b L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (hstep : ∀ t ∈ Icc a b, ∀ d : ℝ, 0 < d → d ≤ δ → dist (u t) (u (t + d)) ≤ L * d) :
    LipschitzOnWith L.toNNReal u (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ hL]
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
  obtain rfl | hxy := hxy.eq_or_lt
  · simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (y - x) / δ < n := exists_nat_gt _
  have hnpos : (0 : ℝ) < n := (div_nonneg (sub_nonneg.mpr hxy.le) hδ.le).trans_lt hn
  let d : ℝ := (y - x) / n
  have hd : 0 < d := div_pos (sub_pos.mpr hxy) hnpos
  have hnd : (n : ℝ) * d = y - x := by dsimp [d]; field_simp
  have hdδ : d ≤ δ := by
    apply (div_le_iff₀ hnpos).2
    linarith [(div_lt_iff₀ hδ).1 hn]
  have hsum := dist_le_range_sum_of_dist_le (f := fun i : ℕ ↦ u (x + i * d)) n
    (d := fun _ ↦ L * d) (by
      intro i hi
      have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.le
      have ht : x + i * d ∈ Icc a b := by
        constructor
        · exact hx.1.trans (le_add_of_nonneg_right (by positivity))
        · have := mul_le_mul_of_nonneg_right hin hd.le
          linarith [hy.2]
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hstep _ ht d hd hdδ)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub]
  simpa [hnd, mul_left_comm (n : ℝ) L] using hsum

/-- The positive-time Lipschitz bound used for Lemma `sub:restrict`, written with the square
of the contraction factor. Its parameter `k` is the nonnegative part of minus the EVI constant. (codex) -/
noncomputable def sublevelLipschitzBound (E : ℝ → ℝ) (k a b : ℝ) : ℝ :=
  Real.sqrt ((2 / a) * Real.exp (k * (b - a / 2)) ^ 2 *
    ((1 + k * (a / 2) * Real.exp (k * (a / 2)) / 3) * (E (a / 2) - E (3 * a / 2))))

/-- Average the comparison inequality for time translates over `[a/2,a]`, then use the
quadratic increment estimate on this same interval. -/
theorem lipschitzOnWith_of_integral_increment {u : ℝ → X} {E : ℝ → ℝ} {k a b : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (hu : ContinuousOn u (Ici 0)) (hE : AntitoneOn E (Ici 0))
    (hcomp : ∀ {s t d : ℝ}, 0 ≤ s → s ≤ t → 0 < d →
      dist (u (t + d)) (u t) ≤ Real.exp (k * (t - s)) * dist (u (s + d)) (u s))
    (hinc : ∀ d : ℝ, 0 < d →
      (∫ s in (a / 2)..a, dist (u (s + d)) (u s) ^ 2) / d ^ 2 ≤
        (1 + k * d * Real.exp (k * d) / 3) * (E (a / 2) - E (a + d))) :
    LipschitzOnWith (sublevelLipschitzBound E k a b).toNNReal u (Icc a b) := by
  let M := Real.exp (k * (b - a / 2))
  let B := (1 + k * (a / 2) * Real.exp (k * (a / 2)) / 3) * (E (a / 2) - E (3 * a / 2))
  have hA : 0 < a / 2 := by positivity
  have hAa : a / 2 ≤ a := by linarith
  have hdiff : 0 ≤ E (a / 2) - E (3 * a / 2) :=
    sub_nonneg.mpr (hE hA.le (show 0 ≤ 3 * a / 2 by positivity) (by linarith))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply lipschitzOnWith_of_short_steps (Real.sqrt_nonneg _) hA
  intro t ht d hd hdA
  have hcont : ContinuousOn (fun s : ℝ ↦ dist (u (s + d)) (u s) ^ 2) (Icc (a / 2) a) :=
    (continuousOn_dist_add hu hA.le hd.le).pow 2
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hAa
  have hpoint (s : ℝ) (hs : s ∈ Icc (a / 2) a) :
      dist (u (t + d)) (u t) ^ 2 ≤ M ^ 2 * dist (u (s + d)) (u s) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ dist_nonneg _ 2
    apply (hcomp (hA.le.trans hs.1) (hs.2.trans ht.1) hd).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hs.1) hk)
  have hav := intervalIntegral.integral_mono_on hAa intervalIntegrable_const
    (hint.const_mul (M ^ 2)) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hav
  have hkd : k * d ≤ k * (a / 2) := mul_le_mul_of_nonneg_left hdA hk
  have hfactor : 1 + k * d * Real.exp (k * d) / 3 ≤
      1 + k * (a / 2) * Real.exp (k * (a / 2)) / 3 := by
    gcongr
  have hdrop : E (a / 2) - E (a + d) ≤ E (a / 2) - E (3 * a / 2) := by
    apply sub_le_sub_left
    exact hE (show 0 ≤ a + d by positivity) (show 0 ≤ 3 * a / 2 by positivity) (by linarith)
  have hinc' : (∫ s in (a / 2)..a, dist (u (s + d)) (u s) ^ 2) ≤ B * d ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hd)).1
    exact (hinc d hd).trans (mul_le_mul hfactor hdrop
      (sub_nonneg.mpr (hE hA.le (show 0 ≤ a + d by positivity) (by linarith))) (by positivity))
  have hdist : dist (u (t + d)) (u t) ^ 2 ≤ ((2 / a) * M ^ 2 * B) * d ^ 2 := by
    calc
      _ ≤ (M ^ 2 * (B * d ^ 2)) / (a / 2) := by
        apply (le_div_iff₀ hA).2
        calc
          _ = (a - a / 2) * dist (u (t + d)) (u t) ^ 2 := by ring
          _ ≤ _ := hav.trans (mul_le_mul_of_nonneg_left hinc' (sq_nonneg M))
      _ = _ := by field_simp
  rw [dist_comm]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd.le)).1
  change _ ≤ (Real.sqrt ((2 / a) * M ^ 2 * B) * d) ^ 2
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

/-- Fatou's lemma gives both integrability and the bound for a nonnegative limit when the
integrals of its approximants have a convergent upper bound. -/
private theorem integrable_and_integral_le_of_fatou {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} {R : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hf₀ : ∀ n x, 0 ≤ f n x)
    (hg : AEStronglyMeasurable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hR : Tendsto R atTop (𝓝 c)) (hc : 0 ≤ c) (hbound : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ R n) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have hfat := lintegral_liminf_le' (μ := μ) (f := fun n x ↦ ENNReal.ofReal (f n x))
    (u := atTop) (fun n ↦ (hf n).aemeasurable.ennreal_ofReal)
  have hlin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal c := by
    calc
      _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ _ := hfat
      _ ≤ ENNReal.ofReal c := by
        rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hR).liminf_eq]
        exact Filter.liminf_le_liminf (hbound.mono fun n hn ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (.of_forall (hf₀ n))]
          exact ENNReal.ofReal_le_ofReal hn)
  have hgi := (lintegral_ofReal_ne_top_iff_integrable hg (.of_forall hg₀)).1
    (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall hg₀),
    ENNReal.ofReal_le_ofReal_iff hc] at hlin
  exact ⟨hgi, hlin⟩

/-- The quadratic time-increment estimate implies the action bound on `(s,T]`.  At `s = 0`
all points of this integration interval are still positive, so the same Fatou argument works. -/
theorem action_of_integral_increment {u : ℝ → X} {E g : ℝ → ℝ} {k s T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hu : ContinuousOn u (Ici 0))
    (hg : Measurable g) (hdrop : 0 ≤ E s - E T) (hE : ContinuousWithinAt E (Ioi T) T)
    (hconv : ∀ᵐ r ∂volume, 0 < r → Tendsto
      (fun n : ℕ ↦ (n : ℝ) * dist (u (r + 1 / (n : ℝ))) (u r)) atTop (𝓝 (g r)))
    (hinc : ∀ d : ℝ, 0 < d →
      (∫ r in s..T, dist (u (r + d)) (u r) ^ 2) / d ^ 2 ≤
        (1 + k * d * Real.exp (k * d) / 3) * (E s - E (T + d))) :
    MemLp g 2 (volume.restrict (Ioc s T)) ∧ ∫ r in s..T, g r ^ 2 ≤ E s - E T := by
  let d (n : ℕ) : ℝ := 1 / n
  let q (n : ℕ) (r : ℝ) := ((n : ℝ) * dist (u (r + d n)) (u r)) ^ 2
  let R (n : ℕ) := (1 + k * d n * Real.exp (k * d n) / 3) * (E s - E (T + d n))
  have hd₀ (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have hdpos : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hshift : Tendsto (fun n ↦ T + d n) atTop (𝓝[>] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [add_zero] using tendsto_const_nhds.add hdlim,
      hdpos.mono (fun n hn ↦ lt_add_of_pos_right T hn)⟩
  have hR : Tendsto R atTop (𝓝 (E s - E T)) := by
    have hfac : Tendsto (fun z : ℝ ↦ 1 + k * z * Real.exp (k * z) / 3) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous (fun z : ℝ ↦ 1 + k * z * Real.exp (k * z) / 3) by
        fun_prop).tendsto 0
    simpa only [R, Function.comp_apply, one_mul] using
      (hfac.comp hdlim).mul (tendsto_const_nhds.sub (hE.tendsto.comp hshift))
  have hqi (n : ℕ) : IntegrableOn (q n) (Ioc s T) := by
    have hh : ContinuousOn (q n) (Icc s T) :=
      (continuousOn_const.mul (continuousOn_dist_add hu hs (hd₀ n))).pow 2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).1 (hh.intervalIntegrable_of_Icc hsT)
  have hqbound : ∀ᶠ n in atTop, ∫ r in Ioc s T, q n r ≤ R n := by
    filter_upwards [hdpos] with n hn
    rw [← intervalIntegral.integral_of_le hsT]
    have heq : (∫ r in s..T, q n r) = (∫ r in s..T, dist (u (r + d n)) (u r) ^ 2) / d n ^ 2 := by
      simp only [q, mul_pow, intervalIntegral.integral_const_mul, d, one_div, inv_pow,
        div_inv_eq_mul, mul_comm]
    exact heq.le.trans (hinc _ hn)
  have hqconv : ∀ᵐ r ∂volume.restrict (Ioc s T), Tendsto (fun n ↦ q n r) atTop (𝓝 (g r ^ 2)) := by
    filter_upwards [ae_restrict_of_ae hconv, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with r hr hr'
    exact (hr (hs.trans_lt hr'.1)).pow 2
  have hfat := integrable_and_integral_le_of_fatou hqi (fun n r ↦ sq_nonneg _)
    (hg.pow_const 2).aestronglyMeasurable (fun r ↦ sq_nonneg _) hqconv hR hdrop hqbound
  rw [intervalIntegral.integral_of_le hsT]
  exact ⟨(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hfat.1, hfat.2⟩

/-- A positive-time upper gradient that is integrable at zero controls distances from the
initial point of a right-continuous curve. -/
theorem dist_zero_le_integral_of_pos {u : ℝ → X} {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hu : Tendsto u (𝓝[>] 0) (𝓝 (u 0)))
    (hg : IntervalIntegrable g volume 0 T) (hg₀ : ∀ r, 0 ≤ g r)
    (hpos : ∀ r : ℝ, 0 < r → r ≤ T → dist (u r) (u T) ≤ ∫ z in r..T, g z) :
    dist (u 0) (u T) ≤ ∫ z in (0 : ℝ)..T, g z := by
  obtain rfl | hT := hT.eq_or_lt
  · simp
  apply le_of_tendsto (hu.dist (tendsto_const_nhds (x := u T)))
  filter_upwards [Ioo_mem_nhdsGT hT] with r hr
  exact (hpos r hr.1 hr.2.le).trans
    (intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl (.of_forall hg₀) hg)

/-- An integrable upper gradient on a closed interval implies absolute continuity in the
finite-family definition of Mathlib. Its primitive bounds each distance on the interval. -/
theorem absolutelyContinuousOnInterval_of_integral_bound {u : ℝ → X} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hupper : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (u x) (u y) ≤ ∫ r in x..y, g r) :
    AbsolutelyContinuousOnInterval u a b := by
  let F (t : ℝ) := ∫ r in a..t, g r
  have hF : AbsolutelyContinuousOnInterval F a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdist (x : ℝ) (hx : x ∈ uIcc a b) (y : ℝ) (hy : y ∈ uIcc a b) :
      dist (u x) (u y) ≤ dist (F x) (F y) := by
    wlog hxy : x ≤ y generalizing x y
    · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
    change _ ≤ dist (∫ r in a..x, g r) (∫ r in a..y, g r)
    rw [Real.dist_eq, abs_sub_comm, intervalIntegral.integral_interval_sub_left
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))]
    rw [uIcc_of_le hab] at hx hy
    exact (hupper x hx y hy hxy).trans (le_abs_self _)
  apply (absolutelyContinuousOnInterval_iff u a b).2
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := (absolutelyContinuousOnInterval_iff F a b).1 hF ε hε
  refine ⟨δ, hδ, fun S hS hSδ ↦ (Finset.sum_le_sum fun i hi ↦ ?_).trans_lt (hFδ S hS hSδ)⟩
  exact hdist _ (hS.1 i hi).1 _ (hS.1 i hi).2

end EVIPaper.Sec8
