module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Sec4.EndpointSlopes
public import EVIPaper.Sec4.NegativePowers
public import EVIPaper.Sec4.PositivePowers
public import EVIPaper.Sec4.ShiftedPowerCriterion

/-! codex. The profile identities of Remark 4.4 and the square-root and power
profiles of Example 4.5(a). The shifted-power proofs of Example 4.5(c) are by antigravity. -/

@[expose] public section

namespace EVIPaper.Sec4

open Filter Set Sec2
open scoped Topology

variable {E E₁ E₂ : ℝ → ℝ}

/-- The profile expression for convexity is four times the density's second derivative
at the squared radius, multiplied by the cube of the radius. -/
theorem ex_rem_d2_convexity_identity (E E₁ E₂ : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    s ^ 2 * G2of2 E E₁ E₂ s + s * G1of2 E E₁ s - Gof2 E s = 4 * s ^ 3 * E₂ (s ^ 2) := by
  unfold G2of2 G1of2 Gof2
  field_simp [hs.ne']
  ring

/-- Remark 4.4(a). Continuity at the boundary extends the profile convexity test
to the closed half-line. -/
theorem ex_rem_d2_convex_iff (hC : ContinuousOn E (Ici 0))
    (h₁ : ∀ c, 0 < c → HasDerivAt E (E₁ c) c) (h₂ : ∀ c, 0 < c → HasDerivAt E₁ (E₂ c) c) :
    ConvexOn ℝ (Ici 0) E ↔
      ∀ s, 0 < s → 0 ≤ s ^ 2 * G2of2 E E₁ E₂ s + s * G1of2 E E₁ s - Gof2 E s := by
  constructor
  · intro hc s hs
    rw [ex_rem_d2_convexity_identity E E₁ E₂ hs]
    have hpos := (convexOn_Ioi_iff_second_deriv_nonneg h₁ h₂).1
      (hc.subset Ioi_subset_Ici_self (convex_Ioi _)) (s ^ 2) (sq_pos_of_pos hs)
    exact mul_nonneg (by positivity) hpos
  · intro h
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := E₁) (f'' := E₂) (convex_Ici 0) hC
    · intro c hc
      exact (h₁ c (by simpa only [interior_Ici, mem_Ioi] using hc)).hasDerivWithinAt
    · intro c hc
      exact (h₂ c (by simpa only [interior_Ici, mem_Ioi] using hc)).hasDerivWithinAt
    · intro c hc
      rw [interior_Ici, mem_Ioi] at hc
      have hroot := Real.sqrt_pos.2 hc
      have htest := h (Real.sqrt c) hroot
      rw [ex_rem_d2_convexity_identity E E₁ E₂ hroot, Real.sq_sqrt hc.le] at htest
      exact nonneg_of_mul_nonneg_right htest (by positivity)

/-- For a density continuous from the right, the weighted profile limit is its actual
value at zero. In particular normalization is equivalent to this limit being zero. -/
theorem ex_rem_d2_zero_iff (hC : ContinuousWithinAt E (Ici 0) 0) :
    E 0 = 0 ↔ Tendsto (fun s : ℝ ↦ s * Gof2 E s) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝[≥] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (show ContinuousAt (fun s : ℝ ↦ s ^ 2) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · exact Eventually.of_forall fun s ↦ sq_nonneg s
  have hlim : Tendsto (fun s : ℝ ↦ s * Gof2 E s) (𝓝[>] 0) (𝓝 (E 0)) := by
    refine (hC.tendsto.comp hsq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change E (s ^ 2) = s * (E (s ^ 2) / s)
    field_simp [(show 0 < s from hs).ne']
  exact ⟨fun h ↦ by simpa only [h] using hlim, fun h ↦ tendsto_nhds_unique hlim h⟩

/-- Remark 4.4(b). If the profile tends to zero, its limiting derivative gives the
initial density slope. This also handles a limit of minus infinity. -/
theorem ex_rem_d2_slopeZero_of_profile_limit (hE : IsEnergyDensity E)
    (h₁ : ∀ c, 0 < c → HasDerivAt E (E₁ c) c)
    (hG : Tendsto (Gof2 E) (𝓝[>] 0) (𝓝 0)) {l : EReal}
    (hlim : Tendsto (fun s ↦ (G1of2 E E₁ s : EReal)) (𝓝[>] 0) (𝓝 l)) : slopeZero E = l := by
  have hg : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt (Gof2 E) (G1of2 E E₁ s) s := by
    filter_upwards [self_mem_nhdsWithin] with s hs using hasDerivAt_Gof2 h₁ hs
  have h₀ : Tendsto (fun s : ℝ ↦ Gof2 E s / s) (𝓝[>] 0)
      (comap ((↑) : ℝ → EReal) (𝓝 l)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (g := id) (g' := fun _ ↦ 1) hg
      (Eventually.of_forall hasDerivAt_id) (Eventually.of_forall fun _ ↦ one_ne_zero) hG
      nhdsWithin_le_nhds
    simpa only [div_one, tendsto_comap_iff, Function.comp_def] using hlim
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (show ContinuousAt (fun s : ℝ ↦ s ^ 2) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs using sq_pos_of_pos hs
  apply tendsto_nhds_unique (hE.tendsto_quotient_zero.comp hsq)
  apply (tendsto_comap_iff.mp h₀).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [Gof2, div_div, sq]

/-- The initial density slope is the extended infimum of the profile derivatives. -/
theorem ex_rem_d2_slopeZero (hE : IsEnergyDensity E) (h₁ : ∀ c, 0 < c → HasDerivAt E (E₁ c) c)
    (hc : ConvexOn ℝ (Ioi 0) (Gof2 E)) (hG : Tendsto (Gof2 E) (𝓝[>] 0) (𝓝 0)) :
    slopeZero E = ⨅ s : Ioi (0 : ℝ), (G1of2 E E₁ s : EReal) :=
  ex_rem_d2_slopeZero_of_profile_limit hE h₁ hG (ex_d2_endpoint_limits hE h₁ hc).1

/-- The two profiles in Example 4.5(a), including the endpoint exponent one. -/
theorem ex_d2_sqrt_power_profiles (m : ℝ) {s : ℝ} (hs : 0 < s) :
    Gof2 (fun c ↦ -Real.sqrt c) s = -1 ∧ Gof2 (fun c ↦ c ^ m) s = s ^ (2 * m - 1) := by
  constructor
  · simp [Gof2, Real.sqrt_sq hs.le, hs.ne']
  · change (s ^ 2) ^ m / s = _
    rw [Real.rpow_sub_one hs.ne']
    exact congrArg (fun t : ℝ ↦ t / s) (by simpa using (Real.rpow_natCast_mul hs.le 2 m).symm)

/-- The negative square root satisfies the scalar criterion at zero in dimension two. -/
theorem ex_d2_neg_sqrt_lms : LMSCondition 2 0 (fun c : ℝ ↦ -Real.sqrt c) := by
  have h := (lmsCondition_negPow_iff (d := 2) (q := 1 / 2) (by decide) (by norm_num)
    (by norm_num) 0).2 ⟨le_rfl, Or.inr ⟨rfl, rfl⟩⟩
  exact lmsCondition_congr_density h fun c _ ↦ (congrArg Neg.neg (Real.sqrt_eq_rpow c)).symm

/-- The negative square root is a normalized convex density. -/
theorem ex_d2_neg_sqrt_density : IsEnergyDensity (fun c : ℝ ↦ -Real.sqrt c) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact Sec3.isEnergyDensity_neg_rpow (by norm_num) (by norm_num)

/-- Every power in Example 4.5(a) is admissible, with nonnegative initial slope. -/
theorem ex_d2_power_density {m : ℝ} (hm : 1 ≤ m) :
    IsEnergyDensity (fun c : ℝ ↦ c ^ m) ∧ slopeZero (fun c : ℝ ↦ c ^ m) ≠ ⊥ := by
  refine ⟨⟨convexOn_rpow hm, Real.zero_rpow (by linarith),
    (Real.continuous_rpow_const (by linarith : 0 ≤ m)).continuousWithinAt⟩, ?_⟩
  apply ne_of_gt ((EReal.bot_lt_coe 0).trans_le ?_)
  apply coe_le_slopeZero_iff.mpr
  intro c hc
  simpa only [zero_mul] using Real.rpow_nonneg hc.le m

end EVIPaper.Sec4

namespace EVIPaper.Sec4

open Set Filter Topology
open EVIPaper.Sec2

/-! ### Correspondence `G(s) = (1 - (1 + s^2)^q) / s` and equation `(4.3)` for `G''` -/

/-- The canonical dimension-two profile `Gof2 (shifted q)` is `(1 - (1 + s^2)^q) / s`. -/
theorem Gof2_shifted_eq (q s : ℝ) :
    Gof2 (shifted q) s = (1 - (1 + s ^ 2) ^ q) / s := rfl

/-- The profile `Gof2 (shifted q)` reconstructs `shifted q` via `Eof 2` on `(0, ∞)`. -/
theorem Eof_Gof2_shifted (q : ℝ) {c : ℝ} (hc : 0 < c) :
    Eof ((2 : ℕ) : ℝ) (Gof2 (shifted q)) c = shifted q c :=
  Eof_Gof2 (shifted q) hc

/-- Equation `(4.3)` (`ex:eq-G`) in dimension two: `G''(s) = 2 Q_2(s²) / s³` for `s ≠ 0`. -/
theorem G2of2_eq_two_mul_Qq_div (E E1 E2 : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    G2of2 E E1 E2 s = 2 * Qq 2 E E1 E2 (s ^ 2) / s ^ 3 := by
  simp only [G2of2, Qq, Aq, Rq, Nat.cast_ofNat]
  field_simp [hs]
  ring

/-! ### Convexity of `G` on `(0, ∞)` iff `q ≥ 1/2` -/

/-- For `1 / 2 ≤ q < 1`, the second derivative of `G(s) = (1 - (1 + s^2)^q) / s` is
strictly positive on `(0, ∞)`. -/
theorem G2of2_shifted_pos {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) {s : ℝ} (hs : 0 < s) :
    0 < G2of2 (shifted q) (shifted1 q) (shifted2 q) s := by
  rw [G2of2_eq_two_mul_Qq_div _ _ _ hs.ne']
  have hu : 0 < s ^ 2 := sq_pos_of_pos hs
  have hq0 : 0 < q := by linarith
  have hR := shR_pos hq0 hq1 hu
  have hA := shA_gt_mul_shR hq0 hq1 hu
  have hQ : 0 < Qq 2 (shifted q) (shifted1 q) (shifted2 q) (s ^ 2) := by
    simp only [Qq, Rq_shifted, Aq_shifted, Nat.cast_ofNat]
    nlinarith
  positivity

/-- **Example `ex:ex-d2`(c), convexity equivalence:** for `0 < q < 1`, the profile
`G(s) = (1 - (1 + s^2)^q) / s` is convex on `(0, ∞)` if and only if `q ≥ 1/2`. -/
theorem convexOn_Gof2_shifted_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Ioi 0) (Gof2 (shifted q)) ↔ 1 / 2 ≤ q := by
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted q) (shifted1 q u) u :=
    fun u hu => hasDerivAt_shifted q u (by linarith)
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted1 q) (shifted2 q u) u :=
    fun u hu => hasDerivAt_shifted1 q u (by linarith)
  rw [convexOn_Ioi_iff_second_deriv_nonneg
    (fun s hs => hasDerivAt_Gof2 hE1 hs)
    (fun s hs => hasDerivAt_G1of2 hE1 hE2 hs)]
  have hiff_Q :
      (∀ s : ℝ, 0 < s → 0 ≤ G2of2 (shifted q) (shifted1 q) (shifted2 q) s) ↔
        ∀ u : ℝ, 0 < u → 0 ≤ Qq 2 (shifted q) (shifted1 q) (shifted2 q) u := by
    constructor
    · intro hG2 u hu
      have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
      have h := hG2 (Real.sqrt u) hs
      rw [G2of2_eq_two_mul_Qq_div _ _ _ hs.ne', Real.sq_sqrt hu.le] at h
      have hmul := mul_nonneg h (pow_nonneg hs.le 3)
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hs.ne')] at hmul
      linarith
    · intro hQ s hs
      rw [G2of2_eq_two_mul_Qq_div _ _ _ hs.ne']
      exact div_nonneg (mul_nonneg zero_le_two (hQ (s ^ 2) (sq_pos_of_pos hs))) (pow_nonneg hs.le 3)
  rw [hiff_Q, shifted_Qq_nonneg_iff (d := 2) (by omega) hq0 hq1]
  norm_num

/-! ### Endpoint limits `G(0⁺) = 0`, `G'(0⁺) = -q`, `G'(∞) = 0` -/

private theorem tendsto_shifted_div_sq_zero (q : ℝ) :
    Tendsto (fun s : ℝ => shifted q (s ^ 2) / s ^ 2) (𝓝[>] 0) (𝓝 (-q)) := by
  have h0 : HasDerivAt (shifted q) (-q) 0 := by
    simpa [shifted1] using hasDerivAt_shifted q 0 (by norm_num)
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (sq_pos_of_pos hs).ne'
  refine (h0.tendsto_slope.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [Function.comp_apply, slope_def_field, shifted]

/-- `G(0⁺) = 0` for `G(s) = (1 - (1 + s^2)^q) / s`. -/
theorem tendsto_Gof2_shifted_zero (q : ℝ) :
    Tendsto (Gof2 (shifted q)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => s * (shifted q (s ^ 2) / s ^ 2)) (𝓝[>] 0) (𝓝 (0 * (-q))) :=
    hid.mul (tendsto_shifted_div_sq_zero q)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  simp only [Gof2]
  field_simp [hs0]

/-- **Endpoint slope at zero:** `G'(0⁺) = -q` for `G(s) = (1 - (1 + s^2)^q) / s`. -/
theorem tendsto_G1of2_shifted_zero (q : ℝ) :
    Tendsto (G1of2 (shifted q) (shifted1 q)) (𝓝[>] 0) (𝓝 (-q)) := by
  have hcont : ContinuousAt (fun s : ℝ => 2 * shifted1 q (s ^ 2)) 0 := by
    have hbase : ContinuousAt (fun s : ℝ => 1 + s ^ 2) 0 := by fun_prop
    have hpow : ContinuousAt (fun s : ℝ => (1 + s ^ 2) ^ (q - 1)) 0 :=
      hbase.rpow continuousAt_const (Or.inl (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0))
    exact continuousAt_const.mul (continuousAt_const.mul hpow)
  have h1 : Tendsto (fun s : ℝ => 2 * shifted1 q (s ^ 2)) (𝓝[>] 0) (𝓝 (-2 * q)) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [shifted1] using h
  have hsub := h1.sub (tendsto_shifted_div_sq_zero q)
  rw [show -2 * q - -q = -q by ring] at hsub
  exact hsub

/-- **Endpoint slope at infinity:** `G'(∞) = 0` for `0 < q < 1`. -/
theorem tendsto_G1of2_shifted_atTop {q : ℝ} (hq1 : q < 1) :
    Tendsto (G1of2 (shifted q) (shifted1 q)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hpow : Tendsto (fun s : ℝ => (1 + s ^ 2) ^ (q - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 1 - q) (by linarith)).comp
      ((tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).comp hsq)
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, id_eq, neg_sub]
  have h1 : Tendsto (fun s : ℝ => 2 * shifted1 q (s ^ 2)) atTop (𝓝 0) := by
    simpa [shifted1, mul_assoc] using hpow.const_mul (2 * (-q))
  have h2 : Tendsto (fun s : ℝ => shifted q (s ^ 2) / s ^ 2) atTop (𝓝 0) :=
    (tendsto_shifted_div hq1).comp hsq
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub

/-- Both one-sided derivative limits of `G(s) = (1 - (1 + s^2)^q) / s`, expressed via `deriv`:
`G'(0⁺) = -q` and `G'(∞) = 0`. -/
theorem ex_d2_shifted_profile_endpoints {q : ℝ} (hq1 : q < 1) :
    Tendsto (deriv (Gof2 (shifted q))) (𝓝[>] 0) (𝓝 (-q)) ∧
      Tendsto (deriv (Gof2 (shifted q))) atTop (𝓝 0) := by
  have heq : ∀ s : ℝ, 0 < s → deriv (Gof2 (shifted q)) s = G1of2 (shifted q) (shifted1 q) s :=
    fun s hs =>
      (hasDerivAt_Gof2 (fun u hu => hasDerivAt_shifted q u (by linarith)) hs).deriv
  constructor
  · refine (tendsto_G1of2_shifted_zero q).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (heq s hs).symm
  · refine (tendsto_G1of2_shifted_atTop hq1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (heq s hs).symm

/-! ### Monotonicity, bounds, infimum, supremum, and full dimension-two range -/

/-- For `1 / 2 ≤ q < 1`, `G'` is strictly increasing on `(0, ∞)` and satisfies
`-q ≤ G'(s) ≤ 0` for all `s > 0`. -/
theorem G1of2_shifted_bounds {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    MonotoneOn (G1of2 (shifted q) (shifted1 q)) (Ioi 0) ∧
      ∀ s : ℝ, 0 < s → -q ≤ G1of2 (shifted q) (shifted1 q) s ∧
        G1of2 (shifted q) (shifted1 q) s ≤ 0 := by
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted q) (shifted1 q u) u :=
    fun u hu => hasDerivAt_shifted q u (by linarith)
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted1 q) (shifted2 q u) u :=
    fun u hu => hasDerivAt_shifted1 q u (by linarith)
  have hmono : MonotoneOn (G1of2 (shifted q) (shifted1 q)) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs => (hasDerivAt_G1of2 hE1 hE2 hs).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_G1of2 hE1 hE2 (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs0 : 0 < s := interior_subset hs
    rw [(hasDerivAt_G1of2 hE1 hE2 hs0).deriv]
    exact (G2of2_shifted_pos hq hq1 hs0).le
  refine ⟨hmono, fun s hs => ⟨?_, ?_⟩⟩
  · refine le_of_tendsto (tendsto_G1of2_shifted_zero q) ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    exact hmono ht.1 hs ht.2.le
  · refine ge_of_tendsto (tendsto_G1of2_shifted_atTop hq1) ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hmono hs (lt_of_lt_of_le hs ht) ht

/-- For `1 / 2 ≤ q < 1`, `inf_{s > 0} G'(s) = G'(0⁺) = -q` and `sup_{s > 0} G'(s) = 0`. -/
theorem sInf_sSup_G1of2_shifted {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    sInf (G1of2 (shifted q) (shifted1 q) '' Ioi 0) = -q ∧
      sSup (G1of2 (shifted q) (shifted1 q) '' Ioi 0) = 0 := by
  obtain ⟨_, hb⟩ := G1of2_shifted_bounds hq hq1
  have hne : (G1of2 (shifted q) (shifted1 q) '' Ioi (0 : ℝ)).Nonempty :=
    (nonempty_Ioi (a := (0 : ℝ))).image _
  have hbddLo : BddBelow (G1of2 (shifted q) (shifted1 q) '' Ioi 0) :=
    ⟨-q, by rintro _ ⟨s, hs, rfl⟩; exact (hb s hs).1⟩
  have hbddHi : BddAbove (G1of2 (shifted q) (shifted1 q) '' Ioi 0) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hb s hs).2⟩
  constructor
  · apply le_antisymm
    · refine ge_of_tendsto (tendsto_G1of2_shifted_zero q) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact csInf_le hbddLo ⟨s, hs, rfl⟩
    · refine le_csInf hne ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hb s hs).1
  · apply le_antisymm
    · refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hb s hs).2
    · refine le_of_tendsto (tendsto_G1of2_shifted_atTop hq1) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact le_csSup hbddHi ⟨s, hs, rfl⟩

/-- **Example `ex:ex-d2`(c), complete dimension-two LMS classification:** for `0 < q < 1`,
`E_q` satisfies the `d = 2` LMS condition with constant `λ` if and only if
`q ≥ 1/2` and `λ ≤ -2q` (`= 2 G'(0⁺)`). -/
theorem ex_d2_shifted_lms_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (lam : ℝ) :
    LMSCondition 2 lam (shifted q) ↔ 1 / 2 ≤ q ∧ lam ≤ -2 * q := by
  have hE := isEnergyDensity_shifted hq0.le hq1.le
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted q) (shifted1 q u) u :=
    fun u hu => hasDerivAt_shifted q u (by linarith)
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt (shifted1 q) (shifted2 q u) u :=
    fun u hu => hasDerivAt_shifted1 q u (by linarith)
  rw [ex_d2_iff_density hE.convexOn hE.map_zero hE1 hE2, convexOn_Gof2_shifted_iff hq0 hq1]
  refine and_congr_right fun hq => ?_
  constructor
  · intro hlam
    have hlim : Tendsto (fun s : ℝ => 2 * G1of2 (shifted q) (shifted1 q) s)
        (𝓝[>] 0) (𝓝 (-2 * q)) := by
      simpa only [show (2 : ℝ) * (-q) = -2 * q by ring] using
        (tendsto_G1of2_shifted_zero q).const_mul 2
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hlam s hs
  · intro hlam s hs
    have hlo := ((G1of2_shifted_bounds hq hq1).2 s hs).1
    linarith

/-- For `1 / 2 ≤ q < 1`, the greatest real LMS constant of `E_q` in dimension two is
`-2q = 2 G'(0⁺)`. -/
theorem ex_d2_shifted_greatest_lms {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    IsGreatest {lam : ℝ | LMSCondition 2 lam (shifted q)} (-2 * q) ∧
      2 * sInf (G1of2 (shifted q) (shifted1 q) '' Ioi 0) = -2 * q := by
  have hq0 : 0 < q := by linarith
  refine ⟨⟨(ex_d2_shifted_lms_iff hq0 hq1 (-2 * q)).2 ⟨hq, le_rfl⟩,
    fun lam hlam => ((ex_d2_shifted_lms_iff hq0 hq1 lam).1 hlam).2⟩, ?_⟩
  rw [(sInf_sSup_G1of2_shifted hq hq1).1]
  ring

/-- **Example `ex:ex-d2`(c), full range:** for `d = 2` and `0 < q < 1`, `E_q` satisfies the
LMS condition for some real constant if and only if `q ≥ 1/2`, so the range `[q_2, 1) = [1/2, 1)`
of Theorem `ex:shifted`(b) is the full range. -/
theorem ex_d2_shifted_exists_lms_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ lam : ℝ, LMSCondition 2 lam (shifted q)) ↔ 1 / 2 ≤ q := by
  constructor
  · rintro ⟨lam, hlam⟩
    exact ((ex_d2_shifted_lms_iff hq0 hq1 lam).1 hlam).1
  · intro hq
    exact ⟨-2 * q, (ex_d2_shifted_lms_iff hq0 hq1 (-2 * q)).2 ⟨hq, le_rfl⟩⟩

/-- Set formulation: the exponents `q ∈ (0, 1)` for which `E_q` admits a dimension-two
LMS constant form exactly `[q_2, 1) = [1/2, 1)`. -/
theorem ex_d2_shifted_admissible_set_eq :
    {q : ℝ | 0 < q ∧ q < 1 ∧ ∃ lam : ℝ, LMSCondition 2 lam (shifted q)} =
      Ico (qd (2 : ℕ)) 1 ∧
    Ico (qd (2 : ℕ)) 1 = Ico (1 / 2 : ℝ) 1 := by
  have hqd2 : qd (2 : ℕ) = 1 / 2 := by
    simpa only [Nat.cast_ofNat] using qd_values.2.1
  refine ⟨?_, by rw [hqd2]⟩
  rw [hqd2]
  ext q
  constructor
  · rintro ⟨hq0, hq1, hex⟩
    exact ⟨(ex_d2_shifted_exists_lms_iff hq0 hq1).1 hex, hq1⟩
  · rintro ⟨hq, hq1⟩
    have hq0 : 0 < q := by linarith
    exact ⟨hq0, hq1, (ex_d2_shifted_exists_lms_iff hq0 hq1).2 hq⟩

end EVIPaper.Sec4
