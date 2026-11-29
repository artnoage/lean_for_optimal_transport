module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.LMSZeroSlope
public import EVIPaper.Sec4.ShiftedPowers

/-! # The critical exponent in Proposition 4.17

codex. In the coordinate `z = (1 + u)⁻¹`, the normalized reduced determinant has a
strictly negative limit in every dimension at least three.
-/

@[expose] public section

namespace EVIPaper.Sec4

open EVIPaper.Sec2 Filter Set Topology

private theorem critical_parameters {d : ℕ} (hd : 3 ≤ d) :
    let q := ((d : ℝ) - 1) / d
    0 < q ∧ q < 1 ∧ 0 < 2 * q - 1 ∧ 4 * q < d ∧ (d : ℝ) * q = d - 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) := by linarith
  let q := ((d : ℝ) - 1) / d
  have hq : 0 < q := div_pos (by linarith) hpos
  have hq1 : q < 1 := (div_lt_one hpos).mpr (by linarith)
  have hhalf : 1 / 2 < q := (lt_div_iff₀ hpos).mpr (by linarith)
  have hmul : (d : ℝ) * q = d - 1 := by dsimp only [q]; field_simp
  refine ⟨hq, hq1, by linarith, ?_, hmul⟩
  rw [← mul_div_assoc, div_lt_iff₀ hpos]
  nlinarith only [sq_pos_of_pos (show 0 < (d : ℝ) - 2 by linarith)]

/-- Reciprocal-density coordinate z = (1+u)⁻¹. The final two factors in the second
summand are (1+u)⁻ᑫ R and (1+u)⁻ᑫ (4A−dR), respectively. -/
private noncomputable def normalizedDet (d : ℕ) (q lam z : ℝ) : ℝ :=
  let R := 1 - z ^ q - q * (1 - z)
  let A := q * (1 - q) * (1 - z) ^ 2
  let ζ := 1 - z ^ (1 - q) - (1 - q) * (1 - z) * z ^ (1 - q)
  d * q * ζ * (1 - z) * z ^ (2 * q - 1) * (-2 * q * z ^ (1 - q) - lam) +
    R * (4 * A - d * R)

private theorem normalizedDet_eq {d : ℕ} {q : ℝ} (hcrit : (d : ℝ) * q = d - 1)
    (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    (z ^ q) ^ 2 * Fq d lam (shifted q) (shifted1 q) (shifted2 q) (z⁻¹ - 1) =
      normalizedDet d q lam z := by
  have hbase : 1 + (z⁻¹ - 1) = z⁻¹ := by ring
  have hw : 0 < z⁻¹ := inv_pos.mpr hz
  have hZ : 0 < z ^ q := Real.rpow_pos_of_pos hz q
  have h₁ : z⁻¹ ^ (q - 1) = z / z ^ q := by
    rw [Real.rpow_sub hw, Real.rpow_one, Real.inv_rpow hz.le]
    field_simp
  have h₂ : z⁻¹ ^ (q - 2) = z ^ 2 / z ^ q := by
    rw [Real.rpow_sub hw, Real.rpow_two, Real.inv_rpow hz.le]
    field_simp
  have e₁ : z ^ (1 - q) = z / z ^ q := by rw [Real.rpow_sub hz, Real.rpow_one]
  have e₂ : z ^ (2 * q - 1) = (z ^ q) ^ 2 / z := by
    rw [Real.rpow_sub hz, Real.rpow_one, two_mul, Real.rpow_add hz, sq]
  rw [Fq, Qq_shifted _ _ _ (by linarith), show (d : ℝ) - 1 - d * q = 0 by linarith,
    zero_mul, sub_zero, Rq_shifted, Aq_shifted]
  unfold normalizedDet shR shA shifted1 zeta shZ
  simp only [hbase, h₁, h₂, Real.inv_rpow hz.le, e₁, e₂]
  field_simp [hz.ne', hZ.ne']

/-- At the critical exponent, the scaled determinant tends to the same negative constant
for every real LMS rate. -/
private theorem normalized_Fq_tendsto {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) :
    let q := ((d : ℝ) - 1) / d
    Tendsto (fun z : ℝ ↦ (z ^ q) ^ 2 * Fq d lam (shifted q) (shifted1 q) (shifted2 q)
      (z⁻¹ - 1)) (𝓝[>] 0) (𝓝 ((1 - q) ^ 2 * (4 * q - d))) := by
  intro q
  obtain ⟨hq, hq1, htwice, _, hcrit⟩ := critical_parameters hd
  have hq' : 0 < q := hq
  have hc₁ : 0 < 1 - q := sub_pos.mpr hq1
  have hc₂ : 0 < 2 * q - 1 := htwice
  have hcont : Continuous (normalizedDet d q lam) := by
    unfold normalizedDet
    fun_prop (disch := first | positivity | linarith)
  have hzero : normalizedDet d q lam 0 = (1 - q) ^ 2 * (4 * q - d) := by
    simp only [normalizedDet, Real.zero_rpow hq'.ne', Real.zero_rpow hc₁.ne',
      Real.zero_rpow hc₂.ne', sub_zero, mul_one, one_pow, mul_zero, zero_mul, zero_add]
    ring
  rw [← hzero]
  apply hcont.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with z hz
  exact (normalizedDet_eq hcrit lam hz).symm

/-- At the critical exponent in Proposition 4.17, the reduced determinant tends to
minus infinity. Its leading coefficient is independent of the rate. -/
theorem ex_counter_tendsto {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) :
    let q := ((d : ℝ) - 1) / d
    Tendsto (fun u : ℝ ↦ Fq d lam (shifted q) (shifted1 q) (shifted2 q) u) atTop atBot := by
  intro q
  obtain ⟨hq, hq1, _, hfour, _⟩ := critical_parameters hd
  have hlimit := mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hq1)) (sub_neg.mpr hfour)
  have hshift : Tendsto (fun u : ℝ ↦ u + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hscaled := (normalized_Fq_tendsto hd lam).comp (tendsto_inv_atTop_nhdsGT_zero.comp hshift)
  have hpow : Tendsto (fun u : ℝ ↦ ((u + 1) ^ q) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ((tendsto_rpow_atTop hq).comp hshift)
  apply (hpow.atTop_mul_neg hlimit hscaled).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  change ((u + 1) ^ q) ^ 2 * ((((u + 1)⁻¹) ^ q) ^ 2 *
    Fq d lam (shifted q) (shifted1 q) (shifted2 q) (((u + 1)⁻¹)⁻¹ - 1)) = _
  rw [inv_inv, add_sub_cancel_right, Real.inv_rpow (by linarith : 0 ≤ u + 1)]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < u + 1) q)]

/-- Proposition 4.17 in all dimensions: the LMS condition fails at rate `-2q`
throughout a right neighbourhood of the critical exponent, including the endpoint. -/
theorem ex_counter_all {d : ℕ} (hd : 3 ≤ d) :
    let a := ((d : ℝ) - 1) / d
    ∃ ε > 0, ∀ q ∈ Ico a (a + ε), ¬ LMSCondition d (-2 * q) (shifted q) := by
  intro a
  have hneg := (ex_counter_tendsto hd (-2 * a)).eventually (eventually_lt_atBot (0 : ℝ))
  obtain ⟨u, hu, hF⟩ := ((eventually_gt_atTop (0 : ℝ)).and hneg).exists
  have hev := (continuous_Fq_shifted d hu.le).continuousAt.eventually_lt continuousAt_const hF
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := hev.exists_Ioo_subset
  refine ⟨r - a, by linarith, ?_⟩
  intro q hq hLMS
  obtain ⟨haq, hqr⟩ := hq
  have hbad := hsub (show q ∈ Ioo l r from ⟨by linarith, by linarith⟩)
  exact hbad.not_ge (Fq_shifted_nonneg_of_lmsCondition (by omega) hLMS hu)

/-- Remark 4.18(b). Whenever the shifted power admits the rate −2q, that rate is
the greatest scalar LMS rate. -/
theorem ex_rem_counter_greatest {d : ℕ} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hadm : LMSCondition d (-2 * q) (shifted q)) :
    IsGreatest {lam : ℝ | LMSCondition d lam (shifted q)} (-2 * q) := by
  refine ⟨hadm, fun lam hlam ↦ ?_⟩
  have he := slopeZero_shifted hq₀.le hq₁.le
  have hb := half_lms_le_slopeZero (isEnergyDensity_shifted hq₀.le hq₁.le) he.ge hlam
  rw [he, EReal.coe_le_coe_iff] at hb
  linarith only [hb]

/-- Remark 4.18(c). The infimum of the exponents that work on the entire interval
up to one lies strictly above the critical exponent and at most at q_d. -/
theorem ex_rem_counter_threshold {d : ℕ} (hd : 3 ≤ d) (hd₇ : d ≤ 7) :
    let a := ((d : ℝ) - 1) / d
    let T := {q₀ ∈ Ioo (0 : ℝ) 1 | ∀ q ∈ Ico q₀ 1, LMSCondition d (-2 * q) (shifted q)}
    sInf T ∈ Ioc a (qd d) := by
  intro a T
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd₈ : (d : ℝ) < 8 := by exact_mod_cast (show d < 8 by omega)
  have hqd : qd d ∈ T :=
    ⟨⟨qd_pos hd₁, qd_lt_one hd₁ hd₈⟩, fun _ hq ↦ ex_shifted_b (by omega) hq.1 hq.2⟩
  obtain ⟨ε, hε, hfail⟩ := ex_counter_all hd
  have ha₁ : a < 1 := (critical_parameters hd).2.1
  let δ := min ε (1 - a) / 2
  have hδ : 0 < δ := half_pos (lt_min hε (sub_pos.mpr ha₁))
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (1 - a)]
  have hδ₁ : a + δ < 1 := by dsimp [δ]; linarith [min_le_right ε (1 - a)]
  have hlower : a + δ ∈ lowerBounds T := by
    intro q₀ hq₀
    apply le_of_not_ge
    intro hle
    have hbad := hfail (a + δ) ⟨by linarith, by linarith⟩
    exact hbad (hq₀.2 _ ⟨hle, hδ₁⟩)
  exact ⟨(lt_add_of_pos_right a hδ).trans_le (le_csInf ⟨_, hqd⟩ hlower),
    csInf_le ⟨_, hlower⟩ hqd⟩

end EVIPaper.Sec4
