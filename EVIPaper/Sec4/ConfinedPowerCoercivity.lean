module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.NegativePowers
import Mathlib.Tactic

/-!
# Young coercivity and integrable weights for confined negative powers

E6, Lemma 3.1(1). The real and measure estimates include the strict Young inequality and both critical exponents.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec4
open scoped ENNReal NNReal Topology

/-- `[scalar]` **Lemma 3.1(1a) (Pointwise Young coercivity for `-c^q + W c`).**
For every `0 < q < 1`, `W > 0`, and `c ≥ 0`,
`-(1 - q) q^{q/(1-q)} W^{-q/(1-q)} ≤ -c^q + W c`. -/
theorem young_negPower_lower_bound {q W c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW : 0 < W) (hc : 0 ≤ c) :
    -((1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) ≤ -(c ^ q) + W * c := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hconj : Real.HolderConjugate (1 / q) (1 / (1 - q)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq0).mpr hq1, ?_⟩
    field_simp [hq0.ne', h1q.ne']
    ring
  let a : ℝ := (W * c / q) ^ q
  let b : ℝ := (q / W) ^ q
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hy := Real.young_inequality_of_nonneg ha hb hconj
  have hab : a * b = c ^ q := by
    dsimp only [a, b]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hq0.ne', hW.ne']
  have hap : a ^ (1 / q) / (1 / q) = W * c := by
    dsimp only [a]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    field_simp [hq0.ne']
  have hbp :
      b ^ (1 / (1 - q)) / (1 / (1 - q)) =
        (1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q))) := by
    dsimp only [b]
    rw [← Real.rpow_mul (by positivity), show q * (1 / (1 - q)) = q / (1 - q) by ring,
      Real.div_rpow hq0.le hW.le, Real.rpow_neg hW.le, div_eq_mul_inv (q ^ _),
      one_div (1 - q), div_inv_eq_mul]
    ring
  rw [hab, hap, hbp] at hy
  linarith

/-- `[scalar]` **Lemma 3.1(1b) (Exact equality at the pointwise equilibrium `c_* = (q/W)^{1/(1-q)}`).**
For every `0 < q < 1` and `W > 0`, `c_* = (q / W) ^ (1 / (1 - q))` achieves the exact Young lower
bound `-(1 - q) q^{q/(1-q)} W^{-q/(1-q)}`. -/
theorem young_negPower_eq_at_equilib {q W : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hW : 0 < W) :
    let cstar := (q / W) ^ (1 / (1 - q));
    -(cstar ^ q) + W * cstar = -((1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) := by
  intro cstar
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hc1 : cstar ^ q = q ^ (q / (1 - q)) * W ^ (-(q / (1 - q))) := by
    dsimp only [cstar]
    rw [← Real.rpow_mul (by positivity), show 1 / (1 - q) * q = q / (1 - q) by ring,
      Real.div_rpow hq0.le hW.le, Real.rpow_neg hW.le, div_eq_mul_inv]
  have hc2 : W * cstar = q * (q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) := by
    dsimp only [cstar]
    rw [Real.div_rpow hq0.le hW.le]
    have hW1 : W / W ^ (1 / (1 - q)) = W ^ (-(q / (1 - q))) := by
      calc
        W / W ^ (1 / (1 - q)) = W ^ (1 : ℝ) / W ^ (1 / (1 - q)) := by rw [Real.rpow_one]
        _ = W ^ (1 - 1 / (1 - q)) := (Real.rpow_sub hW 1 (1 / (1 - q))).symm
        _ = W ^ (-(q / (1 - q))) := by
          congr 1
          field_simp [h1q.ne']
          ring
    have hq1' : q ^ (1 / (1 - q)) = q * q ^ (q / (1 - q)) := by
      rw [← Real.rpow_one_add' hq0.le (by positivity)]
      congr 1
      field_simp [h1q.ne']
      ring
    calc
      W * (q ^ (1 / (1 - q)) / W ^ (1 / (1 - q)))
          = q ^ (1 / (1 - q)) * (W / W ^ (1 / (1 - q))) := by ring
      _ = q * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q))) := by rw [hq1', hW1]
      _ = q * (q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) := by ring
  rw [hc1, hc2]
  ring

/-- `[scalar]` **Lemma 3.1(1c) (Strict uniqueness of the pointwise equilibrium `c_* = (q/W)^{1/(1-q)}`).**
For every `0 < q < 1`, `W > 0`, and `c ≥ 0` with `c ≠ (q / W) ^ (1 / (1 - q))`, the pointwise Young
inequality is strict: `-(1 - q) q^{q/(1-q)} W^{-q/(1-q)} < -c^q + W c`. -/
theorem young_negPower_strict_of_ne {q W c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW : 0 < W) (hc : 0 ≤ c) (hne : c ≠ (q / W) ^ (1 / (1 - q))) :
    -((1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) < -(c ^ q) + W * c := by
  let f : ℝ → ℝ := fun u ↦ -(u ^ q) + W * u
  let cstar : ℝ := (q / W) ^ (1 / (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hcstar_pos : 0 < cstar := Real.rpow_pos_of_pos (div_pos hq0 hW) _
  have hcstar_pow : cstar ^ (1 - q) = q / W := by
    dsimp only [cstar]
    rw [← Real.rpow_mul (div_pos hq0 hW).le, one_div_mul_cancel h1q.ne', Real.rpow_one]
  have hf_cont : ContinuousOn f (Ici (0 : ℝ)) := by
    have hpow : ContinuousOn (fun u : ℝ ↦ u ^ q) (Ici (0 : ℝ)) :=
      (Real.continuous_rpow_const hq0.le).continuousOn
    exact hpow.neg.add (continuousOn_const.mul continuousOn_id)
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (-q * u ^ (q - 1) + W) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ q)) (-(q * u ^ (q - 1))) u :=
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ W * x) W u := by
      simpa using (hasDerivAt_id u).const_mul W
    exact (h1.add h2).congr_deriv (by ring)
  have hmul_deriv :
      ∀ u : ℝ, 0 < u → u ^ (1 - q) * (-q * u ^ (q - 1) + W) = W * u ^ (1 - q) - q := by
    intro u hu
    have hinv : u ^ (1 - q) * u ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hu, show (1 - q) + (q - 1) = 0 by ring, Real.rpow_zero]
    calc
      u ^ (1 - q) * (-q * u ^ (q - 1) + W)
          = -q * (u ^ (1 - q) * u ^ (q - 1)) + W * u ^ (1 - q) := by ring
      _ = W * u ^ (1 - q) - q := by rw [hinv]; ring
  rw [← young_negPower_eq_at_equilib hq0 hq1 hW]
  change f cstar < f c
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn f (Icc 0 cstar) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 cstar)
      · exact hf_cont.mono (fun u hu ↦ hu.1)
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hf_deriv u hu.1).deriv]
        have hu_pow : u ^ (1 - q) < cstar ^ (1 - q) :=
          Real.rpow_lt_rpow hu.1.le hu.2 h1q
        rw [hcstar_pow] at hu_pow
        have hlt0 : W * u ^ (1 - q) - q < 0 := by
          have := (lt_div_iff₀ hW).mp hu_pow
          linarith
        have hpos : 0 < u ^ (1 - q) := Real.rpow_pos_of_pos hu.1 _
        nlinarith [hmul_deriv u hu.1]
    exact hanti ⟨hc, hlt.le⟩ ⟨hcstar_pos.le, le_rfl⟩ hlt
  · have hmono : StrictMonoOn f (Ici cstar) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici cstar)
      · exact hf_cont.mono (fun u hu ↦ hcstar_pos.le.trans hu)
      · intro u hu
        rw [interior_Ici] at hu
        have hu_pos : 0 < u := hcstar_pos.trans hu
        rw [(hf_deriv u hu_pos).deriv]
        have hu_pow : cstar ^ (1 - q) < u ^ (1 - q) :=
          Real.rpow_lt_rpow hcstar_pos.le hu h1q
        rw [hcstar_pow] at hu_pow
        have hgt0 : 0 < W * u ^ (1 - q) - q := by
          have := (div_lt_iff₀ hW).mp hu_pow
          linarith
        have hpos : 0 < u ^ (1 - q) := Real.rpow_pos_of_pos hu_pos _
        nlinarith [hmul_deriv u hu_pos]
    exact hmono self_mem_Ici hgt.le hgt

/-- `[scalar]` **Lemma 3.1(1d) (Pointwise Young coercivity split, equation `(3.2)`).**
For every `0 < q < 1`, `c ≥ 0`, and real `V, C0` with `W := V + C0 > 0`,
`(1/2) W c ≤ (-c^q + V c) + C0 c + (1 - q) (2 q)^{q/(1-q)} W^{-q/(1-q)}`. -/
theorem young_negPower_coercivity_split {q V C0 c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW : 0 < V + C0) (hc : 0 ≤ c) :
    (1 / 2) * (V + C0) * c ≤
      (-(c ^ q) + V * c) + C0 * c +
        (1 - q) * (2 * q) ^ (q / (1 - q)) * (V + C0) ^ (-(q / (1 - q))) := by
  have hhalf : 0 < (V + C0) / 2 := half_pos hW
  have hy := young_negPower_lower_bound hq0 hq1 hhalf hc
  have hrew :
      q ^ (q / (1 - q)) * ((V + C0) / 2) ^ (-(q / (1 - q))) =
        (2 * q) ^ (q / (1 - q)) * (V + C0) ^ (-(q / (1 - q))) := by
    rw [Real.div_rpow hW.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      Real.mul_rpow zero_le_two hq0.le]
    ring
  rw [mul_assoc, hrew] at hy
  linarith

/-- `[scalar]` **Pointwise tail-energy Young bound.**
For every `0 < q < 1`, `V > 0`, and `rho ≥ 0`,
`rho ^ q - V * rho ≤ (1 - q) * q ^ (q / (1 - q)) * V ^ (-(q / (1 - q)))`. -/
theorem tail_energy_young_bound {q V rho : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hV : 0 < V) (hrho : 0 ≤ rho) :
    rho ^ q - V * rho ≤ (1 - q) * q ^ (q / (1 - q)) * V ^ (-(q / (1 - q))) := by
  have h := young_negPower_lower_bound hq0 hq1 hV hrho
  linarith

/-- `[scalar]` **Admissible `(d, q)` parameter bridge including both critical endpoints.**
Every `(d, q)` in canonical `EVIPaper.Sec4.QRange d q` satisfies `1 ≤ d`, `0 < q < 1`, and the
canonical `0`-LMS condition `LMSCondition d 0 (negPow q)`. -/
theorem qRange_admissible_params {d : ℕ} {q : ℝ} (hr : QRange d q) :
    1 ≤ d ∧ 0 < q ∧ q < 1 ∧ LMSCondition d 0 (negPow q) := by
  have hpar : 1 ≤ d ∧ 0 < q ∧ q < 1 := by
    rcases hr with ⟨rfl, hlo, hhi⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, by linarith, by linarith⟩
    · norm_num
  exact ⟨hpar.1, hpar.2.1, hpar.2.2, (tr_eq_qrange hpar.1 hpar.2.1 hpar.2.2).mpr hr⟩

/-- `[scalar]` **Critical endpoint `(d = 1, q = 1/3)` lies in `QRange` and satisfies `LMSCondition 1 0`.** -/
theorem negPow_lms_dim1_third :
    QRange 1 (1 / 3) ∧ LMSCondition 1 0 (negPow (1 / 3)) := by
  have hr : QRange 1 (1 / 3) := Or.inl ⟨rfl, le_rfl, by norm_num⟩
  exact ⟨hr, (qRange_admissible_params hr).2.2.2⟩

/-- `[scalar]` **Critical endpoint `(d = 2, q = 1/2)` lies in `QRange` and satisfies `LMSCondition 2 0`.** -/
theorem negPow_lms_dim2_half :
    QRange 2 (1 / 2) ∧ LMSCondition 2 0 (negPow (1 / 2)) := by
  have hr : QRange 2 (1 / 2) := Or.inr ⟨rfl, rfl⟩
  exact ⟨hr, (qRange_admissible_params hr).2.2.2⟩

/-- `[pointwise]` **Positive uniform lower bound from continuity, positivity, and coercivity.**
On any proper metric space `E`, a continuous function `V : E → ℝ` with `∀ x, 0 < V x` and
`Tendsto V (cocompact E) atTop` attains a strictly positive global lower bound `0 < v_min ≤ V x`. -/
theorem exists_pos_lower_bound_of_tendsto_atTop {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [Nonempty E] {V : E → ℝ} (hcont : Continuous V) (hpos : ∀ x, 0 < V x)
    (hinf : Tendsto V (cocompact E) atTop) :
    ∃ v_min : ℝ, 0 < v_min ∧ ∀ x : E, v_min ≤ V x := by
  obtain ⟨x0⟩ := ‹Nonempty E›
  have hev : {x : E | V x0 ≤ V x} ∈ cocompact E := hinf.eventually (eventually_ge_atTop (V x0))
  obtain ⟨K, hKcomp, hKout⟩ := Filter.mem_cocompact.mp hev
  let K' : Set E := K ∪ {x0}
  have hK'comp : IsCompact K' := hKcomp.union isCompact_singleton
  have hK'ne : K'.Nonempty := ⟨x0, Or.inr rfl⟩
  obtain ⟨xmin, _, hmin⟩ := hK'comp.exists_isMinOn hK'ne hcont.continuousOn
  refine ⟨V xmin, hpos xmin, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hmin (Or.inl hx)
  · exact (hmin (Or.inr rfl)).trans (hKout hx)

/-- `[pointwise]` **Integrability of the equilibrium density `ρ_∞ = (q/V)^{1/(1-q)}`.**
If `0 < q < 1`, `0 < v_min ≤ V x` everywhere, `V` is `m`-a.e. strongly measurable, and
`V^{-(q/(1-q))} ∈ L¹(m)`, then `ρ_∞(x) := (q / V x) ^ (1 / (1 - q))` is `m`-integrable, with the
pointwise bound `ρ_∞(x) ≤ q^{1/(1-q)} * v_min⁻¹ * V(x)^{-q/(1-q)}`. -/
theorem integrable_equilibDensity_of_weight_integrable {X : Type*} [MeasurableSpace X]
    {m : Measure X} {q v_min : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : 0 < v_min)
    (hV_ge : ∀ x, v_min ≤ V x) (hV_meas : AEStronglyMeasurable V m)
    (hW_int : Integrable (fun x ↦ V x ^ (-(q / (1 - q)))) m) :
    Integrable (fun x ↦ (q / V x) ^ (1 / (1 - q))) m := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmeas : AEStronglyMeasurable (fun x ↦ (q / V x) ^ (1 / (1 - q))) m := by
    have hdiv : AEStronglyMeasurable (fun x ↦ q / V x) m :=
      (aestronglyMeasurable_const.mul hV_meas.aemeasurable.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ (div_eq_mul_inv q (V x)).symm)
    exact (Real.continuous_rpow_const
      (by positivity : (0 : ℝ) ≤ 1 / (1 - q))).comp_aestronglyMeasurable hdiv
  have hdom : Integrable (fun x ↦ (q ^ (1 / (1 - q)) * v_min⁻¹) * V x ^ (-(q / (1 - q)))) m :=
    hW_int.const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hVx : 0 < V x := hv.trans_le (hV_ge x)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hq0.le hVx.le) _),
    Real.div_rpow hq0.le hVx.le, div_eq_mul_inv]
  have hsplit : (V x ^ (1 / (1 - q)))⁻¹ = (V x)⁻¹ * V x ^ (-(q / (1 - q))) := by
    rw [← Real.rpow_neg hVx.le, ← Real.rpow_neg_one, ← Real.rpow_add hVx]
    congr 1
    field_simp [h1q.ne']
    ring
  rw [hsplit, ← mul_assoc]
  have hinv : (V x)⁻¹ ≤ v_min⁻¹ := inv_anti₀ hv (hV_ge x)
  have hqpow : 0 ≤ q ^ (1 / (1 - q)) := Real.rpow_nonneg hq0.le _
  have hVpow : 0 ≤ V x ^ (-(q / (1 - q))) := Real.rpow_nonneg hVx.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hqpow) hVpow

/-- `[pointwise]` **Sufficient polynomial growth threshold `p > d (1 - q) / q` for `W^{-(q/(1-q))} ∈ L¹`.**
On a finite-dimensional real normed space `E` with Haar measure `m`, if `0 < q < 1`, `c_min > 0`,
`a₀ > 0`, `p > (finrank ℝ E) * (1 - q) / q`, `W` is `m`-a.e. strongly measurable, and
`∀ x, c_min ≤ W x ∧ a₀ * ‖x‖ ^ p - B₀ ≤ W x`, then `W ^ (-(q / (1 - q)))` is `m`-integrable. -/
theorem integrable_power_weight_of_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]
    {q p a₀ B₀ c_min : ℝ} {W : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hcmin : 0 < c_min) (ha₀ : 0 < a₀)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hW_meas : AEStronglyMeasurable W m)
    (hW_lo : ∀ x, c_min ≤ W x) (hW_grow : ∀ x, a₀ * ‖x‖ ^ p - B₀ ≤ W x) :
    Integrable (fun x ↦ W x ^ (-(q / (1 - q)))) m := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := q / (1 - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr_pos : 0 < r := div_pos hq0 h1q
  have hp_pos : 0 < p := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) * (1 - q) / q := by positivity
    exact hnn.trans_lt hp
  have hdr : (d : ℝ) < p * r := by
    dsimp only [r, d]
    have h1 : (Module.finrank ℝ E : ℝ) * (1 - q) < p * q := (div_lt_iff₀ hq0).mp hp
    rw [mul_div_assoc', lt_div_iff₀ h1q]
    linarith
  have hf_meas : AEStronglyMeasurable (fun x ↦ W x ^ (-r)) m :=
    (hW_meas.aemeasurable.pow_const (-r)).aestronglyMeasurable
  have hf_nn : ∀ x, 0 ≤ W x ^ (-r) := fun x ↦
    Real.rpow_nonneg (hcmin.le.trans (hW_lo x)) (-r)
  refine ⟨hf_meas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)).mpr ?_⟩
  let R₀ : ℝ := max 1 ((2 * max B₀ 0 / a₀) ^ (1 / p))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge1
  have htail : ∀ x : E, R₀ ≤ ‖x‖ → (a₀ / 2) * ‖x‖ ^ p ≤ W x := by
    intro x hx
    have h1 : (2 * max B₀ 0 / a₀) ^ (1 / p) ≤ ‖x‖ := (le_max_right _ _).trans hx
    have h2 : 2 * max B₀ 0 / a₀ ≤ ‖x‖ ^ p := by
      have hbase_nn : 0 ≤ 2 * max B₀ 0 / a₀ := by positivity
      calc
        2 * max B₀ 0 / a₀ = ((2 * max B₀ 0 / a₀) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    have h3 : max B₀ 0 ≤ (a₀ / 2) * ‖x‖ ^ p := by
      have := (div_le_iff₀ ha₀).mp h2
      linarith
    have h4 : B₀ ≤ (a₀ / 2) * ‖x‖ ^ p := (le_max_left _ _).trans h3
    linarith [hW_grow x]
  let B : Set E := Metric.closedBall (0 : E) R₀
  let A : ℕ → Set E := fun k ↦ {x : E | R₀ * (2 : ℝ) ^ k ≤ ‖x‖ ∧ ‖x‖ < R₀ * (2 : ℝ) ^ (k + 1)}
  have hcov : (Set.univ : Set E) ⊆ B ∪ ⋃ k : ℕ, A k := by
    intro x _
    by_cases hx : ‖x‖ ≤ R₀
    · exact Or.inl (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx)
    · push Not at hx
      refine Or.inr ?_
      have hex : ∃ n : ℕ, ‖x‖ < R₀ * (2 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / R₀)
        refine ⟨n, ?_⟩
        have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have hlt : n < 2 ^ n := Nat.lt_two_pow_self
          have hle : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
          exact_mod_cast hlt.trans_le hle
        have hlt2 : ‖x‖ / R₀ < (2 : ℝ) ^ (n + 1) := hn.trans hpow
        rw [mul_comm]
        exact (div_lt_iff₀ hR₀_pos).mp hlt2
      classical
      let k : ℕ := Nat.find hex
      have hk_hi : ‖x‖ < R₀ * (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
      have hk_lo : R₀ * (2 : ℝ) ^ k ≤ ‖x‖ := by
        cases hk : k with
        | zero =>
          simp only [pow_zero, mul_one]
          exact hx.le
        | succ k' =>
          have hnot : ¬ ‖x‖ < R₀ * (2 : ℝ) ^ (k' + 1) :=
            Nat.find_min hex (by omega)
          exact not_lt.mp hnot
      exact mem_iUnion.mpr ⟨k, hk_lo, hk_hi⟩
  have hsplit :
      (∫⁻ x, ENNReal.ofReal (W x ^ (-r)) ∂m) ≤
        (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m) +
          ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m := by
    calc
      (∫⁻ x, ENNReal.ofReal (W x ^ (-r)) ∂m)
          = ∫⁻ x in Set.univ, ENNReal.ofReal (W x ^ (-r)) ∂m := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in B ∪ ⋃ k : ℕ, A k, ENNReal.ofReal (W x ^ (-r)) ∂m :=
            lintegral_mono_set hcov
      _ ≤ (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m) +
            ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (W x ^ (-r)) ∂m :=
            lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m) +
            ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m :=
            add_le_add_right (lintegral_iUnion_le _ _) _
  have hB_lt : (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m) < ⊤ := by
    have hle :
        (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m) ≤
          ENNReal.ofReal (c_min ^ (-r)) * m B := by
      calc
        (∫⁻ x in B, ENNReal.ofReal (W x ^ (-r)) ∂m)
            ≤ ∫⁻ _ in B, ENNReal.ofReal (c_min ^ (-r)) ∂m := by
              apply setLIntegral_mono' measurableSet_closedBall
              intro x _
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hcmin (hW_lo x) (neg_nonpos.mpr hr_pos.le))
        _ = ENNReal.ofReal (c_min ^ (-r)) * m B := by
              rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (isCompact_closedBall (0 : E) R₀).measure_lt_top)
  let C_ann : ℝ := ((a₀ / 2) * R₀ ^ p) ^ (-r) * (2 * R₀) ^ d
  let ρ : ℝ := (2 : ℝ) ^ ((d : ℝ) - p * r)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hA_bound : ∀ k : ℕ,
      (∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m) ≤
        (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) * (ENNReal.ofReal ρ) ^ k := by
    intro k
    have hrad_pos : 0 < R₀ * (2 : ℝ) ^ (k + 1) := by positivity
    have hrad_k_pos : 0 < R₀ * (2 : ℝ) ^ k := by positivity
    have hR0_le : R₀ ≤ R₀ * (2 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      nlinarith
    have hA_sub : A k ⊆ Metric.closedBall (0 : E) (R₀ * (2 : ℝ) ^ (k + 1)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2.le
    have hval : ∀ x ∈ A k, W x ^ (-r) ≤ ((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k := by
      intro x hx
      have hWx : (a₀ / 2) * (R₀ * (2 : ℝ) ^ k) ^ p ≤ W x := by
        calc
          (a₀ / 2) * (R₀ * (2 : ℝ) ^ k) ^ p
              ≤ (a₀ / 2) * ‖x‖ ^ p :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hrad_k_pos.le hx.1 hp_pos.le) (by positivity)
          _ ≤ W x := htail x (hR0_le.trans hx.1)
      have hbase_pos : 0 < (a₀ / 2) * (R₀ * (2 : ℝ) ^ k) ^ p := by positivity
      calc
        W x ^ (-r)
            ≤ ((a₀ / 2) * (R₀ * (2 : ℝ) ^ k) ^ p) ^ (-r) :=
              Real.rpow_le_rpow_of_nonpos hbase_pos hWx (neg_nonpos.mpr hr_pos.le)
        _ = (((a₀ / 2) * R₀ ^ p) * ((2 : ℝ) ^ k) ^ p) ^ (-r) := by
              rw [Real.mul_rpow hR₀_pos.le (by positivity), mul_assoc]
        _ = ((a₀ / 2) * R₀ ^ p) ^ (-r) * (((2 : ℝ) ^ k) ^ p) ^ (-r) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = ((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k := by
              congr 1
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(p * r))) k,
                ← Real.rpow_mul zero_le_two]
              congr 1
              ring
    have hm_Ak : m (A k) ≤ ENNReal.ofReal ((2 * R₀) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1) := by
      calc
        m (A k) ≤ m (Metric.closedBall (0 : E) (R₀ * (2 : ℝ) ^ (k + 1))) := measure_mono hA_sub
        _ = ENNReal.ofReal ((R₀ * (2 : ℝ) ^ (k + 1)) ^ d) * m (Metric.ball (0 : E) 1) := by
              simpa [d] using Measure.addHaar_closedBall m (0 : E) hrad_pos.le
        _ = ENNReal.ofReal ((2 * R₀) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1) := by
              congr 2
              rw [pow_succ, show R₀ * ((2 : ℝ) ^ k * 2) = (2 * R₀) * (2 : ℝ) ^ k by ring,
                mul_pow, ← pow_mul, ← pow_mul, mul_comm k d]
    have hcoeff_eq :
        (((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            ((2 * R₀) ^ d * ((2 : ℝ) ^ d) ^ k) =
          C_ann * ρ ^ k := by
      dsimp only [C_ann, ρ]
      have hpow_mul : ((2 : ℝ) ^ (-(p * r))) ^ k * ((2 : ℝ) ^ d) ^ k = ((2 : ℝ) ^ ((d : ℝ) - p * r)) ^ k := by
        rw [← mul_pow]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add zero_lt_two]
        congr 1
        ring
      calc
        (((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            ((2 * R₀) ^ d * ((2 : ℝ) ^ d) ^ k)
            = (((a₀ / 2) * R₀ ^ p) ^ (-r) * (2 * R₀) ^ d) *
                (((2 : ℝ) ^ (-(p * r))) ^ k * ((2 : ℝ) ^ d) ^ k) := by ring
        _ = (((a₀ / 2) * R₀ ^ p) ^ (-r) * (2 * R₀) ^ d) *
              ((2 : ℝ) ^ ((d : ℝ) - p * r)) ^ k := by rw [hpow_mul]
    calc
      (∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m)
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) ∂m := by
            refine lintegral_mono_ae ?_
            have hAm : MeasurableSet (A k) :=
              (measurableSet_le measurable_const continuous_norm.measurable).inter
                (measurableSet_lt continuous_norm.measurable measurable_const)
            filter_upwards [ae_restrict_mem hAm] with x hx
            exact ENNReal.ofReal_le_ofReal (hval x hx)
      _ = ENNReal.ofReal (((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) * m (A k) := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((a₀ / 2) * R₀ ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            (ENNReal.ofReal ((2 * R₀) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1)) := by
            gcongr
      _ = (ENNReal.ofReal (C_ann * ρ ^ k)) * m (Metric.ball (0 : E) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoeff_eq]
      _ = (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) * (ENNReal.ofReal ρ) ^ k := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ_pos.le]
            ring
  have hsum_lt : (∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m) < ⊤ := by
    have hle :
        (∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (W x ^ (-r)) ∂m) ≤
          (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) *
            ∑' k : ℕ, (ENNReal.ofReal ρ) ^ k := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum hA_bound
    have hgeom : (∑' k : ℕ, (ENNReal.ofReal ρ) ^ k) < ⊤ := by
      rw [ENNReal.tsum_geometric, lt_top_iff_ne_top, ENNReal.inv_ne_top]
      exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ_lt1)).ne'
    have hball_lt : m (Metric.ball (0 : E) 1) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : E) 1).measure_lt_top
    have hC_lt : ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt
    exact hle.trans_lt (ENNReal.mul_lt_top hC_lt hgeom)
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨hB_lt, hsum_lt⟩)

/-- For `q < 1`, the quotients `-c^q / c` are unbounded below at positive densities. -/
theorem negPow_quotient_unbounded_below {q : ℝ} (hq1 : q < 1) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ negPow q c / c < B := by
  set K : ℝ := max 1 (-B + 1)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set c : ℝ := (1 / K) ^ (1 / (1 - q))
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c, hc, ?_⟩
  have hpow : c ^ q / c = K := by
    calc
      c ^ q / c = c ^ q / c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ (q - 1) := (Real.rpow_sub hc q 1).symm
      _ = (1 / K) ^ ((1 / (1 - q)) * (q - 1)) := by
          dsimp only [c]
          rw [← Real.rpow_mul (by positivity)]
      _ = (1 / K) ^ (-1 : ℝ) := by
          congr 1
          field_simp [h1q.ne']
          ring
      _ = K := by rw [Real.rpow_neg_one, one_div, inv_inv]
  change -(c ^ q) / c < B
  rw [neg_div, hpow]
  have hKB : -B + 1 ≤ K := le_max_right _ _
  linarith

/-- `[scalar]` For every `q < 1`, the recession slope of `u ↦ u - u ^ q` equals `1`. -/
theorem slopeInf_id_sub_rpow {q : ℝ} (hq1 : q < 1) :
    Sec2.slopeInf (fun c : ℝ ↦ c - c ^ q) = (1 : EReal) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  apply le_antisymm
  · unfold Sec2.slopeInf
    refine iSup_le fun c ↦ ?_
    have hc : (0 : ℝ) < c := c.2
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [div_le_one hc]
    have hnn : 0 ≤ (c : ℝ) ^ q := Real.rpow_nonneg hc.le q
    linarith
  · have ht : Tendsto (fun c : ℝ ↦ (((c - c ^ q) / c : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
      have hr : Tendsto (fun c : ℝ ↦ (c - c ^ q) / c) atTop (𝓝 (1 : ℝ)) := by
        have hpow : Tendsto (fun c : ℝ ↦ c ^ (q - 1)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(q - 1)) |>.congr fun x ↦ by
            congr 1; ring
        have hsub : Tendsto (fun c : ℝ ↦ 1 - c ^ (q - 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hpow
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
        rw [sub_div, div_self hc.ne']
        congr 1
        calc
          c ^ (q - 1) = c ^ q / c ^ (1 : ℝ) := Real.rpow_sub hc q 1
          _ = c ^ q / c := by rw [Real.rpow_one]
      exact (continuous_coe_real_ereal.tendsto 1).comp hr
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact Sec2.quotient_le_slopeInf (fun u : ℝ ↦ u - u ^ q) hc

/-- A smooth radial power exceeding the moment threshold gives an integrable
reciprocal weight for every shift that makes its minimum strictly positive. -/
theorem smoothPower_shift_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p C0 : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) (hC0 : 0 < α + β + C0) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    Continuous V ∧ (∀ x : E, 0 < V x + C0) ∧
      Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m := by
  intro V
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hV_cont : Continuous V :=
    continuous_const.add (continuous_const.mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr (by positivity)))
  have hW_lo : ∀ x : E, α + β + C0 ≤ V x + C0 := fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    dsimp only [V]
    nlinarith
  have hW_pos : ∀ x : E, 0 < V x + C0 := fun x ↦ hC0.trans_le (hW_lo x)
  have hW_grow : ∀ x : E, β * ‖x‖ ^ p - (-(α + C0)) ≤ V x + C0 := fun x ↦ by
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      calc
        ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
          congr 1; ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    dsimp only [V]
    nlinarith
  have hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    integrable_power_weight_of_growth m hq0 hq1 hC0 hβ hp
      (hV_cont.add continuous_const).aestronglyMeasurable hW_lo hW_grow
  exact ⟨hV_cont, hW_pos, hW_int⟩

end EVIPaper.E6
