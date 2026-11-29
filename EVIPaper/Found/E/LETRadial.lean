module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETScaling
public import EVIPaper.Found.E.Scaling

/-! codex. Equality of the LET minimum and squared cone distance on a common
measure ray, with the unique minimizing plan on the ordinary product space. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

variable {X : Type*}

/-- The unit-scale transport cost vanishes exactly on the diagonal of a metric base. -/
theorem cost_eq_zero_iff [MetricSpace X] (z : X × X) : cost z = 0 ↔ z.1 = z.2 := by
  constructor
  · intro h
    by_contra hne
    have hpos := dist_pos.mpr hne
    by_cases hshort : dist z.1 z.2 < Real.pi / 2
    · have hp := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hshort⟩
      have hc : Real.cos (dist z.1 z.2) < 1 := by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by norm_num : (0 : ℝ) ≤ 0)
          hshort.le hpos
      have hlog := Real.log_neg hp hc
      have : 0 < cost z := by
        rw [cost, ite_eq_left hshort, ENNReal.ofReal_pos]
        linarith
      exact this.ne' h
    · simp [cost, hshort] at h
  · intro h
    simp [cost, h, Real.pi_pos]

variable [MeasurableSpace X]

/-- The diagonal base plan transports a finite measure to itself at zero LET cost. -/
theorem objective_diagonal [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : FiniteMeasure X) : objective μ μ (μ.map (fun x : X ↦ (x, x))) = 0 := by
  let d := fun x : X ↦ (x, x)
  have hd : Measurable d := measurable_id.prodMk measurable_id
  have hf : ((μ.map d : FiniteMeasure (X × X)) : Measure (X × X)).fst = (μ : Measure X) := by
    rw [FiniteMeasure.toMeasure_map, Measure.fst, Measure.map_map measurable_fst hd]
    exact Measure.map_id
  have hs : ((μ.map d : FiniteMeasure (X × X)) : Measure (X × X)).snd = (μ : Measure X) := by
    rw [FiniteMeasure.toMeasure_map, Measure.snd, Measure.map_map measurable_snd hd]
    exact Measure.map_id
  change objective μ μ (μ.map d) = 0
  rw [objective, hf, hs, FiniteMeasure.toMeasure_map, lintegral_map measurable_cost hd]
  simp [cost, d, Real.pi_pos]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Equality in both the marginal entropy and the transport term determines the entire plan. -/
theorem objective_self_eq_zero_iff (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    objective μ μ γ = 0 ↔ γ = μ.map (fun x : X ↦ (x, x)) := by
  constructor
  · intro h
    simp only [objective, add_eq_zero, klDiv_eq_zero_iff] at h
    let d := fun x : X ↦ (x, x)
    have hd : Measurable d := measurable_id.prodMk measurable_id
    apply FiniteMeasure.toMeasure_injective
    calc
      (γ : Measure (X × X)) = (γ : Measure (X × X)).map id := Measure.map_id.symm
      _ = (γ : Measure (X × X)).map (d ∘ Prod.fst) := by
        apply Measure.map_congr
        filter_upwards [(lintegral_eq_zero_iff measurable_cost).mp h.2] with z hz
        exact Prod.ext rfl ((cost_eq_zero_iff z).mp hz).symm
      _ = (γ : Measure (X × X)).fst.map d := (Measure.map_map hd measurable_fst).symm
      _ = (μ : Measure X).map d := by rw [h.1.1]
  · rintro rfl
    exact objective_diagonal μ

/-- Between two multiples of one finite measure, the product-scaled diagonal is the
unique minimizing base-space plan. This includes both zero-radius cases and a zero measure. -/
theorem minimizes_iff_eq_scaled_diagonal (μ : FiniteMeasure X) (r s : ℝ≥0)
    (γ : FiniteMeasure (X × X)) :
    (∀ π, objective (r ^ 2 • μ) (s ^ 2 • μ) γ ≤ objective (r ^ 2 • μ) (s ^ 2 • μ) π) ↔
      γ = (r * s) • μ.map (fun x : X ↦ (x, x)) := by
  by_cases hc : r * s = 0
  · have hz : r ^ 2 • μ = 0 ∨ s ^ 2 • μ = 0 := by
      rcases mul_eq_zero.mp hc with hr | hs <;> simp [*]
    simpa only [hc, zero_smul] using minimizes_iff_eq_zero_of_zero_endpoint hz γ
  constructor
  · intro hmin
    obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp hc
    have hback (t : ℝ≥0) (ht : t ≠ 0) : t⁻¹ ^ 2 • (t ^ 2 • μ) = μ := by
      rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht), one_smul]
    have hunscaled := minimizes_scale hmin r⁻¹ s⁻¹
    rw [hback r hr, hback s hs] at hunscaled
    have h := hunscaled (μ.map (fun x : X ↦ (x, x)))
    rw [objective_diagonal, le_zero_iff, objective_self_eq_zero_iff] at h
    rw [← h, smul_smul, mul_mul_mul_comm r s r⁻¹ s⁻¹, mul_inv_cancel₀ hr,
      mul_inv_cancel₀ hs, one_mul, one_smul]
  · rintro rfl
    apply minimizes_scale
    intro π
    rw [objective_diagonal]
    exact bot_le

/-- On this ray the LET optimizer realizes the squared distance defined independently
by the infimum over finite cone plans. -/
theorem objective_scaled_diagonal_eq_hkDistance_sq (μ : HKMeasure X) (r s : ℝ≥0) :
    objective (μ.scaleRadius r).toFiniteMeasure (μ.scaleRadius s).toFiniteMeasure
        ((r * s) • μ.toFiniteMeasure.map (fun x : X ↦ (x, x))) =
      ENNReal.ofReal (hkDistance (μ.scaleRadius r) (μ.scaleRadius s) ^ 2) := by
  rw [hkDistance_sq]
  have h := objective_scale μ.toFiniteMeasure μ.toFiniteMeasure
    (μ.toFiniteMeasure.map (fun x : X ↦ (x, x))) r s
  have hc := hkCostInf_scaleRadius_balance μ μ r s
  rw [objective_diagonal, mul_zero, zero_add] at h
  rw [hkCostInf_self, mul_zero, zero_add] at hc
  have hm := measure_ne_top (μ.toFiniteMeasure : Measure X) univ
  have hf := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := r * s)) (ENNReal.add_ne_top.mpr ⟨hm, hm⟩)
  exact (WithTop.add_right_inj hf).mp (h.trans hc.symm)

/-- The ordinary LET minimum on a measure ray equals `(r - s)² μ(X)`. -/
theorem isLeast_objective_on_ray (μ : HKMeasure X) (r s : ℝ≥0) :
    IsLeast (range (objective (μ.scaleRadius r).toFiniteMeasure (μ.scaleRadius s).toFiniteMeasure))
      (ENNReal.ofReal (((r : ℝ) - s) ^ 2 * ((μ.toFiniteMeasure : Measure X) univ).toReal)) := by
  have h := objective_scaled_diagonal_eq_hkDistance_sq μ r s
  rw [hkDistance_scaleRadius_same, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  rw [← h]
  exact (minimizes_iff_eq_scaled_diagonal μ.toFiniteMeasure r s _).mpr rfl π

end EVIPaper.LogEntropyTransport
