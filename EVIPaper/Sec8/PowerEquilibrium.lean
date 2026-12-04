module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HellingerBound
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec3.PowerDivergence
public import EVIPaper.Sec8.EquilibriumDecay
public import EVIPaper.Sec8.PowerVariance

/-! Entropy and distance to equilibrium on the actual SHK measure space. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Sec2 Real Set
open scoped ENNReal

/-- The squared spherical-to-conical distance bound on the probability slice. -/
theorem shk_sq_le_pi_sq_hk {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (ν σ : SHKMeasure X) :
    dist ν σ ^ 2 ≤ Real.pi^2/8 * hkDistance ν.toHKMeasure σ.toHKMeasure^2 := by
  have hs := SHKMeasure.sphere.dist_le_mul_dist_toM ν σ
  change dist ν σ ≤ Real.pi/(2*√2)*dist ν.toHKMeasure σ.toHKMeasure at hs
  rw [HKMeasure.dist_eq_hkDistance] at hs
  have hs2 := pow_le_pow_left₀ dist_nonneg hs 2
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs2
  norm_num at hs2
  exact hs2

/-- Lemma 8.16 and the distance part of Theorem 8.17. The reference probability can
be arbitrary. For uniform reference, `r = volume(K)*ρ` gives the printed volume factor. -/
theorem shk_sq_le_power_gap {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (ref ν : SHKMeasure X) {p : ℝ} (hp : 1 < p)
    (hac : ν.toProbabilityMeasure.toMeasure ≪ ref.toProbabilityMeasure.toMeasure)
    (hm : Integrable (fun x ↦ measureDensity ν.toHKMeasure ref.toProbabilityMeasure.toMeasure x ^ p)
      ref.toProbabilityMeasure.toMeasure) :
    let μ := ref.toProbabilityMeasure.toMeasure
    let r := measureDensity ν.toHKMeasure μ
    let H := ∫ x, (√(r x)-1)^2 ∂μ
    let G := (∫ x, r x ^ p ∂μ)-1
    hkDistance ref.toHKMeasure ν.toHKMeasure ^ 2 ≤ H ∧ (p-1)*H ≤ G ∧
      dist ref ν ^ 2 ≤ Real.pi^2/(8*(p-1))*G := by
  intro μ r H G
  have hr (x : X) : 0 ≤ r x := measureDensity_nonneg _ _ _
  have hi : Integrable r μ := Measure.integrable_toReal_rnDeriv
  have hmass : ∫ x, r x ∂μ = 1 := by
    change ∫ x, (ν.toProbabilityMeasure.toMeasure.rnDeriv μ x).toReal ∂μ = 1
    rw [Measure.integral_toReal_rnDeriv hac]; simp
  have hsqrt : Integrable (fun x ↦ √(r x)) μ := ((integrable_const (1 : ℝ)).add hi).mono'
    (by fun_prop) (by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      change √(r x) ≤ 1+r x
      nlinarith [sq_nonneg (√(r x)-1), Real.sq_sqrt (hr x), hr x])
  have hH : H = 2-2*(∫ x, √(r x) ∂μ) := by
    have he (x : X) : (√(r x)-1)^2 = r x - 2*√(r x) + 1 := by nlinarith [Real.sq_sqrt (hr x)]
    have hsub : Integrable (fun x ↦ r x-2*√(r x)) μ := hi.sub (hsqrt.const_mul _)
    dsimp only [H]; simp_rw [he]
    rw [integral_add hsub (integrable_const (1 : ℝ)), integral_sub hi (hsqrt.const_mul _),
      integral_const_mul, hmass]; simp; ring
  have hHK := E6.hkDistance_sq_ref_le_hellinger μ ν.toHKMeasure
  change hkDistance ref.toHKMeasure ν.toHKMeasure ^ 2 ≤ (μ univ).toReal +
    (ν.toProbabilityMeasure.toMeasure univ).toReal - 2*(∫ x, √(r x) ∂μ) at hHK
  have hHle : hkDistance ref.toHKMeasure ν.toHKMeasure^2 ≤ H := by
    rw [hH]; norm_num [μ] at hHK ⊢; exact hHK
  have hHG := integral_hellinger_le_power_gap μ hp (Filter.Eventually.of_forall hr) hi hmass hm
  refine ⟨hHle, hHG, ?_⟩
  have hpos : 0 < (p-1) := by linarith
  calc dist ref ν ^ 2 ≤ Real.pi^2/8*H := (shk_sq_le_pi_sq_hk ref ν).trans
           (mul_le_mul_of_nonneg_left hHle (by positivity))
       _ ≤ Real.pi^2/8*(G/(p-1)) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mpr
           (by simpa only [mul_comm] using hHG)) (by positivity)
       _ = _ := by field_simp

/-- Uniform probability as an actual point of SHK for a finite nonzero reference. -/
noncomputable def powerEquilibrium {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (hV : 0 < m.real univ) : SHKMeasure X :=
  have hne : m univ ≠ 0 := fun h ↦ by simp [Measure.real, h] at hV
  ⟨⟨(m univ)⁻¹ • m, ⟨by simp [ENNReal.inv_mul_cancel hne (measure_ne_top m univ)]⟩⟩⟩

/-- The density of the uniform equilibrium relative to its finite reference. -/
theorem powerEquilibrium_density {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (m : Measure X) [IsFiniteMeasure m]
    (hV : 0 < m.real univ) :
    measureDensity (powerEquilibrium m hV).toHKMeasure m =ᵐ[m] fun _ ↦ (m.real univ)⁻¹ := by
  have hne : m univ ≠ 0 := fun h ↦ by simp [Measure.real, h] at hV
  have hmul := Measure.rnDeriv_smul_left_of_ne_top m m (r := (m univ)⁻¹) (ENNReal.inv_ne_top.mpr hne)
  filter_upwards [hmul, Measure.rnDeriv_self m] with x hx h1
  change (((m univ)⁻¹ • m).rnDeriv m x).toReal = _
  rw [hx, Pi.smul_apply, h1, smul_eq_mul, mul_one, ENNReal.toReal_inv]
  rfl

/-- Lemma 8.16 and the single-power distance bound with the printed volume factor. -/
theorem power_equilibrium_distance {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (m : Measure X) [IsFiniteMeasure m]
    (hV : 0 < m.real univ) (ν : SHKMeasure X) {p : ℝ} (hp : 1 < p)
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m)
    (hint : Integrable (fun x ↦ measureDensity ν.toHKMeasure m x^p) m) :
    let V := m.real univ
    let eq := powerEquilibrium m hV
    let ρ := measureDensity ν.toHKMeasure m
    let H := ∫ x, (√(ρ x) - (√V)⁻¹)^2 ∂m
    let G := (∫ x, ρ x^p ∂m) - V^(1-p)
    hkDistance ν.toHKMeasure eq.toHKMeasure ^ 2 ≤ H ∧ H ≤ V^(p-1)/(p-1)*G ∧
      dist ν eq ^ 2 ≤ Real.pi^2*V^(p-1)/(8*(p-1))*G := by
  intro V eq ρ H G
  let ref := eq.toProbabilityMeasure.toMeasure
  let r := measureDensity ν.toHKMeasure ref
  have hn x : 0 ≤ ρ x := measureDensity_nonneg _ _ _
  have href : ref = ENNReal.ofReal V⁻¹ • m := by
    change (m univ)⁻¹ • m = _
    rw [ENNReal.ofReal_inv_of_pos hV, show ENNReal.ofReal V = m univ from ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he : r =ᵐ[m] (fun x ↦ V*ρ x) := by
    change (fun x ↦ (ν.toProbabilityMeasure.toMeasure.rnDeriv ref x).toReal) =ᵐ[m] _
    rw [href]; exact Sec3.PowerDivergence.density_uniform m _ hV
  have hpow : (fun x ↦ r x^p) =ᵐ[m] (fun x ↦ V^p*ρ x^p) := by
    filter_upwards [he] with x hx
    rw [hx, Real.mul_rpow hV.le (hn x)]
  have hi : Integrable (fun x ↦ r x^p) ref := by
    rw [href]; exact ((hint.const_mul _).congr hpow.symm).smul_measure ENNReal.ofReal_ne_top
  have hac' : ν.toProbabilityMeasure.toMeasure ≪ ref := by
    rw [href]; exact hac.smul_right (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hV))
  obtain ⟨hhk,hHG,hdist⟩ := shk_sq_le_power_gap eq ν hp hac' hi
  change _ ≤ ∫ x, (√(r x)-1)^2 ∂ref at hhk
  change (p-1)*(∫ x, (√(r x)-1)^2 ∂ref) ≤ (∫ x, r x^p ∂ref)-1 at hHG
  change dist eq ν^2 ≤ _*((∫ x, r x^p ∂ref)-1) at hdist
  have hscale : V^(p-1)*V^(1-p) = 1 := by rw [← Real.rpow_add hV, show p-1+(1-p)=0 by ring, Real.rpow_zero]
  have henergy : (∫ x, r x^p ∂ref)-1 = V^(p-1)*G := by
    rw [href, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hV).le, smul_eq_mul,
      integral_congr_ae hpow, integral_const_mul]
    change V⁻¹ * (V^p * _) - 1 = V^(p-1)*(_-V^(1-p))
    rw [mul_sub, hscale, Real.rpow_sub hV, Real.rpow_one]; ring
  have hpoint : (fun x ↦ (√(r x)-1)^2) =ᵐ[m] fun x ↦ V*(√(ρ x)-(√V)⁻¹)^2 := by
    filter_upwards [he] with x hx
    rw [hx, Real.sqrt_mul hV.le]
    have hs := Real.sqrt_pos.mpr hV
    calc (√V*√(ρ x)-1)^2 = (√V*(√(ρ x)-(√V)⁻¹))^2 := by rw [mul_sub, mul_inv_cancel₀ hs.ne']
         _ = _ := by rw [mul_pow, Real.sq_sqrt hV.le]
  have hhel : (∫ x, (√(r x)-1)^2 ∂ref) = H := by
    rw [href, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hV).le, smul_eq_mul,
      integral_congr_ae hpoint, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [hhel] at hhk hHG
  rw [henergy] at hHG hdist
  rw [dist_comm, hkDistance_comm]
  refine ⟨hhk, ?_, ?_⟩
  · have hh := (le_div_iff₀ (sub_pos.mpr hp)).2 (show H*(p-1) ≤ _ by simpa only [mul_comm H] using hHG)
    exact hh.trans_eq (by ring)
  · exact hdist.trans_eq (by ring)

/-- The Hellinger integral is controlled by the full energy gap, with the coefficient
of any chosen term of the energy. -/
theorem power_equilibrium_sum_hellinger {X ι : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] [Fintype ι]
    (m : Measure X) [IsFiniteMeasure m] (hV : 0 < m.real univ) (ν : SHKMeasure X)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m)
    (hm : ∀ i, Integrable (fun x ↦ measureDensity ν.toHKMeasure m x^p i) m) (i : ι) :
    let V := m.real univ
    let ρ := measureDensity ν.toHKMeasure m
    let H := ∫ x, (√(ρ x) - (√V)⁻¹)^2 ∂m
    let G := ∑ j, α j*((∫ x, ρ x^p j ∂m)-V^(1-p j))
    H ≤ V^(p i-1)/(α i*(p i-1))*G := by
  intro V ρ H G
  let g j := (∫ x, ρ x^p j ∂m)-V^(1-p j)
  have hH j : H ≤ V^(p j-1)/(p j-1)*g j :=
    (power_equilibrium_distance m hV ν (hp j) hac (hm j)).2.1
  have hH0 : 0 ≤ H := integral_nonneg fun _ ↦ sq_nonneg _
  have hnon j : 0 ≤ α j*g j := by
    have hc : 0 < V^(p j-1)/(p j-1) := div_pos (Real.rpow_pos_of_pos hV _) (sub_pos.mpr (hp j))
    exact mul_nonneg (hα j).le (nonneg_of_mul_nonneg_right (hH0.trans (hH j)) hc)
  have hterm : α i*g i ≤ G := Finset.single_le_sum (fun j _ ↦ hnon j) (Finset.mem_univ i)
  have hgi := (le_div_iff₀ (hα i)).mpr (show g i * α i ≤ G by rwa [mul_comm])
  have hc : 0 ≤ V^(p i-1)/(p i-1) := (div_pos (Real.rpow_pos_of_pos hV _) (sub_pos.mpr (hp i))).le
  calc H ≤ V^(p i-1)/(p i-1)*(G/α i) := (hH i).trans (mul_le_mul_of_nonneg_left hgi hc)
       _ = _ := by field_simp [(hα i).ne', (sub_pos.mpr (hp i)).ne']

/-- The distance estimates for each term measured against the full sum of energy gaps. -/
theorem power_equilibrium_sum_distance {X ι : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] [Fintype ι]
    (m : Measure X) [IsFiniteMeasure m] (hV : 0 < m.real univ) (ν : SHKMeasure X)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m)
    (hm : ∀ i, Integrable (fun x ↦ measureDensity ν.toHKMeasure m x^p i) m) (i : ι) :
    let V := m.real univ
    let eq := powerEquilibrium m hV
    let G := ∑ j, α j*((∫ x, measureDensity ν.toHKMeasure m x^p j ∂m)-V^(1-p j))
    dist ν eq^2 ≤ Real.pi^2/8*hkDistance ν.toHKMeasure eq.toHKMeasure^2 ∧
    Real.pi^2/8*hkDistance ν.toHKMeasure eq.toHKMeasure^2 ≤
      Real.pi^2*V^(p i-1)/(8*α i*(p i-1))*G := by
  intro V eq G
  have hk := (power_equilibrium_distance m hV ν (hp i) hac (hm i)).1
  have hH := power_equilibrium_sum_hellinger m hV ν hα hp hac hm i
  refine ⟨shk_sq_le_pi_sq_hk ν eq, ?_⟩
  calc _ ≤ Real.pi^2/8 * (V^(p i-1)/(α i*(p i-1))*G) :=
         mul_le_mul_of_nonneg_left (hk.trans hH) (by positivity)
       _ = _ := by field_simp [(hα i).ne', (sub_pos.mpr (hp i)).ne']

/-- Cauchy–Schwarz bounds the squared L¹ distance of two probability densities by
four times their squared Hellinger integral. The reference measure is arbitrary. -/
theorem density_l1_sq_le_four_hellinger {X : Type*} [MeasurableSpace X] (m : Measure X)
    {f g : X → ℝ} (hf : Integrable f m) (hg : Integrable g m)
    (hf0 : 0 ≤ᵐ[m] f) (hg0 : 0 ≤ᵐ[m] g)
    (hfm : (∫ x, f x ∂m) = 1) (hgm : (∫ x, g x ∂m) = 1) :
    (∫ x, |f x - g x| ∂m)^2 ≤ 4 * ∫ x, (√(f x) - √(g x))^2 ∂m := by
  have sqrt_mem {u : X → ℝ} (hu : Integrable u m) (hu0 : 0 ≤ᵐ[m] u) :
      MemLp (fun x ↦ √(u x)) 2 m :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable)).2
      (hu.congr (hu0.mono fun _ hx ↦ (Real.sq_sqrt hx).symm))
  let a x := √(f x) - √(g x)
  let b x := √(f x) + √(g x)
  have ha : MemLp a 2 m := (sqrt_mem hf hf0).sub (sqrt_mem hg hg0)
  have hb : MemLp b 2 m := (sqrt_mem hf hf0).add (sqrt_mem hg hg0)
  have hab : (∫ x, |f x - g x| ∂m) = ∫ x, ‖a x‖ * ‖b x‖ ∂m := by
    apply integral_congr_ae
    filter_upwards [hf0, hg0] with x hfx hgx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    exact congrArg abs (by dsimp [a, b]; nlinarith [Real.sq_sqrt hfx, Real.sq_sqrt hgx])
  have hcs : (∫ x, |f x - g x| ∂m) ≤ √(∫ x, a x^2 ∂m) * √(∫ x, b x^2 ∂m) := by
    rw [hab]
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow, one_div] using
      integral_mul_norm_le_Lp_mul_Lq (f := a) (g := b) (μ := m) Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using ha)
        (by simpa only [ENNReal.ofReal_ofNat] using hb)
  have hb4 : (∫ x, b x^2 ∂m) ≤ 4 := by
    calc (∫ x, b x^2 ∂m) ≤ ∫ x, 2 * (f x + g x) ∂m := by
           apply integral_mono_ae hb.integrable_sq ((hf.add hg).const_mul 2)
           filter_upwards [hf0, hg0] with x hfx hgx
           dsimp [b]
           nlinarith [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt hfx, Real.sq_sqrt hgx]
         _ = 4 := by rw [integral_const_mul, integral_add hf hg, hfm, hgm]; norm_num
  have ha0 : 0 ≤ ∫ x, a x^2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
  have hb0 : 0 ≤ ∫ x, b x^2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
  have hs := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs 2
  rw [mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hb0] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hb4 ha0).trans_eq (mul_comm _ _))

end EVIPaper.Sec8
