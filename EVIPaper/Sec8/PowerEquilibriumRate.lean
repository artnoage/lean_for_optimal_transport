module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PowerPressureVariance
public import EVIPaper.Sec8.PowerVariance
import Mathlib.Tactic

/-! The printed exponential rate obtained from the pressure and variance estimates.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.PowerEquilibriumRate

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace
open PowerPressureInverse

/-- Lemma 8.15 in volume normalization, for densities of mass one. -/
theorem variance_volume {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (hV : 0 < m.real univ) {ρ : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ m)
    (hmass : ∫ x, ρ x ∂m = 1) {p : ℝ} (hp : 1 < p)
    (hLp : MemLp (fun x ↦ ρ x^(p-1/2)) 2 m) :
    let V := m.real univ
    let f x := ρ x^(p-1/2)
    (∫ x, ρ x^p ∂m)-V^(1-p) ≤
      max (1/2) (p-1)*V^(p-1)*(∫ x, (f x-(∫ z, f z ∂m)/V)^2 ∂m) := by
  intro V f
  let μ := ENNReal.ofReal V⁻¹ • m
  have hn : ENNReal.ofReal V = m univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  let _ : IsProbabilityMeasure μ := ⟨by
    change ENNReal.ofReal (V⁻¹) * m univ = 1
    rw [ENNReal.ofReal_inv_of_pos (show 0<V from hV), ← hn]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hV) ENNReal.ofReal_ne_top⟩
  let r x := V*ρ x
  let q := p-1/2
  have hr x : 0 ≤ r x := mul_nonneg hV.le (hρ x)
  have he (a : ℝ) (x : X) : r x^a = V^a*ρ x^a := Real.mul_rpow hV.le (hρ x)
  have hs (g : X → ℝ) : ∫ x, g x ∂μ = V⁻¹*∫ x, g x ∂m := by
    dsimp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hV).le, smul_eq_mul]
  have hmass' : ∫ x, r x ∂μ = 1 := by rw [hs]; dsimp only [r]; rw [integral_const_mul, hmass, mul_one, inv_mul_cancel₀ hV.ne']
  have hLp' : MemLp (fun x ↦ r x^q) 2 μ := by
    simp_rw [he q]; exact (hLp.const_mul (V^q)).smul_measure ENNReal.ofReal_ne_top
  have H := power_variance μ hp (ae_of_all _ hr) ((hi.const_mul V).smul_measure ENNReal.ofReal_ne_top) hmass' hLp'
  let a := (∫ z, f z ∂m)/V
  have hmean : ∫ z, r z^q ∂μ = V^q*a := by
    rw [hs]; simp_rw [he q]; rw [integral_const_mul]
    change V⁻¹*(V^q*_) = V^q*(_/V); ring
  have hv : (∫ x, (r x^q-(∫ z, r z^q ∂μ))^2 ∂μ) =
      (V^(p-1)*V^(p-1))*(∫ x, (f x-a)^2 ∂m) := by
    rw [hmean, hs]
    have hpt x : (r x^q-V^q*a)^2 = (V^q)^2*(f x-a)^2 := by rw [he, ← mul_sub, mul_pow]
    have hcoef : V⁻¹*(V^q)^2 = V^(p-1)*V^(p-1) := by
      calc _ = V^((-1:ℝ)+q*2) := by rw [Real.rpow_add hV, Real.rpow_neg_one, Real.rpow_mul hV.le, Real.rpow_two]
           _ = V^((p-1)+(p-1)) := by congr 1; dsimp [q]; ring
           _ = _ := Real.rpow_add hV _ _
    simp_rw [hpt]; rw [integral_const_mul, ← mul_assoc, hcoef]
  have hm : (∫ x, r x^p ∂μ)-1 = V^(p-1)*((∫ x, ρ x^p ∂m)-V^(1-p)) := by
    rw [hs]; simp_rw [he p]; rw [integral_const_mul, mul_sub,
      ← Real.rpow_add hV, show p-1+(1-p)=0 by ring, Real.rpow_zero, Real.rpow_sub hV, Real.rpow_one]
    ring
  change (∫ x, r x^p ∂μ)-1 ≤ max (1/2) (p-1)*(∫ x, (r x^q-(∫ z, r z^q ∂μ))^2 ∂μ) at H
  rw [hm, hv] at H
  apply le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hV (p-1))
  exact H.trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The $κ$ of Theorem 8.17. Here $C$ denotes the squared Poincaré constant. -/
noncomputable def rate (α p : ι → ℝ) (V C : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦
    4*α i*(p i)^2*(p i-1)^2/((2*p i-1)^2*max (1/2) (p i-1)*V^(p i-1)))/C

theorem rate_pos {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {V C : ℝ} (hV : 0 < V) (hC : 0 < C) : 0 < rate α p V C := by
  apply div_pos _ hC
  apply (Finset.lt_inf'_iff _).mpr
  intro i _
  have h₁ := hα i
  have h₂ : 0 < p i-1 := sub_pos.mpr (hp i)
  have h₃ : 0 < 2*p i-1 := by linarith [hp i]
  have h₄ : 0 < p i := by linarith [hp i]
  positivity

theorem rate_term_le {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {V C : ℝ} (hV : 0 < V) (hC : 0 < C) (i : ι) :
    rate α p V C * (α i*(max (1/2) (p i-1)*V^(p i-1))) ≤ weight α p i^2 / C := by
  let A := α i
  let q := p i
  let B := max (1/2) (q-1)*V^(q-1)
  have hq : 0 < q-1/2 := by dsimp [q]; linarith [hp i]
  have hB : 0 < B := by dsimp [B]; positivity
  have hw : 4*A*q^2*(q-1)^2/((2*q-1)^2*max (1/2) (q-1)*V^(q-1)) * (A*B) = weight α p i^2 := by
    change 4*A*q^2*(q-1)^2/((2*q-1)^2*max (1/2) (q-1)*V^(q-1))*(A*B) = (A*(q-1)*q/(q-1/2))^2
    rw [mul_assoc ((2*q-1)^2), show 2*q-1 = 2*(q-1/2) by ring]
    change _ / ((2*(q-1/2))^2*B)*(A*B) = _
    generalize q-1/2 = z at hq ⊢
    field_simp [hB.ne', hq.ne']; ring
  have hmin := Finset.inf'_le (fun j ↦ 4*α j*(p j)^2*(p j-1)^2/((2*p j-1)^2*max (1/2) (p j-1)*V^(p j-1))) (Finset.mem_univ i)
  change (_ / C)*(A*B) ≤ _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hmin (mul_pos (hα i) hB).le).trans_eq hw) hC.le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Squared Poincaré constant of Lemma 8.14. -/
noncomputable def poincareConstant (d : ℕ) (K : Set V) : ℝ := 2^(d-1)*diam K^2

theorem poincareConstant_pos {K : Set V} (hK : IsCompact K) (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ V) : 0 < poincareConstant (Module.finrank ℝ V) K := by
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  have hn : K.Nontrivial := by
    by_contra h
    have hz := (Set.not_nontrivial_iff.mp h).measure_zero (volume : Measure V)
    simp [Measure.real, hz] at hvol
  have hD := Metric.diam_pos hn hK.isBounded
  unfold poincareConstant; positivity

/-- Step 4 of Theorem 8.17. The energy gap is controlled by the weighted
squared norm of the field representing the actual weak pressure gradient. -/
theorem spatial_gap {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hvol : 0 < volume.real K)
    (hd : 1 ≤ Module.finrank ℝ V) {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i)
    {ρ : K → ℝ} {v : K → V} (hρ : ∀ x, 0 ≤ ρ x) :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    let w x := powerPressure α p (ρ x)
    Integrable ρ ref → (∫ x, ρ x ∂ref) = 1 → (∀ i, Integrable (fun x ↦ ρ x^p i) ref) →
    Integrable w ref → Integrable (fun x ↦ ρ x • v x) ref → Integrable (fun x ↦ ρ x*‖v x‖^2) ref →
    (∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref w ξ = ∫ x : K, ⟪ρ x • v x, ξ x⟫_ℝ ∂ref) →
    rate α p (volume.real K) (poincareConstant (Module.finrank ℝ V) K) *
      ((∫ x, powerE α p (ρ x) ∂ref) - ∑ i, α i*(volume.real K)^(1-p i)) ≤
      ∫ x, ρ x*‖v x‖^2 ∂ref := by
  intro ref w hi hmass hm hiw him hiq hweak
  let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
  let V₀ := volume.real K
  let C := poincareConstant (Module.finrank ℝ V) K
  let a := rate α p V₀ C
  have hC : 0 < C := poincareConstant_pos hK hvol hd
  have ha : 0 < a := rate_pos hα hp hvol hC
  have href : ref.real univ = V₀ := by
    dsimp [ref, V₀, Measure.real]; rw [comap_subtype_coe_apply hK.measurableSet, Subtype.coe_image_univ]
  obtain ⟨hlp,hvar⟩ := PowerPressureVariance.spatial hK hc hvol hd hα hp hρ hi hiw him hiq hweak
  let vᵢ i x := ρ x^(p i-1/2)
  let A i := ∫ x, (vᵢ i x - (∫ z, vᵢ i z ∂ref)/V₀)^2 ∂ref
  let G i := (∫ x, ρ x^p i ∂ref)-V₀^(1-p i)
  have he :
      (∫ x, powerE α p (ρ x) ∂ref)-(∑ i, α i*V₀^(1-p i)) = ∑ i, α i*G i := by
    change (∫ x, ∑ i, α i*ρ x^p i ∂ref)-_ = _
    rw [integral_finsetSum Finset.univ (f := fun i x ↦ α i*ρ x^p i) (fun i _ ↦ (hm i).const_mul _),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; dsimp only [G]; rw [integral_const_mul, mul_sub]
  rw [he, Finset.mul_sum]
  have hterm i : a*(α i*G i) ≤ weight α p i^2*A i/C := by
    have ht := variance_volume ref (href ▸ hvol) hρ hi hmass (hp i) (hlp i)
    dsimp only at ht; rw [href] at ht
    have hx : G i ≤ max (1/2) (p i-1)*V₀^(p i-1)*A i := ht
    have hnn : 0 ≤ A i := integral_nonneg fun _ ↦ sq_nonneg _
    calc a*(α i*G i) ≤ a*(α i*(max (1/2) (p i-1)*V₀^(p i-1)*A i)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (hα i).le) ha.le
         _ = (a*(α i*(max (1/2) (p i-1)*V₀^(p i-1))))*A i := by ring
         _ ≤ (weight α p i^2/C)*A i := mul_le_mul_of_nonneg_right (rate_term_le hα hp hvol hC i) hnn
         _ = _ := by ring
  apply (Finset.sum_le_sum (fun i _ ↦ hterm i)).trans
  rw [← Finset.sum_div, div_le_iff₀ hC, mul_comm _ C]
  exact hvar

end EVIPaper.Sec8.PowerEquilibriumRate
