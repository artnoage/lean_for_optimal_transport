module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxScalarConvexity
public import EVIPaper.Found.E.HopfLaxStaticDensity
public import EVIPaper.Found.R.ConvexEndpointBounds
public import EVIPaper.Found.R.EnergyMinorant
import Mathlib.Tactic

/-! codex. Closing the characteristic energy chord at a regular, singular, or
collapsed endpoint. The singular estimate uses the recession slope. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : Measure V} [m.IsAddHaarMeasure]
  {u v : V → EReal} {s i : ℝ} {x : V} {F : ℝ → ℝ}

/-- The three bounds for the specific energy at an endpoint. At a collapsed point the
interior Jacobian is one. On a regular fibre use the incoming specific energy. A point
arriving in the endpoint singular carrier may use the recession slope. -/
def HopfLaxEndpointEnergyBound (s i : ℝ) (u v : V → EReal) (x : V)
    (F : ℝ → ℝ) (c p : ℝ) : Prop :=
  let q := fun r ↦ hopfLaxCharacteristicGrowth s r u x
  let J := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
  (q i = 0 ∧ ∀ r ∈ Ioo (0 : ℝ) 1, J r = 1) ∨
  (hopfLaxCharFactor (i-s) (forwardHopfLax s u x).toReal ≠ 0 ∧ 0 < J i ∧
    F (c * q i ^ 2 / J i) / (c * q i ^ 2 / J i) ≤ p) ∨ Sec2.slopeInf F ≤ (p : EReal)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem characteristic_mass_continuous (s : ℝ) (u : V → EReal) (x : V) (c : ℝ) :
    Continuous (fun r ↦ c * hopfLaxCharacteristicGrowth s r u x ^ 2) := by
  simp only [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, hopfLaxCharFactor]
  fun_prop

private theorem eventually_lt_of_upper_limit {l : Filter ℝ} {f g : ℝ → ℝ} {a b z : ℝ}
    (hle : f ≤ᶠ[l] g) (hg : Tendsto g l (𝓝 a)) (hab : a ≤ b) (hz : b < z) :
    ∀ᶠ r in l, f r < z := by
  filter_upwards [hle, hg.eventually_lt_const (hab.trans_lt hz)] with r hr hr'
  exact hr.trans_lt hr'

/-- The Jacobian times the density energy, with its quadratic correction, has the
claimed one-sided upper bound at each of the three kinds of endpoint. -/
theorem hopfLaxCharacteristic_energy_endpoint_upper
    (hs : 0 < s) (hs' : s < 1) (hi : i ∈ Icc 0 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    (hx : x ∈ hopfLaxDifferentiabilitySet m s u v) (hF : Sec2.IsEnergyDensity F)
    (lam : ℝ) {c p : ℝ} (hc : 0 < c) (hb : HopfLaxEndpointEnergyBound s i u v x F c p) :
    let W := fun r ↦ c * hopfLaxCharacteristicGrowth s r u x ^ 2
    let J := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
    ∀ z > W i * (p - lam / 2), ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] i,
      J r * F (W r / J r) - lam / 2 * W r < z := by
  intro W J z hz
  let l := 𝓝[Ioo (0 : ℝ) 1] i
  have hW : Tendsto W l (𝓝 (W i)) := (characteristic_mass_continuous s u x c).continuousAt
    |>.continuousWithinAt
  have hW0 (r : ℝ) : 0 ≤ W r := mul_nonneg hc.le (sq_nonneg _)
  have hFc := hF.convexOn.continuousOn_Ici hF.continuousWithinAt_zero
  have hwi : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  rcases hb with ⟨hzero, hstatic⟩ | ⟨hfac, hj, hratio⟩ | hinf
  · have hWi : W i = 0 := by simp [W, hzero]
    have hF0 : Tendsto (fun r ↦ F (W r)) l (𝓝 (F (W i))) :=
      (hFc _ (hW0 i)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hW, Eventually.of_forall hW0⟩)
    refine eventually_lt_of_upper_limit ?_ (hF0.sub
      ((tendsto_const_nhds (x := lam/2)).mul hW)) ?_ hz
    · filter_upwards [hwi] with r hr
      simp [show J r = 1 from hstatic r hr]
    · simp [hWi, hF.map_zero]
  · have hJ := (hopfLaxCharacteristicJacobian_limit_nonneg hs hs' hi hu huv hx hfac).1
    change Tendsto J l (𝓝 (J i)) at hJ
    have hWpos : 0 < W i := by
      have hfpos := (hopfLaxCharFactor_forward_nonneg hs hs' hi hu x).lt_of_ne' hfac
      exact mul_pos hc (sq_pos_of_pos (hopfLaxCharGrowth_pos _ hfpos))
    have hd := div_pos hWpos hj
    have harg : Tendsto (fun r ↦ W r / J r) l (𝓝[Ici 0] (W i / J i)) := by
      apply tendsto_nhdsWithin_iff.mpr ⟨hW.div hJ hj.ne', ?_⟩
      filter_upwards [hwi] with r hr
      exact div_nonneg (hW0 _) (hopfLaxCharacteristicJacobian_pos hs hs' hr.1 hr.2 hu huv hx).le
    have hval := (hFc _ hd.le).tendsto.comp harg
    apply eventually_lt_of_upper_limit (Eventually.of_forall fun _ ↦ le_rfl)
      ((hJ.mul hval).sub ((tendsto_const_nhds (x := lam/2)).mul hW)) _ hz
    change F (W i / J i) / (W i / J i) ≤ p at hratio
    have hE := (div_le_iff₀ hd).mp hratio
    have hE' := (le_div_iff₀ hj).mp (show F (W i/J i) ≤ p*W i/J i by
      simpa [mul_div_assoc] using hE)
    linarith
  · apply eventually_lt_of_upper_limit _ (hW.mul (tendsto_const_nhds (x := p-lam/2))) le_rfl hz
    filter_upwards [hwi] with r hr
    have hJ := hopfLaxCharacteristicJacobian_pos hs hs' hr.1 hr.2 hu huv hx
    have hupper := Sec2.le_mul_of_slopeInf_le hF.map_zero hinf (div_nonneg (hW0 r) hJ.le)
    change F (W r / J r) ≤ p * (W r / J r) at hupper
    have hprod := (le_div_iff₀ hJ).mp (show F (W r/J r) ≤ p * W r / J r by
      simpa [mul_div_assoc] using hupper)
    linarith

/-- The specific energy at the interior source lies below the chord of the two
endpoint values weighted by the squared growth, with the LMS mass correction. -/
theorem hopfLaxCharacteristic_specificEnergy_chord
    (hs : 0 < s) (hs' : s < 1) (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (huv : v ≤ forwardHopfLax 1 u) (hd : 0 < Module.finrank ℝ V)
    (hx : x ∈ hopfLaxRationalDifferentiabilitySet m s u v) (hF : Sec2.IsEnergyDensity F)
    {lam c p₀ p₁ : ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ V) lam F) (hc : 0 < c)
    (h₀ : HopfLaxEndpointEnergyBound s 0 u v x F c p₀)
    (h₁ : HopfLaxEndpointEnergyBound s 1 u v x F c p₁) :
    F c / c - lam / 2 ≤
      (1-s) * (hopfLaxCharacteristicGrowth s 0 u x ^ 2 * (p₀-lam/2)) +
      s * (hopfLaxCharacteristicGrowth s 1 u x ^ 2 * (p₁-lam/2)) := by
  have h := convexOn_le_endpoint_chord
    (convexOn_hopfLaxCharacteristic_densityIntegrand hs hs' hu huv hd hx hLMS hc)
    (hopfLaxCharacteristic_energy_endpoint_upper hs hs' (left_mem_Icc.mpr zero_le_one)
      hu huv hx.1 hF lam hc h₀)
    (hopfLaxCharacteristic_energy_endpoint_upper hs hs' (right_mem_Icc.mpr zero_le_one)
      hu huv hx.1 hF lam hc h₁) hs hs'
  simp only [hopfLaxCharacteristicGrowth_self, one_pow, mul_one,
    hopfLaxCharacteristicJacobian_self hx.1.1, div_one, one_mul] at h
  rw [sub_le_iff_le_add, div_le_iff₀ hc]
  linarith only [h]

end EVIPaper
