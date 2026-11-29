module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.R.ProfileTargetVariation
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-!
# Integration of the marginal labels in the HK profile comparison

A plan transports its first weighted marginal to its second. Saturation of the
contact inequality only on the diagonal makes the threshold sets invariant,
including the selected part of each equality set. The target-label bounds and
the reciprocal source inequality are inputs from first variation.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Filter MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

private theorem const_mul_le_weight {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    {u : X → ℝ} {c : ℝ} (hle : ∀ᵐ x ∂μ, x ∈ A → c ≤ u x) :
    ENNReal.ofReal c * μ A ≤ μ.withDensity (fun x ↦ ENNReal.ofReal (u x)) A := by
  rw [withDensity_apply _ hA, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_iff' hA).mpr
    (hle.mono fun x hx hxA ↦ ENNReal.ofReal_le_ofReal (hx hxA)))

private theorem weight_le_const_mul {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    {u : X → ℝ} {c : ℝ} (hle : ∀ᵐ x ∂μ, x ∈ A → u x ≤ c) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (u x)) A ≤ ENNReal.ofReal c * μ A := by
  rw [withDensity_apply _ hA, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_iff' hA).mpr
    (hle.mono fun x hx hxA ↦ ENNReal.ofReal_le_ofReal (hx hxA)))

/-- If every density deficit belongs to a measurable set on which the reverse
inequality holds, the mass comparison on that single set rules out all deficits. -/
private theorem density_le_of_test_set {m : Measure X} {s b : X → ℝ≥0∞}
    (hb : Measurable b) [IsFiniteMeasure (m.withDensity s)] {A : Set X}
    (hA : MeasurableSet A) (hon : ∀ᵐ x ∂m, x ∈ A → s x ≤ b x)
    (hdef : ∀ᵐ x ∂m, s x < b x → x ∈ A)
    (hmass : m.withDensity b A ≤ m.withDensity s A) : b ≤ᵐ[m] s := by
  have hfin : (∫⁻ x in A, s x ∂m) ≠ ⊤ :=
    (withDensity_apply s hA) ▸ measure_ne_top (m.withDensity s) A
  rw [withDensity_apply _ hA, withDensity_apply _ hA] at hmass
  have heq := ae_eq_of_ae_le_of_lintegral_le ((ae_restrict_iff' hA).mpr hon)
    hfin hb.aemeasurable hmass
  filter_upwards [(ae_restrict_iff' hA).mp heq, hdef] with x hx hD
  exact le_of_not_gt fun hlt ↦ hlt.ne (hx (hD hlt))

private theorem recip_mul {k : ℝ} (hk : 0 < k) :
    ENNReal.ofReal (1/k) * ENNReal.ofReal k = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hk.ne', ENNReal.ofReal_one]

private theorem scale_profile_mass {k : ℝ} (hk : 0 < k) (a : ℝ≥0∞) :
    ENNReal.ofReal (1/k) * (ENNReal.ofReal k ^ 2 * a) = ENNReal.ofReal k * a := by
  rw [pow_two, mul_assoc (ENNReal.ofReal k), ← mul_assoc, recip_mul hk, one_mul]

private theorem cancel_profile_scale {k : ℝ} (hk : 0 < k) {a b : ℝ≥0∞}
    (h : ENNReal.ofReal k * a ≤ ENNReal.ofReal k * b) : a ≤ b := by
  simpa only [← mul_assoc, recip_mul hk, one_mul] using
    (mul_le_mul_right h (ENNReal.ofReal (1/k)))

/-- Measure-level lower profile comparison. The reference `m` can include
singular source and target parts, and `b` may vanish on their carrier. The
finite target is `s dm`. The diagonal product inequality on the source is
needed only at labels at or below the threshold. -/
theorem profile_lower_of_marginal_labels
    {m μ : Measure X} {s b : X → ℝ≥0∞} [IsFiniteMeasure (m.withDensity s)]
    {η : Measure (X × X)} {u v : X → ℝ} {k : ℝ} (hk : 0 < k)
    (hs : Measurable s) (hb : Measurable b) (hv : Measurable v)
    (hfst : η.fst = μ.withDensity (fun x ↦ ENNReal.ofReal (u x)))
    (hsnd : η.snd = (m.withDensity s).withDensity (fun x ↦ ENNReal.ofReal (v x)))
    (hdiag : ∀ᵐ x ∂μ, v x ≤ k → 0 ≤ u x ∧ 1 ≤ u x * v x)
    (hedge : ∀ᵐ z ∂η, 0 < u z.1 ∧ 1 ≤ u z.1 * v z.1 ∧
      u z.1 * v z.2 ≤ 1 ∧ (u z.1 * v z.2 = 1 → z.1 = z.2))
    (hlabel : ∀ᵐ x ∂m, (s x < b x → v x ≤ k) ∧ (b x < s x → k ≤ v x))
    (hsource : ENNReal.ofReal k ^ 2 • m.withDensity b ≤ μ) :
    m.withDensity b ≤ m.withDensity s := by
  let A := {x | v x < k} ∪ ({x | v x = k} ∩ {x | s x < b x})
  have hA : MeasurableSet A := (measurableSet_lt hv measurable_const).union
    ((measurableSet_eq_fun hv measurable_const).inter (measurableSet_lt hs hb))
  have hvA {x} (hx : x ∈ A) : v x ≤ k := by
    change v x < k ∨ v x = k ∧ s x < b x at hx
    exact hx.elim le_of_lt (fun h ↦ h.1.le)
  apply withDensity_mono
  apply density_le_of_test_set hb hA
  · filter_upwards [hlabel] with x hx hxA
    change v x < k ∨ v x = k ∧ s x < b x at hxA
    exact hxA.elim (fun h ↦ le_of_not_gt fun hgt ↦ h.not_ge (hx.2 hgt)) (fun h ↦ h.2.le)
  · filter_upwards [hlabel] with x hx hlt
    exact ((hx.1 hlt).lt_or_eq).elim Or.inl (fun he ↦ Or.inr ⟨he, hlt⟩)
  · apply cancel_profile_scale hk
    calc
      ENNReal.ofReal k * m.withDensity b A =
          ENNReal.ofReal (1/k) * (ENNReal.ofReal k ^ 2 * m.withDensity b A) :=
        (scale_profile_mass hk _).symm
      _ ≤ ENNReal.ofReal (1/k) * μ A :=
        mul_le_mul_right (hsource A) _
      _ ≤ η.fst A := by
        rw [hfst]
        apply const_mul_le_weight hA
        filter_upwards [hdiag] with x hx hxA
        obtain ⟨hu, hd⟩ := hx (hvA hxA)
        exact (div_le_iff₀ hk).mpr (hd.trans (mul_le_mul_of_nonneg_left (hvA hxA) hu))
      _ ≤ η.snd A := by
        rw [Measure.fst_apply hA, Measure.snd_apply hA]
        apply measure_mono_ae
        filter_upwards [hedge] with z hz hx
        exact (profile_contact_lower_set (P := fun x ↦ s x < b x)
          hz.1 hk hz.2.1 hz.2.2.1 hz.2.2.2 hx).2
      _ ≤ ENNReal.ofReal k * m.withDensity s A := by
        rw [hsnd]
        exact weight_le_const_mul hA (ae_of_all _ fun _ hx ↦ hvA hx)

/-- Measure-level upper profile comparison. Incoming mass at the threshold
originates on the selected equality set with a bounded first factor. This also
rules out a target singular part wherever the profile density is zero. -/
theorem profile_upper_of_marginal_labels
    {m μ : Measure X} {s b : X → ℝ≥0∞} [IsFiniteMeasure (m.withDensity b)]
    {η : Measure (X × X)} {u v : X → ℝ} {k : ℝ} (hk : 0 < k)
    (hs : Measurable s) (hb : Measurable b) (hu : Measurable u) (hv : Measurable v)
    (hfst : η.fst = μ.withDensity (fun x ↦ ENNReal.ofReal (u x)))
    (hsnd : η.snd = (m.withDensity s).withDensity (fun x ↦ ENNReal.ofReal (v x)))
    (hedge : ∀ᵐ z ∂η, 0 < u z.1 ∧ 1 ≤ u z.1 * v z.1 ∧
      u z.1 * v z.2 ≤ 1 ∧ (u z.1 * v z.2 = 1 → z.1 = z.2))
    (hlabel : ∀ᵐ x ∂m, (s x < b x → v x ≤ k) ∧ (b x < s x → k ≤ v x))
    (hsource : μ ≤ ENNReal.ofReal k ^ 2 • m.withDensity b) :
    m.withDensity s ≤ m.withDensity b := by
  let A := {x | k < v x} ∪ ({x | v x = k} ∩ {x | b x < s x})
  let C := A ∩ {x | u x ≤ 1/k}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hv).union
    ((measurableSet_eq_fun hv measurable_const).inter (measurableSet_lt hb hs))
  have hC : MeasurableSet C := hA.inter (measurableSet_le hu measurable_const)
  have hvA {x} (hx : x ∈ A) : k ≤ v x := by
    change k < v x ∨ v x = k ∧ b x < s x at hx
    exact hx.elim le_of_lt (fun h ↦ h.1.ge)
  apply withDensity_mono
  apply density_le_of_test_set hs hA
  · filter_upwards [hlabel] with x hx hxA
    change k < v x ∨ v x = k ∧ b x < s x at hxA
    exact hxA.elim (fun h ↦ le_of_not_gt fun hlt ↦ h.not_ge (hx.1 hlt)) (fun h ↦ h.2.le)
  · filter_upwards [hlabel] with x hx hlt
    exact ((hx.2 hlt).lt_or_eq).elim Or.inl (fun he ↦ Or.inr ⟨he.symm, hlt⟩)
  · apply cancel_profile_scale hk
    calc
      ENNReal.ofReal k * m.withDensity s A ≤ η.snd A := by
        rw [hsnd]
        exact const_mul_le_weight hA (ae_of_all _ fun _ hx ↦ hvA hx)
      _ ≤ η.fst C := by
        rw [Measure.snd_apply hA, Measure.fst_apply hC]
        apply measure_mono_ae
        filter_upwards [hedge] with z hz hy
        have hin := profile_contact_upper_set (P := fun x ↦ b x < s x)
          hz.1 hk hz.2.1 hz.2.2.1 hz.2.2.2 hy
        exact ⟨hin.2, hin.1⟩
      _ ≤ ENNReal.ofReal (1/k) * μ C := by
        rw [hfst]
        exact weight_le_const_mul hC (ae_of_all _ fun _ hx ↦ hx.2)
      _ ≤ ENNReal.ofReal (1/k) * (ENNReal.ofReal k ^ 2 * m.withDensity b A) :=
        mul_le_mul_right ((measure_mono (inter_subset_left : C ⊆ A)).trans (hsource A)) _
      _ = ENNReal.ofReal k * m.withDensity b A := scale_profile_mass hk _

/-- At a nonpositive profile threshold, a positive target label on the source
excludes a deficit wherever the profile is absolutely continuous with respect to
that source. No lower bound on the magnitude of the source density is needed. -/
theorem profile_lower_of_nonpos_threshold
    {m μ : Measure X} {s b : X → ℝ≥0∞} {v : X → ℝ} {k : ℝ}
    (hk : k ≤ 0) (hb : Measurable b) (hsource : m.withDensity b ≪ μ)
    (hpos : ∀ᵐ x ∂μ, 0 < v x) (hbelow : ∀ᵐ x ∂m, s x < b x → v x ≤ k) :
    m.withDensity b ≤ m.withDensity s := by
  apply withDensity_mono
  filter_upwards [(ae_withDensity_iff hb).mp (hsource.ae_le hpos), hbelow] with x hx hD
  exact le_of_not_gt fun hlt ↦ (hx (lt_of_le_of_lt bot_le hlt).ne').not_ge ((hD hlt).trans hk)

section OrdinaryPlan

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- For an optimal ordinary LET plan the off-diagonal contact and both weighted
marginal identities follow from optimality. The target label may be extended off
the target support. At positive source labels the extension must satisfy the
diagonal inequality. The floor additionally needs a positive source label at
levels at or below the threshold. -/
theorem profile_comparison_of_ordinary_minimizer {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {m : Measure X} {s b : X → ℝ≥0∞} [IsFiniteMeasure (m.withDensity b)]
    (hν : ν.toMeasure = m.withDensity s) (hs : Measurable s) (hb : Measurable b)
    {v : X → ℝ} (hv : Measurable v)
    (hrep : v =ᵐ[ν.toMeasure] fun x ↦ (γ.1.toMeasure.snd.rnDeriv ν x).toReal)
    (hdiag : ∀ᵐ x ∂μ.toMeasure, 0 < (γ.1.toMeasure.fst.rnDeriv μ x).toReal →
      1 ≤ (γ.1.toMeasure.fst.rnDeriv μ x).toReal * v x)
    {k : ℝ} (hk : 0 < k)
    (hlabel : ∀ᵐ x ∂m, (s x < b x → v x ≤ k) ∧ (b x < s x → k ≤ v x)) :
    ((∀ᵐ x ∂μ.toMeasure, v x ≤ k → 0 < (γ.1.toMeasure.fst.rnDeriv μ x).toReal) →
      ENNReal.ofReal k ^ 2 • m.withDensity b ≤ μ.toMeasure → m.withDensity b ≤ ν.toMeasure) ∧
    (μ.toMeasure ≤ ENNReal.ofReal k ^ 2 • m.withDensity b → ν.toMeasure ≤ m.withDensity b) := by
  let η := γ.1.toMeasure
  let u := fun x ↦ (η.fst.rnDeriv μ x).toReal
  have hu : Measurable u := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfst : η.fst = μ.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (u x)) := by
    apply (Measure.withDensity_rnDeriv_eq η.fst μ γ.2.1).symm.trans
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top η.fst μ] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hsnd : η.snd = (m.withDensity s).withDensity (fun x ↦ ENNReal.ofReal (v x)) := by
    rw [← hν]
    apply (Measure.withDensity_rnDeriv_eq η.snd ν γ.2.2).symm.trans
    apply withDensity_congr_ae
    filter_upwards [hrep, Measure.rnDeriv_lt_top η.snd ν] with x hx hfin
    rw [hx, ENNReal.ofReal_toReal hfin.ne]
  have hpos : ∀ᵐ x ∂η.fst, u x ≠ 0 := ae_iff.mpr (measure_compl_activeSet γ.2.1)
  have hedge : ∀ᵐ z ∂η, 0 < u z.1 ∧ 1 ≤ u z.1 * v z.1 ∧
      u z.1 * v z.2 ≤ 1 ∧ (u z.1 * v z.2 = 1 → z.1 = z.2) := by
    filter_upwards [ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin,
      ae_of_ae_map measurable_fst.aemeasurable hpos,
      ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le hdiag),
      ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hrep)] with z hc hp hd hvz
    have hpos' : 0 < u z.1 := lt_of_le_of_ne ENNReal.toReal_nonneg hp.symm
    let angle := min (dist z.1 z.2) (Real.pi/2)
    have hlow : 0 ≤ angle := le_min dist_nonneg Real.pi_div_two_pos.le
    have hhigh : angle ≤ Real.pi/2 := min_le_right _ _
    have hcos : 0 ≤ Real.cos angle :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhigh⟩
    have hprod : u z.1 * v z.2 = Real.cos angle ^ 2 := by
      rw [hvz]
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using
        congrArg ENNReal.toReal hc
    refine ⟨hpos', hd hpos', hprod.trans_le ?_, ?_⟩
    · simpa using pow_le_pow_left₀ hcos (Real.cos_le_one _) 2
    · intro hsat
      by_contra hne
      have hangle : 0 < angle := lt_min (dist_pos.mpr hne) Real.pi_div_two_pos
      have hstrict : Real.cos angle < 1 := by
        simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
          ⟨hlow, by linarith [Real.pi_pos]⟩ hangle
      have hltsq : Real.cos angle ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ hstrict hcos (show (2 : ℕ) ≠ 0 by decide)
      exact hltsq.ne (hprod.symm.trans hsat)
  let _ : IsFiniteMeasure (m.withDensity s) := hν ▸ inferInstanceAs (IsFiniteMeasure ν.toMeasure)
  constructor
  · intro hpositive hsource
    rw [hν]
    apply profile_lower_of_marginal_labels hk hs hb hv hfst hsnd _ hedge hlabel hsource
    filter_upwards [hpositive, hdiag] with x hp hd hx
    exact ⟨(hp hx).le, hd (hp hx)⟩
  · intro hsource
    rw [hν]
    exact profile_upper_of_marginal_labels hk hs hb hu hv hfst hsnd hedge hlabel hsource

end OrdinaryPlan

end EVIPaper.LogEntropyTransport
