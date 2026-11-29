module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy

/-!
# Section 4.4: dilations and mixtures (`ex:dilation`, `ex:mixture`)

Paper: `sec-examples.tex`, Lemma `ex:dilation`, Proposition `ex:mixture`.

Ported from `LMSClosure.lean` of an earlier development by codex, restated on the Sec2 definitions `Nfun`,
`LMSCondition`, `positiveQuadrant`.  The dilation `c ↦ a E(c/a)` leaves `N` invariant up to
the linear change `ρ ↦ a^{1/d} ρ`; joint convexity and the weighted `ρ`-monotonicity pass
to integrals over a finite measure of dilations (Bochner integrals with explicit
integrability hypotheses).
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set MeasureTheory
open EVIPaper.Sec2

/-- The density dilation `c ↦ a E(c/a)`. -/
noncomputable def dilation (a : ℝ) (E : ℝ → ℝ) (c : ℝ) : ℝ := a * E (c / a)

/-- Lemma `ex:dilation`. At differentiability points the positive dilation has the
original derivative at the rescaled argument (codex). -/
theorem hasDerivAt_dilation {a c e : ℝ} {E : ℝ → ℝ} (ha : 0 < a)
    (hE : HasDerivAt E e (c / a)) : HasDerivAt (dilation a E) e c := by
  convert (hE.comp c ((hasDerivAt_id c).div_const a)).const_mul a using 1
  · rfl
  · field_simp [ha.ne']

/-- Lemma `ex:dilation` for restricted derivatives, including the left and right
derivatives when the two sets are the corresponding half-lines (codex). -/
theorem hasDerivWithinAt_dilation {a c e : ℝ} {E : ℝ → ℝ} {s t : Set ℝ} (ha : 0 < a)
    (hE : HasDerivWithinAt E e t (c / a)) (hst : MapsTo (fun x ↦ x / a) s t) :
    HasDerivWithinAt (dilation a E) e s c := by
  convert (hE.comp c ((hasDerivAt_id c).div_const a).hasDerivWithinAt hst).const_mul a using 1
  · rfl
  · field_simp [ha.ne']

private theorem dilation_quotient_range (E : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    range (fun c : Ioi (0 : ℝ) ↦ ((dilation a E c / c : ℝ) : EReal)) =
      range (fun c : Ioi (0 : ℝ) ↦ ((E c / c : ℝ) : EReal)) := by
  ext r
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c / a, div_pos c.property ha⟩, ?_⟩
    apply congrArg ((↑) : ℝ → EReal)
    change E (c / a) / (c / a) = a * E (c / a) / c
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c * a, mul_pos c.property ha⟩, ?_⟩
    apply congrArg ((↑) : ℝ → EReal)
    change a * E (c * a / a) / (c * a) = E c / c
    rw [mul_div_cancel_right₀ _ ha.ne']
    field_simp [ha.ne', c.property.ne']

/-- A positive dilation preserves the extended initial slope, including `⊥` (codex). -/
theorem slopeZero_dilation (E : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    slopeZero (dilation a E) = slopeZero E :=
  congrArg sInf (dilation_quotient_range E ha)

/-- A positive dilation preserves the extended recession slope, including `⊤` (codex). -/
theorem slopeInf_dilation (E : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    slopeInf (dilation a E) = slopeInf E :=
  congrArg sSup (dilation_quotient_range E ha)

/-- Scaling only the rho coordinate is a linear map. -/
def rhoScale (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (t * z.1, z.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a z := by ext <;> simp [mul_left_comm]

/-- The dilation identity uses the actual real `d`th root. It even holds off the positive domain. -/
theorem Nfun_dilation {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (l : ℝ) (E : ℝ → ℝ) (z : ℝ × ℝ) :
    Nfun d l (dilation a E) z = Nfun d l E (a ^ (1 / (d : ℝ)) * z.1, z.2) := by
  have hroot : (a ^ (1 / (d : ℝ))) ^ d = a := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow ha.le (by omega : d ≠ 0)
  simp only [Nfun, dilation, div_pow, mul_pow, hroot]
  congr 1
  rw [div_div, mul_comm (z.1 ^ d) a]
  ring

/-- Joint convexity of the actual LMS function is preserved by density dilation. -/
theorem convexOn_Nfun_dilation {d : ℕ} (hd : 1 ≤ d) {a l : ℝ} (ha : 0 < a)
    {E : ℝ → ℝ} (hE : ConvexOn ℝ positiveQuadrant (Nfun d l E)) :
    ConvexOn ℝ positiveQuadrant (Nfun d l (dilation a E)) := by
  have ht : 0 < a ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos ha _
  have h := (hE.comp_linearMap (rhoScale (a ^ (1 / (d : ℝ))))).subset
    (fun z hz ↦ show rhoScale (a ^ (1 / (d : ℝ))) z ∈ positiveQuadrant from
      ⟨mul_pos ht hz.1, hz.2⟩) convex_positiveQuadrant
  apply h.congr
  intro z _
  exact (Nfun_dilation hd ha l E z).symm

/-- The exact weighted rho-monotonicity condition is also preserved, including `d = 1`. -/
theorem antitoneOn_Nfun_dilation {d : ℕ} (hd : 1 ≤ d) {a l : ℝ} (ha : 0 < a)
    {E : ℝ → ℝ} {γ : ℝ}
    (hE : AntitoneOn (fun ρ ↦ ((d : ℝ) - 1) * Nfun d l E (ρ, γ)) (Ioi 0)) :
    AntitoneOn (fun ρ ↦ ((d : ℝ) - 1) * Nfun d l (dilation a E) (ρ, γ)) (Ioi 0) := by
  have ht : 0 < a ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos ha _
  intro ρ hρ σ hσ hρσ
  simp only [Nfun_dilation hd ha]
  exact hE (mul_pos ht hρ) (mul_pos ht hσ) (mul_le_mul_of_nonneg_left hρσ ht.le)

/-- Dilation preserves the full auxiliary LMS criterion with the same constant. -/
theorem _root_.EVIPaper.Sec2.LMSCondition.dilation {d : ℕ} (hd : 1 ≤ d) {a l : ℝ} (ha : 0 < a)
    {E : ℝ → ℝ} (hE : LMSCondition d l E) : LMSCondition d l (dilation a E) :=
  ⟨convexOn_Nfun_dilation hd ha hE.1,
    fun γ hγ ↦ antitoneOn_Nfun_dilation hd ha (hE.2 γ hγ)⟩

/-- Dilation also preserves the ordinary convexity of the density on nonnegative arguments. -/
theorem convexOn_dilation {a : ℝ} (ha : 0 < a) {E : ℝ → ℝ}
    (hE : ConvexOn ℝ (Ici 0) E) : ConvexOn ℝ (Ici 0) (dilation a E) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy r s hr hs hrs
  have h := mul_le_mul_of_nonneg_left
    (hE.2 (div_nonneg hx ha.le) (div_nonneg hy ha.le) hr hs hrs) ha.le
  simp only [dilation, smul_eq_mul] at h ⊢
  calc
    a * E ((r * x + s * y) / a) = a * E (r * (x / a) + s * (y / a)) := by
      rw [add_div, mul_div_assoc, mul_div_assoc]
    _ ≤ a * (r * E (x / a) + s * E (y / a)) := h
    _ = r * (a * E (x / a)) + s * (a * E (y / a)) := by ring

theorem dilation_zero (a : ℝ) {E : ℝ → ℝ} (hE : E 0 = 0) : dilation a E 0 = 0 := by
  simp [dilation, hE]

section Integral

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

/-- A parameter mixture of scalar densities, using the actual Bochner integral. -/
noncomputable def mixture (μ : Measure ι) (E : ι → ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ i, E i c ∂μ

/-- Integrability of `N` follows from the constant and the density at its actual argument. -/
theorem integrable_Nfun (d : ℕ) {l : ι → ℝ} {E : ι → ℝ → ℝ} (z : ℝ × ℝ)
    (hl : Integrable l μ) (hE : Integrable (fun i ↦ E i (z.2 ^ (d + 2) / z.1 ^ d)) μ) :
    Integrable (fun i ↦ Nfun d (l i) (E i) z) μ :=
  (hE.const_mul ((z.1 / z.2) ^ d)).sub ((hl.div_const 2).mul_const (z.2 ^ 2))

/-- The exact auxiliary function of an integral mixture, allowing parameter-dependent constants. -/
theorem Nfun_mixture (d : ℕ) {l : ι → ℝ} {E : ι → ℝ → ℝ} (z : ℝ × ℝ)
    (hl : Integrable l μ) (hE : Integrable (fun i ↦ E i (z.2 ^ (d + 2) / z.1 ^ d)) μ) :
    Nfun d (∫ i, l i ∂μ) (mixture μ E) z = ∫ i, Nfun d (l i) (E i) z ∂μ := by
  simp only [Nfun, mixture]
  rw [integral_sub (hE.const_mul _) ((hl.div_const _).mul_const _),
    integral_const_mul, integral_mul_const, integral_div]

/-- Integrating auxiliary criteria preserves the full criterion. The hypotheses impose
integrability of the density at each positive scalar, rather than assuming the conclusion. -/
theorem criterion_mixture {d : ℕ} {l : ι → ℝ} {E : ι → ℝ → ℝ}
    (hl : Integrable l μ) (hE : ∀ c > 0, Integrable (fun i ↦ E i c) μ)
    (hcrit : ∀ᵐ i ∂μ, LMSCondition d (l i) (E i)) :
    LMSCondition d (∫ i, l i ∂μ) (mixture μ E) := by
  have hInt : ∀ z ∈ positiveQuadrant, Integrable (fun i ↦ Nfun d (l i) (E i) z) μ := by
    intro z hz
    exact integrable_Nfun d z hl (hE _ (div_pos (pow_pos hz.2 _) (pow_pos hz.1 _)))
  have hEq : ∀ z ∈ positiveQuadrant,
      Nfun d (∫ i, l i ∂μ) (mixture μ E) z = ∫ i, Nfun d (l i) (E i) z ∂μ := by
    intro z hz
    exact Nfun_mixture d z hl (hE _ (div_pos (pow_pos hz.2 _) (pow_pos hz.1 _)))
  refine ⟨?_, ?_⟩
  · exact (integral_convexOn_of_integrand_ae convex_positiveQuadrant
      (hcrit.mono fun _ hi ↦ hi.1) hInt).congr (fun z hz ↦ (hEq z hz).symm)
  · intro γ hγ
    have hAnti := integral_antitoneOn_of_integrand_ae
      (hcrit.mono fun _ hi ↦ hi.2 γ hγ)
      (fun ρ hρ ↦ (hInt (ρ, γ) ⟨hρ, hγ⟩).const_mul ((d : ℝ) - 1))
    intro ρ hρ σ hσ hρσ
    change ((d : ℝ) - 1) * Nfun d (∫ i, l i ∂μ) (mixture μ E) (σ, γ) ≤
      ((d : ℝ) - 1) * Nfun d (∫ i, l i ∂μ) (mixture μ E) (ρ, γ)
    rw [hEq (σ, γ) ⟨hσ, hγ⟩, hEq (ρ, γ) ⟨hρ, hγ⟩,
      ← integral_const_mul, ← integral_const_mul]
    exact hAnti hρ hσ hρσ

/-- For a finite parameter measure, a common LMS constant is multiplied by its total mass. -/
theorem criterion_mixture_const [IsFiniteMeasure μ] {d : ℕ} {l : ℝ} {E : ι → ℝ → ℝ}
    (hE : ∀ c > 0, Integrable (fun i ↦ E i c) μ)
    (hcrit : ∀ᵐ i ∂μ, LMSCondition d l (E i)) :
    LMSCondition d (l * μ.real univ) (mixture μ E) := by
  simpa only [integral_const, smul_eq_mul, mul_comm] using
    criterion_mixture (integrable_const l) hE hcrit

/-- A finite mixture of positive dilations preserves the full LMS criterion. -/
theorem _root_.EVIPaper.Sec2.LMSCondition.dilation_mixture [IsFiniteMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {l : ℝ} {E : ℝ → ℝ} (hcrit : LMSCondition d l E) {a : ι → ℝ}
    (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hInt : ∀ c > 0, Integrable (fun i ↦ EVIPaper.Sec4.dilation (a i) E c) μ) :
    LMSCondition d (l * μ.real univ) (mixture μ (fun i ↦ EVIPaper.Sec4.dilation (a i) E)) :=
  criterion_mixture_const hInt (ha.mono fun _ hi ↦ hcrit.dilation hd hi)

/-- Ordinary convexity of the density also passes to an integrable parameter mixture. -/
theorem convexOn_mixture {E : ι → ℝ → ℝ}
    (hE : ∀ᵐ i ∂μ, ConvexOn ℝ (Ici 0) (E i))
    (hInt : ∀ c ≥ 0, Integrable (fun i ↦ E i c) μ) :
    ConvexOn ℝ (Ici 0) (mixture μ E) :=
  integral_convexOn_of_integrand_ae (convex_Ici 0) hE hInt

/-- Zero normalization requires only almost-everywhere zero normalization of the components. -/
theorem mixture_zero {E : ι → ℝ → ℝ} (hE : ∀ᵐ i ∂μ, E i 0 = 0) :
    mixture μ E 0 = 0 := by
  exact (integral_congr_ae hE).trans (integral_zero ι ℝ)

/-- A common linear bound makes every positive dilation integrable against a finite measure,
provided the scalar parameter integrand is measurable. No moment of the dilation is needed. -/
theorem integrable_dilation_of_linear_bound [IsFiniteMeasure μ]
    {M c : ℝ} {E : ℝ → ℝ} {a : ι → ℝ} (hc : 0 ≤ c)
    (hE : ∀ x ≥ 0, |E x| ≤ M * x) (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hm : AEStronglyMeasurable (fun i ↦ dilation (a i) E c) μ) :
    Integrable (fun i ↦ dilation (a i) E c) μ := by
  apply (integrable_const (M * c)).mono' hm
  filter_upwards [ha] with i hi
  calc
    ‖dilation (a i) E c‖ = a i * |E (c / a i)| := by
      rw [dilation, Real.norm_eq_abs, abs_mul, abs_of_pos hi]
    _ ≤ a i * (M * (c / a i)) :=
      mul_le_mul_of_nonneg_left (hE _ (div_nonneg hc hi.le)) hi.le
    _ = M * c := by field_simp

/-- The finite-measure dilation closure with integrability derived from a common linear bound. -/
theorem criterion_dilation_mixture_of_linear_bound [IsFiniteMeasure μ]
    {d : ℕ} (hd : 1 ≤ d) {l M : ℝ} {E : ℝ → ℝ} (hcrit : LMSCondition d l E)
    (hE : ∀ c ≥ 0, |E c| ≤ M * c) {a : ι → ℝ} (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hm : ∀ c > 0, AEStronglyMeasurable (fun i ↦ dilation (a i) E c) μ) :
    LMSCondition d (l * μ.real univ) (mixture μ (fun i ↦ dilation (a i) E)) :=
  hcrit.dilation_mixture hd ha
    (fun c hc ↦ integrable_dilation_of_linear_bound hc.le hE ha (hm c hc))

/-- Dilation mixtures simultaneously preserve the auxiliary criterion, density convexity,
and zero normalization. The finite measure may be zero. -/
theorem dilation_mixture_properties [IsFiniteMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {l : ℝ} {E : ℝ → ℝ} (hcrit : LMSCondition d l E)
    (hconv : ConvexOn ℝ (Ici 0) E) (hzero : E 0 = 0) {a : ι → ℝ}
    (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hInt : ∀ c ≥ 0, Integrable (fun i ↦ dilation (a i) E c) μ) :
    LMSCondition d (l * μ.real univ) (mixture μ (fun i ↦ dilation (a i) E)) ∧
      ConvexOn ℝ (Ici 0) (mixture μ (fun i ↦ dilation (a i) E)) ∧
      mixture μ (fun i ↦ dilation (a i) E) 0 = 0 :=
  ⟨hcrit.dilation_mixture hd ha (fun c hc ↦ hInt c hc.le),
    convexOn_mixture (ha.mono fun _ hi ↦ convexOn_dilation hi hconv) hInt,
    mixture_zero (Filter.Eventually.of_forall fun i ↦ dilation_zero (a i) hzero)⟩

end Integral

/-- Table 1 (codex). Nonnegative linear combinations preserve the scalar criterion at the
weighted sum of the individual rates, including zero coefficients and the empty sum. -/
theorem lmsCondition_finset_weighted {ι : Type*} (s : Finset ι) {d : ℕ}
    {α Λ : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hE : ∀ i ∈ s, LMSCondition d (Λ i) (E i)) :
    LMSCondition d (∑ i ∈ s, α i * Λ i) (fun u ↦ ∑ i ∈ s, α i * E i u) := by
  have hN (z : ℝ × ℝ) : Nfun d (∑ i ∈ s, α i * Λ i) (fun u ↦ ∑ i ∈ s, α i * E i u) z =
      ∑ i ∈ s, α i * Nfun d (Λ i) (E i) z := by
    simp only [Nfun, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [hN, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left ((hE i hi).1.2 hx hy ha hb hab) (hα i hi)
    simpa only [smul_eq_mul] using h.trans_eq (by ring)
  · intro γ hγ x hx y hy hxy
    simp only [hN, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_left_comm (α i)] using
      mul_le_mul_of_nonneg_left ((hE i hi).2 γ hγ hx hy hxy) (hα i hi)

/-- The standing density hypotheses pass to all the finite combinations in Table 1 (codex). -/
theorem isEnergyDensity_finset_weighted {ι : Type*} (s : Finset ι)
    {α : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hE : ∀ i ∈ s, IsEnergyDensity (E i)) :
    IsEnergyDensity (fun c ↦ ∑ i ∈ s, α i * E i c) := by
  refine ⟨⟨convex_Ici _, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left ((hE i hi).convexOn.2 hx hy ha hb hab) (hα i hi)
    simpa only [smul_eq_mul] using h.trans_eq (by ring)
  · exact Finset.sum_eq_zero fun i hi ↦ by rw [(hE i hi).map_zero, mul_zero]
  · exact tendsto_finsetSum s fun i hi ↦ ((hE i hi).continuousWithinAt_zero.tendsto).const_mul (α i)

/-- Finite right slopes at zero suffice on unbounded domains for every finite nonnegative
combination in Table 1 (codex). -/
theorem slopeZero_finset_weighted_ne_bot {ι : Type*} (s : Finset ι)
    {α : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hzero : ∀ i ∈ s, slopeZero (E i) ≠ ⊥) :
    slopeZero (fun c ↦ ∑ i ∈ s, α i * E i c) ≠ ⊥ := by
  let e := ∑ i ∈ s, α i * (slopeZero (E i)).toReal
  have lower : (e : EReal) ≤ slopeZero (fun c ↦ ∑ i ∈ s, α i * E i c) := by
    apply coe_le_slopeZero_iff.mpr
    intro c hc
    unfold e
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (coe_le_slopeZero_iff.mp (EReal.coe_toReal_le (hzero i hi)) c hc) (hα i hi)
  exact (lt_of_lt_of_le (EReal.bot_lt_coe e) lower).ne'

/-- Finite recession bounds for a positive combination add with its coefficients (codex). -/
theorem slopeInf_finset_weighted_le {ι : Type*} (s : Finset ι)
    {α L : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hL : ∀ i ∈ s, slopeInf (E i) ≤ (L i : EReal)) :
    slopeInf (fun c ↦ ∑ i ∈ s, α i * E i c) ≤ ((∑ i ∈ s, α i * L i : ℝ) : EReal) := by
  apply slopeInf_le_coe_iff.mpr
  intro c hc
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (slopeInf_le_coe_iff.mp (hL i hi) c hc) (hα i hi)

end EVIPaper.Sec4
