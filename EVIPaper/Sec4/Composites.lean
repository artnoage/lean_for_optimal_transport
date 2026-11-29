module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Mixture
public import EVIPaper.Sec4.Kernel
public import EVIPaper.Sec4.Consequences
public import EVIPaper.Sec4.Bernstein
public import EVIPaper.Sec4.OneFunction
public import EVIPaper.Sec4.Slopes

/-!
# Section 4: remaining slopes and composites with `tr:consequences`

Paper: `sec-examples.tex`, Proposition `ex:kernel` (slopes, constants), Theorem `ex:d2` and
Proposition `ex:Cd` (constants), Proposition `ex:mixture` (slope bounds, constants).

* `isEnergyDensity_kernel`, `slopeZero_kernel` (`K_d'(0⁺) = -1`), `slopeInf_kernel`
  (`(K_d)'_∞ = 0`), `ex_kernel_consequences` (constant `-2` on both spaces).
* `ex_Cd_consequences`, `ex_d2_consequences`.
* `slopeZero_mixture_ge`, `slopeInf_mixture_le` — `Ē'(0⁺) ≥ e₀|m|`, `Ē'_∞ ≤ E'_∞|m|`;
  `ex_mixture` — Proposition `ex:mixture` at the scalar level (`Ē` is an energy density,
  LMS condition with constant `Λ|m|`, both slope bounds); `ex_mixture_consequences` —
  constants `Λ|m|` on `HK` and `(Λ - 2E'_∞)|m|` on `SHK`, relative to `IsInternalEnergy`.
* `aestronglyMeasurable_dilation`, `ex_mixture_paper` — the paper's formulation with a finite
  measure on `(0,∞)`; the measurability of `a ↦ a E(c/a)` is derived from convexity.
* `ex_eq_dF` (`ex:eq-dF`), `ex_rem_Kd`, `ex_rem_Kd_four` (Remark `ex:rem-Kd`).
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

/-! ### The kernel -/

section Kernel

variable {n : ℕ}

/-- `K_d` is an energy density (convex on `[0,∞)`, `K_d(0) = 0`, continuous at `0`). -/
theorem isEnergyDensity_kernel (hn : n ≠ 0) : IsEnergyDensity (kernel n) := by
  have hD1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  exact ⟨convexOn_kernel hD1, kernel_zero n,
    (continuousAt_kernel (by linarith) le_rfl).continuousWithinAt⟩

/-- `K_d(c)/c = -1/(1 + c^{1/d})` for `c > 0`. -/
theorem kernel_div {c : ℝ} (hc : 0 < c) : kernel n c / c = -1 / (1 + root n c) := by
  have hs : 1 + root (n : ℝ) c ≠ 0 := ne_of_gt (by linarith [root_pos (d := (n : ℝ)) hc])
  simp only [kernel]
  field_simp

/-- **`K_d'(0⁺) = -1`** (Proposition `ex:kernel`). -/
theorem slopeZero_kernel (hn : n ≠ 0) : slopeZero (kernel n) = ((-1 : ℝ) : EReal) := by
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  refine slopeZero_eq_of_tendsto (isEnergyDensity_kernel hn) ?_
  have hc : ContinuousAt (fun c : ℝ => -1 / (1 + root (n : ℝ) c)) 0 :=
    continuousAt_const.div ((continuousAt_root hD0).const_add 1)
      (by rw [root_zero hD0]; norm_num)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : -1 / (1 + root (n : ℝ) 0) = -1 := by rw [root_zero hD0]; norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (kernel_div hc).symm

/-- **`(K_d)'_∞ = 0`** (Proposition `ex:kernel`: `K_d'(c) → 0`). -/
theorem slopeInf_kernel (hn : n ≠ 0) : slopeInf (kernel n) = ((0 : ℝ) : EReal) := by
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  refine slopeInf_eq_of_tendsto (isEnergyDensity_kernel hn) ?_
  have h1 : Tendsto (fun c : ℝ => root (n : ℝ) c) atTop atTop :=
    tendsto_rpow_atTop (one_div_pos.2 hD0)
  have h2 : Tendsto (fun c : ℝ => 1 + root (n : ℝ) c) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 h1
  have h3 := h2.const_div_atTop (-1)
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact (kernel_div hc).symm

end Kernel

section Consequences

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} {S : H.Sphere P}
  [Nonempty P] {𝓔 : M → EReal}

/-- **Proposition `ex:kernel` on both spaces**, at interface level: the functional with
density `K_d` has the constant `-2` on `HK` and `-2 = 2(e₀ - E'_∞)` on `SHK`. -/
theorem ex_kernel_consequences {n : ℕ} (hn : n ≠ 0) (h : IsInternalEnergy S n (kernel n) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2) := by
  have h1 := tr_consequences h (ex_kernel hn)
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 0 (by rw [slopeInf_kernel hn])
  have e : (-2 : ℝ) - 2 * 0 = -2 := by ring
  rwa [e] at h2

variable {G G1 G2 : ℝ → ℝ}

/-- Proposition `ex:Cd` composed with `tr:consequences`. -/
theorem ex_Cd_consequences {n : ℕ} (hn : n ≠ 0) {lam : ℝ}
    (h : IsInternalEnergy S n (Eof n G) 𝓔)
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (hP : ∀ s : ℝ, 0 < s → 0 ≤ ((n : ℝ) - 1) * (s * G1 s - G s))
    (hpos : ∀ s : ℝ, 0 < s → 0 < G2 s)
    (hCd : ∀ s : ℝ, 0 < s → ((n : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2
      ≤ s ^ 2 * G2 s * ((n : ℝ) ^ 2 * s * (2 * G1 s - lam)
          - 2 * ((n : ℝ) - 2) * (n + 1) * (s * G1 s - G s))) :
    StronglyGeodesicallyConvex 𝓔 lam ∧
      ∀ L : ℝ, slopeInf (Eof n G) ≤ (L : EReal) →
        StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (lam - 2 * L) :=
  tr_consequences h (ex_Cd hn hG1 hG2 hP hpos hCd)

/-- **Theorem `ex:d2` on both spaces**, at interface level: if `G` is convex and
`2G' ≥ λ`, the functional with density `√c G(√c)` has the constant `λ` on `HK` and
`λ - 2L` on `SHK` for every `L ≥ E'_∞`. -/
theorem ex_d2_consequences {lam : ℝ} (h : IsInternalEnergy S 2 (Eof ((2 : ℕ) : ℝ) G) 𝓔)
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (hP : ∀ s : ℝ, 0 < s → 0 ≤ s * G1 s - G s)
    (hconv : ∀ s : ℝ, 0 < s → 0 ≤ G2 s) (hlam : ∀ s : ℝ, 0 < s → lam ≤ 2 * G1 s) :
    StronglyGeodesicallyConvex 𝓔 lam ∧
      ∀ L : ℝ, slopeInf (Eof ((2 : ℕ) : ℝ) G) ≤ (L : EReal) →
        StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (lam - 2 * L) :=
  tr_consequences h (ex_d2 hG1 hG2 hP hconv hlam)

end Consequences

/-! ### Mixtures: slope bounds and constants -/

/-- A function with `f 0 = 0` and `|f x| ≤ K x` on `[0,∞)` is continuous at `0` from the
right. -/
theorem continuousWithinAt_zero_of_abs_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : f 0 = 0)
    (hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * x) : ContinuousWithinAt f (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  refine ⟨ε / (K + 1), div_pos hε hK1, fun x hx hdist => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hdist
  rw [h0, Real.dist_eq, sub_zero]
  have h2 := (lt_div_iff₀ hK1).1 hdist
  have h3 := hb x hx0
  nlinarith [mul_nonneg hK hx0]

/-- "The bound `|E(x)| ≤ max{|e₀|, |E'_∞|} x`", in the form `|E(x)| ≤ (|e₀| + |L|) x`. -/
theorem abs_le_of_slopes {E : ℝ → ℝ} {e0 L : ℝ} (hE0 : E 0 = 0)
    (he0 : (e0 : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal)) {x : ℝ} (hx : 0 ≤ x) :
    |E x| ≤ (|e0| + |L|) * x := by
  have h1 := mul_le_of_le_slopeZero hE0 he0 hx
  have h2 := le_mul_of_slopeInf_le hE0 hL hx
  have h3 : -|e0| * x ≤ e0 * x := mul_le_mul_of_nonneg_right (neg_abs_le e0) hx
  have h4 : L * x ≤ |L| * x := mul_le_mul_of_nonneg_right (le_abs_self L) hx
  have h5 : 0 ≤ |L| * x := mul_nonneg (abs_nonneg L) hx
  have h6 : 0 ≤ |e0| * x := mul_nonneg (abs_nonneg e0) hx
  rw [abs_le]
  constructor <;> nlinarith

section Mixture

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ] {E : ℝ → ℝ}
  {a : ι → ℝ}

/-- **`Ē'(0⁺) ≥ e₀ |m|`** (Proposition `ex:mixture`). -/
theorem slopeZero_mixture_ge {e0 : ℝ} (he0 : (e0 : EReal) ≤ slopeZero E)
    (ha : ∀ᵐ i ∂μ, 0 < a i) (hInt : ∀ c > 0, Integrable (fun i => dilation (a i) E c) μ) :
    ((e0 * μ.real univ : ℝ) : EReal) ≤ slopeZero (mixture μ (fun i => dilation (a i) E)) := by
  refine coe_le_slopeZero_iff.2 fun c hc => ?_
  have h1 : ∀ᵐ i ∂μ, e0 * c ≤ dilation (a i) E c := by
    filter_upwards [ha] with i hi
    have h2 := coe_le_slopeZero_iff.1 he0 (c / a i) (div_pos hc hi)
    have h3 := mul_le_mul_of_nonneg_left h2 hi.le
    have e : a i * (e0 * (c / a i)) = e0 * c := by field_simp
    rw [e] at h3
    exact h3
  have h4 := integral_mono_ae (integrable_const (e0 * c)) (hInt c hc) h1
  have e : ∫ _ : ι, e0 * c ∂μ = e0 * μ.real univ * c := by
    rw [integral_const, smul_eq_mul]
    ring
  rw [e] at h4
  exact h4

/-- **`Ē'_∞ ≤ E'_∞ |m|`** (Proposition `ex:mixture`). -/
theorem slopeInf_mixture_le {L : ℝ} (hL : slopeInf E ≤ (L : EReal))
    (ha : ∀ᵐ i ∂μ, 0 < a i) (hInt : ∀ c > 0, Integrable (fun i => dilation (a i) E c) μ) :
    slopeInf (mixture μ (fun i => dilation (a i) E)) ≤ ((L * μ.real univ : ℝ) : EReal) := by
  refine slopeInf_le_coe_iff.2 fun c hc => ?_
  have h1 : ∀ᵐ i ∂μ, dilation (a i) E c ≤ L * c := by
    filter_upwards [ha] with i hi
    have h2 := slopeInf_le_coe_iff.1 hL (c / a i) (div_pos hc hi)
    have h3 := mul_le_mul_of_nonneg_left h2 hi.le
    have e : a i * (L * (c / a i)) = L * c := by field_simp
    rw [e] at h3
    exact h3
  have h4 := integral_mono_ae (hInt c hc) (integrable_const (L * c)) h1
  have e : ∫ _ : ι, L * c ∂μ = L * μ.real univ * c := by
    rw [integral_const, smul_eq_mul]
    ring
  rw [e] at h4
  exact h4

/-- **Proposition `ex:mixture`, scalar level.**  Let `E` be an energy density that satisfies
the LMS condition with constant `Λ`, with finite slopes `e₀ ≤ E'(0⁺)`, `E'_∞ ≤ L`.  Let `μ`
be a finite measure and `a > 0` `μ`-a.e.  Then `Ē(c) = ∫ a E(c/a) dμ` is an energy density,
satisfies the LMS condition with constant `Λ μ(univ)`, and
`Ē'(0⁺) ≥ e₀ μ(univ)`, `Ē'_∞ ≤ L μ(univ)`. -/
theorem ex_mixture {d : ℕ} (hd : 1 ≤ d) {Λ e0 L : ℝ} (hcrit : LMSCondition d Λ E)
    (hE : IsEnergyDensity E) (he0 : (e0 : EReal) ≤ slopeZero E)
    (hL : slopeInf E ≤ (L : EReal)) (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hm : ∀ c ≥ 0, AEStronglyMeasurable (fun i => dilation (a i) E c) μ) :
    IsEnergyDensity (mixture μ (fun i => dilation (a i) E)) ∧
      LMSCondition d (Λ * μ.real univ) (mixture μ (fun i => dilation (a i) E)) ∧
      ((e0 * μ.real univ : ℝ) : EReal) ≤ slopeZero (mixture μ (fun i => dilation (a i) E)) ∧
      slopeInf (mixture μ (fun i => dilation (a i) E)) ≤ ((L * μ.real univ : ℝ) : EReal) := by
  have hInt : ∀ c ≥ 0, Integrable (fun i => dilation (a i) E c) μ :=
    fun c hc => integrable_dilation_of_linear_bound hc
      (fun x hx => abs_le_of_slopes hE.map_zero he0 hL hx) ha (hm c hc)
  obtain ⟨h1, h2, h3⟩ := dilation_mixture_properties hd hcrit hE.convexOn hE.map_zero ha hInt
  have hlow := slopeZero_mixture_ge he0 ha (fun c hc => hInt c hc.le)
  have hup := slopeInf_mixture_le hL ha (fun c hc => hInt c hc.le)
  refine ⟨⟨h2, h3, ?_⟩, h1, hlow, hup⟩
  have hm0 : 0 ≤ μ.real univ := measureReal_nonneg
  refine continuousWithinAt_zero_of_abs_le (K := (|e0| + |L|) * μ.real univ)
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hm0) h3 ?_
  intro x hx
  rcases hx.eq_or_lt with rfl | hx'
  · rw [h3]
    simp
  · have b1 := coe_le_slopeZero_iff.1 hlow x hx'
    have b2 := slopeInf_le_coe_iff.1 hup x hx'
    have hmx : 0 ≤ μ.real univ * x := mul_nonneg hm0 hx
    have h4 : -|e0| * (μ.real univ * x) ≤ e0 * (μ.real univ * x) :=
      mul_le_mul_of_nonneg_right (neg_abs_le e0) hmx
    have h5 : L * (μ.real univ * x) ≤ |L| * (μ.real univ * x) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) hmx
    have h6 : 0 ≤ |L| * (μ.real univ * x) := mul_nonneg (abs_nonneg L) hmx
    have h7 : 0 ≤ |e0| * (μ.real univ * x) := mul_nonneg (abs_nonneg e0) hmx
    rw [abs_le]
    constructor <;> nlinarith

/-- **Proposition `ex:mixture` on both spaces**, at interface level: the functional with
density `Ē` has the constant `Λ|m|` on `HK` and `(Λ - 2L)|m|` on `SHK` for `L ≥ E'_∞`. -/
theorem ex_mixture_consequences {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    {S : H.Sphere P} [Nonempty P] {𝓔 : M → EReal} {d : ℕ} (hd : 1 ≤ d) {Λ e0 L : ℝ}
    (hcrit : LMSCondition d Λ E) (hE : IsEnergyDensity E)
    (he0 : (e0 : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))
    (ha : ∀ᵐ i ∂μ, 0 < a i)
    (hm : ∀ c ≥ 0, AEStronglyMeasurable (fun i => dilation (a i) E c) μ)
    (h : IsInternalEnergy S d (mixture μ (fun i => dilation (a i) E)) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (Λ * μ.real univ) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) ((Λ - 2 * L) * μ.real univ) := by
  obtain ⟨-, h2, -, h4⟩ := ex_mixture hd hcrit hE he0 hL ha hm
  have h1 := tr_consequences h h2
  refine ⟨h1.1, ?_⟩
  have h5 := h1.2 (L * μ.real univ) h4
  have e : Λ * μ.real univ - 2 * (L * μ.real univ) = (Λ - 2 * L) * μ.real univ := by ring
  rwa [e] at h5

end Mixture

/-! ### Proposition `ex:mixture` in the paper's formulation: a measure on `(0,∞)` -/

/-- For a density that is convex on `[0,∞)`, the integrand `a ↦ a E(c/a)` is measurable
with respect to every measure concentrated on `(0,∞)`; no measurability hypothesis is
needed in Proposition `ex:mixture`. -/
theorem aestronglyMeasurable_dilation {E : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) E)
    {m : Measure ℝ} (hm : ∀ᵐ b ∂m, 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    AEStronglyMeasurable (fun b : ℝ => dilation b E c) m := by
  rcases hc.eq_or_lt with rfl | hc'
  · have e : (fun b : ℝ => dilation b E 0) = fun b : ℝ => b * E 0 := by
      funext b
      simp [dilation]
    rw [e]
    exact (continuous_id.mul continuous_const).aestronglyMeasurable
  · have hE : ContinuousOn E (Ioi 0) :=
      (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
    have hdiv : ContinuousOn (fun b : ℝ => c / b) (Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun b hb => (show (0 : ℝ) < b from hb).ne')
    have hcomp : ContinuousOn (fun b : ℝ => E (c / b)) (Ioi 0) :=
      hE.comp hdiv (fun b hb => div_pos hc' hb)
    have hf : ContinuousOn (fun b : ℝ => dilation b E c) (Ioi 0) := continuousOn_id.mul hcomp
    have h := hf.aestronglyMeasurable (μ := m) measurableSet_Ioi
    have hm' : ∀ᵐ b ∂m, b ∈ Ioi (0 : ℝ) := hm
    rwa [Measure.restrict_eq_self_of_ae_mem hm'] at h

/-- **Proposition `ex:mixture`** (scalar level, the paper's formulation).  Let `E` be an
energy density satisfying the LMS condition with constant `Λ`, with `e₀ ≤ E'(0⁺)` and
`E'_∞ ≤ L` finite, and let `m` be a finite measure concentrated on `(0,∞)`.  Then
`Ē(c) = ∫ a E(c/a) m(da)` is an energy density (finite, convex, continuous at `0`,
`Ē(0) = 0`), satisfies the LMS condition with constant `Λ|m|`, and
`Ē'(0⁺) ≥ e₀|m|`, `Ē'_∞ ≤ L|m|`. -/
theorem ex_mixture_paper {d : ℕ} (hd : 1 ≤ d) {E : ℝ → ℝ} {Λ e0 L : ℝ}
    (hcrit : LMSCondition d Λ E) (hE : IsEnergyDensity E) (he0 : (e0 : EReal) ≤ slopeZero E)
    (hL : slopeInf E ≤ (L : EReal)) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ b ∂m, 0 < b) :
    IsEnergyDensity (mixture m (fun b : ℝ => dilation b E)) ∧
      LMSCondition d (Λ * m.real univ) (mixture m (fun b : ℝ => dilation b E)) ∧
      ((e0 * m.real univ : ℝ) : EReal) ≤ slopeZero (mixture m (fun b : ℝ => dilation b E)) ∧
      slopeInf (mixture m (fun b : ℝ => dilation b E)) ≤ ((L * m.real univ : ℝ) : EReal) :=
  ex_mixture (a := fun b : ℝ => b) hd hcrit hE he0 hL hm
    (fun _ hc => aestronglyMeasurable_dilation hE.convexOn hm hc)

/-! ### Algebraic remarks: `ex:eq-dF`, `ex:rem-Kd` -/

/-- **`ex:eq-dF`**: `d F_λ = d Q u (2E' - λ) + 4QR - (d-2)² R²`. -/
theorem ex_eq_dF (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    (d : ℝ) * Fq d lam E E1 E2 u
      = d * Qq d E E1 E2 u * u * (2 * E1 u - lam) + 4 * Qq d E E1 E2 u * Rq E E1 u
        - ((d : ℝ) - 2) ^ 2 * Rq E E1 u ^ 2 := by
  simp only [Fq, Qq]
  ring

/-- **Remark `ex:rem-Kd`**: `κ_d = 3/2 - 4/(d+2)` and `d/4 - κ_d = (d-2)²/(4(d+2))`. -/
theorem ex_rem_Kd {d : ℝ} (hd : 0 ≤ d) :
    (3 * d - 2) / (2 * (d + 2)) = 3 / 2 - 4 / (d + 2) ∧
      d / 4 - (3 * d - 2) / (2 * (d + 2)) = (d - 2) ^ 2 / (4 * (d + 2)) := by
  have h2 : d + 2 ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Remark `ex:rem-Kd`**: `4A ≥ dR` (with `R ≥ 0`) is a stronger sufficient condition than
`ex:eq-Kd`. -/
theorem ex_rem_Kd_four {d : ℝ} (hd : 0 ≤ d) {A R : ℝ} (hR : 0 ≤ R) (h : d * R ≤ 4 * A) :
    (3 * d - 2) / (2 * (d + 2)) * R ≤ A := by
  have h1 := (ex_rem_Kd hd).2
  have h2 : 0 ≤ (d - 2) ^ 2 / (4 * (d + 2)) := by positivity
  have h3 : (3 * d - 2) / (2 * (d + 2)) ≤ d / 4 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hR
  linarith

end EVIPaper.Sec4
