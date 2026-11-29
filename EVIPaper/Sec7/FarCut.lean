module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec7.Growth

/-!
# Section 7.3: the normalised far cut and the minimisers of the `SHK` step functional

Sharp factor and strictness checked by codex, 2026-11-18.

Paper: `sec-shk-unbdd.tex`, Section `shk:ss-min`: Lemma `shk:farcut`, Lemma `shk:minimiser`.

## Lemma `shk:farcut` (proved on a sphere over an `HKSpace`)

`ν₀, ν` are probabilities, `μ'` stands for `ν|_{F^c}` (mass `1 - a`) and `ν'` for its
normalisation.  The only measure-level input is the far-cut inequality `prelim:eq-farcut`
for `HK` (hypothesis `hfar`); the cosine formula `prelim:eq-normalise` and the cone identity
are Sec2 theorems.

* `shk_eq_farcut` — `shk:eq-farcut`: `cos SHK(ν₀,ν') ≥ (I - √(aε))/√(1-a)`.
* `fargain_scalar` — `(I - s)/√(1-a) - I ≥ aI/2 - s ≥ 0` if `2s ≤ aI`.
* `shk_eq_fargain` — `shk:eq-fargain`.

## Lemma `shk:minimiser` (scalar core)

* `shk_minimiser_dist`, `shk_minimiser_I` — `SHK² ≤ 2τ(ω+δ)` and `I ≥ 1 - τ(ω+δ)`.
* `shk_minimiser_a_lt_one` — `a < 1` for a near-minimiser (on the sphere; from the far-cut
  inequality with all the mass cut).
* `shk_minimiser_caseA` — if `aI < 2√(aε)` then `a < 4ε/I²`.
* `shk_minimiser_caseB` — otherwise `a ≤ ε/κ² + 2τδ/κ`, `κ = ½(1 - 3τω - τδ)`.

codex. The measure-level attainment theorems are `Sec7.shk_minimiser_measure` in
`Inst/Sec7/SharpFarCut.lean` and `Sec6.hk_minimiser_measure` in `Inst/Sec6/ProperMinimiser.lean`.
-/

@[expose] public section

namespace EVIPaper.Sec7

open Set Filter Topology
open EVIPaper.Sec2

/-! ### Lemma `shk:farcut` -/

section FarCut

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} (S : H.Sphere P)

include S in
/-- `cos SHK ≥ 0` on a sphere over an `HKSpace` (`SHK ≤ π/2`). -/
theorem cos_dist_nonneg (ν₀ ν : P) : 0 ≤ Real.cos (dist ν₀ ν) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [dist_nonneg (x := ν₀) (y := ν), Real.pi_pos], S.dist_le_pi_div_two ν₀ ν⟩

/-- **Lemma `shk:farcut`, `shk:eq-farcut`.**  Let `ν₀, ν` be probabilities, `μ'` a measure
of mass `1 - a`, `0 ≤ a < 1`, with the far-cut inequality
`HK²(ν₀, μ') ≤ HK²(ν₀, ν) - a + 2√(aε)` (`prelim:eq-farcut`), and `ν' = μ'/(1-a)`.  Then
`cos SHK(ν₀, ν') ≥ (I - √(aε))/√(1-a)`, `I = cos SHK(ν₀, ν)`. -/
theorem shk_eq_farcut (ν₀ ν ν' : P) {μ' : M} {a ε : ℝ} (ha1 : a < 1)
    (hmass : H.mass μ' = 1 - a)
    (hfar : dist (S.toM ν₀) μ' ^ 2 ≤ dist (S.toM ν₀) (S.toM ν) ^ 2 - a + 2 * √(a * ε))
    (hν' : S.toM ν' = H.normalise μ') :
    (Real.cos (dist ν₀ ν) - √(a * ε)) / √(1 - a) ≤ Real.cos (dist ν₀ ν') := by
  have hpos : 0 < 1 - a := by linarith
  have hμ : 0 < H.mass μ' := by
    rw [hmass]
    exact hpos
  have hs : 0 < √(1 - a) := Real.sqrt_pos.2 hpos
  rw [S.prelim_normalise ν₀ ν' hμ hν', hmass, S.cos_dist ν₀ ν,
    div_le_div_iff₀ hs (by positivity)]
  nlinarith

/-- From the weighted cosine lower bound, including strict decrease at the threshold. -/
theorem farcut_cos_gain {I J a b : ℝ} (hI : 0 ≤ I) (ha : 0 ≤ a) (ha1 : a < 1)
    (hweighted : I - b ≤ √(1-a) * J) (hcond : 2 * b ≤ a * I) :
    a * I / 2 - b ≤ J - I ∧ 0 ≤ a * I / 2 - b ∧ (0 < a → 0 < I → I < J) := by
  let r := √(1-a)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have hr2 : r ^ 2 = 1-a := Real.sq_sqrt (sub_nonneg.mpr ha1.le)
  have hr1 : r ≤ 1 := by nlinarith only [hr2, ha, sq_nonneg (r-1)]
  have hgap : a / 2 ≤ 1-r := by nlinarith only [hr2, sq_nonneg (1-r)]
  change I - b ≤ r * J at hweighted
  have hgain : a * I / 2 - b ≤ r * (J-I) := by
    linarith only [hweighted, mul_le_mul_of_nonneg_right hgap hI]
  have hnonneg : 0 ≤ a * I / 2 - b := by linarith only [hcond]
  have hJI : 0 ≤ J-I := nonneg_of_mul_nonneg_right (hnonneg.trans hgain) hr
  refine ⟨hgain.trans ?_, hnonneg, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hJI
  · intro hap hIp
    have hrlt : r < 1 := by nlinarith only [hr2, hr, hap, sq_nonneg (r-1)]
    have hstrict : a / 2 < 1-r := by nlinarith only [hr2, sq_pos_of_pos (sub_pos.mpr hrlt)]
    by_contra! h
    linarith only [hweighted, hcond, mul_lt_mul_of_pos_right hstrict hIp,
      mul_le_mul_of_nonneg_left h hr.le]

/-- Scalar gain for the normalized lower estimate Γ = (I − b)/√(1−a). -/
theorem fargain_scalar {I a b : ℝ} (hI : 0 ≤ I) (ha : 0 ≤ a) (ha1 : a < 1)
    (hcond : 2 * b ≤ a * I) :
    a * I / 2 - b ≤ (I - b) / √(1 - a) - I ∧ 0 ≤ a * I / 2 - b := by
  have hr : 0 < √(1-a) := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have hw : I - b ≤ √(1-a) * ((I-b) / √(1-a)) := by
    rw [mul_div_cancel₀ _ hr.ne']
  have h := farcut_cos_gain hI ha ha1 hw hcond
  exact ⟨h.1, h.2.1⟩

/-- **Lemma `shk:farcut`, `shk:eq-fargain`.**  In the situation of `shk_eq_farcut`, if
moreover `aI ≥ 2√(aε)`, then
`½ SHK²(ν₀, ν') ≤ ½ SHK²(ν₀, ν) - (aI/2 - √(aε))`. -/
theorem shk_eq_fargain (ν₀ ν ν' : P) {μ' : M} {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hmass : H.mass μ' = 1 - a)
    (hfar : dist (S.toM ν₀) μ' ^ 2 ≤ dist (S.toM ν₀) (S.toM ν) ^ 2 - a + 2 * √(a * ε))
    (hν' : S.toM ν' = H.normalise μ') (hcond : 2 * √(a * ε) ≤ a * Real.cos (dist ν₀ ν)) :
    1 / 2 * dist ν₀ ν' ^ 2
      ≤ 1 / 2 * dist ν₀ ν ^ 2 - (a * Real.cos (dist ν₀ ν) / 2 - √(a * ε)) := by
  have hπ := Real.pi_pos
  have hI0 := cos_dist_nonneg S ν₀ ν
  have hΓ := shk_eq_farcut S ν₀ ν ν' ha1 hmass hfar hν'
  obtain ⟨hg1, hg2⟩ := fargain_scalar hI0 ha0 ha1 hcond
  have hc1 : Real.cos (dist ν₀ ν') ≤ 1 := Real.cos_le_one _
  have hIΓ : Real.cos (dist ν₀ ν) ≤ (Real.cos (dist ν₀ ν) - √(a * ε)) / √(1 - a) := by
    linarith
  have g1 := shk_G_antitone (hI0.trans hIΓ) hΓ hc1
  have g2 := shk_eq_G hI0 hIΓ (hΓ.trans hc1)
  have e1 := half_sq_eq_G (dist_nonneg (x := ν₀) (y := ν'))
    ((S.dist_le_pi_div_two ν₀ ν').trans (by linarith))
  have e2 := half_sq_eq_G (dist_nonneg (x := ν₀) (y := ν))
    ((S.dist_le_pi_div_two ν₀ ν).trans (by linarith))
  rw [e1, e2]
  linarith

/-- **Lemma `shk:minimiser`, "for large `j`, `a < 1`"**: a probability `ν` close to `ν₀`
cannot have all its mass in the far set.  If the cut `μ'` has mass `1 - a`, `a ≤ 1`, the
far-cut inequality holds with `ε < 1/4`, and `SHK²(ν₀, ν) ≤ 2τ(ω+δ) < 3/4`, then `a < 1`. -/
theorem shk_minimiser_a_lt_one (ν₀ ν : P) {μ' : M} {a ε τ ω δ : ℝ} (ha1 : a ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hmass : H.mass μ' = 1 - a)
    (hfar : dist (S.toM ν₀) μ' ^ 2 ≤ dist (S.toM ν₀) (S.toM ν) ^ 2 - a + 2 * √(a * ε))
    (hd : dist ν₀ ν ^ 2 ≤ 2 * τ * (ω + δ)) (hsmall : 2 * τ * (ω + δ) < 3 / 4) : a < 1 := by
  by_contra hcon
  have ha : a = 1 := le_antisymm ha1 (not_lt.1 hcon)
  rw [ha, sub_self] at hmass
  rw [ha, one_mul] at hfar
  have hz := H.eq_zero_of_mass_eq_zero hmass
  rw [hz, H.dist_sq_zero, S.mass_toM] at hfar
  have hsε : √ε < 1 / 2 := by
    have h1 := Real.sq_sqrt hε0
    have h2 := Real.sqrt_nonneg ε
    nlinarith
  have h3 := pow_le_pow_left₀ dist_nonneg (S.dist_toM_le ν₀ ν) 2
  linarith

end FarCut

/-! ### Lemma `shk:minimiser`: scalar core -/

/-- Comparison of a `δ`-minimiser with the competitor `ν₀`: from
`SHK²/(2τ) + 𝓔(ν) ≤ 𝓔(ν₀) + δ` and `𝓔(ν₀) - 𝓔(ν) ≤ ω`, `SHK² ≤ 2τ(ω + δ)`. -/
theorem shk_minimiser_dist {dsq τ ω δ E E0 : ℝ} (hτ : 0 < τ)
    (hmin : dsq / (2 * τ) + E ≤ E0 + δ) (hE : E0 - E ≤ ω) : dsq ≤ 2 * τ * (ω + δ) := by
  have h1 : dsq / (2 * τ) ≤ ω + δ := by linarith
  rw [div_le_iff₀ (by linarith)] at h1
  linarith

/-- `I = cos SHK ≥ 1 - τ(ω + δ)` if `SHK² ≤ 2τ(ω + δ)`. -/
theorem shk_minimiser_I {d τ ω δ : ℝ} (hd : d ^ 2 ≤ 2 * τ * (ω + δ)) :
    1 - τ * (ω + δ) ≤ Real.cos d := by
  have h := Real.one_sub_sq_div_two_le_cos (x := d)
  linarith

/-- **Lemma `shk:minimiser`, case A**: if `aI < 2√(aε)` with `I > 0`, then `a < 4ε/I²`. -/
theorem shk_minimiser_caseA {a ε I : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hI : 0 < I)
    (h : a * I < 2 * √(a * ε)) : a < 4 * ε / I ^ 2 := by
  rw [Real.sqrt_mul ha] at h
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hε
  have hx0 := Real.sqrt_nonneg a
  have hy0 := Real.sqrt_nonneg ε
  have hxpos : 0 < √a := by
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0] at h hx
      nlinarith
    · exact h0
  have h1 : √a * I < 2 * √ε := by
    have h2 : √a * (√a * I) < √a * (2 * √ε) := by nlinarith
    exact lt_of_mul_lt_mul_left h2 hx0
  have h3 : (√a * I) ^ 2 < (2 * √ε) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- **Lemma `shk:minimiser`, case B**: if the cut is profitable (`shk:eq-fargain`), the
energy rises by at most `ω a` (`shk:eq-cutE`) and `ν` is a `δ`-minimiser, then with
`I ≥ 1 - τ(ω+δ)` and `κ = ½(1 - 3τω - τδ) > 0`:
`κ a - √(aε) ≤ τδ`, hence `a ≤ ε/κ² + 2τδ/κ`. -/
theorem shk_minimiser_caseB {a ε I τ ω δ dsq dsq' E E' : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hI : 1 - τ * (ω + δ) ≤ I)
    (hgain : 1 / 2 * dsq' ≤ 1 / 2 * dsq - (a * I / 2 - √(a * ε)))
    (hE : E' ≤ E + ω * a) (hmin : dsq / (2 * τ) + E ≤ dsq' / (2 * τ) + E' + δ)
    (hκ : 0 < (1 - 3 * τ * ω - τ * δ) / 2) :
    a ≤ ε / ((1 - 3 * τ * ω - τ * δ) / 2) ^ 2
      + 2 * τ * δ / ((1 - 3 * τ * ω - τ * δ) / 2) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (1 - 3 * τ * ω - τ * δ) / 2 := ⟨_, rfl⟩
  rw [← hκdef] at hκ ⊢
  have h1 : dsq / 2 - dsq' / 2 ≤ τ * (E' - E) + τ * δ := by
    have h2 : dsq / (2 * τ) - dsq' / (2 * τ) ≤ E' - E + δ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
    have e : τ * (dsq / (2 * τ) - dsq' / (2 * τ)) = dsq / 2 - dsq' / 2 := by
      field_simp
    linarith
  have h4 : τ * (E' - E) ≤ τ * (ω * a) := mul_le_mul_of_nonneg_left (by linarith) hτ.le
  have h5 : a * I / 2 - √(a * ε) ≤ τ * (ω * a) + τ * δ := by linarith
  have h6 : κ * a ≤ a * (I / 2 - τ * ω) := by
    have : κ ≤ I / 2 - τ * ω := by
      rw [hκdef]
      linarith
    nlinarith
  have h7 : κ * a ≤ √(a * ε) + τ * δ := by linarith
  rw [Real.sqrt_mul ha] at h7
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hε
  have key : 0 ≤ (κ * √a - √ε) ^ 2 := sq_nonneg _
  have h8 := mul_le_mul_of_nonneg_left h7 hκ.le
  have h9 : κ ^ 2 * a ≤ ε + 2 * κ * τ * δ := by nlinarith
  have e : ε / κ ^ 2 + 2 * τ * δ / κ = (ε + 2 * κ * τ * δ) / κ ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end EVIPaper.Sec7
