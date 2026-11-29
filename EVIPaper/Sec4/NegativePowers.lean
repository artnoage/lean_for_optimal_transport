module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Consequences
public import EVIPaper.Sec4.ReducedConverse

/-!
# The negative powers `E(c) = -c^q`: the classification behind `tr:eq-qrange`

Paper: `sec-transfer.tex`, `tr:eq-qrange` (Section `tr:ss-negpowers`) and Step 6 of the proof
of Theorem `tr:rigidity`, with fact (F2).

**Layering.**  These statements are used by Section 3 of the paper (`tr:negpowers`,
`tr:rigidity`), where `tr:eq-qrange` is a citation of \cite{LMS23}.  Their Lean proof rests
on the reduced form of the LMS condition (Proposition `ex:reduced`, both directions), which
is Section 4; so they live in the Section 4 layer.

Ported from `NegativePowerCriterion.lean` of an earlier development by codex onto the Sec4 definitions
(`Bform`, `Rq`, `Aq`, `ex_reduced_iff`); Mathlib's `Matrix.PosSemidef` is not used.

* `negPow q c = -c^q` with derivatives `negPow1`, `negPow2`.
* `powerForm d q` — the quadratic form of the matrix `B(1)` of Step 6;
  `Bform_negPow`: `(x,y) B_λ(c) (x,y)ᵀ = c^q · powerForm d q x y - (λc/4) y²`;
  `Bform_negPow_one`: at `c = 1`, `λ = 0` the form of `B_0(1)` is `powerForm`;
  `powerForm_det`: `det B(1) = (1-q)(1/2-q)((d+2)q-d)/(2d)`.
* `QRange d q` — the range `tr:eq-qrange`; `powerForm_nonneg_iff`: `B(1) ≥ 0` iff
  `QRange d q`.
* **`tr_rigidity_step6`** — outside the range, `B_0(1)` has a negative direction (what
  Step 6 uses, to be fed into (F3)).
* **`tr_eq_qrange`** — `LMSCondition d 0 (-c^q)` iff `QRange d q`; and
  `lmsCondition_negPow_iff`: for every real `λ`, `LMSCondition d λ (-c^q)` iff `λ ≤ 0` and
  `QRange d q`.
* `tr_negpowers_zero` — with the interface `IsInternalEnergy`: in the range, the energy is
  strongly geodesically `0`-convex on both spaces.

The measure interpretation in Section 3 is on a compact domain. In particular the
interface requires `NeverBot 𝓔`; it is not automatically satisfied by negative power
energies on an unbounded domain, where even a probability density can have energy `-∞`.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2

/-- The negative power density `E(c) = -c^q`. -/
noncomputable def negPow (q c : ℝ) : ℝ := -(c ^ q)

/-- Its first derivative on `(0,∞)`. -/
noncomputable def negPow1 (q c : ℝ) : ℝ := -q * c ^ (q - 1)

/-- Its second derivative on `(0,∞)`. -/
noncomputable def negPow2 (q c : ℝ) : ℝ := q * (1 - q) * c ^ (q - 2)

theorem hasDerivAt_negPow (q c : ℝ) (hc : 0 < c) :
    HasDerivAt (negPow q) (negPow1 q c) c := by
  convert! (Real.hasDerivAt_rpow_const (p := q) (Or.inl hc.ne')).neg using 1
  unfold negPow1
  ring

theorem hasDerivAt_negPow1 (q c : ℝ) (hc : 0 < c) :
    HasDerivAt (negPow1 q) (negPow2 q c) c := by
  have h := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hc.ne')).const_mul (-q)
  rw [show q - 1 - 1 = q - 2 by ring] at h
  convert! h using 1
  unfold negPow2
  ring

section Quantities

variable {q c : ℝ}

/-- `c E'(c) = -q c^q`. -/
theorem mul_negPow1 (hc : 0 < c) : c * negPow1 q c = -q * c ^ q := by
  rw [negPow1, Real.rpow_sub_one hc.ne']
  field_simp

/-- `R = (1-q) c^q`. -/
theorem Rq_negPow (hc : 0 < c) : Rq (negPow q) (negPow1 q) c = (1 - q) * c ^ q := by
  simp only [Rq]
  rw [mul_negPow1 hc, negPow]
  ring

/-- `A = q(1-q) c^q`. -/
theorem Aq_negPow (hc : 0 < c) : Aq (negPow2 q) c = q * (1 - q) * c ^ q := by
  have hp : c ^ (q - 2) = c ^ q / c ^ 2 := by
    simpa using Real.rpow_sub_natCast hc.ne' q 2
  simp only [Aq, negPow2]
  rw [hp]
  field_simp

end Quantities

/-- The quadratic form of the matrix `B(1)` of Step 6 of the proof of `tr:rigidity`:
entries `(1-q)(q - (d-1)/d)`, `(1-q)(q - 1/2)`, `q(1/2 - q)`. -/
noncomputable def powerForm (d : ℕ) (q x y : ℝ) : ℝ :=
  (1 - q) * (q - ((d : ℝ) - 1) / d) * x ^ 2 + 2 * ((1 - q) * (q - 1 / 2)) * x * y
    + q * (1 / 2 - q) * y ^ 2

/-- **The matrix `B_λ(c)` of `-c^q`**: its quadratic form is `c^q` times the form of `B(1)`
minus `(λc/4) y²`. -/
theorem Bform_negPow {d : ℕ} {q c : ℝ} (hc : 0 < c) (lam x y : ℝ) :
    Bform d lam (negPow q) (negPow1 q) (negPow2 q) c x y
      = c ^ q * powerForm d q x y - lam * c / 4 * y ^ 2 := by
  have h1 := mul_negPow1 (q := q) hc
  simp only [Bform, Tq, powerForm]
  rw [Aq_negPow hc, Rq_negPow hc]
  linear_combination (1 / 2 * y ^ 2) * h1

/-- **Step 6**: for `E(c) = -c^q` the matrix of (F2) at `c = 1` is `B(1)`. -/
theorem Bform_negPow_one (d : ℕ) (q x y : ℝ) :
    Bform d 0 (negPow q) (negPow1 q) (negPow2 q) 1 x y = powerForm d q x y := by
  rw [Bform_negPow one_pos, Real.one_rpow]
  ring

/-- **Step 6**: `det B(1) = (1-q)(1/2-q)((d+2)q-d)/(2d)`. -/
theorem powerForm_det {d : ℕ} (hd : d ≠ 0) (q : ℝ) :
    (1 - q) * (q - ((d : ℝ) - 1) / d) * (q * (1 / 2 - q)) - ((1 - q) * (q - 1 / 2)) ^ 2
      = (1 - q) * (1 / 2 - q) * (((d : ℝ) + 2) * q - d) / (2 * d) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  field_simp
  ring

/-- **The range `tr:eq-qrange`**: `d = 1` and `1/3 ≤ q ≤ 1/2`, or `d = 2` and `q = 1/2`. -/
def QRange (d : ℕ) (q : ℝ) : Prop :=
  (d = 1 ∧ 1 / 3 ≤ q ∧ q ≤ 1 / 2) ∨ (d = 2 ∧ q = 1 / 2)

/-- **`B(1)` is positive semidefinite exactly in the range `tr:eq-qrange`.** -/
theorem powerForm_nonneg_iff {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ x y : ℝ, 0 ≤ powerForm d q x y) ↔ QRange d q := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : d ≠ 0 := by omega
  have hiff := quad_nonneg_iff (α := (1 - q) * (q - ((d : ℝ) - 1) / d))
    (β := (1 - q) * (q - 1 / 2)) (τ := q * (1 / 2 - q))
  constructor
  · intro h
    obtain ⟨h11, h22, hdet⟩ := hiff.1 h
    rw [powerForm_det hd0] at hdet
    have hhalf : q ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      have : q * (1 / 2 - q) < 0 := mul_neg_of_pos_of_neg hq0 (by linarith)
      linarith
    have hratio : ((d : ℝ) - 1) / d ≤ q := by
      by_contra hc
      push Not at hc
      have : (1 - q) * (q - ((d : ℝ) - 1) / d) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hdim : d ≤ 2 := by
      have hr := (div_le_iff₀ hdpos).1 (hratio.trans hhalf)
      have : (d : ℝ) ≤ 2 := by linarith
      exact_mod_cast this
    by_cases hd1 : d = 1
    · refine Or.inl ⟨hd1, ?_, hhalf⟩
      subst hd1
      rw [Nat.cast_one] at hdet
      by_contra hlow
      push Not at hlow
      have hneg : (1 - q) * (1 / 2 - q) * (((1 : ℝ) + 2) * q - 1) / (2 * 1) < 0 :=
        div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
          (by norm_num)
      linarith
    · have hd2 : d = 2 := by omega
      refine Or.inr ⟨hd2, le_antisymm hhalf ?_⟩
      subst hd2
      have e : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [e] at hratio
      exact hratio
  · intro h
    rcases h with ⟨rfl, hlo, hhi⟩ | ⟨rfl, rfl⟩
    · have e : (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) = 0 := by norm_num
      refine hiff.2 ⟨?_, ?_, ?_⟩
      · rw [e]
        exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg hq0.le (by linarith)
      · rw [powerForm_det one_ne_zero, Nat.cast_one]
        exact div_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
    · intro x y
      have e : powerForm 2 (1 / 2) x y = 0 := by
        simp only [powerForm]
        push_cast
        ring
      rw [e]

/-- Outside the range `tr:eq-qrange` the form of `B(1)` has a negative direction. -/
theorem exists_negative_direction {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hout : ¬ QRange d q) : ∃ x y : ℝ, powerForm d q x y < 0 := by
  by_contra h
  push Not at h
  exact hout ((powerForm_nonneg_iff hd hq0 hq1).1 h)

/-- **Step 6 of the proof of `tr:rigidity`.**  Let `d ≥ 1` and `0 < q < 1`.  If `(d, q)` is
not in the range `tr:eq-qrange`, then the matrix `B(1)` of (F2) for `E(c) = -c^q` (that is
`B_0(1)`, `ex:eq-B` with `λ = 0`) has a negative direction. -/
theorem tr_rigidity_step6 {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hout : ¬ QRange d q) :
    ∃ x y : ℝ, Bform d 0 (negPow q) (negPow1 q) (negPow2 q) 1 x y < 0 := by
  obtain ⟨x, y, h⟩ := exists_negative_direction hd hq0 hq1 hout
  exact ⟨x, y, by rw [Bform_negPow_one]; exact h⟩

/-- For `q < 1` and `ε > 0` there is `c > 0` with `c^{1-q} = ε`, i.e. `c = c^q ε`. -/
theorem exists_pos_rpow_mul_eq {q ε : ℝ} (hq1 : q < 1) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ^ q * ε = c := by
  have h1 : 1 - q ≠ 0 := by linarith
  obtain ⟨c, hc, h2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ (1 - q) = ε := by
    refine ⟨ε ^ (1 / (1 - q)), Real.rpow_pos_of_pos hε _, ?_⟩
    rw [← Real.rpow_mul hε.le]
    have : 1 / (1 - q) * (1 - q) = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨c, hc, ?_⟩
  rw [← h2, ← Real.rpow_add hc]
  have : q + (1 - q) = 1 := by ring
  rw [this, Real.rpow_one]

/-- **Classification of the negative powers for every constant.**  For `d ≥ 1`,
`0 < q < 1` and every real `λ`, the density `-c^q` satisfies the LMS condition with constant
`λ` if and only if `λ ≤ 0` and `(d, q)` is in the range `tr:eq-qrange`. -/
theorem lmsCondition_negPow_iff {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (lam : ℝ) : LMSCondition d lam (negPow q) ↔ lam ≤ 0 ∧ QRange d q := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt (negPow q) (negPow1 q u) u :=
    fun u hu => hasDerivAt_negPow q u hu
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt (negPow1 q) (negPow2 q u) u :=
    fun u hu => hasDerivAt_negPow1 q u hu
  constructor
  · intro h
    have hB : ∀ c : ℝ, 0 < c → ∀ x y : ℝ,
        0 ≤ c ^ q * powerForm d q x y - lam * c / 4 * y ^ 2 := by
      intro c hc x y
      rw [← Bform_negPow hc]
      exact h.Bform_nonneg hd0 hE1 hE2 hc x y
    refine ⟨?_, ?_⟩
    · -- a positive constant fails at large densities (second diagonal entry)
      by_contra hl
      push Not at hl
      have hε : 0 < 4 * (q * (1 / 2 - q) + 1) / lam := by
        refine div_pos ?_ hl
        nlinarith
      obtain ⟨c, hc, hceq⟩ := exists_pos_rpow_mul_eq hq1 hε
      have h1 := hB c hc 0 1
      have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
      have e : powerForm d q 0 1 = q * (1 / 2 - q) := by simp [powerForm]
      rw [e] at h1
      have h3 : lam * c = c ^ q * (4 * (q * (1 / 2 - q) + 1)) := by
        have h4 : lam * c = lam * (c ^ q * (4 * (q * (1 / 2 - q) + 1) / lam)) := by rw [hceq]
        rw [h4]
        field_simp
      nlinarith
    · -- outside the range a negative direction of `B(1)` survives at small densities
      by_contra hout
      obtain ⟨x, y, hneg⟩ := exists_negative_direction hd hq0 hq1 hout
      by_cases hl : 0 ≤ lam
      · have h1 := hB 1 one_pos x y
        rw [Real.one_rpow, one_mul] at h1
        have h2 : 0 ≤ lam * 1 / 4 * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
        linarith
      · push Not at hl
        obtain ⟨K, hK⟩ : ∃ K : ℝ, K = -lam / 4 * y ^ 2 := ⟨_, rfl⟩
        have hK0 : 0 ≤ K := by
          rw [hK]
          exact mul_nonneg (by linarith) (sq_nonneg y)
        have hK1 : K + 1 ≠ 0 := by linarith
        have hε : 0 < -powerForm d q x y / (K + 1) := div_pos (by linarith) (by linarith)
        obtain ⟨c, hc, hceq⟩ := exists_pos_rpow_mul_eq hq1 hε
        have h1 := hB c hc x y
        have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
        have h3 : K * c = K * (c ^ q * (-powerForm d q x y / (K + 1))) := by rw [hceq]
        have h4 : c ^ q * powerForm d q x y - lam * c / 4 * y ^ 2
            = c ^ q * (powerForm d q x y / (K + 1)) := by
          have h5 : c ^ q * powerForm d q x y - lam * c / 4 * y ^ 2
              = c ^ q * powerForm d q x y + K * c := by
            rw [hK]
            ring
          rw [h5, h3]
          field_simp
          ring
        rw [h4] at h1
        have h6 : c ^ q * (powerForm d q x y / (K + 1)) < 0 :=
          mul_neg_of_pos_of_neg hcq (div_neg_of_neg_of_pos hneg (by linarith))
        linarith
  · rintro ⟨hl, hr⟩
    refine lmsCondition_of_hessForm_nonneg hE1 hE2 ?_ ?_
    · intro u hu
      rw [Rq_negPow hu]
      exact mul_nonneg (by linarith)
        (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hu q).le)
    · intro u hu
      refine (hessForm_nonneg_iff hd0).2 ?_
      intro x y
      rw [Bform_negPow hu]
      have h1 := (powerForm_nonneg_iff hd hq0 hq1).2 hr x y
      have h2 : 0 ≤ u ^ q * powerForm d q x y :=
        mul_nonneg (Real.rpow_pos_of_pos hu q).le h1
      have h3 : 0 ≤ -lam * u / 4 * y ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) hu.le) (by norm_num)) (sq_nonneg y)
      linarith

/-- **The classification `tr:eq-qrange`** at the level of the LMS condition: for `d ≥ 1`
and `0 < q < 1`, the density `-c^q` satisfies the LMS condition with constant `0` if and only
if `d = 1` and `1/3 ≤ q ≤ 1/2`, or `d = 2` and `q = 1/2`. -/
theorem tr_eq_qrange {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    LMSCondition d 0 (negPow q) ↔ QRange d q := by
  rw [lmsCondition_negPow_iff hd hq0 hq1]
  exact and_iff_right le_rfl

/-- Outside the range no constant works: `-c^q` does not satisfy the LMS condition with any
real constant. -/
theorem not_lmsCondition_negPow {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hout : ¬ QRange d q) (lam : ℝ) : ¬ LMSCondition d lam (negPow q) :=
  fun h => hout ((lmsCondition_negPow_iff hd hq0 hq1 lam).1 h).2

/-- `E'_∞ ≤ 0` for `-c^q` ("here `E'_∞ = 0`"; only the upper bound is used). -/
theorem slopeInf_negPow_le (q : ℝ) : slopeInf (negPow q) ≤ ((0 : ℝ) : EReal) := by
  refine slopeInf_le_coe_iff.2 fun c hc => ?_
  have := Real.rpow_nonneg hc.le q
  simp only [negPow]
  linarith

/-- **`tr:negpowers`, the unquantified part, at interface level.**  In the range
`tr:eq-qrange`, the functional with density `-c^q` is strongly geodesically `0`-convex on
`(M, HK)` and on `(P, SHK)`. -/
theorem tr_negpowers_zero {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    {S : H.Sphere P} [Nonempty P] {𝓔 : M → EReal} {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hr : QRange d q) (h : IsInternalEnergy S d (negPow q) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 0 ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) 0 := by
  have h1 := tr_consequences h ((tr_eq_qrange hd hq0 hq1).2 hr)
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 0 (slopeInf_negPow_le q)
  have e : (0 : ℝ) - 2 * 0 = 0 := by ring
  rw [e] at h2
  exact h2

end EVIPaper.Sec4
