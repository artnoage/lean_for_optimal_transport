module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Kernel

/-!
# Section 4.1–4.2: the one-function form (`ex:Cd`) and dimension two (`ex:d2`)

Paper: `sec-examples.tex`, Proposition `ex:Cd` (`ex:eq-G`, `ex:eq-FG`, `ex:eq-Cd`),
Theorem `ex:d2`.

The substitution `E(c) = s^{d-1} G(s)`, `s = c^{1/d}`, is written `Eof d G c = c G(s)/s`
(`Eof_eq_pow`: the two agree for `c > 0`).  For a twice differentiable `G`
(`HasDerivAt G (G1 s) s`, `HasDerivAt G1 (G2 s) s` for `s > 0`):

* `hasDerivAt_Eof`, `hasDerivAt_E1of` — `E` is twice differentiable on `(0,∞)` with
  `E' = ((d-1)G/s + G')/d` (`ex:eq-G`);
* `Rq_ofG`, `Qq_ofG`, `Fq_ofG` — `R = (c/s) P/d`, `Q = c s G''/d` and the formula
  `ex:eq-FG` for `F_λ`, with `P = sG' - G` and `c/s = s^{d-1}`;
* `ex_Cd` — **sufficiency** in Proposition `ex:Cd`: `(d-1)P ≥ 0`, `G'' > 0` and
  `ex:eq-Cd` imply `LMSCondition d λ E`;
* `ex_d2` — **sufficiency** in Theorem `ex:d2`: for `d = 2`, `P ≥ 0`, `G'' ≥ 0` and
  `2G' ≥ λ` imply `LMSCondition 2 λ E`.

`Sec4/ReducedConverse.lean` proves the converses (`ex_Cd_iff`, `ex_d2_iff`, `ex_d2_iff_density`).
`Sec4/EndpointSlopes.lean` gives the best scalar constant and identifies the recession slope
with the limiting profile derivative. For Remark `ex:rem-d2`, see `Sec4/DimensionTwoExamples.lean`
for the boundary identities, `Sec4/NonsmoothSecants.lean` for the nonsmooth characterization,
and `Inst/Sec4/InternalEnergy.lean` for sharpness on measures. References checked by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2

/-- `E(c) = s^{d-1} G(s)`, `s = c^{1/d}`, written as `c G(s)/s`. -/
noncomputable def Eof (d : ℝ) (G : ℝ → ℝ) (c : ℝ) : ℝ := c * G (root d c) / root d c

/-- `E' = ((d-1) G/s + G')/d` (`ex:eq-G`). -/
noncomputable def E1of (d : ℝ) (G G1 : ℝ → ℝ) (c : ℝ) : ℝ :=
  ((d - 1) * G (root d c) / root d c + G1 (root d c)) / d

/-- `E'' = ((d-1) P/s + s G'')/(d² c)`, `P = sG' - G`. -/
noncomputable def E2of (d : ℝ) (G G1 G2 : ℝ → ℝ) (c : ℝ) : ℝ :=
  ((d - 1) * (root d c * G1 (root d c) - G (root d c)) / root d c
    + root d c * G2 (root d c)) / (d ^ 2 * c)

/-- For `c > 0`, `c G(s)/s = s^{d-1} G(s)`. -/
theorem Eof_eq_pow {n : ℕ} (hn : n ≠ 0) (G : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    Eof n G c = root n c ^ (n - 1) * G (root n c) := by
  have hs := root_pos (d := (n : ℝ)) hc
  have hpow : root (n : ℝ) c ^ n = c := by
    simpa only [root, one_div] using Real.rpow_inv_natCast_pow hc.le hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Eof, Nat.succ_sub_one]
  nth_rewrite 1 [← hpow]
  rw [pow_succ]
  field_simp

section Derivatives

variable {d : ℝ} {G G1 G2 : ℝ → ℝ} {c : ℝ}

theorem hasDerivAt_Eof (hd : d ≠ 0) (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hc : 0 < c) : HasDerivAt (Eof d G) (E1of d G G1 c) c := by
  have hs := root_pos (d := d) hc
  have hc' : c ≠ 0 := hc.ne'
  have hs' : root d c ≠ 0 := hs.ne'
  have hroot := hasDerivAt_root d c hc
  have hG : HasDerivAt (fun x : ℝ => G (root d x)) _ c := (hG1 _ hs).comp c hroot
  refine (((hasDerivAt_id c).mul hG).div hroot hs').congr_deriv ?_
  simp only [E1of, Pi.mul_apply, id_eq]
  field_simp
  ring

theorem hasDerivAt_E1of (hd : d ≠ 0) (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s) (hc : 0 < c) :
    HasDerivAt (E1of d G G1) (E2of d G G1 G2 c) c := by
  have hs := root_pos (d := d) hc
  have hc' : c ≠ 0 := hc.ne'
  have hs' : root d c ≠ 0 := hs.ne'
  have hroot := hasDerivAt_root d c hc
  have hG : HasDerivAt (fun x : ℝ => G (root d x)) _ c := (hG1 _ hs).comp c hroot
  have hG1c : HasDerivAt (fun x : ℝ => G1 (root d x)) _ c := (hG2 _ hs).comp c hroot
  refine ((((hG.const_mul (d - 1)).div hroot hs').add hG1c).div_const d).congr_deriv ?_
  simp only [E2of]
  field_simp

end Derivatives

section Quantities

variable {n : ℕ} {G G1 G2 : ℝ → ℝ} {u : ℝ}

/-- `R = s^{d-1} P/d` (`ex:eq-G`), with `s^{d-1} = u/s`. -/
theorem Rq_ofG (hn : n ≠ 0) (hu : 0 < u) :
    Rq (Eof n G) (E1of n G G1) u
      = u / root n u * (root n u * G1 (root n u) - G (root n u)) / n := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hs : root (n : ℝ) u ≠ 0 := (root_pos (d := (n : ℝ)) hu).ne'
  simp only [Rq, Eof, E1of]
  field_simp
  ring

/-- `Q = s^{d+1} G''/d` (`ex:eq-G`), with `s^{d+1} = u s`. -/
theorem Qq_ofG (hn : n ≠ 0) (hu : 0 < u) :
    Qq n (Eof n G) (E1of n G G1) (E2of n G G1 G2) u = u * root n u * G2 (root n u) / n := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu' : u ≠ 0 := hu.ne'
  have hs : root (n : ℝ) u ≠ 0 := (root_pos (d := (n : ℝ)) hu).ne'
  simp only [Qq, Aq, Rq, Eof, E1of, E2of]
  field_simp
  ring

/-- **`ex:eq-FG`**: `F_λ = s^{2d-2}/d³ · (s²G''[d² s(2G' - λ) - 2(d-2)(d+1)P] - (d-2)²P²)`,
with `s^{2d-2} = (u/s)²`. -/
theorem Fq_ofG (hn : n ≠ 0) (hu : 0 < u) (lam : ℝ) :
    Fq n lam (Eof n G) (E1of n G G1) (E2of n G G1 G2) u
      = (u / root n u) ^ 2 / (n : ℝ) ^ 3
        * (root n u ^ 2 * G2 (root n u)
            * ((n : ℝ) ^ 2 * root n u * (2 * G1 (root n u) - lam)
              - 2 * ((n : ℝ) - 2) * (n + 1) * (root n u * G1 (root n u) - G (root n u)))
          - ((n : ℝ) - 2) ^ 2 * (root n u * G1 (root n u) - G (root n u)) ^ 2) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu' : u ≠ 0 := hu.ne'
  have hs : root (n : ℝ) u ≠ 0 := (root_pos (d := (n : ℝ)) hu).ne'
  simp only [Fq, Qq, Aq, Rq, Eof, E1of, E2of]
  field_simp
  ring

/-- The third quantity of `ex:eq-three` for `d = 2`:
`A + u(2E' - λ)/4 = u (s G'' + 2G' - λ)/4`. -/
theorem Tq_ofG_two (hu : 0 < u) (lam : ℝ) :
    Tq lam (E1of 2 G G1) (E2of 2 G G1 G2) u
      = u * (root 2 u * G2 (root 2 u) + (2 * G1 (root 2 u) - lam)) / 4 := by
  have hu' : u ≠ 0 := hu.ne'
  have hs : root (2 : ℝ) u ≠ 0 := (root_pos (d := (2 : ℝ)) hu).ne'
  simp only [Tq, Aq, E1of, E2of]
  field_simp
  ring

end Quantities

variable {G G1 G2 : ℝ → ℝ}

/-- **Proposition `ex:Cd`, sufficiency.**  Let `G` be twice differentiable on `(0,∞)` with
`G'' > 0` and `(d-1)P ≥ 0`, `P = sG' - G`.  If
`s²G''[d² s(2G' - λ) - 2(d-2)(d+1)P] ≥ (d-2)²P²` for all `s > 0` (`ex:eq-Cd`), then
`E(c) = s^{d-1}G(s)` satisfies the LMS condition with constant `λ`. -/
theorem ex_Cd {n : ℕ} (hn : n ≠ 0) {lam : ℝ}
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (hP : ∀ s : ℝ, 0 < s → 0 ≤ ((n : ℝ) - 1) * (s * G1 s - G s))
    (hpos : ∀ s : ℝ, 0 < s → 0 < G2 s)
    (hCd : ∀ s : ℝ, 0 < s → ((n : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2
      ≤ s ^ 2 * G2 s * ((n : ℝ) ^ 2 * s * (2 * G1 s - lam)
          - 2 * ((n : ℝ) - 2) * (n + 1) * (s * G1 s - G s))) :
    LMSCondition n lam (Eof n G) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hQ : ∀ u : ℝ, 0 < u → 0 < Qq n (Eof n G) (E1of n G G1) (E2of n G G1 G2) u := by
    intro u hu
    have hs := root_pos (d := (n : ℝ)) hu
    rw [Qq_ofG hn hu]
    exact div_pos (mul_pos (mul_pos hu hs) (hpos _ hs)) hD0
  have hF : ∀ u : ℝ, 0 < u → 0 ≤ Fq n lam (Eof n G) (E1of n G G1) (E2of n G G1 G2) u := by
    intro u hu
    have hs := root_pos (d := (n : ℝ)) hu
    rw [Fq_ofG hn hu]
    exact mul_nonneg (by positivity) (by linarith [hCd _ hs])
  refine ex_reduced_sufficient (E1 := E1of n G G1) (E2 := E2of n G G1 G2) hn
    (fun u hu => hasDerivAt_Eof hD hG1 hu) (fun u hu => hasDerivAt_E1of hD hG1 hG2 hu) ?_ ?_
  · intro u hu
    have hs := root_pos (d := (n : ℝ)) hu
    rw [Rq_ofG hn hu]
    have h1 : 0 ≤ u / root (n : ℝ) u / n := by positivity
    have h2 := mul_nonneg h1 (hP _ hs)
    have e : ((n : ℝ) - 1) * (u / root n u * (root n u * G1 (root n u) - G (root n u)) / n)
        = u / root n u / n * (((n : ℝ) - 1) * (root n u * G1 (root n u) - G (root n u))) := by
      ring
    rw [e]
    exact h2
  · intro u hu
    exact ⟨(hQ u hu).le, hF u hu, Tq_nonneg_of_Qq_pos hn (hQ u hu) (hF u hu)⟩

/-- **Theorem `ex:d2`, sufficiency.**  Let `d = 2` and `E(c) = √c G(√c)` with `G` twice
differentiable on `(0,∞)`, `P = sG' - G ≥ 0` (which holds when `E` is convex with
`E(0) = 0`).  If `G` is convex (`G'' ≥ 0`) and `2G'(s) ≥ λ` for all `s > 0`, then `E`
satisfies the LMS condition with constant `λ`. -/
theorem ex_d2 {lam : ℝ} (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (hP : ∀ s : ℝ, 0 < s → 0 ≤ s * G1 s - G s)
    (hconv : ∀ s : ℝ, 0 < s → 0 ≤ G2 s) (hlam : ∀ s : ℝ, 0 < s → lam ≤ 2 * G1 s) :
    LMSCondition 2 lam (Eof ((2 : ℕ) : ℝ) G) := by
  have h2 : (2 : ℕ) ≠ 0 := two_ne_zero
  have hD : ((2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h2
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  refine ex_reduced_sufficient (E1 := E1of ((2 : ℕ) : ℝ) G G1)
    (E2 := E2of ((2 : ℕ) : ℝ) G G1 G2) h2
    (fun u hu => hasDerivAt_Eof hD hG1 hu) (fun u hu => hasDerivAt_E1of hD hG1 hG2 hu) ?_ ?_
  · intro u hu
    have hs := root_pos (d := ((2 : ℕ) : ℝ)) hu
    rw [Rq_ofG h2 hu]
    have h1 : 0 ≤ u / root ((2 : ℕ) : ℝ) u := by positivity
    have h3 := div_nonneg (mul_nonneg h1 (hP _ hs)) (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ))
    have h4 : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) - 1 := by norm_num
    exact mul_nonneg h4 h3
  · intro u hu
    have hs := root_pos (d := ((2 : ℕ) : ℝ)) hu
    have hl : 0 ≤ 2 * G1 (root ((2 : ℕ) : ℝ) u) - lam := by linarith [hlam _ hs]
    have hg := hconv _ hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Qq_ofG h2 hu]
      exact div_nonneg (mul_nonneg (mul_nonneg hu.le hs.le) hg) (by norm_num)
    · rw [Fq_ofG h2 hu]
      have e : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
      rw [e]
      have h5 : 0 ≤ root ((2 : ℕ) : ℝ) u ^ 2 * G2 (root ((2 : ℕ) : ℝ) u)
          * (((2 : ℕ) : ℝ) ^ 2 * root ((2 : ℕ) : ℝ) u
            * (2 * G1 (root ((2 : ℕ) : ℝ) u) - lam)) :=
        mul_nonneg (mul_nonneg (by positivity) hg) (mul_nonneg (by positivity) hl)
      have h6 : 0 ≤ (u / root ((2 : ℕ) : ℝ) u) ^ 2 / ((2 : ℕ) : ℝ) ^ 3 := by positivity
      have h7 := mul_nonneg h6 h5
      refine le_trans h7 (le_of_eq ?_)
      ring
    · rw [hcast] at hs hl hg ⊢
      rw [Tq_ofG_two hu]
      have h5 : 0 ≤ root 2 u * G2 (root 2 u) := mul_nonneg hs.le hg
      exact div_nonneg (mul_nonneg hu.le (by linarith)) (by norm_num)

end EVIPaper.Sec4
