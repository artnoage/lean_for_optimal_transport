module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.ErrorIntegral
public import EVIPaper.Sec5.Scheme

/-!
# Example `cp:ex-error`: the bound of \cite[Lemma 5.17]{LaM22} fails

Paper: `sec-compact.tex`, Example `cp:ex-error`.

The metric space is the unit interval `I = Set.Icc (0:ℝ) 1` with the distance of `ℝ`,
`φ(x) = -x`, `λ = 0` (so `ℓ = 0`), `τ = 1/100`, `T = 1/10`, `κ = 100`, and the scheme is
`x_n = min{nτ, 1}`.

Proved here, in this metric space (not only for sequences of numbers):

* `isMMScheme_U`: `x_n = min{nτ,1}` is an exact minimizing movement scheme for `φ`;
* `standing_U`: the standing assumptions of Section `cp:ss-error` hold with `ℓ = 0`;
* `slopeR_U_zero`: `|∂φ|(x_0) = 1`;
* geodesics of `I` are segments (`geodesic_val`), hence `D_n = 0` for every choice of the
  geodesics (`Dseq_eq_zero`) and `d_n = τ` (`dseq_U`);
* `cp_ex_error`: for every admissible interpolant and every choice of back geodesics, the
  weighted integral `∫_0^T e^{-4t} Er^{τ,κ}(t) dt` of the error function `cp:eq-Er` exceeds
  `τ(4 + τκ)|∂φ|²(x_0) = 1/20`, the bound stated in \cite[Lemma 5.17]{LaM22}.

Not formalised: that "all assumptions" of \cite[Lemma 5.17]{LaM22} hold (that lemma is not
formalised; its error function is taken to be `cp:eq-Er`, as the paper says).
-/

@[expose] public section

namespace EVIPaper.Sec5.ExError

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

/-- The unit interval. -/
abbrev I : Type := Icc (0 : ℝ) 1

theorem dist_I (x y : I) : dist x y = |x.1 - y.1| := by
  rw [Subtype.dist_eq, Real.dist_eq]

/-- `φ(x) = -x`. -/
noncomputable def phi : I → EReal := fun x => ((-x.1 : ℝ) : EReal)

theorem phi_toReal (x : I) : (phi x).toReal = -x.1 := EReal.toReal_coe _

theorem mem_dom_phi (x : I) : x ∈ dom phi := EReal.coe_lt_top _

theorem neverBot_phi : NeverBot phi := fun _ => EReal.coe_ne_bot _

/-- The segment from `x` to `y`. -/
noncomputable def seg (x y : I) (t : ℝ) : I :=
  projIcc (0 : ℝ) 1 zero_le_one (x.1 + t * (y.1 - x.1))

theorem seg_val (x y : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (seg x y t).1 = x.1 + t * (y.1 - x.1) := by
  have hx := x.2
  have hy := y.2
  have hm : x.1 + t * (y.1 - x.1) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [mul_nonneg ht.1 hy.1, mul_nonneg (sub_nonneg.2 ht.2) hx.1]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hy.2),
        mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx.2)]
  unfold seg
  rw [projIcc_of_mem zero_le_one hm]

theorem seg_zero (x y : I) : seg x y 0 = x := by
  apply Subtype.ext
  rw [seg_val x y zero_mem_unit]
  ring

theorem seg_one (x y : I) : seg x y 1 = y := by
  apply Subtype.ext
  rw [seg_val x y one_mem_unit]
  ring

theorem isGeodesic_seg (x y : I) : IsGeodesic (seg x y) := by
  refine ⟨fun s hs t ht => ?_⟩
  rw [dist_I, dist_I, seg_val x y hs, seg_val x y ht, seg_zero, seg_one]
  have e : x.1 + s * (y.1 - x.1) - (x.1 + t * (y.1 - x.1)) = (t - s) * (x.1 - y.1) := by ring
  rw [e, abs_mul]

theorem convex_seg (x y : I) : IsLamConvexAlong phi (-0) (seg x y) := by
  intro s hs t ht _ _ θ hθ
  unfold phi
  rw [EReal.coe_le_coe_iff, EReal.toReal_coe, EReal.toReal_coe, seg_val x y hs, seg_val x y ht,
    seg_val x y (convexComb_mem_unit hs ht hθ)]
  exact le_of_eq (by ring)

theorem weak_phi : WeaklyGeodesicallyConvex phi (-0) :=
  fun x _ y _ => ⟨seg x y, ⟨isGeodesic_seg x y, seg_zero x y, seg_one x y⟩, convex_seg x y⟩

/-- Geodesics of the interval are segments. -/
theorem geodesic_val {γ : ℝ → I} {x y : I} (hγ : IsGeodesicBetween γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).1 = x.1 + t * (y.1 - x.1) := by
  have h1 := hγ.1.dist_zero_left ht
  have h2 := hγ.1.dist_one_right ht
  rw [hγ.2.1, hγ.2.2, dist_I, dist_I] at h1 h2
  rcases le_total x.1 y.1 with hxy | hxy
  · rw [abs_of_nonpos (sub_nonpos.2 hxy)] at h1 h2
    linarith [neg_le_abs (x.1 - (γ t).1), neg_le_abs ((γ t).1 - y.1)]
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h1 h2
    linarith [le_abs_self (x.1 - (γ t).1), le_abs_self ((γ t).1 - y.1)]

/-- If `γ_b` goes from `p` to `p - τ` and `γ_f` from `p` to `p + τ`, then `Δ²(γ_b,γ_f) = 0`. -/
theorem DeltaSq_opposite {γb γf : ℝ → I} {p pm pp : I} {τ : ℝ}
    (hb : IsGeodesicBetween γb p pm) (hf : IsGeodesicBetween γf p pp) (hm : pm.1 = p.1 - τ)
    (hp : pp.1 = p.1 + τ) : DeltaSq γb γf = 0 := by
  have hev : (fun q : ℝ × ℝ => Theta γb γf q.1 q.2)
      =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] fun _ => -τ ^ 2 := by
    filter_upwards [eventually_dbl_mem] with q hq
    have hs : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2⟩
    have ht : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2⟩
    have hs0 : 0 < q.1 := hq.1.1
    have ht0 : 0 < q.2 := hq.2.1
    unfold Theta
    rw [dist_I, dist_I, dist_I, sq_abs, sq_abs, sq_abs, geodesic_val hb hs, geodesic_val hf ht,
      geodesic_val hb zero_mem_unit, geodesic_val hf zero_mem_unit, hm, hp]
    field_simp
    ring
  have hup : upProd γb γf = -τ ^ 2 := by
    unfold upProd
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  unfold DeltaSq
  rw [hup, hb.2.1, hb.2.2, hf.2.1, hf.2.2, dist_I, dist_I, sq_abs, sq_abs, hm, hp]
  ring

/-- The scheme `x_n = min{nτ, 1}`, `τ = 1/100`. -/
noncomputable def U (n : ℕ) : I :=
  ⟨min ((n : ℝ) * (1 / 100)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem U_val {n : ℕ} (hn : n ≤ 100) : (U n).1 = (n : ℝ) * (1 / 100) := by
  have h : (n : ℝ) ≤ 100 := by exact_mod_cast hn
  show min ((n : ℝ) * (1 / 100)) 1 = (n : ℝ) * (1 / 100)
  exact min_eq_left (by linarith)

theorem U_val_ge {n : ℕ} (hn : 100 ≤ n) : (U n).1 = 1 := by
  have h : (100 : ℝ) ≤ n := by exact_mod_cast hn
  show min ((n : ℝ) * (1 / 100)) 1 = 1
  exact min_eq_right (by linarith)

theorem isMMStep_U (n : ℕ) : IsMMStep phi (1 / 100) (U n) (U (n + 1)) := by
  intro W
  have hW := W.2
  unfold mmFunctional phi
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_I, dist_I, sq_abs, sq_abs]
  have e : ∀ a : ℝ, a ^ 2 / (2 * (1 / 100)) = 50 * a ^ 2 := fun a => by ring
  rw [e, e]
  rcases Nat.lt_or_ge n 100 with hn | hn
  · rw [U_val hn.le, U_val (Nat.succ_le_of_lt hn)]
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) * (1 / 100) - W.1 + 1 / 100)]
  · rw [U_val_ge hn, U_val_ge (Nat.le_succ_of_le hn)]
    nlinarith [sq_nonneg (1 - W.1), hW.2]

theorem isMMScheme_U : IsMMScheme phi (1 / 100) U :=
  ⟨mem_dom_phi _, isMMStep_U⟩

theorem U_zero_val : (U 0).1 = 0 := by
  rw [U_val (Nat.zero_le 100)]
  simp

/-- `|∂φ|(x_0) = 1`. -/
theorem metricSlope_U_zero : metricSlope phi (U 0) = 1 := by
  apply le_antisymm
  · have h := metricSlope_le_of_eventually neverBot_phi (mem_dom_phi (U 0)) (S := 1)
      zero_le_one (fun ε hε => Filter.Eventually.of_forall fun z _ => by
        rw [phi_toReal, phi_toReal, dist_I, U_zero_val]
        have hz := z.2.1
        have e : |(0 : ℝ) - z.1| = z.1 := by
          rw [zero_sub, abs_neg, abs_of_nonneg hz]
        rw [e]
        nlinarith)
    exact_mod_cast h
  · obtain ⟨e1, h1⟩ : ∃ e1 : I, e1.1 = 1 := ⟨⟨1, zero_le_one, le_rfl⟩, rfl⟩
    have hd : dist (seg (U 0) e1 0) (seg (U 0) e1 1) = 1 := by
      rw [seg_zero, seg_one, dist_I, U_zero_val, h1]
      norm_num
    have h := le_metricSlope_of_curve neverBot_phi (mem_dom_phi (U 0))
      (isGeodesic_seg (U 0) e1) (seg_zero (U 0) e1) (by rw [hd]; exact one_pos) (c := 1)
      (fun s hs => ⟨mem_dom_phi _, by
        rw [hd, phi_toReal, phi_toReal, seg_val (U 0) e1 ⟨hs.1.le, hs.2⟩, U_zero_val, h1]
        linarith⟩)
    exact_mod_cast h

theorem slopeR_U_zero : slopeR phi (U 0) = 1 := by
  unfold slopeR
  rw [metricSlope_U_zero]
  exact EReal.toReal_one

/-- The standing assumptions of Section `cp:ss-error` hold, with `ℓ = 0`. -/
theorem standing_U (N : ℕ) : Standing phi 0 (1 / 100) N U :=
  ⟨neverBot_phi, le_rfl, weak_phi, by norm_num, by norm_num, by norm_num,
    isMMSchemeUpTo_of_scheme isMMScheme_U N, by
      rw [metricSlope_U_zero]
      exact EReal.coe_lt_top 1⟩

/-- `d_{n+1} = τ` for `n < 100`. -/
theorem dseq_U {n : ℕ} (hn : n < 100) : dseq U (n + 1) = 1 / 100 := by
  rw [dseq_succ, dist_I, U_val hn.le, U_val (Nat.succ_le_of_lt hn)]
  push_cast
  have e : (n : ℝ) * (1 / 100) - ((n : ℝ) + 1) * (1 / 100) = -(1 / 100) := by ring
  rw [e, abs_neg]
  norm_num

/-- `D_n = 0` for `1 ≤ n < min{N, 100}`, for every choice of the geodesics. -/
theorem Dseq_eq_zero {N : ℕ} {fwd back : ℕ → ℝ → I} {u : ℝ → I}
    (hI : IsAdmInterp phi 0 (1 / 100) N U fwd u) (hB : IsBackChoice N U back) {n : ℕ}
    (hn : n + 1 < N) (hn' : n + 1 < 100) : Dseq fwd back (n + 1) = 0 := by
  refine DeltaSq_opposite (τ := 1 / 100) (hB n hn) (hI.between (n + 1) hn) ?_ ?_
  · rw [U_val (Nat.le_of_succ_le hn'.le), U_val hn'.le]
    push_cast
    ring
  · rw [U_val hn'.le, U_val (Nat.succ_le_of_lt hn')]
    push_cast
    ring

/-- The error function depends only on `d_1, …, d_N` and `D_1, …, D_{N-1}`. -/
theorem errorFunction_congr {τ T ell κ S : ℝ} {d d' D D' : ℕ → ℝ} {N : ℕ}
    (hd : ∀ n : ℕ, n < N → d (n + 1) = d' (n + 1))
    (hD : ∀ n : ℕ, n + 1 < N → D (n + 1) = D' (n + 1)) (t : ℝ) :
    errorFunction τ T ell κ S d D N t = errorFunction τ T ell κ S d' D' N t := by
  unfold errorFunction
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  have hval : errorValue τ ell κ S d D n = errorValue τ ell κ S d' D' n := by
    cases n with
    | zero =>
      have h1 : d 1 = d' 1 := hd 0 hn'
      rw [errorValue_zero, errorValue_zero, h1]
    | succ m =>
      have h1 : d (m + 2) = d' (m + 2) := hd (m + 1) hn'
      rw [errorValue_succ, errorValue_succ, h1, hD m hn']
  rw [hval]

/-- **Example `cp:ex-error`.**  On `[0,1]` with `φ(x) = -x`, `x_0 = 0`, `λ = 0`,
`τ = 1/100`, `T = 1/10`, `κ = 100`: the scheme `x_n = min{nτ,1}` satisfies the standing
assumptions, `|∂φ|(x_0) = 1`, and for every admissible interpolant and every choice of back
geodesics the weighted integral of the error function is larger than the bound
`τ(4 + τκ)|∂φ|²(x_0)` of \cite[Lemma 5.17]{LaM22}. -/
theorem cp_ex_error :
    Standing phi 0 (1 / 100) 10 U ∧ slopeR phi (U 0) = 1 ∧
      ∀ (fwd back : ℕ → ℝ → I) (u : ℝ → I), IsAdmInterp phi 0 (1 / 100) 10 U fwd u →
        IsBackChoice 10 U back →
        (1 / 100 : ℝ) * (4 + 1 / 100 * 100) * slopeR phi (U 0) ^ 2
          < ∫ t in Ico (0 : ℝ) (1 / 10), Real.exp (-4 * t) *
              schemeError phi 0 100 (1 / 100) (1 / 10) U fwd back t := by
  refine ⟨standing_U 10, slopeR_U_zero, fun fwd back u hI hB => ?_⟩
  have hN : ⌈(1 / 10 : ℝ) / (1 / 100)⌉₊ = 10 := by
    have : (1 / 10 : ℝ) / (1 / 100) = ((10 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  have hfun : (fun t : ℝ => Real.exp (-4 * t) *
      schemeError phi 0 100 (1 / 100) (1 / 10) U fwd back t)
      = fun t : ℝ => Real.exp (-4 * t) *
        errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100) (fun _ => 0)
          ⌈(1 / 10 : ℝ) / (1 / 100)⌉₊ t := by
    funext t
    unfold schemeError
    rw [slopeR_U_zero, errorFunction_congr (d' := fun _ => 1 / 100) (D' := fun _ => 0)
      (fun n hn => dseq_U (by rw [hN] at hn; omega))
      (fun n hn => Dseq_eq_zero hI hB (by rw [hN] at hn; exact hn) (by rw [hN] at hn; omega)) t]
  rw [hfun, slopeR_U_zero]
  have h := ex_error_scalar
  linarith [h.1, h.2]

end EVIPaper.Sec5.ExError
