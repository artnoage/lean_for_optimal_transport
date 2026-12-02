module

/- Part of the formalisation of the CurvatureSign project:
   Opposite-Direction Comparison (ODC) and Theorem `t:odc-P`
   (nonexpansive resolvents imply the exact discrete EVI `(P)`).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geometry

/-!
# Opposite-direction comparison and the exact discrete EVI

Paper: Section `ss:odc`, Definition `d:odc` and Theorem `t:odc-P`.

Throughout, `X` is a pseudometric space and geodesics are constant-speed minimizing curves on
`[0, 1]` from `EVIPaper.Sec2` (`IsGeodesic`, `IsGeodesicBetween`, `GeodesicSpace`).

## Contents

* `proxObj E s x ζ` — the proximal objective `F^s_x(ζ) = ½ d²(x, ζ) + s E(ζ)`.
* `IsProxMin E s x q` — `q` minimizes `proxObj E s x`.
* `ExactDiscreteEVI E h x q w` — the exact discrete EVI `(P)`.
* `ODC X` — Definition `d:odc`, almost-everywhere opposite-direction comparison.
* `proxMin_geod_interp` — geodesic resolvent interpolation (`p ∈ argmin F^s_η` implies
  `p ∈ argmin F^{(1-ε)s}_{γ(ε)}` along any geodesic `γ` from `η` to `p`).
* `dist_proxMin_le` — displacement bound `d(x, p) ≤ 2 L_E s` for globally `L_E`-Lipschitz `E`.
* `t_odc_P` — Theorem `t:odc-P`: under `ODC X`, globally Lipschitz `E`, and unique `1`-Lipschitz
  resolvents `J s` for `s ∈ (0, h]`, the step `q = J h μ` satisfies `(P)` against every `w`.
* `t_odc_spaces_inner` — Theorem `t:odc-spaces` (ii): every real inner product space satisfies `ODC`.
* `t_odc_spaces_prod` — Theorem `t:odc-spaces` (iii): the squared metric product of two `ODC`
  spaces satisfies `ODC`.

Note: Theorem `t:odc-spaces` (i) (metric trees) is not formalised in this module.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Proximal objectives and the exact discrete EVI `(P)` -/

/-- The proximal objective `F^s_x(ζ) = ½ d²(x, ζ) + s E(ζ)`. -/
noncomputable def proxObj (E : X → ℝ) (s : ℝ) (x ζ : X) : ℝ :=
  1 / 2 * dist x ζ ^ 2 + s * E ζ

/-- `q` is a global minimizer of `F^s_x`. -/
def IsProxMin (E : X → ℝ) (s : ℝ) (x q : X) : Prop :=
  ∀ ζ : X, proxObj E s x q ≤ proxObj E s x ζ

/-- **Equation `(P)`**: the exact discrete EVI for one proximal step `q` from `x` at step `h`
against observer `w`. -/
def ExactDiscreteEVI (E : X → ℝ) (h : ℝ) (x q w : X) : Prop :=
  1 / 2 * dist x q ^ 2 + h * E q + 1 / 2 * dist q w ^ 2 ≤ 1 / 2 * dist x w ^ 2 + h * E w

/-! ### Definition `d:odc` -/

/-- **Definition `d:odc`**: almost-everywhere opposite-direction comparison on `(X, d)`. -/
def ODC (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ μ ν : X, ∃ σ : ℝ → X, IsGeodesicBetween σ μ ν ∧
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Ioo (0 : ℝ) 1 ∧ volume (Ioo (0 : ℝ) 1 \ G) = 0 ∧
    ∀ t ∈ G, ∀ q : X, ∃ γ : ℝ → X, IsGeodesicBetween γ (σ t) q ∧
      limsup (fun ε : ℝ => dist (γ ε) (σ (t + (1 - t) * ε)) ^ 2 / ε ^ 2) (𝓝[>] 0) ≤
        dist (σ t) q ^ 2 + (1 - t) ^ 2 * dist μ ν ^ 2 +
        (1 - t) * liminf (fun δ : ℝ => (dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2) / δ) (𝓝[>] 0)

/-! ### Elementary proximal lemmas -/

/-- **Geodesic resolvent interpolation**: if `p` minimizes `F^s_η` and `γ` is a geodesic from
`η` to `p`, then `p` also minimizes `F^{(1-ε)s}_{γ(ε)}` for every `ε ∈ [0, 1)`. -/
theorem proxMin_geod_interp {E : X → ℝ} {s : ℝ} {η p : X}
    (hp : IsProxMin E s η p) {γ : ℝ → X} (hγ : IsGeodesicBetween γ η p)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsProxMin E ((1 - ε) * s) (γ ε) p := by
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simpa [hγ.2.1] using hp
  intro ζ
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hmem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0, hε1.le⟩
  have hd0 : dist η (γ ε) = ε * dist η p := by
    simpa [hγ.2.1, hγ.2.2] using hγ.1.dist_zero_left hmem
  have hd1 : dist (γ ε) p = (1 - ε) * dist η p := by
    simpa [hγ.2.1, hγ.2.2] using hγ.1.dist_one_right hmem
  have htri : dist η ζ ≤ dist η (γ ε) + dist (γ ε) ζ := dist_triangle η (γ ε) ζ
  have hsq : dist η ζ ^ 2 ≤
      dist η (γ ε) ^ 2 / ε + dist (γ ε) ζ ^ 2 / (1 - ε) := by
    have h1 : dist η ζ ^ 2 ≤ (dist η (γ ε) + dist (γ ε) ζ) ^ 2 := by
      nlinarith [dist_nonneg (x := η) (y := ζ), htri]
    have h2 : (dist η (γ ε) + dist (γ ε) ζ) ^ 2 ≤
        dist η (γ ε) ^ 2 / ε + dist (γ ε) ζ ^ 2 / (1 - ε) := by
      have hdiff : dist η (γ ε) ^ 2 / ε + dist (γ ε) ζ ^ 2 / (1 - ε) -
          (dist η (γ ε) + dist (γ ε) ζ) ^ 2 =
          ((1 - ε) * dist η (γ ε) - ε * dist (γ ε) ζ) ^ 2 / (ε * (1 - ε)) := by
        field_simp
        ring
      have hnn : 0 ≤ ((1 - ε) * dist η (γ ε) - ε * dist (γ ε) ζ) ^ 2 / (ε * (1 - ε)) :=
        div_nonneg (sq_nonneg _) (mul_pos hεpos h1ε).le
      linarith
    exact h1.trans h2
  have hmin : 1 / 2 * dist η p ^ 2 + s * E p ≤ 1 / 2 * dist η ζ ^ 2 + s * E ζ := hp ζ
  have hmul : (1 - ε) * (1 / 2 * dist η p ^ 2 + s * E p) ≤
      (1 - ε) * (1 / 2 * dist η ζ ^ 2 + s * E ζ) :=
    mul_le_mul_of_nonneg_left hmin h1ε.le
  unfold proxObj
  have heq_p : (1 - ε) * (1 / 2 * dist η p ^ 2) =
      1 / 2 * dist (γ ε) p ^ 2 + (1 - ε) * (dist η (γ ε) ^ 2 / (2 * ε)) := by
    rw [hd0, hd1]
    field_simp
    ring
  have hle_z : (1 - ε) * (1 / 2 * dist η ζ ^ 2) ≤
      1 / 2 * dist (γ ε) ζ ^ 2 + (1 - ε) * (dist η (γ ε) ^ 2 / (2 * ε)) := by
    have h1 : (1 - ε) * (1 / 2 * dist η ζ ^ 2) ≤
        (1 - ε) * (1 / 2 * (dist η (γ ε) ^ 2 / ε + dist (γ ε) ζ ^ 2 / (1 - ε))) :=
      mul_le_mul_of_nonneg_left (by linarith [hsq]) h1ε.le
    have h2 : (1 - ε) * (1 / 2 * (dist η (γ ε) ^ 2 / ε + dist (γ ε) ζ ^ 2 / (1 - ε))) =
        1 / 2 * dist (γ ε) ζ ^ 2 + (1 - ε) * (dist η (γ ε) ^ 2 / (2 * ε)) := by
      field_simp
      ring
    linarith
  linarith

/-- **Step displacement bound**: for globally `L_E`-Lipschitz `E`, any minimizer `p` of `F^s_x`
satisfies `d(x, p) ≤ 2 L_E s`. -/
theorem dist_proxMin_le {E : X → ℝ} {L_E s : ℝ} (hL : 0 ≤ L_E) (hs : 0 < s)
    (hLip : ∀ x y : X, |E x - E y| ≤ L_E * dist x y) {x p : X}
    (hp : IsProxMin E s x p) :
    dist x p ≤ 2 * L_E * s := by
  have hmin : 1 / 2 * dist x p ^ 2 + s * E p ≤ 1 / 2 * dist x x ^ 2 + s * E x := hp x
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hmin
  have hE : E x - E p ≤ L_E * dist x p := (abs_le.1 (hLip x p)).2
  have hsq : dist x p ^ 2 ≤ 2 * L_E * s * dist x p := by
    nlinarith [mul_le_mul_of_nonneg_left hE hs.le]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := p)) with hd0 | hdpos
  · rw [← hd0]; positivity
  · nlinarith

/-! ### Private helper lemmas for Theorem `t:odc-P` -/

/-- If `g ≥ 0` eventually and `g` is bounded above along a `NeBot` filter `l`, then
`(limsup g l)² ≤ limsup (g²) l`. -/
private theorem sq_limsup_le_limsup_sq {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℝ}
    (hnn : ∀ᶠ a in l, 0 ≤ g a) (hbd : IsBoundedUnder (· ≤ ·) l g) :
    limsup g l ^ 2 ≤ limsup (fun a => g a ^ 2) l := by
  have hcobd : IsCoboundedUnder (· ≤ ·) l g :=
    isCoboundedUnder_le_of_eventually_le l hnn
  have hnn_lim : 0 ≤ limsup g l :=
    le_limsup_of_frequently_le hnn.frequently hbd
  rcases hbd with ⟨B, hB⟩
  have hB' : ∀ᶠ a in l, g a ≤ B := Filter.eventually_map.1 hB
  have hBnn : 0 ≤ B := by
    obtain ⟨a, ha0, haB⟩ := (hnn.and hB').exists
    exact ha0.trans haB
  have hbd2 : IsBoundedUnder (· ≤ ·) l (fun a => g a ^ 2) :=
    ⟨B ^ 2, Filter.eventually_map.2 ((hnn.and hB').mono fun a ⟨ha0, haB⟩ => by nlinarith)⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < limsup g l := by
    by_contra hle
    push Not at hle
    have h0 : limsup g l = 0 := le_antisymm hle hnn_lim
    rw [h0, zero_pow two_ne_zero] at hlt
    have h02 : 0 ≤ limsup (fun a => g a ^ 2) l :=
      le_limsup_of_frequently_le (Eventually.of_forall fun a => sq_nonneg (g a)).frequently hbd2
    linarith
  let M := limsup (fun a => g a ^ 2) l
  have hMnn : 0 ≤ M :=
    le_limsup_of_frequently_le (Eventually.of_forall fun a => sq_nonneg (g a)).frequently hbd2
  let r := (Real.sqrt M + limsup g l) / 2
  have hsqrt_lt : Real.sqrt M < limsup g l := by
    rw [Real.sqrt_lt' hpos]
    exact hlt
  have hr_gt : Real.sqrt M < r := by dsimp [r]; linarith
  have hr_lt : r < limsup g l := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg M) hr_gt
  have hr2_gt : M < r ^ 2 := by
    have h1 : Real.sqrt M ^ 2 < r ^ 2 := by nlinarith [Real.sqrt_nonneg M]
    rwa [Real.sq_sqrt hMnn] at h1
  have hfreq : ∃ᶠ a in l, r < g a := frequently_lt_of_lt_limsup hcobd hr_lt
  have hfreq2 : ∃ᶠ a in l, r ^ 2 < g a ^ 2 :=
    hfreq.mono fun a ha => by nlinarith
  have hle2 : r ^ 2 ≤ M := le_limsup_of_frequently_le (hfreq2.mono fun _ h => h.le) hbd2
  linarith

/-- Boundedness of the squared-distance difference quotient along a geodesic. -/
private theorem geod_sqDist_diff_bound {σ : ℝ → X} (hσ : IsGeodesic σ) (q : X)
    {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ0 : 0 < δ) (hδt : δ ≤ t) :
    |(dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2) / δ| ≤
      dist (σ 0) (σ 1) * (2 * dist (σ t) q + dist (σ 0) (σ 1)) := by
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have htd_mem : t - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hstep : dist (σ t) (σ (t - δ)) = δ * dist (σ 0) (σ 1) := by
    rw [hσ.dist_eq t ht_mem (t - δ) htd_mem]
    have : |(t - δ) - t| = δ := by rw [show (t - δ) - t = -δ by ring, abs_neg, abs_of_pos hδ0]
    rw [this]
  have htri1 : dist (σ t) q - dist (σ (t - δ)) q ≤ dist (σ t) (σ (t - δ)) := by
    linarith [dist_triangle (σ t) (σ (t - δ)) q]
  have htri2 : dist (σ (t - δ)) q - dist (σ t) q ≤ dist (σ t) (σ (t - δ)) := by
    have := dist_triangle (σ (t - δ)) (σ t) q
    rw [dist_comm (σ (t - δ)) (σ t)] at this
    linarith
  have habs : |dist (σ t) q - dist (σ (t - δ)) q| ≤ δ * dist (σ 0) (σ 1) := by
    rw [← hstep]
    exact abs_le.2 ⟨by linarith, htri1⟩
  have hsum : dist (σ t) q + dist (σ (t - δ)) q ≤ 2 * dist (σ t) q + dist (σ 0) (σ 1) := by
    have hδ1 : δ ≤ 1 := hδt.trans ht1
    nlinarith [dist_nonneg (x := σ 0) (y := σ 1), htri2, hstep]
  have hsum_nn : 0 ≤ dist (σ t) q + dist (σ (t - δ)) q := add_nonneg dist_nonneg dist_nonneg
  rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]
  have hfac : dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2 =
      (dist (σ t) q - dist (σ (t - δ)) q) * (dist (σ t) q + dist (σ (t - δ)) q) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
  calc |dist (σ t) q - dist (σ (t - δ)) q| * (dist (σ t) q + dist (σ (t - δ)) q)
      ≤ (δ * dist (σ 0) (σ 1)) * (2 * dist (σ t) q + dist (σ 0) (σ 1)) :=
        mul_le_mul habs hsum hsum_nn (mul_nonneg hδ0.le dist_nonneg)
    _ = dist (σ 0) (σ 1) * (2 * dist (σ t) q + dist (σ 0) (σ 1)) * δ := by ring

/-- Boundedness of `d(γ(ε), σ(t + (1 - t) ε)) / ε` for geodesics `γ` from `σ t` to `q` and `σ`. -/
private theorem geod_sep_bound {σ γ : ℝ → X} (hσ : IsGeodesic σ) (hγ : IsGeodesic γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ0 : γ 0 = σ t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    dist (γ ε) (σ (t + (1 - t) * ε)) / ε ≤
      dist (γ 0) (γ 1) + (1 - t) * dist (σ 0) (σ 1) := by
  have hmem_ε : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
  have hmem_t : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hmem_te : t + (1 - t) * ε ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith
  have hd1 : dist (γ ε) (σ t) = ε * dist (γ 0) (γ 1) := by
    rw [dist_comm, ← hγ0]
    exact hγ.dist_zero_left hmem_ε
  have hd2 : dist (σ t) (σ (t + (1 - t) * ε)) = (1 - t) * ε * dist (σ 0) (σ 1) := by
    rw [hσ.dist_eq t hmem_t (t + (1 - t) * ε) hmem_te]
    have hnn : 0 ≤ (1 - t) * ε := mul_nonneg (sub_nonneg.2 ht1) hε0.le
    rw [show t + (1 - t) * ε - t = (1 - t) * ε by ring, abs_of_nonneg hnn]
  have htri := dist_triangle (γ ε) (σ t) (σ (t + (1 - t) * ε))
  rw [hd1, hd2] at htri
  rw [div_le_iff₀ hε0]
  linarith

/-- Step 1c of `t:odc-P`: `Φ(t) → E w` as `t → 1⁻`. -/
private theorem odc_phi_tendsto {E : X → ℝ} {L_E h b₀ : ℝ} {σ q : ℝ → X} {w : X}
    (hL : 0 ≤ L_E) (hh : 0 < h) (hb₀ : 0 ≤ b₀)
    (hLipE : ∀ x y : X, |E x - E y| ≤ L_E * dist x y)
    (hdisp : ∀ t ∈ Ico (0 : ℝ) 1, dist (σ t) (q t) ≤ 2 * L_E * h * (1 - t))
    (hdist_w : ∀ t ∈ Ico (0 : ℝ) 1, dist (q t) w ≤ (2 * L_E * h + b₀) * (1 - t)) :
    Tendsto
      (fun t => dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) + E (q t) +
        dist (q t) w ^ 2 / (2 * (1 - t) * h) - (1 - t) * b₀ ^ 2 / (2 * h))
      (𝓝[<] 1) (𝓝 (E w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := 2 * L_E * h + b₀
  have hKnn : 0 ≤ K := by positivity
  set Ctot := (2 * L_E * h) ^ 2 / (2 * h) + K ^ 2 / (2 * h) + b₀ ^ 2 / (2 * h) + L_E * K
  have hCnn : 0 ≤ Ctot := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
    Ioo_mem_nhdsLT (show 1 - ε / (Ctot + 1) < 1 by
      have : 0 < ε / (Ctot + 1) := div_pos hε (by linarith)
      linarith)] with t ht01 htε
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht01.1.le, ht01.2⟩
  have h1t_pos : 0 < 1 - t := sub_pos.2 ht01.2
  have h1t_lt : 1 - t < ε / (Ctot + 1) := by linarith [htε.1]
  have hterm1 : dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) ≤
      ((2 * L_E * h) ^ 2 / (2 * h)) * (1 - t) := by
    have h1 : dist (σ t) (q t) ^ 2 ≤ (2 * L_E * h * (1 - t)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hdisp t ht) 2
    have hden : 0 < 2 * (1 - t) * h := by positivity
    rw [div_le_iff₀ hden]
    have : ((2 * L_E * h) ^ 2 / (2 * h)) * (1 - t) * (2 * (1 - t) * h) =
        (2 * L_E * h * (1 - t)) ^ 2 := by field_simp
    linarith
  have hterm2 : dist (q t) w ^ 2 / (2 * (1 - t) * h) ≤ (K ^ 2 / (2 * h)) * (1 - t) := by
    have h1 : dist (q t) w ^ 2 ≤ (K * (1 - t)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hdist_w t ht) 2
    have hden : 0 < 2 * (1 - t) * h := by positivity
    rw [div_le_iff₀ hden]
    have : (K ^ 2 / (2 * h)) * (1 - t) * (2 * (1 - t) * h) = (K * (1 - t)) ^ 2 := by
      field_simp
    linarith
  have hterm3 : (1 - t) * b₀ ^ 2 / (2 * h) = (b₀ ^ 2 / (2 * h)) * (1 - t) := by ring
  have hterm4 : |E (q t) - E w| ≤ L_E * K * (1 - t) := by
    calc |E (q t) - E w| ≤ L_E * dist (q t) w := hLipE (q t) w
      _ ≤ L_E * (K * (1 - t)) := mul_le_mul_of_nonneg_left (hdist_w t ht) hL
      _ = L_E * K * (1 - t) := by ring
  rw [Real.dist_eq]
  have hΦdiff : dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) + E (q t) +
      dist (q t) w ^ 2 / (2 * (1 - t) * h) - (1 - t) * b₀ ^ 2 / (2 * h) - E w =
      dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) +
      dist (q t) w ^ 2 / (2 * (1 - t) * h) -
      (1 - t) * b₀ ^ 2 / (2 * h) + (E (q t) - E w) := by ring
  rw [hΦdiff]
  have h1nn : 0 ≤ dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) := by positivity
  have h2nn : 0 ≤ dist (q t) w ^ 2 / (2 * (1 - t) * h) := by positivity
  have h3nn : 0 ≤ (1 - t) * b₀ ^ 2 / (2 * h) := by positivity
  have habs : |dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) +
      dist (q t) w ^ 2 / (2 * (1 - t) * h) - (1 - t) * b₀ ^ 2 / (2 * h) + (E (q t) - E w)| ≤
      Ctot * (1 - t) := by
    have hle1 : |dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) +
        dist (q t) w ^ 2 / (2 * (1 - t) * h) - (1 - t) * b₀ ^ 2 / (2 * h) + (E (q t) - E w)| ≤
        dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) +
        dist (q t) w ^ 2 / (2 * (1 - t) * h) +
        (1 - t) * b₀ ^ 2 / (2 * h) + |E (q t) - E w| := by
      have := abs_le.1 (le_refl |E (q t) - E w|)
      rw [abs_le]
      constructor <;> linarith
    dsimp [Ctot]
    linarith
  have hlt_eps : Ctot * (1 - t) < ε := by
    have h1 : Ctot * (1 - t) ≤ (Ctot + 1) * (1 - t) := by nlinarith
    have h2 : (Ctot + 1) * (1 - t) < ε := (lt_div_iff₀' (by linarith)).1 h1t_lt
    linarith
  exact lt_of_le_of_lt habs hlt_eps

/-- Step 2a of `t:odc-P`: global Lipschitzness of `q(t) = J((1 - t) h, σ(t))` on `[0, 1)`. -/
private theorem odc_q_lip [GeodesicSpace X] {E : X → ℝ} {L_E h : ℝ} {σ : ℝ → X}
    (hh : 0 < h) (hσg : IsGeodesic σ)
    (J : ℝ → X → X)
    (hJmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x : X, IsProxMin E s x (J s x))
    (hJuniq : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x p : X, IsProxMin E s x p → p = J s x)
    (hJlip : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x y : X, dist (J s x) (J s y) ≤ dist x y)
    (hdisp : ∀ t ∈ Ico (0 : ℝ) 1, dist (σ t) (J ((1 - t) * h) (σ t)) ≤ 2 * L_E * h * (1 - t)) :
    ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1,
      dist (J ((1 - t₁) * h) (σ t₁)) (J ((1 - t₂) * h) (σ t₂)) ≤
        (2 * L_E * h + dist (σ 0) (σ 1)) * |t₂ - t₁| := by
  have hht : ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) * h ∈ Ioc (0 : ℝ) h := fun t ⟨ht0, ht1⟩ =>
    ⟨mul_pos (sub_pos.2 ht1) hh, by nlinarith⟩
  have hle : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1, t₁ ≤ t₂ →
      dist (J ((1 - t₁) * h) (σ t₁)) (J ((1 - t₂) * h) (σ t₂)) ≤
        (2 * L_E * h + dist (σ 0) (σ 1)) * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    let ε := (t₂ - t₁) / (1 - t₁)
    have h1t₁ : 0 < 1 - t₁ := sub_pos.2 ht₁.2
    have hε0 : 0 ≤ ε := div_nonneg (sub_nonneg.2 h12) h1t₁.le
    have hε1 : ε < 1 := (div_lt_one h1t₁).2 (by linarith [ht₂.2])
    have hs_eq : (1 - ε) * ((1 - t₁) * h) = (1 - t₂) * h := by
      dsimp [ε]; field_simp; ring
    obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic (σ t₁) (J ((1 - t₁) * h) (σ t₁))
    have hmin_ε : IsProxMin E ((1 - t₂) * h) (γ ε) (J ((1 - t₁) * h) (σ t₁)) := by
      rw [← hs_eq]
      exact proxMin_geod_interp (hJmin _ (hht t₁ ht₁) (σ t₁)) hγ hε0 hε1
    have hq1_eq : J ((1 - t₁) * h) (σ t₁) = J ((1 - t₂) * h) (γ ε) :=
      hJuniq _ (hht t₂ ht₂) (γ ε) _ hmin_ε
    have hstep1 : dist (J ((1 - t₁) * h) (σ t₁)) (J ((1 - t₂) * h) (σ t₂)) ≤ dist (γ ε) (σ t₂) := by
      rw [hq1_eq]
      exact hJlip _ (hht t₂ ht₂) (γ ε) (σ t₂)
    have hstep2 : dist (γ ε) (σ t₂) ≤ dist (γ ε) (σ t₁) + dist (σ t₁) (σ t₂) :=
      dist_triangle (γ ε) (σ t₁) (σ t₂)
    have hγd : dist (γ ε) (σ t₁) = ε * dist (σ t₁) (J ((1 - t₁) * h) (σ t₁)) := by
      rw [dist_comm, ← hγ.2.1]
      simpa [hγ.2.1, hγ.2.2] using hγ.1.dist_zero_left ⟨hε0, hε1.le⟩
    have hσd : dist (σ t₁) (σ t₂) = (t₂ - t₁) * dist (σ 0) (σ 1) := by
      rw [hσg.dist_eq t₁ ⟨ht₁.1, ht₁.2.le⟩ t₂ ⟨ht₂.1, ht₂.2.le⟩, abs_of_nonneg (sub_nonneg.2 h12)]
    have hbound : ε * dist (σ t₁) (J ((1 - t₁) * h) (σ t₁)) ≤ 2 * L_E * h * (t₂ - t₁) := by
      calc ε * dist (σ t₁) (J ((1 - t₁) * h) (σ t₁))
          ≤ ε * (2 * L_E * h * (1 - t₁)) := mul_le_mul_of_nonneg_left (hdisp t₁ ht₁) hε0
        _ = 2 * L_E * h * (t₂ - t₁) := by dsimp [ε]; field_simp
    linarith
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.2 h12)]
    exact hle t₁ ht₁ t₂ ht₂ h12
  · rw [dist_comm, abs_of_nonpos (sub_nonpos.2 h21), neg_sub]
    exact hle t₂ ht₂ t₁ ht₁ h21

/-- Step 2b-1 of `t:odc-P`: `f(t) = d(q t, w)² / (2 (1 - t) h)` is AC on `[0, 1 - η]`. -/
private theorem odc_ac_f {L_E h b₀ η : ℝ} {q : ℝ → X} {w : X}
    (hL : 0 ≤ L_E) (hh : 0 < h) (hb₀ : 0 ≤ b₀) (hη0 : 0 < η) (hη1 : η < 1)
    (hq_lip : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1,
      dist (q t₁) (q t₂) ≤ (2 * L_E * h + b₀) * |t₂ - t₁|) :
    AbsolutelyContinuousOnInterval (fun t => dist (q t) w ^ 2 / (2 * (1 - t) * h)) 0 (1 - η) := by
  set T := 1 - η
  have hT0 : 0 < T := sub_pos.2 hη1
  have hT1 : T < 1 := by dsimp [T]; linarith
  have hsub : Icc (0 : ℝ) T ⊆ Ico (0 : ℝ) 1 := fun t ⟨ht0, htT⟩ => ⟨ht0, lt_of_le_of_lt htT hT1⟩
  have hdw_lip : LipschitzOnWith ⟨2 * L_E * h + b₀, by positivity⟩
      (fun t => dist (q t) w) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    change dist (dist (q t₁) w) (dist (q t₂) w) ≤ (2 * L_E * h + b₀) * dist t₁ t₂
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t₁ t₂]
    exact (abs_dist_sub_le (q t₁) (q t₂) w).trans (hq_lip t₁ (hsub ht₁) t₂ (hsub ht₂))
  have hac_dw : AbsolutelyContinuousOnInterval (fun t => dist (q t) w) 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa [uIcc_of_le hT0.le] using hdw_lip
  have hinv_lip : LipschitzOnWith ⟨1 / (2 * h * η ^ 2), by positivity⟩
      (fun t : ℝ => (2 * (1 - t) * h)⁻¹) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    change dist ((2 * (1 - t₁) * h)⁻¹) ((2 * (1 - t₂) * h)⁻¹) ≤
      (1 / (2 * h * η ^ 2)) * dist t₁ t₂
    have h1 : η ≤ 1 - t₁ := by dsimp [T] at ht₁; linarith [ht₁.2]
    have h2 : η ≤ 1 - t₂ := by dsimp [T] at ht₂; linarith [ht₂.2]
    have h1pos : 0 < 1 - t₁ := lt_of_lt_of_le hη0 h1
    have h2pos : 0 < 1 - t₂ := lt_of_lt_of_le hη0 h2
    have h1ne : 1 - t₁ ≠ 0 := ne_of_gt h1pos
    have h2ne : 1 - t₂ ≠ 0 := ne_of_gt h2pos
    have hhne : h ≠ 0 := ne_of_gt hh
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (2 * (1 - t₁) * h)⁻¹ - (2 * (1 - t₂) * h)⁻¹ =
        (t₁ - t₂) / (2 * h * (1 - t₁) * (1 - t₂)) := by
      field_simp; ring
    have hden_pos : 0 < 2 * h * (1 - t₁) * (1 - t₂) := by positivity
    rw [heq, abs_div, abs_of_pos hden_pos, div_eq_mul_inv, mul_comm |t₁ - t₂|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [one_div]
    have hηsq : η ^ 2 ≤ (1 - t₁) * (1 - t₂) := by
      nlinarith [mul_le_mul h1 h2 hη0.le h1pos.le]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hac_inv : AbsolutelyContinuousOnInterval (fun t : ℝ => (2 * (1 - t) * h)⁻¹) 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa [uIcc_of_le hT0.le] using hinv_lip
  have hfeq : (fun t => dist (q t) w ^ 2 / (2 * (1 - t) * h)) =
      fun t => (dist (q t) w * dist (q t) w) * (2 * (1 - t) * h)⁻¹ := by
    funext t; rw [pow_two, div_eq_mul_inv]
  rw [hfeq]
  exact (hac_dw.fun_mul hac_dw).fun_mul hac_inv

/-- Step 2b-2 of `t:odc-P`: `Mtilde(t) = d(σ t, q t)² / (2 (1 - t) h) + E(q t)` is AC on `[0, 1 - η]`. -/
private theorem odc_ac_Mtilde {E : X → ℝ} {L_E h η : ℝ} {σ : ℝ → X}
    (hL : 0 ≤ L_E) (hh : 0 < h) (hη0 : 0 < η) (hη1 : η < 1) (hσg : IsGeodesic σ)
    (J : ℝ → X → X)
    (hJmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x : X, IsProxMin E s x (J s x))
    (hdisp : ∀ t ∈ Ico (0 : ℝ) 1, dist (σ t) (J ((1 - t) * h) (σ t)) ≤ 2 * L_E * h * (1 - t)) :
    AbsolutelyContinuousOnInterval
      (fun t => dist (σ t) (J ((1 - t) * h) (σ t)) ^ 2 / (2 * (1 - t) * h) +
        E (J ((1 - t) * h) (σ t))) 0 (1 - η) := by
  set T := 1 - η
  have hT0 : 0 < T := sub_pos.2 hη1
  have hT1 : T < 1 := by dsimp [T]; linarith
  have hsub : Icc (0 : ℝ) T ⊆ Ico (0 : ℝ) 1 := fun t ⟨ht0, htT⟩ => ⟨ht0, lt_of_le_of_lt htT hT1⟩
  have hht : ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) * h ∈ Ioc (0 : ℝ) h := fun t ⟨ht0, ht1⟩ =>
    ⟨mul_pos (sub_pos.2 ht1) hh, by nlinarith⟩
  set b₀ := dist (σ 0) (σ 1)
  have hb₀_nn : 0 ≤ b₀ := dist_nonneg
  let q : ℝ → X := fun t => J ((1 - t) * h) (σ t)
  let Mtilde : ℝ → ℝ := fun t => dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) + E (q t)
  set R := b₀ + 2 * L_E * h
  have hRnn : 0 ≤ R := by positivity
  set CM := R * b₀ / (h * η) + R ^ 2 / (2 * h * η ^ 2)
  have hCMnn : 0 ≤ CM := by positivity
  have hM_one_side : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      Mtilde t₂ - Mtilde t₁ ≤ CM * |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hmin2 := hJmin _ (hht t₂ (hsub ht₂)) (σ t₂) (q t₁)
    have h1t₂ : 0 < 1 - t₂ := sub_pos.2 (hsub ht₂).2
    have h1t₁ : 0 < 1 - t₁ := sub_pos.2 (hsub ht₁).2
    have hη₁ : η ≤ 1 - t₁ := by dsimp [T] at ht₁; linarith [ht₁.2]
    have hη₂ : η ≤ 1 - t₂ := by dsimp [T] at ht₂; linarith [ht₂.2]
    have hMle : Mtilde t₂ ≤ dist (σ t₂) (q t₁) ^ 2 / (2 * (1 - t₂) * h) + E (q t₁) := by
      unfold proxObj at hmin2
      have hden : 0 < (1 - t₂) * h := mul_pos h1t₂ hh
      have := (div_le_div_iff_of_pos_right hden).2 hmin2
      dsimp [Mtilde, q]
      have h1 : (1 / 2 * dist (σ t₂) (J ((1 - t₂) * h) (σ t₂)) ^ 2 +
          (1 - t₂) * h * E (J ((1 - t₂) * h) (σ t₂))) / ((1 - t₂) * h) =
          dist (σ t₂) (J ((1 - t₂) * h) (σ t₂)) ^ 2 / (2 * (1 - t₂) * h) +
          E (J ((1 - t₂) * h) (σ t₂)) := by field_simp
      have h2 : (1 / 2 * dist (σ t₂) (q t₁) ^ 2 + (1 - t₂) * h * E (q t₁)) / ((1 - t₂) * h) =
          dist (σ t₂) (q t₁) ^ 2 / (2 * (1 - t₂) * h) + E (q t₁) := by field_simp
      linarith
    have hdiff : Mtilde t₂ - Mtilde t₁ ≤
        dist (σ t₂) (q t₁) ^ 2 / (2 * (1 - t₂) * h) -
        dist (σ t₁) (q t₁) ^ 2 / (2 * (1 - t₁) * h) := by
      dsimp [Mtilde] at hMle ⊢; linarith
    set d₁ := dist (σ t₁) (q t₁)
    set d₂ := dist (σ t₂) (q t₁)
    have hd₁_le : d₁ ≤ R := by
      have := hdisp t₁ (hsub ht₁)
      dsimp [R, d₁, q]; nlinarith [ht₁.1]
    have hd₂_le : d₂ ≤ R := by
      have htri := dist_triangle (σ t₂) (σ t₁) (q t₁)
      have hσ12 : dist (σ t₂) (σ t₁) = |t₁ - t₂| * b₀ :=
        hσg.dist_eq t₂ ⟨ht₂.1, (hsub ht₂).2.le⟩ t₁ ⟨ht₁.1, (hsub ht₁).2.le⟩
      have habs1 : |t₁ - t₂| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht₁.1, ht₂.1, (hsub ht₁).2, (hsub ht₂).2]
      have hσ_le : dist (σ t₂) (σ t₁) ≤ b₀ := by rw [hσ12]; nlinarith
      have hd1_b := hdisp t₁ (hsub ht₁)
      have h2L : 0 ≤ 2 * L_E * h := by positivity
      dsimp [R, d₂, q] at *
      nlinarith [ht₁.1, htri, hσ_le, hd1_b, h2L]
    have hd_lip : |d₂ - d₁| ≤ b₀ * |t₂ - t₁| := by
      have h1 := abs_dist_sub_le (σ t₂) (σ t₁) (q t₁)
      have h2 : dist (σ t₂) (σ t₁) = |t₂ - t₁| * b₀ := by
        rw [hσg.dist_eq t₂ ⟨ht₂.1, (hsub ht₂).2.le⟩ t₁ ⟨ht₁.1, (hsub ht₁).2.le⟩, abs_sub_comm]
      linarith
    have hsplit : d₂ ^ 2 / (2 * (1 - t₂) * h) - d₁ ^ 2 / (2 * (1 - t₁) * h) =
        (d₂ ^ 2 - d₁ ^ 2) / (2 * (1 - t₂) * h) +
        d₁ ^ 2 * (t₂ - t₁) / (2 * h * (1 - t₁) * (1 - t₂)) := by
      field_simp; ring
    have hpA : (d₂ ^ 2 - d₁ ^ 2) / (2 * (1 - t₂) * h) ≤ R * b₀ / (h * η) * |t₂ - t₁| := by
      have hfac : d₂ ^ 2 - d₁ ^ 2 = (d₂ - d₁) * (d₂ + d₁) := by ring
      have hnum : d₂ ^ 2 - d₁ ^ 2 ≤ 2 * R * b₀ * |t₂ - t₁| := by
        rw [hfac]
        calc (d₂ - d₁) * (d₂ + d₁)
            ≤ |d₂ - d₁| * (2 * R) :=
              mul_le_mul (le_abs_self _) (by linarith) (add_nonneg dist_nonneg dist_nonneg)
                (abs_nonneg _)
          _ ≤ (b₀ * |t₂ - t₁|) * (2 * R) := mul_le_mul_of_nonneg_right hd_lip (by linarith)
          _ = 2 * R * b₀ * |t₂ - t₁| := by ring
      calc (d₂ ^ 2 - d₁ ^ 2) / (2 * (1 - t₂) * h)
          ≤ (2 * R * b₀ * |t₂ - t₁|) / (2 * (1 - t₂) * h) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * R * b₀ * |t₂ - t₁|) / (2 * η * h) := by
            rcases eq_or_lt_of_le (show 0 ≤ 2 * R * b₀ * |t₂ - t₁| by positivity) with hz | hp
            · rw [← hz]; simp
            · exact div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
        _ = R * b₀ / (h * η) * |t₂ - t₁| := by field_simp
    have hpB : d₁ ^ 2 * (t₂ - t₁) / (2 * h * (1 - t₁) * (1 - t₂)) ≤
        R ^ 2 / (2 * h * η ^ 2) * |t₂ - t₁| := by
      have hnum : d₁ ^ 2 * (t₂ - t₁) ≤ R ^ 2 * |t₂ - t₁| := by
        have hd1_sq : d₁ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hd₁_le 2
        calc d₁ ^ 2 * (t₂ - t₁)
            ≤ d₁ ^ 2 * |t₂ - t₁| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
          _ ≤ R ^ 2 * |t₂ - t₁| := mul_le_mul_of_nonneg_right hd1_sq (abs_nonneg _)
      have hηsq : η ^ 2 ≤ (1 - t₁) * (1 - t₂) := by
        nlinarith [mul_le_mul hη₁ hη₂ hη0.le h1t₁.le]
      calc d₁ ^ 2 * (t₂ - t₁) / (2 * h * (1 - t₁) * (1 - t₂))
          ≤ (R ^ 2 * |t₂ - t₁|) / (2 * h * (1 - t₁) * (1 - t₂)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (R ^ 2 * |t₂ - t₁|) / (2 * h * η ^ 2) := by
            rcases eq_or_lt_of_le (show 0 ≤ R ^ 2 * |t₂ - t₁| by positivity) with hz | hp
            · rw [← hz]; simp
            · exact div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
        _ = R ^ 2 / (2 * h * η ^ 2) * |t₂ - t₁| := by ring
    dsimp [CM]
    linarith
  have hM_lip : LipschitzOnWith ⟨CM, hCMnn⟩ Mtilde (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    change dist (Mtilde t₁) (Mtilde t₂) ≤ CM * dist t₁ t₂
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have h1 := hM_one_side t₁ ht₁ t₂ ht₂
    rw [abs_sub_comm] at h1
    exact ⟨by linarith, by linarith [hM_one_side t₂ ht₂ t₁ ht₁]⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  simpa [uIcc_of_le hT0.le] using hM_lip

/-- Step 2b-3 of `t:odc-P`: the affine term `(1 - t) b₀² / (2 h)` is AC on `[0, T]`. -/
private theorem odc_ac_aff {h b₀ T : ℝ} (hh : 0 < h) (hT0 : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => (1 - t) * b₀ ^ 2 / (2 * h)) 0 T := by
  have hlip : LipschitzOnWith ⟨b₀ ^ 2 / (2 * h), by positivity⟩
      (fun t => (1 - t) * b₀ ^ 2 / (2 * h)) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ => ?_
    change dist ((1 - t₁) * b₀ ^ 2 / (2 * h)) ((1 - t₂) * b₀ ^ 2 / (2 * h)) ≤
      b₀ ^ 2 / (2 * h) * dist t₁ t₂
    rw [Real.dist_eq, Real.dist_eq]
    have : (1 - t₁) * b₀ ^ 2 / (2 * h) - (1 - t₂) * b₀ ^ 2 / (2 * h) =
        (b₀ ^ 2 / (2 * h)) * (t₂ - t₁) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b₀ ^ 2 / (2 * h)), abs_sub_comm]
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  simpa [uIcc_of_le hT0] using hlip

/-- Step 3a of `t:odc-P`: lower bound `(D_t² - b²) / (2 τ² h) ≤ deriv Mtilde t`. -/
private theorem odc_deriv_Mtilde_ge {E : X → ℝ} {h t D_t : ℝ} {σ : ℝ → X}
    (hh : 0 < h) (ht0 : 0 < t) (ht1 : t < 1) (hσg : IsGeodesic σ)
    (J : ℝ → X → X)
    (hJmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x : X, IsProxMin E s x (J s x))
    (hM_diff : DifferentiableAt ℝ
      (fun s => dist (σ s) (J ((1 - s) * h) (σ s)) ^ 2 / (2 * (1 - s) * h) +
        E (J ((1 - s) * h) (σ s))) t)
    (h996 : D_t ^ 2 - dist (σ t) (J ((1 - t) * h) (σ t)) ^ 2 -
        ((1 - t) * dist (σ 0) (σ 1)) ^ 2 ≤
      (1 - t) * liminf
        (fun δ : ℝ => (dist (σ t) (J ((1 - t) * h) (σ t)) ^ 2 -
          dist (σ (t - δ)) (J ((1 - t) * h) (σ t)) ^ 2) / δ) (𝓝[>] 0)) :
    (D_t ^ 2 - ((1 - t) * dist (σ 0) (σ 1)) ^ 2) / (2 * (1 - t) ^ 2 * h) ≤
      deriv (fun s => dist (σ s) (J ((1 - s) * h) (σ s)) ^ 2 / (2 * (1 - s) * h) +
        E (J ((1 - s) * h) (σ s))) t := by
  let q : ℝ → X := fun s => J ((1 - s) * h) (σ s)
  let Mtilde : ℝ → ℝ := fun s => dist (σ s) (q s) ^ 2 / (2 * (1 - s) * h) + E (q s)
  set τ := 1 - t
  have hτ_pos : 0 < τ := sub_pos.2 ht1
  set b₀ := dist (σ 0) (σ 1)
  set a := dist (σ t) (q t)
  set b := τ * b₀
  set L_bw := liminf (fun δ : ℝ => (dist (σ t) (q t) ^ 2 - dist (σ (t - δ)) (q t) ^ 2) / δ) (𝓝[>] 0)
  have hht : ∀ s ∈ Ico (0 : ℝ) 1, (1 - s) * h ∈ Ioc (0 : ℝ) h := fun s ⟨hs0, hs1⟩ =>
    ⟨mul_pos (sub_pos.2 hs1) hh, by nlinarith⟩
  have h_lhs_tend : Tendsto (fun δ : ℝ => (Mtilde t - Mtilde (t - δ)) / δ)
      (𝓝[>] 0) (𝓝 (deriv Mtilde t)) := by
    have hslope := hM_diff.hasDerivAt.tendsto_slope_zero_left
    have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => neg_lt_zero.2 hδ⟩
    have hcomp := hslope.comp hneg
    refine hcomp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => ?_)
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    have hsub : t + -δ = t - δ := by ring
    dsimp only [Function.comp_apply, Mtilde, q]
    rw [hsub, smul_eq_mul, inv_neg, neg_mul, ← div_eq_inv_mul, ← neg_div, neg_sub]
  let rhsM : ℝ → ℝ := fun δ =>
    a ^ 2 / (2 * h * τ * (τ + δ)) +
    1 / (2 * h * (τ + δ)) * ((dist (σ t) (q t) ^ 2 - dist (σ (t - δ)) (q t) ^ 2) / δ)
  have hpw : ∀ᶠ δ : ℝ in 𝓝[>] 0, rhsM δ ≤ (Mtilde t - Mtilde (t - δ)) / δ := by
    filter_upwards [Ioo_mem_nhdsGT ht0] with δ ⟨hδ0, hδt⟩
    have htd : t - δ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmin_d := hJmin _ (hht (t - δ) htd) (σ (t - δ)) (q t)
    unfold proxObj at hmin_d
    have h1td : 1 - (t - δ) = τ + δ := by dsimp [τ]; ring
    have hden_d : 0 < (τ + δ) * h := by positivity
    have hMd_le : Mtilde (t - δ) ≤ dist (σ (t - δ)) (q t) ^ 2 / (2 * (τ + δ) * h) + E (q t) := by
      have := (div_le_div_iff_of_pos_right hden_d).2 hmin_d
      dsimp [Mtilde, q]
      rw [h1td] at this ⊢
      have h1 : (1 / 2 * dist (σ (t - δ)) (J ((τ + δ) * h) (σ (t - δ))) ^ 2 +
          (τ + δ) * h * E (J ((τ + δ) * h) (σ (t - δ)))) / ((τ + δ) * h) =
          dist (σ (t - δ)) (J ((τ + δ) * h) (σ (t - δ))) ^ 2 / (2 * (τ + δ) * h) +
          E (J ((τ + δ) * h) (σ (t - δ))) := by field_simp
      have h2 : (1 / 2 * dist (σ (t - δ)) (q t) ^ 2 + (τ + δ) * h * E (q t)) / ((τ + δ) * h) =
          dist (σ (t - δ)) (q t) ^ 2 / (2 * (τ + δ) * h) + E (q t) := by field_simp
      linarith
    have hsub_le : dist (σ t) (q t) ^ 2 / (2 * τ * h) -
        dist (σ (t - δ)) (q t) ^ 2 / (2 * (τ + δ) * h) ≤ Mtilde t - Mtilde (t - δ) := by
      dsimp [Mtilde, τ]; linarith
    have halg : (dist (σ t) (q t) ^ 2 / (2 * τ * h) -
        dist (σ (t - δ)) (q t) ^ 2 / (2 * (τ + δ) * h)) / δ = rhsM δ := by
      dsimp [rhsM, a]; field_simp; ring
    rw [← halg]
    exact div_le_div_of_nonneg_right hsub_le hδ0.le
  have hterm1_tend : Tendsto (fun δ : ℝ => a ^ 2 / (2 * h * τ * (τ + δ)))
      (𝓝[>] 0) (𝓝 (a ^ 2 / (2 * h * τ * τ))) := by
    have hcont : ContinuousAt (fun δ : ℝ => a ^ 2 / (2 * h * τ * (τ + δ))) 0 := by
      apply ContinuousAt.div continuousAt_const
      · fun_prop
      · positivity
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hM_le_all : ∀ r : ℝ, r < L_bw → a ^ 2 / (2 * τ ^ 2 * h) + r / (2 * τ * h) ≤ deriv Mtilde t := by
    intro r hr
    have hbd_bw : IsBoundedUnder (· ≥ ·) (𝓝[>] 0)
        (fun δ : ℝ => (dist (σ t) (q t) ^ 2 - dist (σ (t - δ)) (q t) ^ 2) / δ) :=
      ⟨-(b₀ * (2 * a + b₀)), Filter.eventually_map.2
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht0) fun δ ⟨hδ0, hδt⟩ => by
          have h1 := geod_sqDist_diff_bound hσg (q t) ht0.le ht1.le hδ0 hδt.le
          exact (abs_le.1 h1).1)⟩
    have hev_r : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        r < (dist (σ t) (q t) ^ 2 - dist (σ (t - δ)) (q t) ^ 2) / δ :=
      eventually_lt_of_lt_liminf hr hbd_bw
    have hlower_tend : Tendsto
        (fun δ : ℝ => a ^ 2 / (2 * h * τ * (τ + δ)) + 1 / (2 * h * (τ + δ)) * r)
        (𝓝[>] 0) (𝓝 (a ^ 2 / (2 * τ ^ 2 * h) + r / (2 * τ * h))) := by
      have h2 : Tendsto (fun δ : ℝ => 1 / (2 * h * (τ + δ)) * r)
          (𝓝[>] 0) (𝓝 (r / (2 * τ * h))) := by
        have hc : ContinuousAt (fun δ : ℝ => 1 / (2 * h * (τ + δ)) * r) 0 := by
          apply ContinuousAt.mul _ continuousAt_const
          apply ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        convert this using 2
        ring
      convert hterm1_tend.add h2 using 2
      ring
    have hev_le : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        a ^ 2 / (2 * h * τ * (τ + δ)) + 1 / (2 * h * (τ + δ)) * r ≤
        (Mtilde t - Mtilde (t - δ)) / δ := by
      filter_upwards [hpw, hev_r, self_mem_nhdsWithin] with δ h1 h2 hδ0
      have hδpos : 0 < δ := hδ0
      have hfac_pos : 0 ≤ 1 / (2 * h * (τ + δ)) := by positivity
      calc a ^ 2 / (2 * h * τ * (τ + δ)) + 1 / (2 * h * (τ + δ)) * r
          ≤ rhsM δ := by
            dsimp [rhsM]
            linarith [mul_le_mul_of_nonneg_left h2.le hfac_pos]
        _ ≤ (Mtilde t - Mtilde (t - δ)) / δ := h1
    exact le_of_tendsto_of_tendsto hlower_tend h_lhs_tend hev_le
  have hM_Lbw : a ^ 2 / (2 * τ ^ 2 * h) + L_bw / (2 * τ * h) ≤ deriv Mtilde t := by
    by_contra hlt
    push Not at hlt
    set ε0 := (a ^ 2 / (2 * τ ^ 2 * h) + L_bw / (2 * τ * h) - deriv Mtilde t) * (τ * h)
    have hε0 : 0 < ε0 := mul_pos (sub_pos.2 hlt) (mul_pos hτ_pos hh)
    have h_step := hM_le_all (L_bw - ε0) (by linarith)
    have heq : a ^ 2 / (2 * τ ^ 2 * h) + (L_bw - ε0) / (2 * τ * h) =
        (a ^ 2 / (2 * τ ^ 2 * h) + L_bw / (2 * τ * h) + deriv Mtilde t) / 2 := by
      dsimp [ε0]; field_simp; ring
    linarith
  have hcomb : (D_t ^ 2 - b ^ 2) / (2 * τ ^ 2 * h) ≤
      a ^ 2 / (2 * τ ^ 2 * h) + L_bw / (2 * τ * h) := by
    have : a ^ 2 / (2 * τ ^ 2 * h) + L_bw / (2 * τ * h) =
        (a ^ 2 + τ * L_bw) / (2 * τ ^ 2 * h) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith [h996]) (by positivity)
  exact hcomb.trans hM_Lbw

/-- Step 3b of `t:odc-P`: lower bound `(c² - 2 c D_t) / (2 τ² h) ≤ deriv f t`. -/
private theorem odc_deriv_f_ge {E : X → ℝ} {h t : ℝ} {σ γ₁ : ℝ → X} {w : X}
    (hh : 0 < h) (ht0 : 0 < t) (ht1 : t < 1)
    (J : ℝ → X → X)
    (hJmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x : X, IsProxMin E s x (J s x))
    (hJuniq : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x p : X, IsProxMin E s x p → p = J s x)
    (hJlip : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x y : X, dist (J s x) (J s y) ≤ dist x y)
    (hγ₁ : IsGeodesicBetween γ₁ (σ t) (J ((1 - t) * h) (σ t)))
    (hf_diff : DifferentiableAt ℝ
      (fun s => dist (J ((1 - s) * h) (σ s)) w ^ 2 / (2 * (1 - s) * h)) t)
    (hg_bd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun ε : ℝ => dist (γ₁ ε) (σ (t + (1 - t) * ε)) / ε))
    (hD_nn : 0 ≤ limsup (fun ε : ℝ => dist (γ₁ ε) (σ (t + (1 - t) * ε)) / ε) (𝓝[>] 0)) :
    (dist (J ((1 - t) * h) (σ t)) w ^ 2 -
        2 * dist (J ((1 - t) * h) (σ t)) w *
          limsup (fun ε : ℝ => dist (γ₁ ε) (σ (t + (1 - t) * ε)) / ε) (𝓝[>] 0)) /
        (2 * (1 - t) ^ 2 * h) ≤
      deriv (fun s => dist (J ((1 - s) * h) (σ s)) w ^ 2 / (2 * (1 - s) * h)) t := by
  let q : ℝ → X := fun s => J ((1 - s) * h) (σ s)
  let f : ℝ → ℝ := fun s => dist (q s) w ^ 2 / (2 * (1 - s) * h)
  set τ := 1 - t
  have hτ_pos : 0 < τ := sub_pos.2 ht1
  set c := dist (q t) w
  let g_sep : ℝ → ℝ := fun ε => dist (γ₁ ε) (σ (t + τ * ε)) / ε
  set D_t := limsup g_sep (𝓝[>] 0)
  have hht : ∀ s ∈ Ico (0 : ℝ) 1, (1 - s) * h ∈ Ioc (0 : ℝ) h := fun s ⟨hs0, hs1⟩ =>
    ⟨mul_pos (sub_pos.2 hs1) hh, by nlinarith⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := q t) (y := w)) with hc0 | hcpos
  · have hceq : c = 0 := hc0.symm
    have hft0 : f t = 0 := by dsimp [f]; rw [show dist (q t) w = 0 from hceq]; simp
    have hmin_f : IsLocalMin f t := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s ⟨hs0, hs1⟩
      rw [hft0]
      dsimp [f]
      have h1s : 0 < 1 - s := sub_pos.2 hs1
      exact div_nonneg (sq_nonneg _) (by positivity)
    rw [hmin_f.deriv_eq_zero, hceq]
    simp
  · have h_rhs_tend : Tendsto (fun δ : ℝ => (f (t + δ) - f t) / δ)
        (𝓝[>] 0) (𝓝 (deriv f t)) := by
      have hslope := hf_diff.hasDerivAt.tendsto_slope_zero_right
      refine hslope.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ => ?_)
      dsimp only [f, q]
      rw [smul_eq_mul, ← div_eq_inv_mul]
    have hf_le_all : ∀ R : ℝ, D_t < R → (c ^ 2 - 2 * c * R) / (2 * τ ^ 2 * h) ≤ deriv f t := by
      intro R hR
      have hR_pos : 0 < R := lt_of_le_of_lt hD_nn hR
      have hev_g : ∀ᶠ ε : ℝ in 𝓝[>] 0, g_sep ε < R :=
        eventually_lt_of_limsup_lt hR hg_bd
      have hdiv_tend : Tendsto (fun δ : ℝ => δ / τ) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (continuous_id.div_const τ).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => div_pos hδ hτ_pos⟩
      have hev_gδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, g_sep (δ / τ) < R := hdiv_tend.eventually hev_g
      have hδ_small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ ∧ R * (δ / τ) < c := by
        have h1 : Ioo (0 : ℝ) τ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hτ_pos
        have h2 : Ioo (0 : ℝ) (c * τ / R) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by positivity)
        filter_upwards [h1, h2] with δ h1δ h2δ
        refine ⟨h1δ.2, ?_⟩
        have : R * (δ / τ) < R * (c * τ / R / τ) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h2δ.2 hτ_pos) hR_pos
        have heq : R * (c * τ / R / τ) = c := by field_simp
        linarith
      have hev_lb : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          c ^ 2 / (2 * h * τ * (τ - δ)) - c * R / (τ * h * (τ - δ)) ≤
          (f (t + δ) - f t) / δ := by
        filter_upwards [hev_gδ, hδ_small, self_mem_nhdsWithin] with δ hgδ ⟨hδτ, hRδc⟩ hδ0
        have hδpos : 0 < δ := hδ0
        have hδne : δ ≠ 0 := ne_of_gt hδpos
        set ε := δ / τ
        have hε0 : 0 < ε := div_pos hδpos hτ_pos
        have hε1 : ε < 1 := (div_lt_one hτ_pos).2 hδτ
        have htd : t + δ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hs_eq : (1 - ε) * ((1 - t) * h) = (1 - (t + δ)) * h := by
          dsimp [ε, τ]; field_simp; ring
        have hmin_ε : IsProxMin E ((1 - (t + δ)) * h) (γ₁ ε) (q t) := by
          rw [← hs_eq]
          exact proxMin_geod_interp (hJmin _ (hht t ⟨ht0.le, ht1⟩) (σ t)) hγ₁ hε0.le hε1
        have hqt_eq : q t = J ((1 - (t + δ)) * h) (γ₁ ε) :=
          hJuniq _ (hht (t + δ) htd) (γ₁ ε) (q t) hmin_ε
        have hnonexp : dist (q t) (q (t + δ)) ≤ dist (γ₁ ε) (σ (t + δ)) := by
          rw [hqt_eq]
          exact hJlip _ (hht (t + δ) htd) (γ₁ ε) (σ (t + δ))
        have hteq : t + τ * ε = t + δ := by dsimp [ε]; field_simp
        have hdist_lt : dist (q t) (q (t + δ)) ≤ R * ε := by
          have h1 : dist (γ₁ ε) (σ (t + δ)) < R * ε := by
            rw [← hteq]
            exact (div_lt_iff₀ hε0).1 hgδ
          linarith
        have htri : c - dist (q t) (q (t + δ)) ≤ dist (q (t + δ)) w := by
          have := dist_triangle (q t) (q (t + δ)) w
          dsimp [c]; linarith
        have hpos_sub : 0 ≤ c - dist (q t) (q (t + δ)) := by linarith
        have hsq_lb : c ^ 2 - 2 * c * (R * ε) ≤ dist (q (t + δ)) w ^ 2 := by
          have h1 : (c - dist (q t) (q (t + δ))) ^ 2 ≤ dist (q (t + δ)) w ^ 2 :=
            pow_le_pow_left₀ hpos_sub htri 2
          nlinarith [sq_nonneg (dist (q t) (q (t + δ))), mul_le_mul_of_nonneg_left hdist_lt hcpos.le]
        have h1td_eq : 1 - (t + δ) = τ - δ := by dsimp [τ]; ring
        have hτδ_pos : 0 < τ - δ := sub_pos.2 hδτ
        have hf_sub : (f (t + δ) - f t) / δ =
            (dist (q (t + δ)) w ^ 2 / (2 * (τ - δ) * h) - c ^ 2 / (2 * τ * h)) / δ := by
          dsimp [f, c, τ]; rw [h1td_eq]
        rw [hf_sub]
        have hstep1 : ((c ^ 2 - 2 * c * (R * ε)) / (2 * (τ - δ) * h) - c ^ 2 / (2 * τ * h)) / δ ≤
            (dist (q (t + δ)) w ^ 2 / (2 * (τ - δ) * h) - c ^ 2 / (2 * τ * h)) / δ := by
          refine div_le_div_of_nonneg_right ?_ hδ0.le
          linarith [div_le_div_of_nonneg_right hsq_lb (by positivity : 0 ≤ 2 * (τ - δ) * h)]
        have halg : ((c ^ 2 - 2 * c * (R * ε)) / (2 * (τ - δ) * h) - c ^ 2 / (2 * τ * h)) / δ =
            c ^ 2 / (2 * h * τ * (τ - δ)) - c * R / (τ * h * (τ - δ)) := by
          dsimp [ε]; field_simp; ring
        linarith
      have hlb_tend : Tendsto
          (fun δ : ℝ => c ^ 2 / (2 * h * τ * (τ - δ)) - c * R / (τ * h * (τ - δ)))
          (𝓝[>] 0) (𝓝 ((c ^ 2 - 2 * c * R) / (2 * τ ^ 2 * h))) := by
        have hc : ContinuousAt
            (fun δ : ℝ => c ^ 2 / (2 * h * τ * (τ - δ)) - c * R / (τ * h * (τ - δ))) 0 := by
          apply ContinuousAt.sub
          · exact ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
          · exact ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        convert this using 2
        field_simp; ring
      exact le_of_tendsto_of_tendsto hlb_tend h_rhs_tend hev_lb
    by_contra hlt
    push Not at hlt
    set ε0 := ((c ^ 2 - 2 * c * D_t) / (2 * τ ^ 2 * h) - deriv f t) * (τ ^ 2 * h / (2 * c))
    have hε0 : 0 < ε0 := mul_pos (sub_pos.2 hlt) (by positivity)
    have h_step := hf_le_all (D_t + ε0) (by linarith)
    have hcne : c ≠ 0 := ne_of_gt hcpos
    have heq : (c ^ 2 - 2 * c * (D_t + ε0)) / (2 * τ ^ 2 * h) =
        ((c ^ 2 - 2 * c * D_t) / (2 * τ ^ 2 * h) + deriv f t) / 2 := by
      dsimp [ε0]; field_simp; ring
    linarith

/-! ### Theorem `t:odc-P` -/

/-- **Theorem `t:odc-P`**: on a geodesic space satisfying `ODC`, if `E` is globally `L_E`-Lipschitz
and for every `s ∈ (0, h]` the proximal objective `F^s_x` has a unique minimizer `J s x` which is
`1`-Lipschitz in `x`, then `q = J h μ` satisfies the exact discrete EVI `(P)` against every `w`. -/
theorem t_odc_P [GeodesicSpace X] (hODC : ODC X) {E : X → ℝ} {L_E h : ℝ}
    (hL : 0 ≤ L_E) (hh : 0 < h)
    (hLipE : ∀ x y : X, |E x - E y| ≤ L_E * dist x y)
    (J : ℝ → X → X)
    (hJmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x : X, IsProxMin E s x (J s x))
    (hJuniq : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x p : X, IsProxMin E s x p → p = J s x)
    (hJlip : ∀ s ∈ Ioc (0 : ℝ) h, ∀ x y : X, dist (J s x) (J s y) ≤ dist x y)
    (μ w : X) :
    ExactDiscreteEVI E h μ (J h μ) w := by
  obtain ⟨σ, hσ, G, _hGmeas, _hGsub, hGnull, hGbound⟩ := hODC μ w
  have hσg : IsGeodesic σ := hσ.1
  have hσ0 : σ 0 = μ := hσ.2.1
  have hσ1 : σ 1 = w := hσ.2.2
  set b₀ : ℝ := dist μ w
  have hb₀_nn : 0 ≤ b₀ := dist_nonneg
  have hσ_len : dist (σ 0) (σ 1) = b₀ := by rw [hσ0, hσ1]
  let q : ℝ → X := fun t => J ((1 - t) * h) (σ t)
  let Mtilde : ℝ → ℝ := fun t => dist (σ t) (q t) ^ 2 / (2 * (1 - t) * h) + E (q t)
  let f : ℝ → ℝ := fun t => dist (q t) w ^ 2 / (2 * (1 - t) * h)
  let Φ : ℝ → ℝ := fun t => Mtilde t + f t - (1 - t) * b₀ ^ 2 / (2 * h)
  have hht : ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) * h ∈ Ioc (0 : ℝ) h := fun t ⟨ht0, ht1⟩ =>
    ⟨mul_pos (sub_pos.2 ht1) hh, by nlinarith⟩
  -- Step 1: Displacement bounds and limit `Φ(t) → E w` as `t → 1⁻`.
  have hdisp : ∀ t ∈ Ico (0 : ℝ) 1, dist (σ t) (q t) ≤ 2 * L_E * h * (1 - t) := by
    intro t ht
    have h1 := dist_proxMin_le hL (hht t ht).1 hLipE (hJmin _ (hht t ht) (σ t))
    simpa [q, mul_assoc, mul_left_comm, mul_comm] using h1
  have hdist_w : ∀ t ∈ Ico (0 : ℝ) 1, dist (q t) w ≤ (2 * L_E * h + b₀) * (1 - t) := by
    intro t ht
    have htri := dist_triangle (q t) (σ t) w
    rw [dist_comm (q t) (σ t)] at htri
    have hσw : dist (σ t) w = (1 - t) * b₀ := by
      rw [← hσ1, hσg.dist_one_right ⟨ht.1, ht.2.le⟩, hσ_len]
    linarith [hdisp t ht]
  have hΦ_tendsto : Tendsto Φ (𝓝[<] 1) (𝓝 (E w)) :=
    odc_phi_tendsto hL hh hb₀_nn hLipE hdisp hdist_w
  -- Step 2: Global Lipschitzness of `q` on `[0, 1)`.
  have hq_lip : ∀ t₁ ∈ Ico (0 : ℝ) 1, ∀ t₂ ∈ Ico (0 : ℝ) 1,
      dist (q t₁) (q t₂) ≤ (2 * L_E * h + b₀) * |t₂ - t₁| := by
    simpa [q, hσ_len] using odc_q_lip hh hσg J hJmin hJuniq hJlip hdisp
  -- Step 3 + 4: Monotonicity `Φ 0 ≤ Φ (1 - η)` for every `η ∈ (0, 1)`.
  have hmono : ∀ η : ℝ, 0 < η → η < 1 → Φ 0 ≤ Φ (1 - η) := by
    intro η hη0 hη1
    set T := 1 - η
    have hT0 : 0 < T := sub_pos.2 hη1
    have hT1 : T < 1 := by dsimp [T]; linarith
    have hac_f : AbsolutelyContinuousOnInterval f 0 T :=
      odc_ac_f hL hh hb₀_nn hη0 hη1 hq_lip
    have hac_M : AbsolutelyContinuousOnInterval Mtilde 0 T :=
      odc_ac_Mtilde hL hh hη0 hη1 hσg J hJmin hdisp
    have hac_aff : AbsolutelyContinuousOnInterval (fun t => (1 - t) * b₀ ^ 2 / (2 * h)) 0 T :=
      odc_ac_aff hh hT0.le
    have hac_Φ : AbsolutelyContinuousOnInterval Φ 0 T := (hac_M.add hac_f).sub hac_aff
    have hderiv_nn : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), 0 ≤ deriv Φ t := by
      apply (ae_restrict_iff' measurableSet_Icc).2
      have hG_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → t ∈ G := by
        rw [ae_iff]
        have hsub_eq : {t : ℝ | ¬(t ∈ Ioo (0 : ℝ) 1 → t ∈ G)} = Ioo (0 : ℝ) 1 \ G := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_imp]
        rw [hsub_eq]
        exact hGnull
      filter_upwards [hac_M.ae_differentiableAt, hac_f.ae_differentiableAt, hG_ae,
        (show ∀ᵐ r : ℝ ∂volume, r ≠ 0 from by simp [ae_iff])] with t hMt hft hGt ht_ne0 ht0T
      have ht_pos : 0 < t := lt_of_le_of_ne ht0T.1 (Ne.symm ht_ne0)
      have ht_lt1 : t < 1 := lt_of_le_of_lt ht0T.2 hT1
      have ht_G : t ∈ G := hGt ⟨ht_pos, ht_lt1⟩
      have hM_diff : DifferentiableAt ℝ Mtilde t :=
        hMt (by simpa only [uIcc_of_le hT0.le] using ht0T)
      have hf_diff : DifferentiableAt ℝ f t :=
        hft (by simpa only [uIcc_of_le hT0.le] using ht0T)
      have haff_deriv : HasDerivAt (fun s => (1 - s) * b₀ ^ 2 / (2 * h))
          (-(b₀ ^ 2 / (2 * h))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        convert (h1.mul_const (b₀ ^ 2)).div_const (2 * h) using 1
        ring
      have hΦ_deriv : HasDerivAt Φ (deriv Mtilde t + deriv f t + b₀ ^ 2 / (2 * h)) t := by
        have := (hM_diff.hasDerivAt.fun_add hf_diff.hasDerivAt).fun_sub haff_deriv
        simpa [Φ, sub_neg_eq_add] using this
      rw [hΦ_deriv.deriv]
      set τ := 1 - t
      have hτ_pos : 0 < τ := sub_pos.2 ht_lt1
      set a := dist (σ t) (q t)
      set b := τ * b₀
      set c := dist (q t) w
      obtain ⟨γ₁, hγ₁, hODC_t⟩ := hGbound t ht_G (q t)
      let g_sep : ℝ → ℝ := fun ε => dist (γ₁ ε) (σ (t + τ * ε)) / ε
      set D_t := limsup g_sep (𝓝[>] 0)
      have hg_nn : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ g_sep ε :=
        Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ε hε =>
          div_nonneg dist_nonneg hε.1.le
      have hg_bd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) g_sep :=
        ⟨a + b, Filter.eventually_map.2
          (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ε hε => by
            have := geod_sep_bound hσg hγ₁.1 ht_pos.le ht_lt1.le hγ₁.2.1 hε.1 hε.2
            simpa [g_sep, hγ₁.2.1, hγ₁.2.2, hσ_len, a, b, τ] using this)⟩
      have hD_nn : 0 ≤ D_t := le_limsup_of_frequently_le hg_nn.frequently hg_bd
      have hD2_le : D_t ^ 2 ≤ limsup (fun ε : ℝ => dist (γ₁ ε) (σ (t + τ * ε)) ^ 2 / ε ^ 2) (𝓝[>] 0) := by
        have h := sq_limsup_le_limsup_sq hg_nn hg_bd
        simpa [g_sep, div_pow] using h
      have h996 : D_t ^ 2 - a ^ 2 - ((1 - t) * dist (σ 0) (σ 1)) ^ 2 ≤
          (1 - t) * liminf
            (fun δ : ℝ => (dist (σ t) (q t) ^ 2 - dist (σ (t - δ)) (q t) ^ 2) / δ) (𝓝[>] 0) := by
        rw [hσ_len]
        have : ((1 - t) * b₀) ^ 2 = (1 - t) ^ 2 * dist μ w ^ 2 := by dsimp [b₀]; ring
        linarith [hD2_le, hODC_t]
      have hM_deriv_lb : (D_t ^ 2 - b ^ 2) / (2 * τ ^ 2 * h) ≤ deriv Mtilde t := by
        have h := odc_deriv_Mtilde_ge hh ht_pos ht_lt1 hσg J hJmin hM_diff h996
        simpa [Mtilde, q, b, τ, hσ_len] using h
      have hf_deriv_lb : (c ^ 2 - 2 * c * D_t) / (2 * τ ^ 2 * h) ≤ deriv f t :=
        odc_deriv_f_ge hh ht_pos ht_lt1 J hJmin hJuniq hJlip hγ₁ hf_diff hg_bd hD_nn
      have hcomb : (D_t - c) ^ 2 / (2 * τ ^ 2 * h) ≤
          deriv Mtilde t + deriv f t + b₀ ^ 2 / (2 * h) := by
        have halg : (D_t ^ 2 - b ^ 2) / (2 * τ ^ 2 * h) +
            (c ^ 2 - 2 * c * D_t) / (2 * τ ^ 2 * h) + b₀ ^ 2 / (2 * h) =
            (D_t - c) ^ 2 / (2 * τ ^ 2 * h) := by
          dsimp [b]; field_simp; ring
        linarith
      exact le_trans (div_nonneg (sq_nonneg _) (by positivity)) hcomb
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, deriv Φ t :=
      intervalIntegral.integral_nonneg_of_ae_restrict hT0.le hderiv_nn
    rw [hac_Φ.integral_deriv_eq_sub] at hint_nn
    linarith
  have hΦ0_le : Φ 0 ≤ E w := by
    have hcomp : Tendsto (fun η : ℝ => Φ (1 - η)) (𝓝[>] 0) (𝓝 (E w)) := by
      have hsub_tend : Tendsto (fun η : ℝ => 1 - η) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hcont : Continuous (fun η : ℝ => 1 - η) := by fun_prop
        refine ⟨by simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => by
            show 1 - η < 1; linarith [Set.mem_Ioi.1 hη]⟩
      exact hΦ_tendsto.comp hsub_tend
    exact ge_of_tendsto hcomp
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun η ⟨hη0, hη1⟩ => hmono η hη0 hη1)
  unfold ExactDiscreteEVI
  have hΦ0 : Φ 0 = (dist μ (J h μ) ^ 2 + dist (J h μ) w ^ 2 - dist μ w ^ 2) / (2 * h) + E (J h μ) := by
    dsimp [Φ, Mtilde, f, q, b₀]
    rw [hσ0, sub_zero, one_mul, mul_one]
    ring
  rw [hΦ0] at hΦ0_le
  have hmul := mul_le_mul_of_nonneg_left hΦ0_le hh.le
  have halg : h * ((dist μ (J h μ) ^ 2 + dist (J h μ) w ^ 2 - dist μ w ^ 2) / (2 * h) + E (J h μ)) =
      1 / 2 * dist μ (J h μ) ^ 2 + h * E (J h μ) + 1 / 2 * dist (J h μ) w ^ 2 - 1 / 2 * dist μ w ^ 2 := by
    field_simp; ring
  linarith

/-! ### Theorem `t:odc-spaces` (ii) (inner product spaces) and (iii) (squared metric products) -/

/-- **Theorem `t:odc-spaces` (ii)** (Hilbert / real inner product spaces): every real inner product
space satisfies `ODC` (in fact with equality at every `t ∈ (0, 1)` along affine geodesics). -/
theorem t_odc_spaces_inner (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ODC H := by
  have hseg : ∀ x y : H, IsGeodesicBetween (fun s : ℝ => (1 - s) • x + s • y) x y := by
    intro x y
    refine ⟨⟨?_⟩, by simp, by simp⟩
    intro s _ t _
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (t - s) • (x - y) := by
      module
    rw [hsub, norm_smul, Real.norm_eq_abs]
    simp [sub_zero, one_smul, zero_smul, add_zero, zero_add]
  intro μ ν
  let σ : ℝ → H := fun s => (1 - s) • μ + s • ν
  refine ⟨σ, hseg μ ν, Ioo 0 1, measurableSet_Ioo, Subset.rfl, by simp, ?_⟩
  intro t _ht q
  let γ : ℝ → H := fun ε => (1 - ε) • σ t + ε • q
  refine ⟨γ, hseg (σ t) q, ?_⟩
  set τ := 1 - t
  have hlhs_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      dist (γ ε) (σ (t + τ * ε)) ^ 2 / ε ^ 2 =
        ‖(q - σ t) - τ • (ν - μ)‖ ^ 2 := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hdiff : γ ε - σ (t + τ * ε) = ε • ((q - σ t) - τ • (ν - μ)) := by
      dsimp [γ, σ, τ]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hεne)]
  have hlhs : limsup (fun ε : ℝ => dist (γ ε) (σ (t + τ * ε)) ^ 2 / ε ^ 2) (𝓝[>] 0) =
      ‖(q - σ t) - τ • (ν - μ)‖ ^ 2 := by
    rw [limsup_congr hlhs_ev]
    exact tendsto_const_nhds.limsup_eq
  have hrhs_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2) / δ =
        2 * @inner ℝ H _ (σ t - q) (ν - μ) - δ * ‖ν - μ‖ ^ 2 := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => ?_
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hdiff : σ (t - δ) - q = (σ t - q) - δ • (ν - μ) := by
      dsimp [σ]; module
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_sub_sq_real (σ t - q) (δ • (ν - μ)),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    field_simp; ring
  have hrhs_tend : Tendsto (fun δ : ℝ => (dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2) / δ)
      (𝓝[>] 0) (𝓝 (2 * @inner ℝ H _ (σ t - q) (ν - μ))) := by
    have hcont : ContinuousAt (fun δ : ℝ => 2 * @inner ℝ H _ (σ t - q) (ν - μ) - δ * ‖ν - μ‖ ^ 2) 0 := by
      fun_prop
    have ht0 : Tendsto (fun δ : ℝ => 2 * @inner ℝ H _ (σ t - q) (ν - μ) - δ * ‖ν - μ‖ ^ 2)
        (𝓝[>] 0) (𝓝 (2 * @inner ℝ H _ (σ t - q) (ν - μ))) := by
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact ht0.congr' (hrhs_ev.mono fun _ h => h.symm)
  rw [hlhs, hrhs_tend.liminf_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have h1 : dist (σ t) q = ‖q - σ t‖ := by rw [dist_comm, dist_eq_norm]
  have h2 : dist μ ν = ‖ν - μ‖ := by rw [dist_comm, dist_eq_norm]
  have h3 : @inner ℝ H _ (σ t - q) (ν - μ) = -@inner ℝ H _ (q - σ t) (ν - μ) := by
    rw [show σ t - q = -(q - σ t) by abel, inner_neg_left]
  rw [h1, h2, h3]
  linarith

private theorem limsup_add_le_of_nonneg {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hf0 : ∀ᶠ a in l, 0 ≤ f a) (hg0 : ∀ᶠ a in l, 0 ≤ g a)
    (hfb : IsBoundedUnder (· ≤ ·) l f) (hgb : IsBoundedUnder (· ≤ ·) l g) :
    limsup (fun a => f a + g a) l ≤ limsup f l + limsup g l := by
  have hcob : IsCoboundedUnder (· ≤ ·) l (fun a => f a + g a) :=
    isCoboundedUnder_le_of_eventually_le l ((hf0.and hg0).mono fun a ⟨h1, h2⟩ => add_nonneg h1 h2)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ a in l, f a < limsup f l + ε / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hfb
  have h2 : ∀ᶠ a in l, g a < limsup g l + ε / 2 :=
    eventually_lt_of_limsup_lt (by linarith) hgb
  exact limsup_le_of_le hcob ((h1.and h2).mono fun a ⟨ha1, ha2⟩ => by linarith)

private theorem le_liminf_add_of_bounded {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfb : IsBoundedUnder (· ≥ ·) l f) (hgb : IsBoundedUnder (· ≥ ·) l g)
    (hfu : IsBoundedUnder (· ≤ ·) l f) (hgu : IsBoundedUnder (· ≤ ·) l g) :
    liminf f l + liminf g l ≤ liminf (fun a => f a + g a) l := by
  have hcob : IsCoboundedUnder (· ≥ ·) l (fun a => f a + g a) := by
    rcases hfu with ⟨A, hA⟩
    rcases hgu with ⟨B, hB⟩
    exact isCoboundedUnder_ge_of_eventually_le l (x := A + B)
      (((Filter.eventually_map.1 hA).and (Filter.eventually_map.1 hB)).mono fun a ⟨h1, h2⟩ =>
        add_le_add h1 h2)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ a in l, liminf f l - ε / 2 < f a :=
    eventually_lt_of_lt_liminf (by linarith) hfb
  have h2 : ∀ᶠ a in l, liminf g l - ε / 2 < g a :=
    eventually_lt_of_lt_liminf (by linarith) hgb
  have hle : liminf f l + liminf g l - ε ≤ liminf (fun a => f a + g a) l :=
    le_liminf_of_le hcob ((h1.and h2).mono fun a ⟨ha1, ha2⟩ => by linarith)
  linarith

/-- **Theorem `t:odc-spaces` (iii)**: any squared metric product `Z` of two spaces `X₁, X₂`
satisfying `ODC` (meaning `Z` admits projections `π₁, π₂` and a pairing `pair` with
`d_Z²(z, w) = d₁²(π₁ z, π₁ w) + d₂²(π₂ z, π₂ w)`) satisfies `ODC`. -/
theorem t_odc_spaces_prod {X₁ X₂ Z : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace Z]
    (π₁ : Z → X₁) (π₂ : Z → X₂) (pair : X₁ → X₂ → Z)
    (hπ₁ : ∀ x y, π₁ (pair x y) = x) (hπ₂ : ∀ x y, π₂ (pair x y) = y)
    (heta : ∀ z, pair (π₁ z) (π₂ z) = z)
    (hsq : ∀ z w : Z, dist z w ^ 2 = dist (π₁ z) (π₁ w) ^ 2 + dist (π₂ z) (π₂ w) ^ 2)
    (hODC₁ : ODC X₁) (hODC₂ : ODC X₂) :
    ODC Z := by
  have hgeod_pair : ∀ {σ₁ : ℝ → X₁} {σ₂ : ℝ → X₂} {a b : Z},
      IsGeodesicBetween σ₁ (π₁ a) (π₁ b) → IsGeodesicBetween σ₂ (π₂ a) (π₂ b) →
      IsGeodesicBetween (fun s => pair (σ₁ s) (σ₂ s)) a b := by
    intro σ₁ σ₂ a b h1 h2
    have h0 : pair (σ₁ 0) (σ₂ 0) = a := by rw [h1.2.1, h2.2.1, heta]
    have h1' : pair (σ₁ 1) (σ₂ 1) = b := by rw [h1.2.2, h2.2.2, heta]
    refine ⟨⟨?_⟩, h0, h1'⟩
    intro s hs t ht
    have hsq_st : dist (pair (σ₁ s) (σ₂ s)) (pair (σ₁ t) (σ₂ t)) ^ 2 =
        (|t - s| * dist a b) ^ 2 := by
      rw [hsq, hπ₁, hπ₁, hπ₂, hπ₂, h1.1.dist_eq s hs t ht, h2.1.dist_eq s hs t ht,
        h1.2.1, h1.2.2, h2.2.1, h2.2.2, mul_pow, mul_pow, mul_pow, ← mul_add, ← hsq]
    have hlhs_nn : 0 ≤ dist (pair (σ₁ s) (σ₂ s)) (pair (σ₁ t) (σ₂ t)) := dist_nonneg
    have hrhs_nn : 0 ≤ |t - s| * dist a b := mul_nonneg (abs_nonneg _) dist_nonneg
    have heq : dist (pair (σ₁ s) (σ₂ s)) (pair (σ₁ t) (σ₂ t)) = |t - s| * dist a b := by
      nlinarith [sq_nonneg (dist (pair (σ₁ s) (σ₂ s)) (pair (σ₁ t) (σ₂ t)) - |t - s| * dist a b)]
    simpa [h0, h1'] using heq
  intro μ ν
  obtain ⟨σ₁, hσ₁, G₁, hG₁m, hG₁sub, hG₁null, hG₁b⟩ := hODC₁ (π₁ μ) (π₁ ν)
  obtain ⟨σ₂, hσ₂, G₂, hG₂m, hG₂sub, hG₂null, hG₂b⟩ := hODC₂ (π₂ μ) (π₂ ν)
  let σ : ℝ → Z := fun s => pair (σ₁ s) (σ₂ s)
  have hσ : IsGeodesicBetween σ μ ν := hgeod_pair hσ₁ hσ₂
  refine ⟨σ, hσ, G₁ ∩ G₂, hG₁m.inter hG₂m, inter_subset_left.trans hG₁sub, ?_, ?_⟩
  · have hdiff : Ioo (0 : ℝ) 1 \ (G₁ ∩ G₂) = (Ioo (0 : ℝ) 1 \ G₁) ∪ (Ioo (0 : ℝ) 1 \ G₂) :=
      sdiff_inter
    rw [hdiff]
    exact measure_union_null hG₁null hG₂null
  · intro t ht q
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := hG₁sub ht.1
    obtain ⟨γ₁, hγ₁, hODC₁_t⟩ := hG₁b t ht.1 (π₁ q)
    obtain ⟨γ₂, hγ₂, hODC₂_t⟩ := hG₂b t ht.2 (π₂ q)
    let γ : ℝ → Z := fun ε => pair (γ₁ ε) (γ₂ ε)
    have hγ : IsGeodesicBetween γ (σ t) q := by
      refine hgeod_pair ?_ ?_
      · simpa [σ, hπ₁] using hγ₁
      · simpa [σ, hπ₂] using hγ₂
    refine ⟨γ, hγ, ?_⟩
    set τ := 1 - t
    have hτ_nn : 0 ≤ τ := sub_nonneg.2 ht01.2.le
    have hlhs_eq : (fun ε : ℝ => dist (γ ε) (σ (t + τ * ε)) ^ 2 / ε ^ 2) =
        fun ε : ℝ => dist (γ₁ ε) (σ₁ (t + τ * ε)) ^ 2 / ε ^ 2 +
          dist (γ₂ ε) (σ₂ (t + τ * ε)) ^ 2 / ε ^ 2 := by
      funext ε
      dsimp [γ, σ]
      rw [hsq, hπ₁, hπ₁, hπ₂, hπ₂, add_div]
    have hsep_bd1 : IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun ε : ℝ => dist (γ₁ ε) (σ₁ (t + τ * ε)) ^ 2 / ε ^ 2) :=
      ⟨(dist (γ₁ 0) (γ₁ 1) + τ * dist (σ₁ 0) (σ₁ 1)) ^ 2, Filter.eventually_map.2
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ε hε => by
          have h := geod_sep_bound hσ₁.1 hγ₁.1 ht01.1.le ht01.2.le hγ₁.2.1 hε.1 hε.2
          rw [← div_pow]
          exact pow_le_pow_left₀ (div_nonneg dist_nonneg hε.1.le) h 2)⟩
    have hsep_bd2 : IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun ε : ℝ => dist (γ₂ ε) (σ₂ (t + τ * ε)) ^ 2 / ε ^ 2) :=
      ⟨(dist (γ₂ 0) (γ₂ 1) + τ * dist (σ₂ 0) (σ₂ 1)) ^ 2, Filter.eventually_map.2
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ε hε => by
          have h := geod_sep_bound hσ₂.1 hγ₂.1 ht01.1.le ht01.2.le hγ₂.2.1 hε.1 hε.2
          rw [← div_pow]
          exact pow_le_pow_left₀ (div_nonneg dist_nonneg hε.1.le) h 2)⟩
    have hlhs_le := limsup_add_le_of_nonneg
      (Eventually.of_forall fun ε => div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun ε => div_nonneg (sq_nonneg _) (sq_nonneg _))
      hsep_bd1 hsep_bd2
    rw [hlhs_eq]
    have hbw_eq : (fun δ : ℝ => (dist (σ t) q ^ 2 - dist (σ (t - δ)) q ^ 2) / δ) =
        fun δ : ℝ => (dist (σ₁ t) (π₁ q) ^ 2 - dist (σ₁ (t - δ)) (π₁ q) ^ 2) / δ +
          (dist (σ₂ t) (π₂ q) ^ 2 - dist (σ₂ (t - δ)) (π₂ q) ^ 2) / δ := by
      funext δ
      dsimp [σ]
      rw [hsq, hsq, hπ₁, hπ₂, hπ₁, hπ₂]
      ring
    have hbw_ge1 : IsBoundedUnder (· ≥ ·) (𝓝[>] 0)
        (fun δ : ℝ => (dist (σ₁ t) (π₁ q) ^ 2 - dist (σ₁ (t - δ)) (π₁ q) ^ 2) / δ) :=
      ⟨-(dist (σ₁ 0) (σ₁ 1) * (2 * dist (σ₁ t) (π₁ q) + dist (σ₁ 0) (σ₁ 1))),
        Filter.eventually_map.2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht01.1) fun δ ⟨hδ0, hδt⟩ =>
          (abs_le.1 (geod_sqDist_diff_bound hσ₁.1 (π₁ q) ht01.1.le ht01.2.le hδ0 hδt.le)).1)⟩
    have hbw_ge2 : IsBoundedUnder (· ≥ ·) (𝓝[>] 0)
        (fun δ : ℝ => (dist (σ₂ t) (π₂ q) ^ 2 - dist (σ₂ (t - δ)) (π₂ q) ^ 2) / δ) :=
      ⟨-(dist (σ₂ 0) (σ₂ 1) * (2 * dist (σ₂ t) (π₂ q) + dist (σ₂ 0) (σ₂ 1))),
        Filter.eventually_map.2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht01.1) fun δ ⟨hδ0, hδt⟩ =>
          (abs_le.1 (geod_sqDist_diff_bound hσ₂.1 (π₂ q) ht01.1.le ht01.2.le hδ0 hδt.le)).1)⟩
    have hbw_le1 : IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun δ : ℝ => (dist (σ₁ t) (π₁ q) ^ 2 - dist (σ₁ (t - δ)) (π₁ q) ^ 2) / δ) :=
      ⟨dist (σ₁ 0) (σ₁ 1) * (2 * dist (σ₁ t) (π₁ q) + dist (σ₁ 0) (σ₁ 1)),
        Filter.eventually_map.2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht01.1) fun δ ⟨hδ0, hδt⟩ =>
          (abs_le.1 (geod_sqDist_diff_bound hσ₁.1 (π₁ q) ht01.1.le ht01.2.le hδ0 hδt.le)).2)⟩
    have hbw_le2 : IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun δ : ℝ => (dist (σ₂ t) (π₂ q) ^ 2 - dist (σ₂ (t - δ)) (π₂ q) ^ 2) / δ) :=
      ⟨dist (σ₂ 0) (σ₂ 1) * (2 * dist (σ₂ t) (π₂ q) + dist (σ₂ 0) (σ₂ 1)),
        Filter.eventually_map.2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht01.1) fun δ ⟨hδ0, hδt⟩ =>
          (abs_le.1 (geod_sqDist_diff_bound hσ₂.1 (π₂ q) ht01.1.le ht01.2.le hδ0 hδt.le)).2)⟩
    have hbw_ge := le_liminf_add_of_bounded hbw_ge1 hbw_ge2 hbw_le1 hbw_le2
    rw [hbw_eq, hsq (σ t) q, hsq μ ν]
    dsimp only [σ]
    rw [hπ₁, hπ₂]
    have hmul_bw := mul_le_mul_of_nonneg_left hbw_ge hτ_nn
    linarith [hlhs_le, hODC₁_t, hODC₂_t, hmul_bw]

end CurvatureSign
