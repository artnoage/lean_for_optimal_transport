module

/- Part of the formalisation of the CurvatureSign project:
   Curve-adapted node comparison (Section `s:curve`: Definition `d:GS`, Lemma `l:descent`,
   and Proposition `p:G-contains` (i)–(ii)).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.Split
public import EVIPaper.Sec2.EVI

/-!
# Curve-adapted node comparison

Paper: Section `s:curve`, Lemma `l:descent`, Definition `d:GS`, and Proposition `p:G-contains`
(i)–(ii).

## Contents

* `metricInitialDescent a σ` — the metric initial descent `p_a(σ) ∈ [-∞, +∞]` of `F_a` along `σ`.
* `l_descent` — Lemma `l:descent`: proximal minimality and `λ`-convexity along `σ` yield
  `p_a(σ) ≤ τ (φ(v) - φ(x) - (λ/2) c²)`.
* `GeodIn K r₀ ζ` — constant-speed minimizing geodesics in `K` of length at most `r₀`.
* `Ftilde L ζ v` — the curve evaluator `F_v(ζ 0) + L(ζ; v)`.
* `CurveComparison K L Σ r₀ C C₀ Λ ω` — Definition `d:GS`, conditions `(GS)+(GM)`.
* `WeaklyConvexAlong K r₀ Σ φ lam` — weak `λ`-convexity of `φ` along a comparison family `Σ`.
* `upProd_le_metricInitialDescent` — first-variation link `⟨ξ, η⟩_up ≤ p_a(η)` via `cp_firstvar`.
* `p_G_contains_split` — Proposition `p:G-contains` (i): `(S)+(M)` implies `(GS)+(GM)`.
* `ChordInequality a x v σ` — equation `(e:chord)`, `1`-convexity of `F_a` along `σ`.
* `p_G_contains_chord` — Proposition `p:G-contains` (ii): chord families give `(GS)+(GM)` with
  `L ≡ 0`, `C = Λ = 0`, `ω ≡ 0`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows (Fsq)

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Private `EReal` order helpers -/

private theorem ereal_le_coe_of_forall_pos {z : EReal} {A : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ((A + ε : ℝ) : EReal)) :
    z ≤ (A : EReal) := by
  induction z using EReal.rec with
  | bot => exact bot_le
  | top =>
    exfalso
    have h1 := h 1 zero_lt_one
    exact not_lt_of_ge h1 (EReal.coe_lt_top (A + 1))
  | coe r =>
    exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε =>
      EReal.coe_le_coe_iff.1 (h ε hε))

private theorem coe_le_ereal_of_forall_pos {z : EReal} {A : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((A - ε : ℝ) : EReal) ≤ z) :
    (A : EReal) ≤ z := by
  induction z using EReal.rec with
  | bot =>
    exfalso
    have h1 := h 1 zero_lt_one
    exact not_lt_of_ge h1 (EReal.bot_lt_coe (A - 1))
  | top => exact le_top
  | coe r =>
    exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => by
      linarith [EReal.coe_le_coe_iff.1 (h ε hε)])

/-! ### Metric initial descent and Lemma `l:descent` -/

/-- The metric initial descent of `F_a` along a curve `σ` starting at `σ 0`:
`p_a(σ) = liminf_{s ↓ 0} (F_a(σ 0) - F_a(σ s)) / s ∈ [-∞, +∞]`. -/
noncomputable def metricInitialDescent (a : X) (σ : ℝ → X) : EReal :=
  Filter.liminf (fun s : ℝ => (((Fsq a (σ 0) - Fsq a (σ s)) / s : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- **Lemma `l:descent`**: if `x = σ 0` minimizes `φ + τ⁻¹ F_a` over a set `S` containing the
curve `σ : [0, 1] → X` from `x` to `v ∈ dom φ`, and `φ` satisfies the `λ`-convexity inequality
along `σ` with weight `c`, then `p_a(σ) ≤ τ (φ(v) - φ(x) - (λ/2) c²)`. -/
theorem l_descent {φ : X → EReal} (hbot : NeverBot φ) {τ lam c : ℝ} (hτ : 0 < τ)
    {S : Set X} {a x v : X} (hx : x ∈ dom φ) (_hv : v ∈ dom φ)
    {σ : ℝ → X} (hσ0 : σ 0 = x) (hσS : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ S)
    (hmin : ∀ y ∈ S, mmFunctional φ τ a x ≤ mmFunctional φ τ a y)
    (hconv : ∀ s ∈ Icc (0 : ℝ) 1,
      φ (σ s) ≤ (((1 - s) * (φ x).toReal + s * (φ v).toReal -
        lam / 2 * s * (1 - s) * c ^ 2 : ℝ) : EReal)) :
    metricInitialDescent a σ ≤
      ((τ * ((φ v).toReal - (φ x).toReal - lam / 2 * c ^ 2) : ℝ) : EReal) := by
  have hpw : ∀ s ∈ Ioo (0 : ℝ) 1,
      (Fsq a (σ 0) - Fsq a (σ s)) / s ≤
        τ * ((φ v).toReal - (φ x).toReal - lam / 2 * (1 - s) * c ^ 2) := by
    intro s ⟨hs0, hs1⟩
    have hm := hmin (σ s) (hσS s ⟨hs0.le, hs1.le⟩)
    have hc := hconv s ⟨hs0.le, hs1.le⟩
    have hlhs : mmFunctional φ τ a x =
        (((φ x).toReal + dist a x ^ 2 / (2 * τ) : ℝ) : EReal) := by
      rw [mmFunctional, EReal.coe_add, EReal.coe_toReal hx.ne (hbot x)]
    have hrhs : mmFunctional φ τ a (σ s) ≤
        ((((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * c ^ 2) +
          dist a (σ s) ^ 2 / (2 * τ) : ℝ) : EReal) := by
      rw [mmFunctional, EReal.coe_add]
      exact add_le_add hc le_rfl
    have hineq := EReal.coe_le_coe_iff.1 (hlhs ▸ hm.trans hrhs)
    rw [hσ0, Fsq, Fsq, dist_comm x a, dist_comm (σ s) a, div_le_iff₀ hs0]
    have hmul := mul_le_mul_of_nonneg_left hineq hτ.le
    have h1 : τ * ((φ x).toReal + dist a x ^ 2 / (2 * τ)) =
        τ * (φ x).toReal + 1 / 2 * dist a x ^ 2 := by field_simp
    have h2 : τ * ((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * c ^ 2 +
        dist a (σ s) ^ 2 / (2 * τ)) =
        τ * ((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * c ^ 2) +
          1 / 2 * dist a (σ s) ^ 2 := by field_simp
    linarith
  refine ereal_le_coe_of_forall_pos fun ε hε => ?_
  have hcont : ContinuousAt (fun s : ℝ => τ * (lam / 2 * s * c ^ 2)) 0 := by fun_prop
  have htend : Tendsto (fun s : ℝ => τ * (lam / 2 * s * c ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), τ * (lam / 2 * s * c ^ 2) < ε :=
    htend.eventually (Iio_mem_nhds hε)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (((Fsq a (σ 0) - Fsq a (σ s)) / s : ℝ) : EReal) ≤
        ((τ * ((φ v).toReal - (φ x).toReal - lam / 2 * c ^ 2) + ε : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hsmall] with s hs hsm
    refine EReal.coe_le_coe_iff.2 ?_
    have h1 := hpw s hs
    have h2 : τ * ((φ v).toReal - (φ x).toReal - lam / 2 * (1 - s) * c ^ 2) =
        τ * ((φ v).toReal - (φ x).toReal - lam / 2 * c ^ 2) + τ * (lam / 2 * s * c ^ 2) := by
      ring
    linarith
  exact Filter.liminf_le_of_frequently_le hev.frequently

/-! ### Definition `d:GS`: curve-adapted comparison -/

/-- The class `𝒢_{r₀}(K)` of constant-speed minimizing geodesics in `K` of length at most `r₀`. -/
def GeodIn (K : Set X) (r₀ : ℝ) (ζ : ℝ → X) : Prop :=
  IsGeodesic ζ ∧ (∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ K) ∧ dist (ζ 0) (ζ 1) ≤ r₀

/-- The evaluator `F̃(ζ; v) = F_v(ζ(0)) + L(ζ; v)`. -/
noncomputable def Ftilde (L : (ℝ → X) → X → ℝ) (ζ : ℝ → X) (v : X) : ℝ :=
  Fsq v (ζ 0) + L ζ v

/-- **Definition `d:GS`**: a curve-adapted comparison system `(L, Fam)` on `K` satisfying
`(GS)+(GM)` with constants `r₀ > 0`, `C, C₀, Λ ≥ 0` and modulus `ω`. Each element of `Fam ζ_prev v`
is a pair `(σ, c)` of a continuous curve `σ` from `x = ζ_prev 1` to `v` and a weight `c`. -/
structure CurveComparison (K : Set X) (L : (ℝ → X) → X → ℝ)
    (Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)) (r₀ C C₀ Λ : ℝ) (ω : ℝ → ℝ) : Prop where
  r₀_pos : 0 < r₀
  C_nonneg : 0 ≤ C
  C₀_nonneg : 0 ≤ C₀
  Λ_nonneg : 0 ≤ Λ
  ω_mono : MonotoneOn ω (Ici 0)
  ω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  /-- Nonemptiness of the curve family `Σ(ζ_prev; v)`. -/
  fam_nonempty : ∀ ζ_prev v, GeodIn K r₀ ζ_prev → v ∈ K → (Fam ζ_prev v).Nonempty
  /-- Every `(σ, c) ∈ Σ(ζ_prev; v)` is a continuous curve from `x = ζ_prev 1` to `v`. -/
  fam_curve : ∀ ζ_prev v σ c, GeodIn K r₀ ζ_prev → v ∈ K → (σ, c) ∈ Fam ζ_prev v →
    ContinuousOn σ (Icc 0 1) ∧ σ 0 = ζ_prev 1 ∧ σ 1 = v
  /-- Weight bound `d(x, v) ≤ c(σ) ≤ d(x, v) + C₀ d(a, x)`. -/
  weight_bound : ∀ ζ_prev v σ c, GeodIn K r₀ ζ_prev → v ∈ K → (σ, c) ∈ Fam ζ_prev v →
    dist (ζ_prev 1) v ≤ c ∧ c ≤ dist (ζ_prev 1) v + C₀ * dist (ζ_prev 0) (ζ_prev 1)
  /-- **(GM)**: `|L(ζ; v)| ≤ Λ d(ζ 0, ζ 1)`. -/
  L_bound : ∀ ζ v, GeodIn K r₀ ζ → v ∈ K → |L ζ v| ≤ Λ * dist (ζ 0) (ζ 1)
  /-- **(GS)**: curve-adapted node comparison with `ξ = ζ_prev.reverse`. -/
  GS : ∀ ζ_prev ζ v σ c, GeodIn K r₀ ζ_prev → GeodIn K r₀ ζ → ζ_prev 1 = ζ 0 → v ∈ K →
    (σ, c) ∈ Fam ζ_prev v →
    ((Ftilde L ζ v - Ftilde L ζ_prev v : ℝ) : EReal) ≤
      metricInitialDescent (ζ_prev 0) σ +
        ((C * (Real.sqrt (DeltaSq (fun t => ζ_prev (1 - t)) ζ) +
            dist (ζ_prev 0) (ζ_prev 1) ^ 2 + dist (ζ 0) (ζ 1) ^ 2) +
          dist (ζ_prev 0) (ζ_prev 1) * ω (dist (ζ_prev 0) (ζ_prev 1)) : ℝ) : EReal)

/-- Weak `λ`-convexity of `φ` along a comparison family `Fam` on `K` (Definition `d:GS`). -/
def WeaklyConvexAlong (K : Set X) (r₀ : ℝ) (Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ))
    (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ ζ_prev v, GeodIn K r₀ ζ_prev → ζ_prev 0 ∈ dom φ → ζ_prev 1 ∈ dom φ →
    (∀ s ∈ Icc (0 : ℝ) 1,
      φ (ζ_prev s) ≤ (((1 - s) * (φ (ζ_prev 0)).toReal + s * (φ (ζ_prev 1)).toReal -
        lam / 2 * s * (1 - s) * dist (ζ_prev 0) (ζ_prev 1) ^ 2 : ℝ) : EReal)) →
    v ∈ dom φ → v ∈ K →
    ∃ σ c, (σ, c) ∈ Fam ζ_prev v ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        φ (σ s) ≤ (((1 - s) * (φ (ζ_prev 1)).toReal + s * (φ v).toReal -
          lam / 2 * s * (1 - s) * c ^ 2 : ℝ) : EReal)

/-! ### Proposition `p:G-contains` (i): `(S)+(M)` implies `(GS)+(GM)` -/

/-- Upper bound on the first-variation difference quotient along a geodesic. -/
private theorem firstvar_quotient_le {γ : ℝ → X} {a : X} (hγ : IsGeodesic γ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    (dist (γ s) a ^ 2 - dist (γ 0) a ^ 2) / (2 * s) ≤
      dist (γ 0) (γ 1) * (2 * dist (γ 0) a + dist (γ 0) (γ 1)) / 2 := by
  have hs0 : 0 < s := hs.1
  have htri : dist (γ s) a ≤ dist (γ 0) a + s * dist (γ 0) (γ 1) := by
    have h1 := dist_triangle (γ s) (γ 0) a
    rw [dist_comm (γ s) (γ 0), hγ.dist_zero_left ⟨hs.1.le, hs.2⟩] at h1
    linarith
  have hsq : dist (γ s) a ^ 2 - dist (γ 0) a ^ 2 ≤
      s * dist (γ 0) (γ 1) * (2 * dist (γ 0) a + dist (γ 0) (γ 1)) := by
    have h1 : dist (γ s) a ^ 2 ≤ (dist (γ 0) a + s * dist (γ 0) (γ 1)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hs1 : s ≤ 1 := hs.2
    have hsq_le : s ^ 2 * dist (γ 0) (γ 1) ^ 2 ≤ s * dist (γ 0) (γ 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- First-variation link via `EVIPaper.Sec5.cp_firstvar`: for geodesics `ξ` from `x` to `a` and
`η` from `x` to `v`, `⟨ξ, η⟩_up ≤ p_a(η)`. -/
theorem upProd_le_metricInitialDescent {a x v : X} {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x v) :
    ((upProd ξ η : ℝ) : EReal) ≤ metricInitialDescent a η := by
  have hξ' : IsGeodesicBetween ξ (η 0) a := by rw [hη.2.1]; exact hξ
  have hfv : Filter.limsup (fun s : ℝ => (dist (η s) a ^ 2 - dist (η 0) a ^ 2) / (2 * s))
      (𝓝[>] (0 : ℝ)) ≤ -upProd ξ η := by
    rw [upProd_comm ξ η]
    exact cp_firstvar hη.1 hξ'
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun s : ℝ => (dist (η s) a ^ 2 - dist (η 0) a ^ 2) / (2 * s)) :=
    ⟨dist (η 0) (η 1) * (2 * dist (η 0) a + dist (η 0) (η 1)) / 2,
      Filter.eventually_map.2
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun _ hs =>
          firstvar_quotient_le hη.1 hs)⟩
  refine coe_le_ereal_of_forall_pos fun ε hε => ?_
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (dist (η s) a ^ 2 - dist (η 0) a ^ 2) / (2 * s) < -upProd ξ η + ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hfv (by linarith)) hbd
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with s hs
  refine EReal.coe_le_coe_iff.2 ?_
  have halg : (Fsq a (η 0) - Fsq a (η s)) / s =
      -((dist (η s) a ^ 2 - dist (η 0) a ^ 2) / (2 * s)) := by
    unfold Fsq
    ring
  linarith

/-- Forward evaluator `L(ζ; v) = A_{ζ(0)}(ζ(1), v) - A_{ζ(0)}(ζ(0), v)` associated to a split `A`. -/
def Lsplit (A : X → X → X → ℝ) (ζ : ℝ → X) (v : X) : ℝ :=
  A (ζ 0) (ζ 1) v - A (ζ 0) (ζ 0) v

/-- Geodesic curve family `Σ(ζ_prev; v) = {(η, d(x, v)) | IsGeodesicBetween η x v}`. -/
def geodFamily (ζ_prev : ℝ → X) (v : X) : Set ((ℝ → X) × ℝ) :=
  {p | IsGeodesicBetween p.1 (ζ_prev 1) v ∧ p.2 = dist (ζ_prev 1) v}

/-- Every constant-speed minimizing geodesic is continuous on `[0, 1]`. -/
private theorem isGeodesic_continuousOn {η : ℝ → X} (hη : IsGeodesic η) :
    ContinuousOn η (Icc 0 1) := by
  have hlip : LipschitzOnWith ⟨dist (η 0) (η 1), dist_nonneg⟩ η (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    change dist (η s) (η t) ≤ dist (η 0) (η 1) * dist s t
    rw [hη.dist_eq s hs t ht, Real.dist_eq, abs_sub_comm, mul_comm]
  exact hlip.continuousOn

/-- **Proposition `p:G-contains` (i)**: on a geodesic space, `(S)+(M)` with split `A` implies
`(GS)+(GM)` with `Σ = geodFamily`, `L = Lsplit A`, `C₀ = 0`, and the same `r₀, C, Λ, ω`. -/
theorem p_G_contains_split [GeodesicSpace X] {K : Set X} {A : X → X → X → ℝ}
    {r₀ C Λ : ℝ} {ω : ℝ → ℝ} (hs : SplitComparison K A r₀ C Λ ω) :
    CurveComparison K (Lsplit A) geodFamily r₀ C 0 Λ ω := by
  refine ⟨hs.r₀_pos, hs.C_nonneg, le_rfl, hs.Λ_nonneg, hs.ω_mono, hs.ω_lim,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro ζ_prev v _ _
    obtain ⟨η, hη⟩ := GeodesicSpace.exists_geodesic (ζ_prev 1) v
    exact ⟨(η, dist (ζ_prev 1) v), hη, rfl⟩
  · intro ζ_prev v σ c _ _ ⟨hσ, _⟩
    exact ⟨isGeodesic_continuousOn hσ.1, hσ.2.1, hσ.2.2⟩
  · intro ζ_prev v σ c _ _ ⟨_, hc⟩
    dsimp only at hc
    rw [hc, zero_mul, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  · intro ζ v hζ hv
    exact hs.M_lip (ζ 0) (ζ 1) v (hζ.2.1 0 ⟨le_rfl, zero_le_one⟩)
      (hζ.2.1 1 ⟨zero_le_one, le_rfl⟩) hv hζ.2.2
  · intro ζ_prev ζ v η c hprev hζ hjoin hv ⟨hη, _⟩
    set a := ζ_prev 0
    set x := ζ_prev 1
    set b := ζ 1
    have ha : a ∈ K := hprev.2.1 0 ⟨le_rfl, zero_le_one⟩
    have hx : x ∈ K := hprev.2.1 1 ⟨zero_le_one, le_rfl⟩
    have hb : b ∈ K := hζ.2.1 1 ⟨zero_le_one, le_rfl⟩
    have hda : dist x a ≤ r₀ := by rw [dist_comm]; exact hprev.2.2
    have hdb : dist x b ≤ r₀ := by rw [hjoin]; exact hζ.2.2
    have hξ : IsGeodesicBetween (fun t => ζ_prev (1 - t)) x a :=
      IsGeodesicBetween.reverse ⟨hprev.1, rfl, rfl⟩
    have hζb : IsGeodesicBetween ζ x b := ⟨hζ.1, hjoin.symm, rfl⟩
    have hS := hs.S a x b v ha hx hb hv hda hdb _ _ _ hξ hζb hη
    have hH := (abs_le.1 (hs.M_H a x v ha hx hv hprev.2.2)).2
    have hid := l_identity A a x b v
    have hdiff : Ftilde (Lsplit A) ζ v - Ftilde (Lsplit A) ζ_prev v =
        (A x b v - A x x v) + (backPart A x x v - backPart A x a v) + Hterm A a x v := by
      unfold Ftilde Lsplit
      rw [← hjoin]
      linarith
    have hreal : Ftilde (Lsplit A) ζ v - Ftilde (Lsplit A) ζ_prev v ≤
        upProd (fun t => ζ_prev (1 - t)) η +
          (C * (Real.sqrt (DeltaSq (fun t => ζ_prev (1 - t)) ζ) +
              dist a x ^ 2 + dist (ζ 0) b ^ 2) +
            dist a x * ω (dist a x)) := by
      have hdist_ax : dist x a = dist a x := dist_comm x a
      have hdist_xb : dist x b = dist (ζ 0) b := by rw [hjoin]
      rw [hdist_ax, hdist_xb] at hS
      linarith
    have hfv : ((upProd (fun t => ζ_prev (1 - t)) η : ℝ) : EReal) ≤
        metricInitialDescent a η :=
      upProd_le_metricInitialDescent hξ hη
    calc ((Ftilde (Lsplit A) ζ v - Ftilde (Lsplit A) ζ_prev v : ℝ) : EReal)
        ≤ ((upProd (fun t => ζ_prev (1 - t)) η +
            (C * (Real.sqrt (DeltaSq (fun t => ζ_prev (1 - t)) ζ) +
                dist a x ^ 2 + dist (ζ 0) b ^ 2) +
              dist a x * ω (dist a x)) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 hreal
      _ = ((upProd (fun t => ζ_prev (1 - t)) η : ℝ) : EReal) +
            ((C * (Real.sqrt (DeltaSq (fun t => ζ_prev (1 - t)) ζ) +
                dist a x ^ 2 + dist (ζ 0) b ^ 2) +
              dist a x * ω (dist a x) : ℝ) : EReal) :=
          EReal.coe_add _ _
      _ ≤ metricInitialDescent a η +
            ((C * (Real.sqrt (DeltaSq (fun t => ζ_prev (1 - t)) ζ) +
                dist a x ^ 2 + dist (ζ 0) b ^ 2) +
              dist a x * ω (dist a x) : ℝ) : EReal) :=
          add_le_add hfv le_rfl

/-! ### Proposition `p:G-contains` (ii): chord families give `(GS)+(GM)` -/

/-- **Equation `(e:chord)`**: `1`-convexity of `F_a` along a curve `σ` from `x` to `v`. -/
def ChordInequality (a x v : X) (σ : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1,
    Fsq a (σ s) ≤ (1 - s) * Fsq a x + s * Fsq a v - 1 / 2 * s * (1 - s) * dist x v ^ 2

/-- Equation `(e:chord)` implies `F_v(x) - F_v(a) ≤ p_a(σ)`. -/
theorem chord_le_metricInitialDescent {a x v : X} {σ : ℝ → X}
    (hσ0 : σ 0 = x) (hchord : ChordInequality a x v σ) :
    ((Fsq v x - Fsq v a : ℝ) : EReal) ≤ metricInitialDescent a σ := by
  have hpw : ∀ s ∈ Ioc (0 : ℝ) 1,
      Fsq v x - Fsq v a - s * Fsq v x ≤ (Fsq a (σ 0) - Fsq a (σ s)) / s := by
    intro s ⟨hs0, hs1⟩
    have hc := hchord s ⟨hs0.le, hs1⟩
    rw [hσ0, le_div_iff₀ hs0]
    have hFa_nn : 0 ≤ Fsq a x := by unfold Fsq; positivity
    have hFav : Fsq a v = Fsq v a := by unfold Fsq; rw [dist_comm]
    have hFvx : Fsq v x = 1 / 2 * dist x v ^ 2 := rfl
    rw [hFav, show 1 / 2 * s * (1 - s) * dist x v ^ 2 = s * (1 - s) * Fsq v x by
      rw [hFvx]; ring] at hc
    nlinarith [mul_nonneg hs0.le hFa_nn]
  refine coe_le_ereal_of_forall_pos fun ε hε => ?_
  have hcont : ContinuousAt (fun s : ℝ => s * Fsq v x) 0 := by fun_prop
  have htend : Tendsto (fun s : ℝ => s * Fsq v x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s * Fsq v x < ε :=
    htend.eventually (Iio_mem_nhds hε)
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hsmall] with s hs hsm
  refine EReal.coe_le_coe_iff.2 ?_
  linarith [hpw s hs]

/-- **Proposition `p:G-contains` (ii)**: if every weighted curve in `Fam ζ_prev v` is continuous
from `x = ζ_prev 1` to `v`, satisfies the weight bound with constant `C₀ ≥ 0`, and satisfies the
chord inequality `(e:chord)` with base `a = ζ_prev 0`, then `(GS)+(GM)` hold with `L ≡ 0`,
`C = Λ = 0`, and `ω ≡ 0`. -/
theorem p_G_contains_chord {K : Set X} {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)}
    {r₀ C₀ : ℝ} (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀)
    (hFam_ne : ∀ ζ_prev v, GeodIn K r₀ ζ_prev → v ∈ K → (Fam ζ_prev v).Nonempty)
    (hFam_curve : ∀ ζ_prev v σ c, GeodIn K r₀ ζ_prev → v ∈ K → (σ, c) ∈ Fam ζ_prev v →
      ContinuousOn σ (Icc 0 1) ∧ σ 0 = ζ_prev 1 ∧ σ 1 = v)
    (hweight : ∀ ζ_prev v σ c, GeodIn K r₀ ζ_prev → v ∈ K → (σ, c) ∈ Fam ζ_prev v →
      dist (ζ_prev 1) v ≤ c ∧ c ≤ dist (ζ_prev 1) v + C₀ * dist (ζ_prev 0) (ζ_prev 1))
    (hchord : ∀ ζ_prev v σ c, GeodIn K r₀ ζ_prev → v ∈ K → (σ, c) ∈ Fam ζ_prev v →
      ChordInequality (ζ_prev 0) (ζ_prev 1) v σ) :
    CurveComparison K (fun _ _ => 0) Fam r₀ 0 C₀ 0 (fun _ => 0) := by
  refine ⟨hr₀, le_rfl, hC₀, le_rfl, zero_modulus.1, zero_modulus.2,
    hFam_ne, hFam_curve, hweight, ?_, ?_⟩
  · intro ζ v _ _
    simp
  · intro ζ_prev ζ v σ c hprev _ hjoin hv hmem
    have hσ0 : σ 0 = ζ_prev 1 := (hFam_curve ζ_prev v σ c hprev hv hmem).2.1
    have hch := chord_le_metricInitialDescent hσ0 (hchord ζ_prev v σ c hprev hv hmem)
    simpa [Ftilde, hjoin] using hch

end CurvatureSign
