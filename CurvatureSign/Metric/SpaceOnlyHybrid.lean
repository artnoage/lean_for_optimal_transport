module

public import CurvatureSign.Metric.GenerationConclusions
public import CurvatureSign.Metric.StepCredits

/-!
# Arrival families and EVI generation (`d:arrival-family`, `t:arrival-generation`)

Formalizes Definition `d:arrival-family` and Theorem `t:arrival-generation` of Section `s:arrival`
("Comparison curves other than geodesics") of the paper.

An arrival family is a chosen family of comparison curves `(γ, Q)` from `x` to `w`
(`Q ≥ d(x, w)²`) together with an energy that is convex along it. In this file the hypothesis
of the theorem is the pair

* `ArrivalFamilyOn K back S curves r L C K₀ M_s ω`: backward geodesics, an edge assignment with
  `|S i j w| ≤ L * dist i j`, and the arrival inequality (`e:arrival`) for every member of a set
  `curves a x b w ζ` of comparison curves, stated on a patch `K`; and
* `ConvexAlongArrivalFamily φ lam K r curves`: for points of `dom φ ∩ K` and every admissible
  forward geodesic `ζ`, some member of `curves a x b w ζ` carries the convexity (`e:arrival-conv`)
  of `φ`.

The arrival inequality alone is not a condition on the space: it holds on every geodesic space
(Remark `r:arrival-trivial`, formalized in `CurvatureSign.Metric.ArrivalFamily`). The energy
enters through `ConvexAlongArrivalFamily`. The paper states the data on `dom φ ∩ K`, with one
curve per admissible `ζ`; that form and the bridge to the present one are in
`CurvatureSign.Metric.ArrivalFamily` (`ArrivalFamilyFor`, `arrivalFamilyFor_generation`).

For every proper lower semicontinuous weakly geodesically `λ`-convex energy `φ`,
`arrivalFamily_generation` yields the full `MovementConclusions φ lam S`: a unique global `EVI_λ`
contractive semigroup on `closure (dom φ)`, existence of positive-relaxation schemes, locally
uniform convergence of all bounded-relaxation and exact prefixes, and `O_T(√τ)` finite-slope
error.

Two special cases of Remark `r:arrival-relation` are proved here:
`ArrivalFamilyOn.ofSpatialSplit` (item (1) for the zero energy; the general energy is
`ArrivalFamilyFor.ofSpatialSplit` in `CurvatureSign.Metric.ArrivalFamily`) and
`ArrivalFamilyOn.ofSeparatelyConvex` (item (2): curves along which the squared distance to the
anchor is 1-convex in `Q`). Assumption 4.0.1 of Ambrosio–Gigli–Savaré is not recovered
(`r:arrival-relation`(3)): it concerns the sum `φ + F_a / τ` along a curve that may depend on the
energy.

The names `SpaceOnlyHybridOn`, `HybridCurveConvex`, `SpaceOnlyHybridPatches`,
`spaceOnlyHybrid_generation`, … of the first version of this file are kept as deprecated aliases
at the end.

Author: antigravity (docstrings and names aligned with the paper by claude, 2026-12-08)
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

/-! ### Section 1: Curve convexity, upper initial speed, and arrival credit -/

/-- Endpoint `λ`-convexity of `φ` along a curve `γ : [0, 1] → X` with quadratic weight `Q`
(allowing `Q ≥ dist (γ 0) (γ 1) ^ 2`, as for generalized geodesics and for curves glued over the
anchor). This is inequality (`e:arrival-conv`).
When `Q = dist (γ 0) (γ 1) ^ 2`, this coincides with `EndpointInequality φ lam γ`. -/
def EndpointConvexOnCurve (φ : X → EReal) (lam Q : ℝ) (γ : ℝ → X) : Prop :=
  γ 0 ∈ dom φ → γ 1 ∈ dom φ → ∀ s ∈ Icc (0 : ℝ) 1,
    φ (γ s) ≤ (((1 - s) * (φ (γ 0)).toReal + s * (φ (γ 1)).toReal -
      lam / 2 * s * (1 - s) * Q : ℝ) : EReal)

omit [MetricSpace X] in
theorem endpointConvexOnCurve_mono {φ : X → EReal} {lam lam' Q : ℝ} {γ : ℝ → X}
    (h : EndpointConvexOnCurve φ lam Q γ) (hle : lam' ≤ lam) (hQ : 0 ≤ Q) :
    EndpointConvexOnCurve φ lam' Q γ := by
  intro h0 h1 s hs
  refine (h h0 h1 s hs).trans ?_
  rw [EReal.coe_le_coe_iff]
  have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hdiff : 0 ≤ (lam - lam') / 2 * (s * (1 - s) * Q) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hle) (by norm_num)) (mul_nonneg hs1 hQ)
  linarith only [hdiff]

theorem endpointConvexOnCurve_iff_endpointInequality {φ : X → EReal} {lam : ℝ} {γ : ℝ → X} :
    EndpointConvexOnCurve φ lam (dist (γ 0) (γ 1) ^ 2) γ ↔ EndpointInequality φ lam γ :=
  Iff.rfl

/-- Upper initial speed bound `limsup_{s ↓ 0} dist x (γ s) / s ≤ M`, expressed directly
without extended-real `limsup` boilerplate. -/
def UpperInitialSpeed (γ : ℝ → X) (x : X) (M : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), dist x (γ s) ≤ (M + ε) * s

theorem upperInitialSpeed_of_le {γ : ℝ → X} {x : X} {M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist x (γ s) ≤ M * s) : UpperInitialSpeed γ x M := by
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have h1 := h s ⟨hs.1.le, hs.2⟩
  nlinarith only [h1, hε, hs.1]

theorem upperInitialSpeed_geodesic {η : ℝ → X} {x w : X} {D : ℝ}
    (hη : IsGeodesicBetween η x w) (hD : dist x w ≤ D) : UpperInitialSpeed η x D := by
  apply upperInitialSpeed_of_le
  intro s hs
  rw [← hη.2.1, hη.1.dist_zero_left hs, hη.2.1, hη.2.2, mul_comm]
  exact mul_le_mul_of_nonneg_right hD hs.1

/-- Real-valued equivalent of `R ≤ B_γ(a, x) = limsup_{s ↓ 0} (Fsq a x - Fsq a (γ s)) / s`
(the credit of Definition `d:arrival-family`), with no `BddAbove` assumptions. -/
def ArrivalRateBound (a x : X) (γ : ℝ → X) (R : ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ s ∈ Ioo (0 : ℝ) δ, R - ε ≤ (Fsq a x - Fsq a (γ s)) / s

theorem arrivalRateBound_mono {a x : X} {γ : ℝ → X} {R₁ R₂ : ℝ}
    (h : ArrivalRateBound a x γ R₂) (hle : R₁ ≤ R₂) : ArrivalRateBound a x γ R₁ := by
  intro ε hε δ hδ
  obtain ⟨s, hs, hval⟩ := h ε hε δ hδ
  exact ⟨s, hs, by linarith only [hle, hval]⟩

/-- Any ordinary geodesic `η : x → w` satisfies `ArrivalRateBound a x η (upProd ξ η)`
via the first-variation inequality `cp_firstvar_eventually`. -/
theorem arrivalRateBound_of_upProd {a x w : X} {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w) :
    ArrivalRateBound a x η (upProd ξ η) := by
  intro ε hε δ hδ
  have hev := cp_firstvar_eventually hη.1 (hη.2.1.symm ▸ hξ) (half_pos hε)
  have hboth := hev.and (Ioo_mem_nhdsGT (lt_min hδ zero_lt_one))
  obtain ⟨s, hs_fv, hs_Ioo⟩ := hboth.exists
  have hs_pos : 0 < s := hs_Ioo.1
  have hs_δ : s < δ := lt_of_lt_of_le hs_Ioo.2 (min_le_left _ _)
  refine ⟨s, ⟨hs_pos, hs_δ⟩, ?_⟩
  have hcomm : upProd ξ η = upProd η ξ := upProd_comm ξ η
  have hdiv : upProd η ξ - ε / 2 ≤ (Fsq a x - Fsq a (η s)) / s := by
    rw [le_div_iff₀ hs_pos]
    unfold Fsq
    rw [hη.2.1] at hs_fv
    have hmul := (div_le_iff₀ (show 0 < 2 * s by positivity)).mp hs_fv
    linarith only [hmul]
  linarith only [hdiv, hcomm, hε]

/-- Along any curve `γ : x → w` on which the squared distance to the anchor is 1-convex in `Q`,
`F_a(γ(s)) ≤ (1 - s) F_a(x) + s F_a(w) - (1/2) s (1 - s) Q`, the arrival bound holds with
`R = F_a(x) - F_a(w) + Q / 2` (Remark `r:arrival-relation`(2)). -/
theorem arrivalRateBound_of_separatelyConvex {a x w : X} {γ : ℝ → X} {Q : ℝ}
    (hQ : 0 ≤ Q)
    (hags : ∀ s ∈ Icc (0 : ℝ) 1,
      Fsq a (γ s) ≤ (1 - s) * Fsq a x + s * Fsq a w - (1 / 2) * s * (1 - s) * Q) :
    ArrivalRateBound a x γ (Fsq a x - Fsq a w + Q / 2) := by
  intro ε hε δ hδ
  let s := min (min (δ / 2) (1 / 2)) (ε / (Q + 1))
  have hs_pos : 0 < s := lt_min (lt_min (half_pos hδ) (by norm_num)) (div_pos hε (by linarith only [hQ]))
  have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hs_le_one : s ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hs_ε : s * Q / 2 ≤ ε := by
    have h1 : s ≤ ε / (Q + 1) := min_le_right _ _
    have h2 : s * (Q + 1) ≤ ε := (le_div_iff₀ (by linarith only [hQ])).mp h1
    nlinarith only [h2, hs_pos, hQ]
  refine ⟨s, ⟨hs_pos, hs_lt_δ⟩, ?_⟩
  have ha := hags s ⟨hs_pos.le, hs_le_one⟩
  rw [le_div_iff₀ hs_pos]
  nlinarith only [ha, hs_ε, hs_pos]

/-- **One-step credit bound (`e:arrival-credit`):** at any relaxed Euler step `IsRelaxedMMStep φ τ ρ a x`
with `ell lam * τ ≤ 1`, any curve `(γ, Q)` from `x` to `w` (`Q ≥ dist x w ^ 2`) along which `φ` is
`(-ell lam)`-convex in `Q`, with upper initial speed `≤ M_s` and arrival bound `R`, satisfies
`R - (Q - d(x,w)²) / 2 ≤ τ * (φ(w) - φ(x) + ℓ F_w(x) + (ρ / 2) d(a,x) M_s)`. -/
theorem IsRelaxedMMStep.arrival_credit_le {φ : X → EReal} {lam τ ρ Q M_s R : ℝ} {a x w : X}
    {γ : ℝ → X} (hstep : IsRelaxedMMStep φ τ ρ a x)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hsmall : ell lam * τ ≤ 1)
    (ha : a ∈ dom φ) (hw : w ∈ dom φ)
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = w) (hQ : dist x w ^ 2 ≤ Q)
    (hconv : EndpointConvexOnCurve φ (-ell lam) Q γ)
    (hspeed : UpperInitialSpeed γ x M_s)
    (harr : ArrivalRateBound a x γ R) :
    R - (Q - dist x w ^ 2) / 2 ≤
      τ * ((φ w).toReal - (φ x).toReal + ell lam * Fsq w x + ρ / 2 * dist a x * M_s) := by
  have hx : x ∈ dom φ := hstep.mem_dom hτ ha
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans hQ
  have hℓ : 0 ≤ ell lam := ell_nonneg lam
  have hcoef : 0 < 1 + τ * (ρ / 2 * dist a x) := by positivity
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η / (1 + τ * (ρ / 2 * dist a x))
  have hε : 0 < ε := div_pos hη hcoef
  have hε_eq : ε * (1 + τ * (ρ / 2 * dist a x)) = η := div_mul_cancel₀ η hcoef.ne'
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hspeed ε hε))
  let δ := min δ₁ 1
  have hδ : 0 < δ := lt_min hδ₁_pos zero_lt_one
  obtain ⟨s, ⟨hs0, hsδ⟩, hs_arr⟩ := harr ε hε δ hδ
  have hs1 : s ≤ 1 := hsδ.le.trans (min_le_right _ _)
  have hs_speed : dist x (γ s) ≤ (M_s + ε) * s := by
    have hmem : s ∈ Ioi (0 : ℝ) := hs0
    have hdist : dist s 0 < δ₁ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hs0] using lt_of_lt_of_le hsδ (min_le_left _ _)
    exact hδ₁ hdist hmem
  have hmin := hstep.minimal (γ s)
  have hcv := hconv (hγ0 ▸ hx) (hγ1 ▸ hw) s ⟨hs0.le, hs1⟩
  rw [hγ0, hγ1] at hcv
  have hlhs : mmFunctional φ τ a x = (((φ x).toReal + dist a x ^ 2 / (2 * τ) : ℝ) : EReal) := by
    rw [mmFunctional, EReal.coe_add, EReal.coe_toReal hx.ne (hbot x)]
  have hrhs : mmFunctional φ τ a (γ s) + ((ρ / 2 * dist a x * dist x (γ s) : ℝ) : EReal) ≤
      ((((1 - s) * (φ x).toReal + s * (φ w).toReal + ell lam / 2 * s * (1 - s) * Q) +
        dist a (γ s) ^ 2 / (2 * τ) + ρ / 2 * dist a x * dist x (γ s) : ℝ) : EReal) := by
    rw [mmFunctional, EReal.coe_add, EReal.coe_add]
    have hcv' : φ (γ s) ≤
        (((1 - s) * (φ x).toReal + s * (φ w).toReal + ell lam / 2 * s * (1 - s) * Q : ℝ) : EReal) := by
      simpa only [neg_div, neg_mul, sub_neg_eq_add] using hcv
    exact add_le_add (add_le_add hcv' le_rfl) le_rfl
  have hineq := EReal.coe_le_coe_iff.mp (hlhs ▸ hmin.trans hrhs)
  have hF : (Fsq a x - Fsq a (γ s)) / s ≤
      τ * ((φ w).toReal - (φ x).toReal + ell lam / 2 * (1 - s) * Q +
        ρ / 2 * dist a x * (M_s + ε)) := by
    have h1 : (Fsq a x - Fsq a (γ s)) / τ ≤
        s * ((φ w).toReal - (φ x).toReal) + ell lam / 2 * s * (1 - s) * Q +
          ρ / 2 * dist a x * dist x (γ s) := by
      unfold Fsq
      have heq1 : dist a x ^ 2 / (2 * τ) = (dist a x ^ 2 / 2) / τ := by ring
      have heq2 : dist a (γ s) ^ 2 / (2 * τ) = (dist a (γ s) ^ 2 / 2) / τ := by ring
      rw [heq1, heq2] at hineq
      rw [dist_comm x a, dist_comm (γ s) a]
      have hdiv_eq : (1 / 2 * dist a x ^ 2 - 1 / 2 * dist a (γ s) ^ 2) / τ =
          dist a x ^ 2 / 2 / τ - dist a (γ s) ^ 2 / 2 / τ := by ring
      rw [hdiv_eq]
      linarith only [hineq]
    have h2 : Fsq a x - Fsq a (γ s) ≤
        τ * (s * ((φ w).toReal - (φ x).toReal) + ell lam / 2 * s * (1 - s) * Q +
          ρ / 2 * dist a x * ((M_s + ε) * s)) := by
      have h1' := (div_le_iff₀ hτ).mp h1
      have hsp := mul_le_mul_of_nonneg_left hs_speed (show 0 ≤ ρ / 2 * dist a x by positivity)
      nlinarith only [h1', hsp, hτ]
    rw [div_le_iff₀ hs0]
    linarith only [h2]
  have h1ms : ell lam / 2 * (1 - s) * Q ≤ ell lam / 2 * Q := by
    have : 0 ≤ ell lam / 2 * s * Q := by positivity
    linarith only [this]
  have hQcancel : τ * (ell lam / 2 * Q) - (Q - dist x w ^ 2) / 2 ≤ τ * (ell lam * Fsq w x) := by
    unfold Fsq
    have hprod : 0 ≤ (1 - ell lam * τ) / 2 * (Q - dist x w ^ 2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hsmall) (by norm_num)) (sub_nonneg.mpr hQ)
    linarith only [hprod]
  have hcomb : R - ε - (Q - dist x w ^ 2) / 2 ≤
      τ * ((φ w).toReal - (φ x).toReal + ell lam * Fsq w x + ρ / 2 * dist a x * (M_s + ε)) := by
    have hstep1 := sub_le_sub_right (hs_arr.trans hF) ((Q - dist x w ^ 2) / 2)
    have hstep2 : τ * (ell lam / 2 * (1 - s) * Q) ≤ τ * (ell lam / 2 * Q) :=
      mul_le_mul_of_nonneg_left h1ms hτ.le
    linarith only [hstep1, hstep2, hQcancel]
  linarith only [hcomb, hε_eq]

/-! ### Section 2: Arrival families -/

/-- **Arrival-family data on a set `K ⊆ X`** (Definition `d:arrival-family`, items 1–3 and
inequality `e:arrival`):
- a backward minimizing-geodesic selector `back`,
- an edge assignment `S` with `|S i j w| ≤ L * dist i j`,
- a set `curves a x b w ζ` of comparison curves `(γ, Q)` from `x` to `w` with `Q ≥ d(x,w)²`,
  upper initial speed `≤ M_s`, and the arrival inequality with credit `B_γ(a, x)`.

Here the data are required on all of `K`, and the arrival inequality for every member of
`curves a x b w ζ` and every minimizing `ζ`. The energy enters only through
`ConvexAlongArrivalFamily`; the pair is the hypothesis of `t:arrival-generation`. The predicate
alone is no condition on the space (Remark `r:arrival-trivial`). The paper's form, with data on
`dom φ ∩ K` and one curve per admissible `ζ`, is `ArrivalFamilyFor` in
`CurvatureSign.Metric.ArrivalFamily`; `ArrivalFamilyFor.toArrivalFamilyOn` passes from it to the
present one. In the paper's notation `K₀ = c₀` and `M_s = V`. -/
structure ArrivalFamilyOn (K : Set X) (back : X → X → ℝ → X) (S : X → X → X → ℝ)
    (curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ))
    (r L C K₀ M_s : ℝ) (ω : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  L_nonneg : 0 ≤ L
  C_nonneg : 0 ≤ C
  K₀_nonneg : 0 ≤ K₀
  M_s_nonneg : 0 ≤ M_s
  modulus_nonneg : ∀ t ∈ Icc 0 r, 0 ≤ ω t
  modulus_mono : MonotoneOn ω (Icc 0 r)
  modulus_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  back_between : ∀ x ∈ K, ∀ a ∈ K, dist x a ≤ r → IsGeodesicBetween (back x a) x a
  edge_bound : ∀ i ∈ K, ∀ j ∈ K, ∀ w ∈ K, dist i j ≤ r → |S i j w| ≤ L * dist i j
  curve_props : ∀ a ∈ K, ∀ x ∈ K, ∀ b ∈ K, ∀ w ∈ K, dist x a ≤ r → dist x b ≤ r →
    ∀ ζ : ℝ → X, IsGeodesicBetween ζ x b → ∀ p ∈ curves a x b w ζ,
      p.1 0 = x ∧ p.1 1 = w ∧ dist x w ^ 2 ≤ p.2 ∧ UpperInitialSpeed p.1 x M_s ∧
      ArrivalRateBound a x p.1
        (assignedIncrement S a x b w + (p.2 - dist x w ^ 2) / 2 -
          (C * Real.sqrt (DeltaSq (back x a) ζ) + K₀ * (dist a x ^ 2 + dist x b ^ 2) +
            dist a x * ω (dist a x) + dist x b * ω (dist x b)))

/-- **Convexity of `φ` along the family** (`e:arrival-conv`): for every quadruple in
`dom φ ∩ K` and every admissible forward geodesic `ζ : x → b`, at least one comparison curve
`(γ, Q) ∈ curves a x b w ζ` carries `EndpointConvexOnCurve φ lam Q γ`. -/
def ConvexAlongArrivalFamily (φ : X → EReal) (lam : ℝ) (K : Set X) (r : ℝ)
    (curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)) : Prop :=
  ∀ a ∈ dom φ ∩ K, ∀ x ∈ dom φ ∩ K, ∀ b ∈ dom φ ∩ K, ∀ w ∈ dom φ ∩ K,
    dist x a ≤ r → dist x b ≤ r →
    ∀ ζ : ℝ → X, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
      ∃ p ∈ curves a x b w ζ, EndpointConvexOnCurve φ lam p.2 p.1

/-- Exact-function (`G_w`) constructor for `ArrivalFamilyOn`, setting `S i j w := G w j - G w i`. -/
theorem ArrivalFamilyOn.ofExact {K : Set X} {back : X → X → ℝ → X} {G : X → X → ℝ}
    {curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)}
    {r L C K₀ M_s : ℝ} {ω : ℝ → ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) (hMs : 0 ≤ M_s)
    (hω0 : ∀ t ∈ Icc 0 r, 0 ≤ ω t) (hωm : MonotoneOn ω (Icc 0 r))
    (hωl : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hback : ∀ x ∈ K, ∀ a ∈ K, dist x a ≤ r → IsGeodesicBetween (back x a) x a)
    (hGlip : ∀ w ∈ K, ∀ i ∈ K, ∀ j ∈ K, |G w j - G w i| ≤ L * dist i j)
    (hcurv : ∀ a ∈ K, ∀ x ∈ K, ∀ b ∈ K, ∀ w ∈ K, dist x a ≤ r → dist x b ≤ r →
      ∀ ζ : ℝ → X, IsGeodesicBetween ζ x b → ∀ p ∈ curves a x b w ζ,
        p.1 0 = x ∧ p.1 1 = w ∧ dist x w ^ 2 ≤ p.2 ∧ UpperInitialSpeed p.1 x M_s ∧
        ArrivalRateBound a x p.1
          ((Fsq w x - G w x) - (Fsq w a - G w a) + (G w b - G w x) + (p.2 - dist x w ^ 2) / 2 -
            (C * Real.sqrt (DeltaSq (back x a) ζ) + K₀ * (dist a x ^ 2 + dist x b ^ 2) +
              dist a x * ω (dist a x) + dist x b * ω (dist x b)))) :
    ArrivalFamilyOn K back (fun i j w ↦ G w j - G w i) curves r L C K₀ M_s ω := by
  refine ⟨hr, hL, hC, hK₀, hMs, hω0, hωm, hωl, hback, fun i hi j hj w hw _ ↦ hGlip w hw i hi j hj, ?_⟩
  intro a ha x hx b hb w hw hxa hxb ζ hζ p hp
  have h := hcurv a ha x hx b hb w hw hxa hxb ζ hζ p hp
  have hinc : assignedIncrement (fun i j w ↦ G w j - G w i) a x b w =
      (Fsq w x - G w x) - (Fsq w a - G w a) + (G w b - G w x) := by
    unfold assignedIncrement observedIncrement; ring
  rw [hinc]
  exact h

/-! ### Section 3: Two special cases (Remark `r:arrival-relation` (1) for `φ ≡ 0`, and (2)) -/

/-- **Separately convex curves (Remark `r:arrival-relation`(2)):** the curves along which the
squared distance to the anchor is 1-convex in `Q`
(`F_a(γ(s)) ≤ (1-s) F_a(x) + s F_a(w) - ½ s(1-s) Q`), with upper initial speed `≤ M_s`,
satisfy `ArrivalFamilyOn` with `S ≡ 0`, `L = C = K₀ = 0`, `ω ≡ 0`.

This is the sub-case in which the energy and the squared distance are separately convex along the
curve. It is **not** Assumption 4.0.1 of Ambrosio–Gigli–Savaré, which concerns the sum
`φ + F_a / τ`; that assumption is not recovered by `arrivalFamily_generation`
(`r:arrival-relation`(3)). -/
theorem ArrivalFamilyOn.ofSeparatelyConvex [GeodesicSpace X] {K : Set X} {r M_s : ℝ}
    (hr : 0 < r) (hMs : 0 ≤ M_s) :
    let curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ) := fun a x _ w _ ↦
      {p | p.1 0 = x ∧ p.1 1 = w ∧ dist x w ^ 2 ≤ p.2 ∧ UpperInitialSpeed p.1 x M_s ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          Fsq a (p.1 s) ≤ (1 - s) * Fsq a x + s * Fsq a w - (1 / 2) * s * (1 - s) * p.2}
    ∃ back : X → X → ℝ → X,
      ArrivalFamilyOn K back (fun _ _ _ ↦ 0) curves r 0 0 0 M_s (fun _ ↦ 0) := by
  intro curves
  classical
  let back : X → X → ℝ → X := fun x a ↦ Classical.choose (GeodesicSpace.exists_geodesic x a)
  have hback : ∀ x a : X, IsGeodesicBetween (back x a) x a :=
    fun x a ↦ Classical.choose_spec (GeodesicSpace.exists_geodesic x a)
  refine ⟨back, hr, le_rfl, le_rfl, le_rfl, hMs, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    tendsto_const_nhds, fun x _ a _ _ ↦ hback x a, fun _ _ _ _ _ _ _ ↦ by simp, ?_⟩
  intro a _ x _ b _ w _ _ _ ζ _ ⟨γ, Q⟩ ⟨hγ0, hγ1, hQ, hsp, hags⟩
  refine ⟨hγ0, hγ1, hQ, hsp, ?_⟩
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans hQ
  have harr := arrivalRateBound_of_separatelyConvex hQ0 hags
  refine arrivalRateBound_mono harr ?_
  simp only [assignedIncrement, observedIncrement, sub_zero, add_zero, zero_mul, mul_zero]
  have hsq : Fsq w x - Fsq w a + (Q - dist x w ^ 2) / 2 =
      (Fsq a x - Fsq a w + Q / 2) - dist a x ^ 2 / 2 := by
    unfold Fsq; rw [dist_comm a w, dist_comm x a]; ring
  have hnn : 0 ≤ dist a x ^ 2 / 2 := by positivity
  linarith only [hsq, hnn]

/-- **Theorem `t:split` for the zero energy (Remark `r:arrival-relation`(1), case `φ ≡ 0`):**
a spatial split `SpatialSplitOn K (fun _ ↦ 0) 0 back A G r L KA KG C` (so that all minimizing
geodesics between points of a bounded set `K` of diameter `≤ D` are admissible) yields
`ArrivalFamilyOn` with `S i j w = G w j - G w i`, `K₀ = max (KA / 2) (KG / 2)`, `M_s = D`,
`ω ≡ 0`, and ordinary minimizing geodesics
`curves a x b w ζ = {(η, d(x,w)²) | IsGeodesicBetween η x w}`; every `MSConvex φ lam` energy is
convex along this family in the sense of `ConvexAlongArrivalFamily`. The version for a general
energy, with (H) and (*) only on `dom φ ∩ K` and admissible geodesics, is
`ArrivalFamilyFor.ofSpatialSplit` in `CurvatureSign.Metric.ArrivalFamily`. -/
theorem ArrivalFamilyOn.ofSpatialSplit {K : Set X} {r L KA KG C D : ℝ}
    {back : X → X → ℝ → X} {A G : X → X → ℝ}
    (H : SpatialSplitOn K (fun _ ↦ (0 : EReal)) 0 back A G r L KA KG C)
    (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    let curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ) := fun _ x _ w _ ↦
      {p | IsGeodesicBetween p.1 x w ∧ p.2 = dist x w ^ 2}
    ArrivalFamilyOn K back (fun i j w ↦ G w j - G w i) curves r L C
        (max (KA / 2) (KG / 2)) D (fun _ ↦ 0) ∧
      ∀ (φ : X → EReal) (lam : ℝ), MSConvex φ lam → ConvexAlongArrivalFamily φ lam K r curves := by
  intro curves
  have hK₀ : 0 ≤ max (KA / 2) (KG / 2) := le_max_of_le_left (div_nonneg H.KA_nonneg (by norm_num))
  have htriv : ∀ γ : ℝ → X, EndpointInequality (fun _ : X ↦ (0 : EReal)) 0 γ := by
    intro γ _ _ t _
    simp only [EReal.toReal_zero, mul_zero, add_zero, zero_div, zero_mul, sub_zero,
      EReal.coe_zero, le_rfl]
  constructor
  · refine ArrivalFamilyOn.ofExact H.r_pos H.L_nonneg H.C_nonneg hK₀ hD
      (fun _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) tendsto_const_nhds H.back_between
      (fun w hw i hi j hj ↦ (H.lip w hw i hi j hj).2) ?_
    intro a ha x hx b hb w hw hxa hxb ζ hζ ⟨η, Q⟩ ⟨hη, hQ⟩
    refine ⟨hη.2.1, hη.2.2, hQ.symm.le, upperInitialSpeed_geodesic hη (hdiam x hx w hw), ?_⟩
    have hξ := H.back_between x hx a ha hxa
    have hnode := H.node ha hx hb hw hxa hxb hζ (htriv ζ) hη (htriv η)
    have hsplit_x := H.split w hw x hx
    have hsplit_a := H.split w hw a ha
    have hA_x : Fsq w x - G w x = A w x := by linarith only [hsplit_x]
    have hA_a : Fsq w a - G w a = A w a := by linarith only [hsplit_a]
    refine arrivalRateBound_mono (arrivalRateBound_of_upProd hξ hη) ?_
    rw [hA_x, hA_a, hQ, sub_self, zero_div, add_zero, mul_zero, mul_zero, add_zero, add_zero,
      dist_comm a x]
    have h1 : KA / 2 * dist x a ^ 2 ≤ max (KA / 2) (KG / 2) * dist x a ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : KG / 2 * dist x b ^ 2 ≤ max (KA / 2) (KG / 2) * dist x b ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith only [hnode, h1, h2]
  · intro φ lam hconv a _ x hx b _ w hw _ _ ζ _ _
    obtain ⟨η, hη, hηφ⟩ := hconv x hx.1 w hw.1
    exact ⟨⟨η, dist x w ^ 2⟩, ⟨hη, rfl⟩, by
      dsimp only
      rw [← hη.2.1, ← hη.2.2, endpointConvexOnCurve_iff_endpointInequality]
      exact hηφ⟩

/-! ### Section 4: Telescoping, discrete EVI, and summed errors -/

/-- Oriented-edge telescoping identity: works for **arbitrary** (possibly non-exact) edge
assignments `S : X → X → X → ℝ`. -/
theorem sum_assignedIncrement (S : X → X → X → ℝ) (V : ℕ → X) (w : X) (l : ℕ) :
    ∑ i ∈ Finset.range l, assignedIncrement S (V i) (V (i + 1)) (V (i + 2)) w =
      Fsq w (V l) - Fsq w (V 0) - S (V 0) (V 1) w + S (V l) (V (l + 1)) w := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    unfold assignedIncrement observedIncrement
    ring

/-- Observer-independent node error `E_j` in the proof of `t:arrival-generation`. -/
noncomputable def arrivalChainError (U : ℕ → X) (back : X → X → ℝ → X) (fwd : ℕ → ℝ → X)
    (C K₀ M_s : ℝ) (ω : ℝ → ℝ) (τ ρ : ℝ) (n : ℕ) : ℝ :=
  C * Real.sqrt (DeltaSq (back (U n) (U (n - 1))) (fwd n)) +
    K₀ * (dseq U n ^ 2 + dseq U (n + 1) ^ 2) +
    dseq U n * max 0 (ω (dseq U n)) + dseq U (n + 1) * max 0 (ω (dseq U (n + 1))) +
    τ * (ρ / 2 * dseq U n * M_s)

/-- **Discrete EVI from `ArrivalFamilyOn`:** for any trapped relaxed scheme `U` with
`M * τ ≤ r` and `ell lam * τ ≤ 1`, `ArrivalFamilyOn` + `ConvexAlongArrivalFamily` yield a
`DiscreteEVI` on `restrictTop φ K` with observer-independent interior error `arrivalChainError`
and boundary coefficient `2 * L * (M * τ)`. -/
theorem ArrivalFamilyOn.discreteEVI {K : Set X} {φ : X → EReal} {lam τ ρ r L C K₀ M_s M : ℝ}
    {back : X → X → ℝ → X} {S : X → X → X → ℝ}
    {curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)} {ω : ℝ → ℝ}
    {U : ℕ → X} {fwd : ℕ → ℝ → X} {N : ℕ}
    (H : ArrivalFamilyOn K back S curves r L C K₀ M_s ω)
    (Hcv : ConvexAlongArrivalFamily φ lam K r curves)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hsmall : ell lam * τ ≤ 1)
    (hU : IsRelaxedMMScheme φ τ ρ U) (hK : ∀ n ≤ N + 1, U n ∈ K)
    (hM : 0 ≤ M) (hshort : M * τ ≤ r) (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ lam (fwd n)) :
    DiscreteEVI (restrictTop φ K) (ell lam) τ N U
      (arrivalChainError U back fwd C K₀ M_s ω τ ρ) (2 * L * (M * τ)) := by
  have hL := H.L_nonneg
  have hC := H.C_nonneg
  have hK₀ := H.K₀_nonneg
  have hMs := H.M_s_nonneg
  have hdom := hU.mem_dom hτ
  have hpatch (n : ℕ) (hn : n ≤ N + 1) : U n ∈ dom φ ∩ K := ⟨hdom n, hK n hn⟩
  refine ⟨hτ, ell_nonneg lam, ?_, ?_, ?_, by positivity, ?_⟩
  · intro n hn; rw [dom_restrictTop]; exact hpatch n (by omega)
  · intro n hn
    rw [restrictTop_of_mem (hK _ (by omega)), restrictTop_of_mem (hK _ (by omega))]
    exact (hU.step n).energy_le hτ
  · intro n
    unfold arrivalChainError
    have hd1 : 0 ≤ dseq U n := dist_nonneg
    have hd2 : 0 ≤ dseq U (n + 1) := dist_nonneg
    positivity
  intro w hwK j k hj hjk hk
  rw [dom_restrictTop] at hwK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = m + l := ⟨k - m, by omega⟩
  let V := fun i ↦ U (m + i)
  let test := fun n ↦ τ * ((restrictTop φ K w).toReal - (restrictTop φ K (U n)).toReal +
    ell lam / 2 * dist (U n) w ^ 2) + arrivalChainError U back fwd C K₀ M_s ω τ ρ n
  have hnode (i : ℕ) (hi : i < l) :
      assignedIncrement S (V i) (V (i + 1)) (V (i + 2)) w ≤ test (m + (i + 1)) := by
    let n := m + i
    have hn : n ≤ N := by dsimp [n]; omega
    have hxa : dist (U (n + 1)) (U n) ≤ r := (dist_comm _ _).trans_le ((speed n hn).trans hshort)
    have hxb : dist (U (n + 1)) (U (n + 2)) ≤ r := (speed (n + 1) (by omega)).trans hshort
    have hf1 := hf (n + 1)
    obtain ⟨⟨γ, Q⟩, hp_mem, hp_cv⟩ := Hcv (U n) (hpatch n (by omega))
      (U (n + 1)) (hpatch (n + 1) (by omega)) (U (n + 2)) (hpatch (n + 2) (by omega))
      w hwK hxa hxb (fwd (n + 1)) hf1.1 hf1.2
    obtain ⟨hγ0, hγ1, hQ, hsp, harr⟩ := H.curve_props (U n) (hK n (by omega))
      (U (n + 1)) (hK (n + 1) (by omega)) (U (n + 2)) (hK (n + 2) (by omega))
      w hwK.2 hxa hxb (fwd (n + 1)) hf1.1 ⟨γ, Q⟩ hp_mem
    have hcv_ell := endpointConvexOnCurve_mono hp_cv (neg_ell_le lam) ((sq_nonneg _).trans hQ)
    have hcred := (hU.step n).arrival_credit_le hbot hτ hρ hsmall (hdom n) hwK.1
      hγ0 hγ1 hQ hcv_ell hsp harr
    have hm1 : dist (U n) (U (n + 1)) * ω (dist (U n) (U (n + 1))) ≤
        dist (U n) (U (n + 1)) * max 0 (ω (dist (U n) (U (n + 1)))) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) dist_nonneg
    have hm2 : dist (U (n + 1)) (U (n + 2)) * ω (dist (U (n + 1)) (U (n + 2))) ≤
        dist (U (n + 1)) (U (n + 2)) * max 0 (ω (dist (U (n + 1)) (U (n + 2)))) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) dist_nonneg
    change assignedIncrement S (U n) (U (n + 1)) (U (n + 2)) w ≤ test (n + 1)
    dsimp only [test, arrivalChainError]
    rw [restrictTop_of_mem hwK.2, restrictTop_of_mem (hK (n + 1) (by omega))]
    simp only [dseq_succ, Nat.add_one_sub_one, Fsq] at hcred hm1 hm2 ⊢
    have h2eq : n + 1 + 1 = n + 2 := by omega
    rw [h2eq]
    linarith only [hcred, hm1, hm2]
  have hsum := Finset.sum_le_sum (s := Finset.range l) fun i hi ↦ hnode i (Finset.mem_range.mp hi)
  rw [sum_assignedIncrement] at hsum
  have hS0 : |S (V 0) (V 1) w| ≤ L * (M * τ) := by
    have h1 := H.edge_bound (V 0) (hK m (by omega)) (V 1) (hK (m + 1) (by omega)) w hwK.2
      ((speed m (by omega)).trans hshort)
    exact h1.trans (mul_le_mul_of_nonneg_left (speed m (by omega)) hL)
  have hSl : |S (V l) (V (l + 1)) w| ≤ L * (M * τ) := by
    have h1 := H.edge_bound (V l) (hK (m + l) (by omega)) (V (l + 1)) (hK (m + l + 1) (by omega))
      w hwK.2 ((speed (m + l) hk).trans hshort)
    exact h1.trans (mul_le_mul_of_nonneg_left (speed (m + l) hk) hL)
  have hbd : S (V 0) (V 1) w - S (V l) (V (l + 1)) w ≤ 2 * L * (M * τ) := by
    have h0 := (le_abs_self _).trans hS0
    have hl' := (neg_le_abs _).trans hSl
    linarith only [h0, hl']
  change Fsq w (U (m + l)) - Fsq w (U ((m + 1) - 1)) ≤
    (∑ n ∈ Finset.Icc (m + 1) (m + l), test n) + 2 * L * (M * τ)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_one_sub_one, show m + l + 1 - (m + 1) = l by omega,
    show ∀ i, m + 1 + i = m + (i + 1) by intro i; omega]
  dsimp only [V] at hsum hbd
  rw [Nat.add_zero] at hsum hbd
  linarith only [hsum, hbd]

/-- Summed error bound for `arrivalChainError`, reusing `sum_relaxed_turns_le`. With `T = 2 T₀`
this is the bound on `∑ E_j` in the proof of `t:arrival-generation`, with the constant
`√(1 + 4 (ℓ + ρ) T₀)`. -/
theorem ArrivalFamilyOn.sum_arrivalChainError_le {K : Set X} {φ : X → EReal}
    {lam τ ρ r L C K₀ M_s M T : ℝ}
    {back : X → X → ℝ → X} {S : X → X → X → ℝ}
    {curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)} {ω : ℝ → ℝ}
    {U : ℕ → X} {fwd : ℕ → ℝ → X} {N : ℕ}
    (H : ArrivalFamilyOn K back S curves r L C K₀ M_s ω)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ)
    (hU : IsRelaxedMMScheme φ τ ρ U) (hK : ∀ n ≤ N + 1, U n ∈ K)
    (hM : 0 ≤ M) (hshort : M * τ ≤ r) (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ lam (fwd n))
    (hT : (N : ℝ) * τ ≤ T) :
    ∑ n ∈ Finset.Icc 1 N, arrivalChainError U back fwd C K₀ M_s ω τ ρ n ≤
      C * (M * Real.sqrt τ * Real.sqrt T * Real.sqrt (1 + 2 * (ell lam + ρ) * T)) +
      T * ((2 * K₀ * M ^ 2 + ρ / 2 * M * M_s) * τ + 2 * M * ω (M * τ)) := by
  let B := M * τ
  have hB : 0 ≤ B := mul_nonneg hM hτ.le
  have hω := H.modulus_nonneg B ⟨hB, hshort⟩
  have hC := H.C_nonneg
  have hK₀ := H.K₀_nonneg
  have hMs := H.M_s_nonneg
  have hturn := sum_relaxed_turns_le hbot hτ hρ (ell_nonneg lam) hU hM speed
    (fun n hn ↦ H.back_between _ (hK (n + 1) (by omega)) _ (hK n (by omega))
      ((dist_comm _ _).trans_le ((speed n hn.le).trans hshort)))
    (fun n ↦ ⟨(hf n).1, endpointInequality_mono (hf n).2 (neg_ell_le lam)⟩) hT
  let Δ := fun n ↦ Real.sqrt (DeltaSq (back (U n) (U (n - 1))) (fwd n))
  let b := (2 * K₀ * M ^ 2 + ρ / 2 * M * M_s) * τ + 2 * M * ω B
  have hbn : 0 ≤ b := by dsimp [b]; positivity
  have each (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      arrivalChainError U back fwd C K₀ M_s ω τ ρ n ≤ C * Δ n + τ * b := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hi : dseq U (i + 1) ≤ B := (dseq_succ U i).trans_le (speed i (by omega))
    have hi' : dseq U (i + 2) ≤ B := (dseq_succ U (i + 1)).trans_le (speed (i + 1) hh)
    have hω1 := H.modulus_mono ⟨dist_nonneg, hi.trans hshort⟩ ⟨hB, hshort⟩ hi
    have hω2 := H.modulus_mono ⟨dist_nonneg, hi'.trans hshort⟩ ⟨hB, hshort⟩ hi'
    have hm1 := mul_le_mul hi (max_le hω hω1) (le_max_left _ _) hB
    have hm2 := mul_le_mul hi' (max_le hω hω2) (le_max_left _ _) hB
    have hsq := mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ dist_nonneg hi 2) (pow_le_pow_left₀ dist_nonneg hi' 2)) hK₀
    have hr := mul_le_mul_of_nonneg_right hi (show 0 ≤ τ * (ρ / 2) * M_s by positivity)
    dsimp only [arrivalChainError, Δ, b, B, dseq] at hsq hm1 hm2 hr ⊢
    simp only [Nat.add_one_sub_one] at hsq hm1 hm2 hr ⊢
    have h2eq : i + 1 + 1 = i + 2 := by omega
    rw [h2eq]
    linarith only [hsq, hm1, hm2, hr]
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 N) each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_one_sub_one, nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hturn hC)
    (by simpa only [b, B, mul_assoc] using mul_le_mul_of_nonneg_right hT hbn))

/-! ### Section 5: Patchwise localization and full EVI generation (`t:arrival-generation`) -/

/-- The hypothesis of Theorem `t:arrival-generation`: every point of `dom φ` is interior to a
bounded closed patch `K` carrying an arrival family along which `φ` is convex. -/
def ArrivalFamilyPatches (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ p ∈ dom φ, ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧
    ∃ back S curves r L C K₀ M_s ω,
      ArrivalFamilyOn K back S curves r L C K₀ M_s ω ∧
      ConvexAlongArrivalFamily φ lam K r curves

private theorem exists_small_meshes' {v : ℝ} (hv : 0 < v) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 < τ i ∧ τ i ≤ v) ∧ Tendsto τ atTop (𝓝 0) := by
  refine ⟨fun i ↦ v * (1 / ((i : ℝ) + 1)), fun i ↦ ⟨by positivity, ?_⟩, ?_⟩
  · apply mul_le_of_le_one_right hv.le
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul v

private theorem ArrivalFamilyOn.solution_finiteSlope [CompleteSpace X]
    {K : Set X} {φ : X → EReal} {lam r L C K₀ M_s : ℝ}
    {back : X → X → ℝ → X} {S : X → X → X → ℝ}
    {curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)} {ω : ℝ → ℝ}
    (H : ArrivalFamilyOn K back S curves r L C K₀ M_s ω)
    (Hcv : ConvexAlongArrivalFamily φ lam K r curves)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) (hc : IsClosed K) {m : ℝ} (hm : ∀ z, (m : EReal) ≤ restrictTop φ K z)
    {x₀ p : X} {R T : ℝ} (closedBall : Metric.closedBall p R ⊆ interior K) (hT : 0 < T)
    (hx : x₀ ∈ dom φ) (hf : metricSlope φ x₀ < ⊤)
    (trap : ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → IsRelaxedMMScheme φ τ 1 U → U 0 = x₀ →
      ∀ n : ℕ, n * τ ≤ 2 * T → dist (U n) p ≤ R) :
    ∃ u, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u := by
  obtain ⟨v, hv, hres⟩ := exists_relaxedMMScheme_small hbot hlsc hw hx
  let ℓ := ell lam
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  let M := Real.exp (2 * (ℓ + 1) * (2 * T)) * slopeR φ x₀ + 1
  have hM : 0 < M := by dsimp [M]; have := slopeR_nonneg φ x₀; positivity
  let b := min (min v (T / 4)) (min (1 / (2 * (ℓ + 1) + 1)) (r / M))
  have hb : 0 < b := lt_min (lt_min hv (by positivity)) (lt_min (by positivity) (div_pos H.r_pos hM))
  obtain ⟨τ, hτb, hτ0⟩ := exists_small_meshes' hb
  have hτ (i : ℕ) := (hτb i).1
  have small (i : ℕ) : (ℓ + 1) * τ i ≤ 1 / 2 := by
    have h : τ i ≤ 1 / (2 * (ℓ + 1) + 1) :=
      (hτb i).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith [hτ i]
  have hℓsmall (i : ℕ) : ell lam * τ i ≤ 1 := by
    have := small i; dsimp only [ℓ] at this; linarith only [this, hτ i]
  have hr (i : ℕ) : M * τ i ≤ r := by
    have h : τ i ≤ r / M := (hτb i).2.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm] using (le_div_iff₀ hM).mp h
  have ht (i : ℕ) : τ i ≤ T / 4 := (hτb i).2.trans ((min_le_left _ _).trans (min_le_right _ _))
  choose U hU0 hs using fun i ↦ hres (τ i) (hτ i)
    ((hτb i).2.trans ((min_le_left _ _).trans (min_le_left _ _))) 1 one_pos x₀ hx
  have hU (i : ℕ) : IsRelaxedMMScheme φ (τ i) 1 (U i) := ⟨hU0 i ▸ hx, hs i⟩
  let N := fun i ↦ ⌈(3 / 2 * T) / τ i⌉₊
  have time (i n : ℕ) (hn : n ≤ N i + 1) : n * τ i ≤ 2 * T := by
    have h₁ := ceil_div_mul_lt (hτ i) (show 0 ≤ 3 / 2 * T by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hn) (hτ i).le
    simp only [N, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h₂
    linarith only [h₁, h₂, ht i]
  have radius (i n : ℕ) (hn : n ≤ N i + 1) := trap (hτ i) (hU i) (hU0 i) n (time i n hn)
  have speed (i n : ℕ) (hn : n ≤ N i) : dist (U i n) (U i (n + 1)) ≤ M * τ i := by
    have hd := (hU i).dist_le_exp hbot (hτ i) zero_le_one hℓ (msConvex_mono hw (neg_ell_le lam))
      (small i) (hU0 i ▸ hf) n
    rw [hU0] at hd
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (time i (n + 1) (by omega))
      (show 0 ≤ 2 * (ℓ + 1) by positivity))
    have h₁ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (hτ i).le (slopeR_nonneg φ x₀))
    dsimp only [M]
    nlinarith only [hd, h₁, hτ i]
  choose fwd hfwd using fun i n ↦ hw _ ((hU i).mem_dom (hτ i) n) _ ((hU i).mem_dom (hτ i) (n + 1))
  let e := fun i ↦ arrivalChainError (U i) back (fwd i) C K₀ M_s ω (τ i) 1
  have he (i : ℕ) : DiscreteEVI (restrictTop φ K) (ell lam) (τ i) (N i) (U i) (e i)
      (2 * L * (M * τ i)) :=
    H.discreteEVI Hcv hbot (hτ i) zero_le_one (hℓsmall i) (hU i)
      (fun n hn ↦ interior_subset (closedBall (radius i n hn))) hM.le (hr i) (speed i) (hfwd i)
  have herr : Tendsto (fun i ↦ ∑ n ∈ Finset.Icc 1 (N i), e i n) atTop (𝓝 0) := by
    have hpos : Tendsto (fun i ↦ M * τ i) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hτ0.const_mul M, .of_forall fun i ↦ mul_pos hM (hτ i)⟩
    have hω := H.modulus_lim.comp hpos
    have hsq : Tendsto (fun i ↦ Real.sqrt (τ i)) atTop (𝓝 0) := by simpa using hτ0.sqrt
    apply squeeze_zero (fun i ↦ Finset.sum_nonneg fun n _ ↦ (he i).e_nonneg n)
      (fun i ↦ H.sum_arrivalChainError_le hbot (hτ i) zero_le_one (hU i)
        (fun n hn ↦ interior_subset (closedBall (radius i n hn))) hM.le (hr i) (speed i)
        (hfwd i) (time i (N i) (by omega)))
    simpa using ((((hsq.const_mul M).mul_const (Real.sqrt (2 * T))).mul_const
      (Real.sqrt (1 + 2 * (ell lam + 1) * (2 * T)))).const_mul C).add
        (((hτ0.const_mul (2 * K₀ * M ^ 2 + 1 / 2 * M * M_s)).add
          (hω.const_mul (2 * M))).const_mul (2 * T))
  have hN (i : ℕ) : 3 / 2 * T ≤ N i * τ i := le_ceil_div_mul (hτ i) _
  obtain ⟨u, hu0, hu, hconv⟩ := solutionUpTo_of_discreteGrids (neverBot_restrictTop hbot K)
    (lowerSemicontinuous_restrictTop hlsc hc) hm hT H.L_nonneg hM hτ0 hN hU0 he
    (fun i n hn ↦ speed i n hn.le) herr
  refine ⟨u, hu0, isEVISolutionUpTo_of_restrictTop_interior hbot hlsc hw hc hu (fun t ht' ↦ ?_)⟩
  apply closedBall
  exact Metric.isClosed_closedBall.mem_of_tendsto (hconv.tendsto_at ht') (.of_forall fun i ↦
    radius i _ ((ceil_div_le_of_le (hτ i) (by linarith only [ht'.2, hT, hN i])).trans (Nat.le_succ _)))

theorem ArrivalFamilyOn.localSolution [CompleteSpace X]
    {K : Set X} {φ : X → EReal} {lam r L C K₀ M_s : ℝ}
    {back : X → X → ℝ → X} {S : X → X → X → ℝ}
    {curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)} {ω : ℝ → ℝ}
    (H : ArrivalFamilyOn K back S curves r L C K₀ M_s ω)
    (Hcv : ConvexAlongArrivalFamily φ lam K r curves)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    {p : X} (hp : p ∈ dom φ) (hK : IsClosed K) (hbounded : Bornology.IsBounded K)
    (hpK : p ∈ interior K) :
    ∃ T : ℝ, 0 < T ∧ ∃ u, u 0 = p ∧ IsEVISolutionUpTo φ lam T u := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hpK)
  have hball' : Metric.closedBall p (R / 2) ⊆ interior K :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  obtain ⟨A, B, hA, hB, _, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hp
  obtain ⟨D, diam⟩ := Metric.isBounded_iff.1 hbounded
  have hm (z : X) : ((-A - B * D ^ 2 : ℝ) : EReal) ≤ restrictTop φ K z := by
    by_cases hz : z ∈ K
    · rw [restrictTop_of_mem hz]
      apply le_trans _ (hq z)
      apply EReal.coe_le_coe_iff.2
      have h := pow_le_pow_left₀ dist_nonneg (diam hz (interior_subset hpK)) 2
      linarith only [mul_le_mul_of_nonneg_left h hB]
    · simp [restrictTop, hz]
  obtain ⟨H₀, hH, _, trap⟩ := relaxed_grid_trapping hbot hp hA hB (half_pos hR) hq
  have hT := half_pos hH
  obtain ⟨δ, hδ, hδ0⟩ := exists_small_meshes' (show 0 < R / 2 / 4 by positivity)
  choose y hyd hys hyE hyR using fun i ↦ exists_nearby_finite_slope hbot hlsc hw hp (hδ i).1
  have hy0 : Tendsto y atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (hyR i).le) hδ0)
  have hu (i : ℕ) : ∃ u, u 0 = y i ∧ IsEVISolutionUpTo φ lam (H₀ / 2) u := by
    apply H.solution_finiteSlope Hcv hbot hlsc hw hK hm hball' hT (hyd i) (hys i)
    intro τ U hτ hU hu0 n hn
    apply trap hτ hU (hu0 ▸ hyE i) (hu0 ▸ (hyR i).le.trans (hδ i).2)
    linarith only [hn]
  choose u hu0 hus using hu
  exact ⟨H₀ / 2, hT, solutionUpTo_of_initial_approximation hbot hlsc hw hp hT hy0 hyE hu0 hus⟩

/-- **Theorem `t:arrival-generation`, flow part:** under `GenerationStanding φ lam` and
`ArrivalFamilyPatches φ lam`, `φ` generates a unique global `EVI_λ` contractive semigroup on
`closure (dom φ)`. -/
theorem ArrivalFamilyPatches.flow {φ : X → EReal} {lam : ℝ}
    (H : ArrivalFamilyPatches φ lam) (h : GenerationStanding φ lam) :
    ∃ S, GeneratesEVI φ lam S := by
  let _ : CompleteSpace X := h.complete
  have localSol (p : X) (hp : p ∈ dom φ) :
      ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → X, u 0 = p ∧ IsEVISolutionUpTo φ lam T u := by
    obtain ⟨K, hc, hb, hi, back, S, curves, r, L, C, K₀, M_s, ω, hhyb, hcv⟩ := H p hp
    exact hhyb.localSolution hcv h.neverBot h.lsc h.convex hp hc hb hi
  obtain ⟨S, hS, huniq⟩ := evi_flow_of_local_upTo h.neverBot h.lsc h.convex localSol
  exact ⟨S, hS, huniq, fun _ hx _ hy _ ht ↦ evi_flow_contraction hS hx hy ht,
    fun x hx _ _ ha hab ↦ evi_regular_positive h.neverBot h.lsc (hS.solution x hx) ha hab⟩

/-- **Theorem `t:arrival-generation`:** under `GenerationStanding φ lam` and
`ArrivalFamilyPatches φ lam`, `MovementConclusions φ lam S` holds (unique global `EVI_λ` flow,
existence of positive-relaxation schemes, locally uniform convergence of all bounded-relaxation
and exact prefixes, and `O_T(√τ)` finite-slope error). The same theorem under the hypotheses in
the paper's form is `arrivalFamilyFor_generation` in `CurvatureSign.Metric.ArrivalFamily`. -/
theorem arrivalFamily_generation {φ : X → EReal} {lam : ℝ}
    (h : GenerationStanding φ lam) (H : ArrivalFamilyPatches φ lam) :
    ∃ S, MovementConclusions φ lam S := by
  obtain ⟨S, hS⟩ := H.flow h
  exact ⟨S, movementConclusions_of_flow h hS⟩

/-! ### Deprecated names (first version of this file) -/

@[deprecated (since := "2026-12-08")] alias HybridArrivalBound := ArrivalRateBound
@[deprecated (since := "2026-12-08")] alias hybridArrivalBound_mono := arrivalRateBound_mono
@[deprecated (since := "2026-12-08")] alias hybridArrivalBound_of_upProd := arrivalRateBound_of_upProd
@[deprecated (since := "2026-12-08")] alias hybridArrivalBound_of_ags :=
  arrivalRateBound_of_separatelyConvex
@[deprecated (since := "2026-12-08")] alias IsRelaxedMMStep.hybrid_credit_le :=
  IsRelaxedMMStep.arrival_credit_le
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn := ArrivalFamilyOn
@[deprecated (since := "2026-12-08")] alias HybridCurveConvex := ConvexAlongArrivalFamily
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.ofExact := ArrivalFamilyOn.ofExact
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.ofAGS :=
  ArrivalFamilyOn.ofSeparatelyConvex
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.ofSpatialSplit :=
  ArrivalFamilyOn.ofSpatialSplit
@[deprecated (since := "2026-12-08")] alias hybridChainError := arrivalChainError
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.discreteEVI :=
  ArrivalFamilyOn.discreteEVI
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.sum_hybridChainError_le :=
  ArrivalFamilyOn.sum_arrivalChainError_le
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridPatches := ArrivalFamilyPatches
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridOn.localSolution :=
  ArrivalFamilyOn.localSolution
@[deprecated (since := "2026-12-08")] alias SpaceOnlyHybridPatches.flow := ArrivalFamilyPatches.flow
@[deprecated (since := "2026-12-08")] alias spaceOnlyHybrid_generation := arrivalFamily_generation

end CurvatureSign
