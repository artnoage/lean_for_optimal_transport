module

public import CurvatureSign.Metric.SpaceOnlyHybrid

/-!
# Arrival families in the form of the paper (`d:arrival-family`, `t:arrival-generation`)

`CurvatureSign.Metric.SpaceOnlyHybrid` proves the generation theorem for the pair
`ArrivalFamilyOn` + `ConvexAlongArrivalFamily`, where the data live on a whole patch `K` and the
comparison curves form a set. This file states the hypothesis as Definition `d:arrival-family`
of the paper does and connects the two.

* `ArrivalFamilyFor φ lam K back S curve cost r L C K₀ V ω`: an arrival family for `φ` on `K`.
  The backward geodesics and the edge assignment are required on `dom φ ∩ K` only; for
  `a, x, b, w ∈ dom φ ∩ K` and every admissible forward geodesic `ζ` there is one comparison
  curve `curve a x b w ζ` with cost `cost a x b w ζ`; the credit in the arrival inequality
  (`e:arrival`) is `B_γ(a, x)` or, for a minimizing geodesic with `Q = d²`, the pairing
  (`ArrivalInequalityAt`).
* `ConvexAlongFamilyFor φ lam K r curve cost`: `φ` is convex along the family (`e:arrival-conv`).
* `ArrivalFamilyFor.toArrivalFamilyOn`: the bridge to `ArrivalFamilyOn` +
  `ConvexAlongArrivalFamily`.
* `arrivalFamilyFor_generation`: Theorem `t:arrival-generation` with the hypotheses of the paper.
* `ArrivalFamilyFor.ofSpatialSplit`, `SpatialPatches.toArrivalFamilyForPatches`: Remark
  `r:arrival-relation`(1), Theorem `t:split` is a special case, for a general energy.
* `throughAnchor`, `arrival_trivial`, `ArrivalFamilyOn.ofAnchorCurves`: Remark
  `r:arrival-trivial`, the arrival inequality alone holds on every geodesic space, along the
  curves through the anchor.

Differences from the text of the paper: `ω(0) = 0` is not required (only `ω ≥ 0`, monotone on
`[0, r]`, `ω(h) → 0` as `h ↓ 0`), which makes the hypothesis weaker; `v_+(γ) ≤ V` is
`UpperInitialSpeed γ x V`; a statement `R ≤ B_γ(a, x)` is `ArrivalRateBound a x γ R`.

Author: claude
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

/-! ### Section 1: Definition `d:arrival-family` as stated -/

/-- The error on the right of the arrival inequality (`e:arrival`):
`C Δ(ξ_xa, ζ) + c₀ (h² + k²) + h ω(h) + k ω(k)` with `h = d(a, x)`, `k = d(x, b)`. -/
noncomputable def arrivalNodeError (back : X → X → ℝ → X) (C K₀ : ℝ) (ω : ℝ → ℝ)
    (a x b : X) (ζ : ℝ → X) : ℝ :=
  C * Real.sqrt (DeltaSq (back x a) ζ) + K₀ * (dist a x ^ 2 + dist x b ^ 2) +
    dist a x * ω (dist a x) + dist x b * ω (dist x b)

/-- The arrival inequality (`e:arrival`) at one node, for the comparison curve `γ` with cost `Q`.
The credit is `B_γ(a, x)` (first alternative); if `γ` is a minimizing geodesic and
`Q = d(x, w)²`, it may instead be the pairing `P(ξ_xa, γ)` (second alternative). -/
def ArrivalInequalityAt (back : X → X → ℝ → X) (S : X → X → X → ℝ) (C K₀ : ℝ) (ω : ℝ → ℝ)
    (a x b w : X) (ζ γ : ℝ → X) (Q : ℝ) : Prop :=
  ArrivalRateBound a x γ
      (assignedIncrement S a x b w + (Q - dist x w ^ 2) / 2 -
        arrivalNodeError back C K₀ ω a x b ζ) ∨
    (IsGeodesicBetween γ x w ∧ Q = dist x w ^ 2 ∧
      assignedIncrement S a x b w + (Q - dist x w ^ 2) / 2 ≤
        upProd (back x a) γ + arrivalNodeError back C K₀ ω a x b ζ)

/-- **Definition `d:arrival-family`:** an arrival family for `φ` on `K` with constants
`r, L, C, K₀ (= c₀), V` and modulus `ω`. All data are required on `dom φ ∩ K` and for
admissible forward geodesics `ζ` only, and there is one comparison curve per
`(a, x, b, w, ζ)`. -/
structure ArrivalFamilyFor (φ : X → EReal) (lam : ℝ) (K : Set X) (back : X → X → ℝ → X)
    (S : X → X → X → ℝ) (curve : X → X → X → X → (ℝ → X) → ℝ → X)
    (cost : X → X → X → X → (ℝ → X) → ℝ) (r L C K₀ V : ℝ) (ω : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  L_nonneg : 0 ≤ L
  C_nonneg : 0 ≤ C
  K₀_nonneg : 0 ≤ K₀
  V_nonneg : 0 ≤ V
  modulus_nonneg : ∀ t ∈ Icc 0 r, 0 ≤ ω t
  modulus_mono : MonotoneOn ω (Icc 0 r)
  modulus_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  back_between : ∀ x ∈ dom φ ∩ K, ∀ a ∈ dom φ ∩ K, dist x a ≤ r →
    IsGeodesicBetween (back x a) x a
  edge_bound : ∀ i ∈ dom φ ∩ K, ∀ j ∈ dom φ ∩ K, ∀ w ∈ dom φ ∩ K, dist i j ≤ r →
    |S i j w| ≤ L * dist i j
  curve_props : ∀ a ∈ dom φ ∩ K, ∀ x ∈ dom φ ∩ K, ∀ b ∈ dom φ ∩ K, ∀ w ∈ dom φ ∩ K,
    dist x a ≤ r → dist x b ≤ r →
    ∀ ζ : ℝ → X, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
      curve a x b w ζ 0 = x ∧ curve a x b w ζ 1 = w ∧ dist x w ^ 2 ≤ cost a x b w ζ ∧
      UpperInitialSpeed (curve a x b w ζ) x V ∧
      ArrivalInequalityAt back S C K₀ ω a x b w ζ (curve a x b w ζ) (cost a x b w ζ)

/-- **`φ` is convex along the family** (`e:arrival-conv`): every comparison curve of item 3 of
Definition `d:arrival-family`, with its cost, carries the `λ`-convexity inequality of `φ`. -/
def ConvexAlongFamilyFor (φ : X → EReal) (lam : ℝ) (K : Set X) (r : ℝ)
    (curve : X → X → X → X → (ℝ → X) → ℝ → X) (cost : X → X → X → X → (ℝ → X) → ℝ) : Prop :=
  ∀ a ∈ dom φ ∩ K, ∀ x ∈ dom φ ∩ K, ∀ b ∈ dom φ ∩ K, ∀ w ∈ dom φ ∩ K,
    dist x a ≤ r → dist x b ≤ r →
    ∀ ζ : ℝ → X, IsGeodesicBetween ζ x b → EndpointInequality φ lam ζ →
      EndpointConvexOnCurve φ lam (cost a x b w ζ) (curve a x b w ζ)

/-- **Bridge from Definition `d:arrival-family` to the hypothesis of
`arrivalFamily_generation`:** on a geodesic space, an arrival family for `φ` on `K` along which
`φ` is convex gives `ArrivalFamilyOn` data on all of `K` (backward geodesics extended by
arbitrary geodesics, the edge assignment by `0`, and the set of curves equal to the chosen
curve for points of `dom φ ∩ K` and admissible `ζ`, empty otherwise) along which `φ` is convex
in the sense of `ConvexAlongArrivalFamily`. -/
theorem ArrivalFamilyFor.toArrivalFamilyOn [GeodesicSpace X] {φ : X → EReal} {lam : ℝ}
    {K : Set X} {back : X → X → ℝ → X} {S : X → X → X → ℝ}
    {curve : X → X → X → X → (ℝ → X) → ℝ → X} {cost : X → X → X → X → (ℝ → X) → ℝ}
    {r L C K₀ V : ℝ} {ω : ℝ → ℝ}
    (F : ArrivalFamilyFor φ lam K back S curve cost r L C K₀ V ω)
    (Hc : ConvexAlongFamilyFor φ lam K r curve cost) :
    ∃ (back' : X → X → ℝ → X) (S' : X → X → X → ℝ)
      (curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ)),
      ArrivalFamilyOn K back' S' curves r L C K₀ V ω ∧
      ConvexAlongArrivalFamily φ lam K r curves := by
  classical
  let s : Set X := dom φ ∩ K
  let geo : X → X → ℝ → X := fun x a ↦ Classical.choose (GeodesicSpace.exists_geodesic x a)
  have hgeo : ∀ x a : X, IsGeodesicBetween (geo x a) x a :=
    fun x a ↦ Classical.choose_spec (GeodesicSpace.exists_geodesic x a)
  let back' : X → X → ℝ → X := fun x a ↦
    if x ∈ s ∧ a ∈ s ∧ dist x a ≤ r then back x a else geo x a
  let S' : X → X → X → ℝ := fun i j w ↦
    if i ∈ s ∧ j ∈ s ∧ w ∈ s ∧ dist i j ≤ r then S i j w else 0
  let curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ) := fun a x b w ζ ↦
    {p | a ∈ s ∧ x ∈ s ∧ b ∈ s ∧ w ∈ s ∧ EndpointInequality φ lam ζ ∧
      p = (curve a x b w ζ, cost a x b w ζ)}
  have hback' : ∀ x ∈ s, ∀ a ∈ s, dist x a ≤ r → back' x a = back x a :=
    fun x hx a ha h ↦ ite_eq_left ⟨hx, ha, h⟩
  have hS' : ∀ i ∈ s, ∀ j ∈ s, ∀ w ∈ s, dist i j ≤ r → S' i j w = S i j w :=
    fun i hi j hj w hw h ↦ ite_eq_left ⟨hi, hj, hw, h⟩
  refine ⟨back', S', curves, ⟨F.r_pos, F.L_nonneg, F.C_nonneg, F.K₀_nonneg, F.V_nonneg,
    F.modulus_nonneg, F.modulus_mono, F.modulus_lim, ?_, ?_, ?_⟩, ?_⟩
  · intro x _ a _ _
    dsimp only [back']
    split_ifs with h
    · exact F.back_between x h.1 a h.2.1 h.2.2
    · exact hgeo x a
  · intro i _ j _ w _ _
    dsimp only [S']
    split_ifs with h
    · exact F.edge_bound i h.1 j h.2.1 w h.2.2.1 h.2.2.2
    · rw [abs_zero]; exact mul_nonneg F.L_nonneg dist_nonneg
  · rintro a _ x _ b _ w _ hxa hxb ζ hζ p ⟨ha, hx, hb, hw, hζφ, rfl⟩
    obtain ⟨h0, h1, hQ, hsp, harr⟩ := F.curve_props a ha x hx b hb w hw hxa hxb ζ hζ hζφ
    refine ⟨h0, h1, hQ, hsp, ?_⟩
    have hinc : assignedIncrement S' a x b w = assignedIncrement S a x b w := by
      unfold assignedIncrement
      rw [hS' a ha x hx w hw ((dist_comm a x).trans_le hxa), hS' x hx b hb w hw hxb]
    rw [hinc, hback' x hx a ha hxa]
    rcases harr with h | ⟨hγ, -, hle⟩
    · exact h
    · refine arrivalRateBound_mono
        (arrivalRateBound_of_upProd (F.back_between x hx a ha hxa) hγ) ?_
      unfold arrivalNodeError at hle
      dsimp only
      linarith only [hle]
  · intro a ha x hx b hb w hw hxa hxb ζ hζ hζφ
    exact ⟨(curve a x b w ζ, cost a x b w ζ), ⟨ha, hx, hb, hw, hζφ, rfl⟩,
      Hc a ha x hx b hb w hw hxa hxb ζ hζ hζφ⟩

/-! ### Section 2: Theorem `t:arrival-generation` with the hypotheses of the paper -/

/-- The hypothesis of Theorem `t:arrival-generation` as stated in the paper: every point of
`dom φ` is interior to a bounded closed patch `K` which carries an arrival family for `φ`
(Definition `d:arrival-family`), and `φ` is convex along it. -/
def ArrivalFamilyForPatches (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ p ∈ dom φ, ∃ K : Set X, IsClosed K ∧ Bornology.IsBounded K ∧ p ∈ interior K ∧
    ∃ back S curve cost r L C K₀ V ω,
      ArrivalFamilyFor φ lam K back S curve cost r L C K₀ V ω ∧
      ConvexAlongFamilyFor φ lam K r curve cost

theorem ArrivalFamilyForPatches.toArrivalFamilyPatches [GeodesicSpace X] {φ : X → EReal}
    {lam : ℝ} (H : ArrivalFamilyForPatches φ lam) : ArrivalFamilyPatches φ lam := by
  intro p hp
  obtain ⟨K, hc, hb, hi, back, S, curve, cost, r, L, C, K₀, V, ω, hF, hcv⟩ := H p hp
  obtain ⟨back', S', curves, hOn, hcv'⟩ := hF.toArrivalFamilyOn hcv
  exact ⟨K, hc, hb, hi, back', S', curves, r, L, C, K₀, V, ω, hOn, hcv'⟩

/-- **Theorem `t:arrival-generation`** with the hypotheses of the paper. Let `(X, d)` be a
complete geodesic space and `φ` proper, lower semicontinuous and weakly geodesically
`λ`-convex (`GenerationStanding φ lam`). If every point of `dom φ` is interior to a bounded
closed patch carrying an arrival family for `φ` along which `φ` is convex, then
`MovementConclusions φ lam S` holds for some `S`: a unique global `EVI_λ` semigroup on
`closure (dom φ)` with Lipschitz constant `e^{-λ t}`, convergence of the relaxed schemes with
bounded relaxation and of exact selections, existence of positive-relaxation steps at small
mesh, and the `O_T(√τ)` error from finite initial slope. -/
theorem arrivalFamilyFor_generation {φ : X → EReal} {lam : ℝ}
    (h : GenerationStanding φ lam) (H : ArrivalFamilyForPatches φ lam) :
    ∃ S, MovementConclusions φ lam S := by
  have := h.geodesic
  exact arrivalFamily_generation h H.toArrivalFamilyPatches

/-! ### Section 3: Theorem `t:split` is a special case (Remark `r:arrival-relation`(1)) -/

/-- **Remark `r:arrival-relation`(1) for a general energy.** Under the hypotheses (H) and (*)
of Theorem `t:split` on `dom φ ∩ K` (`SpatialSplitOn (dom φ ∩ K) φ lam …`, a set of diameter
`≤ D`), the backward geodesics of the split, the assignment `S i j w = G w j - G w i`, and at
each node an admissible observer geodesic `η` from `x` to `w` with cost `d(x, w)²` and the
pairing credit form an arrival family for `φ` on `K` with `c₀ = max (KA / 2) (KG / 2)`,
`ω ≡ 0` and `V = D`, and `φ` is convex along it. The admissible geodesics `η` are chosen with
`MSConvex φ lam`. -/
theorem ArrivalFamilyFor.ofSpatialSplit {K : Set X} {φ : X → EReal} {lam r L KA KG C D : ℝ}
    {back : X → X → ℝ → X} {A G : X → X → ℝ}
    (H : SpatialSplitOn (dom φ ∩ K) φ lam back A G r L KA KG C) (hconv : MSConvex φ lam)
    (hD : 0 ≤ D) (hdiam : ∀ x ∈ dom φ ∩ K, ∀ y ∈ dom φ ∩ K, dist x y ≤ D) :
    ∃ curve : X → X → X → X → (ℝ → X) → ℝ → X,
      (∀ a x b w ζ, x ∈ dom φ → w ∈ dom φ →
        IsGeodesicBetween (curve a x b w ζ) x w ∧ EndpointInequality φ lam (curve a x b w ζ)) ∧
      ArrivalFamilyFor φ lam K back (fun i j w ↦ G w j - G w i) curve
        (fun _ x _ w _ ↦ dist x w ^ 2) r L C (max (KA / 2) (KG / 2)) D (fun _ ↦ 0) ∧
      ConvexAlongFamilyFor φ lam K r curve (fun _ x _ w _ ↦ dist x w ^ 2) := by
  classical
  let curve : X → X → X → X → (ℝ → X) → ℝ → X := fun _ x _ w _ ↦
    if h : x ∈ dom φ ∧ w ∈ dom φ then Classical.choose (hconv x h.1 w h.2) else fun _ ↦ x
  have hcurve : ∀ a x b w ζ, x ∈ dom φ → w ∈ dom φ →
      IsGeodesicBetween (curve a x b w ζ) x w ∧ EndpointInequality φ lam (curve a x b w ζ) := by
    intro a x b w ζ hx hw
    dsimp only [curve]
    rw [dite_eq_left ⟨hx, hw⟩]
    exact Classical.choose_spec (hconv x hx w hw)
  have hK₀ : 0 ≤ max (KA / 2) (KG / 2) :=
    le_max_of_le_left (div_nonneg H.KA_nonneg (by norm_num))
  refine ⟨curve, hcurve, ⟨H.r_pos, H.L_nonneg, H.C_nonneg, hK₀, hD, fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds, H.back_between, ?_, ?_⟩, ?_⟩
  · intro i hi j hj w hw _
    exact (H.lip w hw i hi j hj).2
  · intro a ha x hx b hb w hw hxa hxb ζ hζ hζφ
    obtain ⟨hη, hηφ⟩ := hcurve a x b w ζ hx.1 hw.1
    refine ⟨hη.2.1, hη.2.2, le_rfl, upperInitialSpeed_geodesic hη (hdiam x hx w hw),
      Or.inr ⟨hη, rfl, ?_⟩⟩
    have hnode := H.node ha hx hb hw hxa hxb hζ hζφ hη hηφ
    have hsplit_x := H.split w hw x hx
    have hsplit_a := H.split w hw a ha
    have h1 : KA / 2 * dist x a ^ 2 ≤ max (KA / 2) (KG / 2) * dist x a ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : KG / 2 * dist x b ^ 2 ≤ max (KA / 2) (KG / 2) * dist x b ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have key : (Fsq w x - Fsq w a - (G w x - G w a) + (G w b - G w x)) +
        (dist x w ^ 2 - dist x w ^ 2) / 2 ≤
        upProd (back x a) (curve a x b w ζ) +
          (C * Real.sqrt (DeltaSq (back x a) ζ) +
            max (KA / 2) (KG / 2) * (dist a x ^ 2 + dist x b ^ 2) +
            dist a x * 0 + dist x b * 0) := by
      rw [dist_comm a x]
      linarith only [hnode, hsplit_x, hsplit_a, h1, h2]
    exact key
  · intro a _ x hx b _ w hw _ _ ζ _ _
    obtain ⟨hη, hηφ⟩ := hcurve a x b w ζ hx.1 hw.1
    have h := endpointConvexOnCurve_iff_endpointInequality.mpr hηφ
    rw [hη.2.1, hη.2.2] at h
    exact h

/-- The hypotheses of Theorem `t:split` (`SpatialPatches φ lam`) imply those of Theorem
`t:arrival-generation` (`ArrivalFamilyForPatches φ lam`), for a weakly geodesically
`λ`-convex energy (Remark `r:arrival-relation`(1)). -/
theorem SpatialPatches.toArrivalFamilyForPatches {φ : X → EReal} {lam : ℝ}
    (H : SpatialPatches φ lam) (hconv : MSConvex φ lam) : ArrivalFamilyForPatches φ lam := by
  intro p hp
  obtain ⟨K, hc, hb, hi, back, A, G, r, L, KA, KG, C, hH⟩ := H p hp
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
  obtain ⟨curve, -, hF, hcv⟩ := ArrivalFamilyFor.ofSpatialSplit hH hconv (D := max D 0)
    (le_max_right _ _) (fun x hx y hy ↦ (hD hx.2 hy.2).trans (le_max_left _ _))
  exact ⟨K, hc, hb, hi, back, _, curve, _, r, L, C, _, _, _, hF, hcv⟩

/-! ### Section 4: The arrival inequality alone is not a condition on the space
(Remark `r:arrival-trivial`) -/

/-- The curve that runs along `ξ` (from `x` to the anchor `a`, of length `α`) and then along
`θ` (from `a` to `w`, of length `β`) at constant speed `α + β`. -/
noncomputable def throughAnchor (ξ θ : ℝ → X) (α β : ℝ) (s : ℝ) : X :=
  if s * (α + β) ≤ α then ξ (s * (α + β) / α) else θ ((s * (α + β) - α) / β)

omit [MetricSpace X] in
theorem throughAnchor_zero {ξ θ : ℝ → X} {α β : ℝ} (hα : 0 ≤ α) :
    throughAnchor ξ θ α β 0 = ξ 0 := by
  unfold throughAnchor
  rw [ite_eq_left (by rw [zero_mul]; exact hα), zero_mul, zero_div]

theorem throughAnchor_one {a x w : X} {ξ θ : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hθ : IsGeodesicBetween θ a w) :
    throughAnchor ξ θ (dist x a) (dist a w) 1 = w := by
  unfold throughAnchor
  rw [one_mul]
  split_ifs with h
  · have hβ : dist a w = 0 := le_antisymm (by linarith only [h]) dist_nonneg
    have haw : a = w := dist_eq_zero.mp hβ
    rw [hβ, add_zero]
    by_cases hα : dist x a = 0
    · rw [hα, div_zero, hξ.2.1, ← haw]
      exact dist_eq_zero.mp hα
    · rw [div_self hα, hξ.2.2, haw]
  · have hβ : dist a w ≠ 0 := fun h0 ↦ h (by rw [h0, add_zero])
    rw [add_sub_cancel_left, div_self hβ, hθ.2.2]

/-- Along the curve through the anchor, `d(a, γ(s)) ≤ |α - s (α + β)|`. -/
theorem dist_anchor_throughAnchor_le {a x w : X} {ξ θ : ℝ → X} {α β : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hθ : IsGeodesicBetween θ a w)
    (hα : dist x a = α) (hβ : dist a w = β) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist a (throughAnchor ξ θ α β s) ≤ |α - s * (α + β)| := by
  have hα0 : 0 ≤ α := hα ▸ dist_nonneg
  have hβ0 : 0 ≤ β := hβ ▸ dist_nonneg
  have hs0 : 0 ≤ s := hs.1
  unfold throughAnchor
  split_ifs with h
  · rcases hα0.eq_or_lt with h0 | hpos
    · have hxa : x = a := dist_eq_zero.mp (hα.trans h0.symm)
      rw [← h0, div_zero, hξ.2.1, hxa, dist_self]
      exact abs_nonneg _
    · have hu0 : 0 ≤ s * (α + β) / α := by positivity
      have hu1 : s * (α + β) / α ≤ 1 := (div_le_one hpos).mpr h
      have hd := hξ.1.dist_eq _ ⟨hu0, hu1⟩ 1 one_mem_unit
      rw [hξ.2.1, hξ.2.2, hα, abs_of_nonneg (sub_nonneg.mpr hu1)] at hd
      have he : (1 - s * (α + β) / α) * α = α - s * (α + β) := by field_simp
      rw [dist_comm, hd, he]
      exact le_abs_self _
  · have hlt : α < s * (α + β) := not_le.mp h
    have hβpos : 0 < β := by
      by_contra hneg
      have hβz : β = 0 := le_antisymm (not_lt.mp hneg) hβ0
      rw [hβz, add_zero] at hlt
      have := mul_le_mul_of_nonneg_right hs.2 hα0
      linarith only [hlt, this]
    have hle := mul_le_mul_of_nonneg_right hs.2 (add_nonneg hα0 hβ0)
    have hv0 : 0 ≤ (s * (α + β) - α) / β := div_nonneg (by linarith only [hlt]) hβpos.le
    have hv1 : (s * (α + β) - α) / β ≤ 1 := (div_le_one hβpos).mpr (by linarith only [hle])
    have hd := hθ.1.dist_zero_left ⟨hv0, hv1⟩
    rw [hθ.2.1, hθ.2.2, hβ, div_mul_cancel₀ _ hβpos.ne'] at hd
    rw [hd, abs_sub_comm]
    exact le_abs_self _

/-- The curve through the anchor has speed at most `α + β` at `x`. -/
theorem dist_throughAnchor_le {a x w : X} {ξ θ : ℝ → X} {α β : ℝ}
    (hξ : IsGeodesicBetween ξ x a) (hθ : IsGeodesicBetween θ a w)
    (hα : dist x a = α) (hβ : dist a w = β) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist x (throughAnchor ξ θ α β s) ≤ (α + β) * s := by
  have hα0 : 0 ≤ α := hα ▸ dist_nonneg
  have hβ0 : 0 ≤ β := hβ ▸ dist_nonneg
  have hs0 : 0 ≤ s := hs.1
  unfold throughAnchor
  split_ifs with h
  · rcases hα0.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, hξ.2.1, dist_self]
      positivity
    · have hu0 : 0 ≤ s * (α + β) / α := by positivity
      have hu1 : s * (α + β) / α ≤ 1 := (div_le_one hpos).mpr h
      have hd := hξ.1.dist_zero_left ⟨hu0, hu1⟩
      rw [hξ.2.1, hξ.2.2, hα, div_mul_cancel₀ _ hpos.ne'] at hd
      rw [hd]
      exact (mul_comm _ _).le
  · have hlt : α < s * (α + β) := not_le.mp h
    have hβpos : 0 < β := by
      by_contra hneg
      have hβz : β = 0 := le_antisymm (not_lt.mp hneg) hβ0
      rw [hβz, add_zero] at hlt
      have := mul_le_mul_of_nonneg_right hs.2 hα0
      linarith only [hlt, this]
    have hle := mul_le_mul_of_nonneg_right hs.2 (add_nonneg hα0 hβ0)
    have hv0 : 0 ≤ (s * (α + β) - α) / β := div_nonneg (by linarith only [hlt]) hβpos.le
    have hv1 : (s * (α + β) - α) / β ≤ 1 := (div_le_one hβpos).mpr (by linarith only [hle])
    have hd := hθ.1.dist_zero_left ⟨hv0, hv1⟩
    rw [hθ.2.1, hθ.2.2, hβ, div_mul_cancel₀ _ hβpos.ne'] at hd
    have htri := dist_triangle x a (θ ((s * (α + β) - α) / β))
    rw [hα, hd] at htri
    linarith only [htri]

/-- **Remark `r:arrival-trivial`, the computation.** In any metric space, let `ξ` be a
minimizing geodesic from `x` to `a` and `θ` one from `a` to `w`, and put `α = d(x, a)`,
`β = d(a, w)`. The curve `γ` through the anchor, with cost `Q = (α + β)²`, satisfies
`γ(0) = x`, `γ(1) = w`, `Q ≥ d(x, w)²`, `v_+(γ) ≤ α + β`, and the arrival inequality
(`e:arrival`) with `S ≡ 0`, `C = c₀ = 0`, `ω ≡ 0`:
`F_w(x) - F_w(a) + (Q - d(x, w)²) / 2 ≤ B_γ(a, x)`. -/
theorem arrival_trivial {a x w : X} {ξ θ : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hθ : IsGeodesicBetween θ a w) :
    throughAnchor ξ θ (dist x a) (dist a w) 0 = x ∧
    throughAnchor ξ θ (dist x a) (dist a w) 1 = w ∧
    dist x w ^ 2 ≤ (dist x a + dist a w) ^ 2 ∧
    UpperInitialSpeed (throughAnchor ξ θ (dist x a) (dist a w)) x (dist x a + dist a w) ∧
    ArrivalRateBound a x (throughAnchor ξ θ (dist x a) (dist a w))
      (Fsq w x - Fsq w a + ((dist x a + dist a w) ^ 2 - dist x w ^ 2) / 2) := by
  refine ⟨(throughAnchor_zero dist_nonneg).trans hξ.2.1, throughAnchor_one hξ hθ,
    pow_le_pow_left₀ dist_nonneg (dist_triangle x a w) 2,
    upperInitialSpeed_of_le fun s hs ↦ dist_throughAnchor_le hξ hθ rfl rfl hs, ?_⟩
  intro ε hε δ hδ
  generalize hα : dist x a = α
  generalize hβ : dist a w = β
  have hα0 : 0 ≤ α := hα ▸ dist_nonneg
  have hβ0 : 0 ≤ β := hβ ▸ dist_nonneg
  let s := min (min (δ / 2) 1) (ε / ((α + β) ^ 2 + 1))
  have hs_pos : 0 < s :=
    lt_min (lt_min (half_pos hδ) one_pos) (div_pos hε (by positivity))
  have hs_lt : s < δ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsε : s * (α + β) ^ 2 ≤ ε := by
    have h1 : s ≤ ε / ((α + β) ^ 2 + 1) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hs_pos]
  refine ⟨s, ⟨hs_pos, hs_lt⟩, ?_⟩
  have hA := dist_anchor_throughAnchor_le hξ hθ hα hβ ⟨hs_pos.le, hs1⟩
  have hsq : dist a (throughAnchor ξ θ α β s) ^ 2 ≤ (α - s * (α + β)) ^ 2 := by
    rw [← sq_abs (α - s * (α + β))]
    exact pow_le_pow_left₀ dist_nonneg hA 2
  rw [le_div_iff₀ hs_pos]
  unfold Fsq
  rw [hα, hβ, dist_comm (throughAnchor ξ θ α β s) a]
  nlinarith only [hsq, mul_nonneg hs_pos.le (sub_nonneg.mpr hsε),
    mul_nonneg hs_pos.le (sq_nonneg α), mul_nonneg (sq_nonneg s) (sq_nonneg (α + β))]

/-- **Remark `r:arrival-trivial`:** the arrival inequality alone is not a condition on the
space. On every geodesic space, every set `K` of diameter `≤ D` carries `ArrivalFamilyOn` data
with `S ≡ 0`, `L = C = K₀ = 0`, `ω ≡ 0`, `V = 2 D` and any `r > 0`, whose comparison curves
are the curves through the anchor; the set of curves is nonempty at every node. The hypothesis
of `t:arrival-generation` is therefore the pair formed by a family and the convexity of the
energy along it. -/
theorem ArrivalFamilyOn.ofAnchorCurves [GeodesicSpace X] {K : Set X} {r D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    let curves : X → X → X → X → (ℝ → X) → Set ((ℝ → X) × ℝ) := fun a x _ w _ ↦
      {p | ∃ ξ θ : ℝ → X, IsGeodesicBetween ξ x a ∧ IsGeodesicBetween θ a w ∧
        p = (throughAnchor ξ θ (dist x a) (dist a w), (dist x a + dist a w) ^ 2)}
    (∃ back : X → X → ℝ → X,
      ArrivalFamilyOn K back (fun _ _ _ ↦ 0) curves r 0 0 0 (2 * D) (fun _ ↦ 0)) ∧
    ∀ a x b w ζ, (curves a x b w ζ).Nonempty := by
  intro curves
  classical
  let back : X → X → ℝ → X := fun x a ↦ Classical.choose (GeodesicSpace.exists_geodesic x a)
  have hback : ∀ x a : X, IsGeodesicBetween (back x a) x a :=
    fun x a ↦ Classical.choose_spec (GeodesicSpace.exists_geodesic x a)
  refine ⟨⟨back, hr, le_rfl, le_rfl, le_rfl, by linarith only [hD], fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds, fun x _ a _ _ ↦ hback x a,
    fun _ _ _ _ _ _ _ ↦ by simp, ?_⟩, fun a x _ w _ ↦
      ⟨_, back x a, back a w, hback x a, hback a w, rfl⟩⟩
  rintro a ha x hx b _ w hw _ _ ζ _ p ⟨ξ, θ, hξ, hθ, rfl⟩
  obtain ⟨h0, h1, hQ, -, harr⟩ := arrival_trivial hξ hθ
  refine ⟨h0, h1, hQ, ?_, ?_⟩
  · apply upperInitialSpeed_of_le
    intro s hs
    have h := dist_throughAnchor_le hξ hθ rfl rfl hs
    have h2 : dist x a + dist a w ≤ 2 * D := by
      have := hdiam x hx a ha
      have := hdiam a ha w hw
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right h2 hs.1)
  · refine arrivalRateBound_mono harr ?_
    simp only [assignedIncrement, observedIncrement, sub_zero, add_zero, zero_mul, mul_zero]
    exact le_rfl

end CurvatureSign
