module

/- Part of the formalisation of the CurvatureSign project: the split comparison across an Euler
   node.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Flows.DiscreteEVI
public import EVIPaper.Found.G.Geometry

/-!
# The split comparison across an Euler node

Paper: Definition `d:split`, Lemma `l:identity`, Propositions `p:cat` and `p:sc`.

Throughout, `X` is a pseudometric space and `F_v(y) = Fsq v y = ½ d²(y, v)` (`Flows.Fsq`) is
the squared distance to the observer `v`. A *split* is given by its forward part
`A x y v = A_x(y, v)`. The backward part is determined by `A_x + B_x = F_v`, that is,
`B_x(y, v) = Fsq v y - A x y v` (`backPart`). Geodesics, the up-product `⟨ξ,η⟩_up` (`upProd`),
the squared turn defect `Δ²` (`DeltaSq`), LAC and the semiconcavity hypothesis `GeomHyp` are
those of `EVIPaper`. The paper's `Δ(ξ, ζ)` is `Real.sqrt (DeltaSq ξ ζ)`.

* `SplitComparison K A r₀ C Λ ω`: conditions (S) and (M) of Definition `d:split` on `K`, with
  explicit constants.
* `l_identity`: Lemma `l:identity`, the exact identity at a node.
* `CAT0On K`: the CAT(0) inequality for pairs of points on two geodesics from a common vertex,
  with endpoints in `K`. Every pair of points of a geodesic triangle lies on two sides with a
  common vertex, so for a set containing its geodesics this is the CAT(0) condition.
* `p_cat`: Proposition `p:cat`, case `κ = 0`. The CAT(0) inequality gives
  `F_v(x) - F_v(a) ≤ ⟨ξ,η⟩_up - ½ d²(x,a)`, hence (S) and (M) for the backward split `A ≡ 0`.
  The case `κ > 0` is not formalised.
* `p_sc`: Proposition `p:sc`. Semiconcavity and LAC (`GeomHyp κ K`) give
  `F_v(b) - F_v(x) ≤ ⟨ξ,η⟩_up + d(x,v) Δ(ξ,ζ) + (κ/2) d²(x,b)`, hence (S) and (M) for the
  forward split `B ≡ 0`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [PseudoMetricSpace X]

/-- The backward part `B_x(y, v) = F_v(y) - A_x(y, v)` of the split with forward part `A`. -/
noncomputable def backPart (A : X → X → X → ℝ) (x y v : X) : ℝ := Fsq v y - A x y v

/-- The change of the split from node `a` to node `x`:
`H(a,x;v) = [A_x - A_a](x,v) - [A_x - A_a](a,v)`. -/
def Hterm (A : X → X → X → ℝ) (a x v : X) : ℝ :=
  (A x x v - A a x v) - (A x a v - A a a v)

/-- **Definition `d:split`**, conditions (S) and (M) on `K` with constants `r₀ > 0`, `C, Λ ≥ 0`
and a modulus `ω`, nondecreasing on `[0, ∞)` with `ω(0+) = 0`. The forward part is `A`; the
backward part is `backPart A`. -/
structure SplitComparison (K : Set X) (A : X → X → X → ℝ) (r₀ C Λ : ℝ) (ω : ℝ → ℝ) : Prop where
  r₀_pos : 0 < r₀
  C_nonneg : 0 ≤ C
  Λ_nonneg : 0 ≤ Λ
  ω_mono : MonotoneOn ω (Ici 0)
  ω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  /-- **(S)**: the node comparison. -/
  S : ∀ a x b v : X, a ∈ K → x ∈ K → b ∈ K → v ∈ K → dist x a ≤ r₀ → dist x b ≤ r₀ →
    ∀ ξ ζ η : ℝ → X, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b →
      IsGeodesicBetween η x v →
      (A x b v - A x x v) + (backPart A x x v - backPart A x a v)
        ≤ upProd ξ η + C * (Real.sqrt (DeltaSq ξ ζ) + dist x a ^ 2 + dist x b ^ 2)
  /-- **(M)**, first part: the forward part is Lipschitz in the point near the node. -/
  M_lip : ∀ x y v : X, x ∈ K → y ∈ K → v ∈ K → dist x y ≤ r₀ →
    |A x y v - A x x v| ≤ Λ * dist x y
  /-- **(M)**, second part: the split changes regularly from node to node. -/
  M_H : ∀ a x v : X, a ∈ K → x ∈ K → v ∈ K → dist a x ≤ r₀ →
    |Hterm A a x v| ≤ dist a x * ω (dist a x)

/-- **Lemma `l:identity`**: for consecutive nodes `a, x, b` and an observer `v`, the left side
of (S) equals `F_v(x) - F_v(a) + L_n - L_{n-1} - H_n`, where
`L_n = A_x(b,v) - A_x(x,v)`, `L_{n-1} = A_a(x,v) - A_a(a,v)` and `H_n = H(a,x;v)`. -/
theorem l_identity (A : X → X → X → ℝ) (a x b v : X) :
    (A x b v - A x x v) + (backPart A x x v - backPart A x a v)
      = Fsq v x - Fsq v a + (A x b v - A x x v) - (A a x v - A a a v) - Hterm A a x v := by
  unfold backPart Hterm
  ring

/-- The modulus `ω ≡ 0` is admissible. -/
theorem zero_modulus : MonotoneOn (fun _ : ℝ => (0 : ℝ)) (Ici 0) ∧
    Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ _ _ _ _ => le_rfl, tendsto_const_nhds⟩

/-! ### The backward split: CAT(0) -/

/-- **CAT(0) on `K`**: for two geodesics `ξ, η` from a common point with endpoints in `K`,
the distance of `ξ s` and `η t` is at most the distance of the corresponding points of the
Euclidean comparison triangle of `(ξ 0, ξ 1, η 1)`:
`d²(ξ s, η t) ≤ s² d²(x,a) + t² d²(x,v) - s t (d²(x,a) + d²(x,v) - d²(a,v))`. -/
def CAT0On (K : Set X) : Prop :=
  ∀ ξ η : ℝ → X, IsGeodesic ξ → IsGeodesic η → ξ 0 = η 0 → ξ 0 ∈ K → ξ 1 ∈ K → η 1 ∈ K →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (ξ s) (η t) ^ 2 ≤ s ^ 2 * dist (ξ 0) (ξ 1) ^ 2 + t ^ 2 * dist (η 0) (η 1) ^ 2
        - s * t * (dist (ξ 0) (ξ 1) ^ 2 + dist (η 0) (η 1) ^ 2 - dist (ξ 1) (η 1) ^ 2)

/-- Under CAT(0), `Θ(s,t) ≥ Θ(1,1)` for `s, t ∈ (0,1]`. -/
theorem Theta_ge_of_cat0 {K : Set X} (hK : CAT0On K) {ξ η : ℝ → X} (hξ : IsGeodesic ξ)
    (hη : IsGeodesic η) (h0 : ξ 0 = η 0) (hx : ξ 0 ∈ K) (ha : ξ 1 ∈ K) (hv : η 1 ∈ K)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (dist (ξ 0) (ξ 1) ^ 2 + dist (η 0) (η 1) ^ 2 - dist (ξ 1) (η 1) ^ 2) / 2
      ≤ Theta ξ η s t := by
  have hc := hK ξ η hξ hη h0 hx ha hv s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩
  have hA : dist (ξ 0) (ξ s) = s * dist (ξ 0) (ξ 1) := hξ.dist_zero_left ⟨hs.1.le, hs.2⟩
  have hB : dist (η 0) (η t) = t * dist (η 0) (η 1) := hη.dist_zero_left ⟨ht.1.le, ht.2⟩
  have hst : 0 < 2 * s * t := by have := hs.1; have := ht.1; positivity
  unfold Theta
  rw [le_div_iff₀ hst, hA, hB]
  nlinarith [hc]

/-- **Proposition `p:cat`** (`κ = 0`): in a CAT(0) set,
`F_v(x) - F_v(a) ≤ ⟨ξ,η⟩_up - ½ d²(x,a)` for geodesics `ξ` from `x` to `a` and `η` from `x`
to `v`. -/
theorem p_cat {K : Set X} (hK : CAT0On K) {a x v : X} (ha : a ∈ K) (hx : x ∈ K) (hv : v ∈ K)
    {ξ η : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x v) :
    Fsq v x - Fsq v a ≤ upProd ξ η - 1 / 2 * dist x a ^ 2 := by
  obtain ⟨hξg, hξ0, hξ1⟩ := hξ
  obtain ⟨hηg, hη0, hη1⟩ := hη
  have h0 : ξ 0 = η 0 := by rw [hξ0, hη0]
  have hlow : (dist (ξ 0) (ξ 1) ^ 2 + dist (η 0) (η 1) ^ 2 - dist (ξ 1) (η 1) ^ 2) / 2
      ≤ upProd ξ η := by
    apply Filter.le_liminf_of_le (isBoundedUnder_Theta_le hξg hηg h0).isCoboundedUnder_ge
    exact eventually_dbl_mem.mono fun p hp =>
      Theta_ge_of_cat0 hK hξg hηg h0 (by rw [hξ0]; exact hx) (by rw [hξ1]; exact ha)
        (by rw [hη1]; exact hv) hp.1 hp.2
  rw [hξ0, hξ1, hη0, hη1] at hlow
  unfold Fsq
  linarith

/-- Under CAT(0), the backward split `A ≡ 0` satisfies (S) and (M) with `C = Λ = 0`, `ω ≡ 0`,
for every `r₀ > 0`. -/
theorem p_cat_split {K : Set X} (hK : CAT0On K) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    SplitComparison K (fun _ _ _ => 0) r₀ 0 0 (fun _ => 0) := by
  refine ⟨hr₀, le_rfl, le_rfl, zero_modulus.1, zero_modulus.2, ?_, ?_, ?_⟩
  · intro a x b v ha hx _ hv _ _ ξ ζ η hξ _ hη
    have h := p_cat hK ha hx hv hξ hη
    have hd : 0 ≤ dist x a ^ 2 := sq_nonneg _
    simp only [backPart, sub_self, zero_add, sub_zero, zero_mul, add_zero]
    linarith
  · intro x y v _ _ _ _
    simp
  · intro a x v _ _ _ _
    simp [Hterm]

/-! ### The forward split: semiconcavity and LAC -/

/-- **Proposition `p:sc`**: if LAC holds on `K` and `½ d²(·, v) - (κ/2) d²(x,y) t²` is concave
along the geodesics of `K` for observers in the geodesic cover (`GeomHyp κ K`), then
`F_v(b) - F_v(x) ≤ ⟨ξ,η⟩_up + d(x,v) Δ(ξ,ζ) + (κ/2) d²(x,b)`. -/
theorem p_sc {K : Set X} {κ : ℝ} (hG : GeomHyp κ K) {a x b v : X} (hx : x ∈ K) (hb : b ∈ K)
    (hv : v ∈ K) {ξ ζ η : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hη : IsGeodesicBetween η x v) :
    Fsq v b - Fsq v x ≤ upProd ξ η + dist x v * Real.sqrt (DeltaSq ξ ζ) + κ / 2 * dist x b ^ 2 := by
  obtain ⟨hζg, hζ0, hζ1⟩ := hζ
  have hη' : IsGeodesicBetween η (ζ 0) v := by rw [hζ0]; exact hη
  have h := hG.deriv_secant hζg (by rw [hζ0]; exact hx) (by rw [hζ1]; exact hb)
    (subset_geodCover K hv) hη' hξ.1 (by rw [hξ.2.1, hζ0]) le_rfl zero_le_one le_rfl
  rw [hζ0, hζ1, DeltaSq_comm] at h
  unfold Fsq
  norm_num at h
  linarith

/-- On a set of diameter at most `D`, the forward split `A_x(y,v) = F_v(y)` satisfies (S) and (M)
with `C = max D (κ/2)`, `Λ = D` and `ω ≡ 0`, for every `r₀ > 0`. -/
theorem p_sc_split {K : Set X} {κ D : ℝ} (hG : GeomHyp κ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hK : K.Nonempty) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    SplitComparison K (fun _ y v => Fsq v y) r₀ (max D (κ / 2)) D (fun _ => 0) := by
  obtain ⟨k, hk⟩ := hK
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hD k hk k hk)
  refine ⟨hr₀, le_max_of_le_left hD0, hD0, zero_modulus.1, zero_modulus.2, ?_, ?_, ?_⟩
  · intro a x b v ha hx hb hv _ _ ξ ζ η hξ hζ hη
    have h := p_sc hG hx hb hv hξ hζ hη
    have hΔ : 0 ≤ Real.sqrt (DeltaSq ξ ζ) := Real.sqrt_nonneg _
    have hxv : dist x v ≤ max D (κ / 2) := le_max_of_le_left (hD x hx v hv)
    have hk2 : κ / 2 ≤ max D (κ / 2) := le_max_right _ _
    have h1 : dist x v * Real.sqrt (DeltaSq ξ ζ) ≤ max D (κ / 2) * Real.sqrt (DeltaSq ξ ζ) :=
      mul_le_mul_of_nonneg_right hxv hΔ
    have h2 : κ / 2 * dist x b ^ 2 ≤ max D (κ / 2) * dist x b ^ 2 :=
      mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    have h3 : 0 ≤ max D (κ / 2) * dist x a ^ 2 :=
      mul_nonneg (le_max_of_le_left hD0) (sq_nonneg _)
    simp only [backPart, sub_self, add_zero]
    nlinarith
  · intro x y v hx hy hv _
    unfold Fsq
    have hxy := dist_nonneg (x := x) (y := y)
    have hyv : dist y v ≤ D := hD y hy v hv
    have hxv : dist x v ≤ D := hD x hx v hv
    have htri : |dist y v - dist x v| ≤ dist x y := by
      rw [dist_comm x y]; exact abs_dist_sub_le y x v
    have hsum : 0 ≤ dist y v + dist x v := by positivity
    have e : 1 / 2 * dist y v ^ 2 - 1 / 2 * dist x v ^ 2
        = 1 / 2 * ((dist y v - dist x v) * (dist y v + dist x v)) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_nonneg hsum]
    calc 1 / 2 * (|dist y v - dist x v| * (dist y v + dist x v))
        ≤ 1 / 2 * (dist x y * (D + D)) := by
          gcongr
      _ = D * dist x y := by ring
  · intro a x v _ _ _ _
    simp [Hterm]

end CurvatureSign
