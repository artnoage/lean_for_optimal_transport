module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.GramAngleScalar
public import EVIPaper.Found.G.Geometry
import Mathlib.Tactic

/-! codex. The positive-weight Gram condition and its three-angle consequence. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Real Set Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The positive-weight Gram local angle condition for every family of `m` nonconstant
geodesics starting at `x`, using the Section 5 upper angle. -/
def GramLAC (m : ℕ) (x : X) : Prop :=
  ∀ γ : Fin m → ℝ → X, (∀ i, IsGeodesic (γ i)) → (∀ i, γ i 0 = x) →
    (∀ i, 0 < dist (γ i 0) (γ i 1)) → ∀ b : Fin m → ℝ, (∀ i, 0 < b i) →
      0 ≤ ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j))

/-- A geodesic's self-comparison is its squared speed on a whole positive rectangle. -/
theorem Theta_self_eventuallyEq {γ : ℝ → X} (hγ : IsGeodesic γ) :
    (fun p : ℝ × ℝ ↦ Theta γ γ p.1 p.2) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      fun _ ↦ dist (γ 0) (γ 1) ^ 2 := by
    apply eventually_dbl_mem.mono
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    change Theta γ γ s t = _
    rw [Theta, hγ.dist_zero_left hs', hγ.dist_zero_left ht', hγ.dist_sq hs' ht',
      div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs.1.ne') ht.1.ne')]
    ring
/-- A geodesic has upper product with itself equal to its squared speed. -/
theorem upProd_self_eq_sq {γ : ℝ → X} (hγ : IsGeodesic γ) :
    upProd γ γ = dist (γ 0) (γ 1) ^ 2 := by
  exact (tendsto_const_nhds.congr' (Theta_self_eventuallyEq hγ).symm).liminf_eq

/-- The upper angle of a nonconstant geodesic with itself is zero. -/
theorem upAngle_self_eq_zero {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hL : 0 < dist (γ 0) (γ 1)) : upAngle γ γ = 0 := by
  rw [upAngle, upProd_self_eq_sq hγ, pow_two, div_self (mul_ne_zero hL.ne' hL.ne'), arccos_one]

/-- Dividing each weight by its own positive speed converts the cosine Gram sum
to the upper-product sum, for arbitrarily many geodesics. -/
theorem weighted_cosine_sum_eq_upProd_sum {m : ℕ} {x : X} {γ : Fin m → ℝ → X}
    (hg : ∀ i, IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = x) (hL : ∀ i, 0 < dist (γ i 0) (γ i 1))
    (b : Fin m → ℝ) :
    ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j)) =
      ∑ i, ∑ j, (b i / dist (γ i 0) (γ i 1)) * (b j / dist (γ j 0) (γ j 1)) *
        upProd (γ i) (γ j) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [upProd_eq_cos_upAngle (hg i) (hg j) ((h₀ i).trans (h₀ j).symm) (hL i) (hL j)]
  field_simp [(hL i).ne', (hL j).ne']

/-- An isometric embedding preserves the full two-time upper product. -/
theorem upProd_comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (γ η : ℝ → X) : upProd (f ∘ γ) (f ∘ η) = upProd γ η := by
  simp only [upProd, Theta, Function.comp_apply, hf.dist_eq]

/-- Isometric embeddings preserve upper angles, including pairs of stationary paths. -/
theorem upAngle_comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (γ η : ℝ → X) : upAngle (f ∘ γ) (f ∘ η) = upAngle γ η := by
  simp only [upAngle, upProd_comp_isometry hf, Function.comp_apply, hf.dist_eq]

/-- Pull back the finite Gram condition at an ambient point along an isometry. -/
theorem GramLAC.of_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) {m : ℕ} {x : X} (h : GramLAC m (f x)) : GramLAC m x := by
  intro γ hg h₀ hL b hb
  have hfg (i : Fin m) : IsGeodesic (f ∘ γ i) := by
    constructor
    intro s hs t ht
    simpa only [Function.comp_apply, hf.dist_eq] using (hg i).dist_eq s hs t ht
  have hG := h (fun i ↦ f ∘ γ i) hfg (fun i ↦ congrArg f (h₀ i))
    (fun i ↦ by simpa only [Function.comp_apply, hf.dist_eq] using hL i) b hb
  simpa only [upAngle_comp_isometry hf] using hG

/-- The positive-weight three-geodesic Gram inequality implies the exact angle-sum
condition of Section 5. -/
theorem GramLAC.lac {x : X} (h : GramLAC 3 x) : LAC x := by
  intro γ η ζ hγ hη hζ eγ eη eζ lγ lη lζ
  apply EVIPaper.GramAngleScalar.sum_le_two_pi_of_positive_gram (upAngle_mem γ η)
    (upAngle_mem η ζ) (upAngle_mem γ ζ)
  intro a b c ha hb hc
  let curves : Fin 3 → ℝ → X := ![γ, η, ζ]
  let weights : Fin 3 → ℝ := ![a, b, c]
  have hG := h curves (fun i ↦ by fin_cases i <;> first | exact hγ | exact hη | exact hζ)
    (fun i ↦ by fin_cases i <;> first | exact eγ | exact eη | exact eζ)
    (fun i ↦ by fin_cases i <;> first | exact lγ | exact lη | exact lζ)
    weights (fun i ↦ by fin_cases i <;> first | exact ha | exact hb | exact hc)
  simp [curves, weights, Fin.sum_univ_succ, upAngle_self_eq_zero hγ lγ,
    upAngle_self_eq_zero hη lη, upAngle_self_eq_zero hζ lζ,
    upAngle_comm η γ, upAngle_comm ζ γ, upAngle_comm ζ η] at hG
  linarith only [hG]

end EVIPaper.Sec5
