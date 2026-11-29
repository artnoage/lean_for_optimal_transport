module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.GramAngles
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! codex. Integration of tangent comparisons for the HK local angle proof.
Two independent times enter the dominated convergence theorem. Integrating
the squared norm of one finite linear combination gives positivity for every
finite family on a common label space. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Filter Set Real MeasureTheory
open scoped Topology InnerProductSpace

variable {X Z L H : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
  [MeasurableSpace L] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fibre geodesic speeds give the integrable dominating function. A common-label
lower bound for the comparison product survives the full two-variable lower limit. -/
theorem integral_tangent_le_upProd {μ : Measure L} {γ η : ℝ → X}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h₀ : γ 0 = η 0)
    {z w : L → ℝ → Z} {q : L → ℝ}
    (hpath : ∀ᵐ l ∂μ, IsGeodesic (z l) ∧ IsGeodesic (w l) ∧ z l 0 = w l 0)
    (hbound : Integrable (fun l ↦ dist (z l 0) (z l 1) * dist (w l 0) (w l 1)) μ)
    (hmeas : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun l ↦ Theta (z l) (w l) p.1 p.2) μ)
    (htan : ∀ᵐ l ∂μ, Tendsto (fun p : ℝ × ℝ ↦ Theta (z l) (w l) p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (q l)))
    (hcomp : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (∫ l, Theta (z l) (w l) p.1 p.2 ∂μ) ≤ Theta γ η p.1 p.2) :
    (∫ l, q l ∂μ) ≤ upProd γ η := by
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun l ↦ dist (z l 0) (z l 1) * dist (w l 0) (w l 1)) hmeas
    (eventually_dbl_mem.mono fun p hp ↦ hpath.mono fun l hl ↦ by
      simpa only [Real.norm_eq_abs] using abs_Theta_le hl.1 hl.2.1 hl.2.2 hp.1 hp.2)
    hbound htan
  apply le_of_forall_lt
  intro r hr
  obtain ⟨u, hru, hu⟩ := exists_between hr
  apply lt_of_lt_of_le hru
  apply le_liminf_of_le (isBoundedUnder_Theta_le hγ hη h₀).isCoboundedUnder_ge
  filter_upwards [hlim.eventually (Ioi_mem_nhds hu), hcomp] with p hl hu
  exact le_trans (le_of_lt hl) hu

/-- For arbitrary real coefficients, the double sum of integrated inner products
equals the integral of the squared norm of the linear combination. -/
theorem integral_gram_eq_integral_norm_sq {m : ℕ} {μ : Measure L} (V : Fin m → L → H)
    (hV : ∀ i j, Integrable (fun l ↦ ⟪V i l, V j l⟫_ℝ) μ) (c : Fin m → ℝ) :
    ∑ i, ∑ j, c i * c j * (∫ l, ⟪V i l, V j l⟫_ℝ ∂μ) =
      ∫ l, ‖∑ i, c i • V i l‖ ^ 2 ∂μ := by
  have hi (i j : Fin m) : Integrable (fun l ↦ (c i * c j) * ⟪V i l, V j l⟫_ℝ) μ :=
    (hV i j).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ l, (c i * c j) * ⟪V i l, V j l⟫_ℝ ∂μ := by
      simp only [integral_const_mul]
    _ = ∫ l, ∑ i, ∑ j, (c i * c j) * ⟪V i l, V j l⟫_ℝ ∂μ := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
      simp only [integral_finsetSum _ fun j _ ↦ hi _ j]
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro l
      dsimp only
      rw [← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm (V i l) (V j l)]

/-- An integrated tangent inner product below every entry of the upper-product
matrix suffices for the positive-weight Gram inequality at any common source. -/
theorem cosine_gram_nonneg_of_integral_inner_le {m : ℕ} {μ : Measure L} {x : X}
    {γ : Fin m → ℝ → X} (hg : ∀ i, IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = x)
    (hL : ∀ i, 0 < dist (γ i 0) (γ i 1)) (V : Fin m → L → H)
    (hV : ∀ i j, Integrable (fun l ↦ ⟪V i l, V j l⟫_ℝ) μ)
    (hcomp : ∀ i j, (∫ l, ⟪V i l, V j l⟫_ℝ ∂μ) ≤ upProd (γ i) (γ j))
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ∑ i, ∑ j, b i * b j * cos (upAngle (γ i) (γ j)) := by
  rw [weighted_cosine_sum_eq_upProd_sum hg h₀ hL]
  let c : Fin m → ℝ := fun i ↦ b i / dist (γ i 0) (γ i 1)
  have hc (i : Fin m) : 0 ≤ c i := div_nonneg (hb i) (hL i).le
  calc
    0 ≤ ∫ l, ‖∑ i, c i • V i l‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ i, ∑ j, c i * c j * (∫ l, ⟪V i l, V j l⟫_ℝ ∂μ) :=
      (integral_gram_eq_integral_norm_sq V hV c).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hcomp i j) (mul_nonneg (hc i) (hc j))

end EVIPaper.Sec5
