module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKAngleIntegration
import Mathlib.Tactic

/-! codex. Passage from joint cone-path lifts to the finite HK angle inequality.
Square-integrability follows from the homogeneous endpoint marginals. The
fibre assumptions concern only ordinary geodesics in the physical cone. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Set Filter MeasureTheory HKMeasure
open scoped Topology

variable {X L : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace L]

/-- If physical comparison products converge at almost every label and their finite
Gram sums are nonnegative there, the lifted measure geodesics satisfy the Gram inequality. -/
theorem cosine_gram_nonneg_of_hk_lifts {m : ℕ} (β : FiniteMeasure L) {x : HKMeasure X}
    {γ : Fin m → ℝ → HKMeasure X} (hg : ∀ i, IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = x)
    (hL : ∀ i, 0 < dist (γ i 0) (γ i 1)) (z : Fin m → L → ℝ → PhysicalCone X)
    (hm : ∀ i t, Measurable (fun l ↦ z i l t))
    (hπ : ∀ i t, t ∈ Icc (0 : ℝ) 1 → homogeneousMarginal (β.toMeasure.map (fun l ↦ z i l t)) =
      (γ i t).toFiniteMeasure.toMeasure)
    (he : ∀ i, (∫ l, dist (z i l 0) (z i l 1) ^ 2 ∂β.toMeasure) = dist (γ i 0) (γ i 1) ^ 2)
    (hf : ∀ᵐ l ∂β.toMeasure, (∀ i, IsGeodesic (z i l)) ∧ ∀ i j, z i l 0 = z j l 0)
    (hlim : ∀ i j, ∀ᵐ l ∂β.toMeasure, Tendsto
      (fun p : ℝ × ℝ ↦ Theta (z i l) (z j l) p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (upProd (z i l) (z j l))))
    (hG : ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → ∀ᵐ l ∂β.toMeasure,
      0 ≤ ∑ i, ∑ j, c i * c j * upProd (z i l) (z j l))
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ∑ i, ∑ j, b i * b j * Real.cos (upAngle (γ i) (γ j)) := by
  let v (i : Fin m) (l : L) := dist (z i l 0) (z i l 1)
  have hsquare (i : Fin m) : Integrable (fun l ↦ v i l ^ 2) β.toMeasure :=
    integrable_sq_dist_of_admissible_pair β (hm i 0) (hm i 1)
      (admissiblePlan_map_pair_of_homogeneousMarginals β (hm i 0) (hm i 1)
        (hπ i 0 (left_mem_Icc.mpr zero_le_one)) (hπ i 1 (right_mem_Icc.mpr zero_le_one)))
  have vm (i : Fin m) : Measurable (v i) := by
    have h : Measurable fun l ↦ dist (z i l 0) (z i l 1) ^ 2 := by
      simpa only [PhysicalCone.dist_sq, Function.comp_def] using
        PhysicalCone.measurable_costSq.comp ((hm i 0).prodMk (hm i 1))
    simpa only [v, Function.comp_def, Real.sqrt_sq dist_nonneg] using Real.continuous_sqrt.measurable.comp h
  have hab (i j : Fin m) : Integrable (fun l ↦ v i l * v j l) β.toMeasure := by
    apply ((hsquare i).add (hsquare j)).mono' ((vm i).mul (vm j)).aestronglyMeasurable
    exact Eventually.of_forall fun l ↦ by
      change ‖v i l * v j l‖ ≤ v i l ^ 2 + v j l ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)]
      nlinarith only [sq_nonneg (v i l - v j l), sq_nonneg (v i l), sq_nonneg (v j l)]
  have hi (i j : Fin m) : Integrable (fun l ↦ upProd (z i l) (z j l)) β.toMeasure := by
    apply (hab i j).mono' (aestronglyMeasurable_of_tendsto_ae _ (fun p : ℝ × ℝ ↦
      (measurable_Theta_lift (hm i) (hm j) p.1 p.2).aestronglyMeasurable) (hlim i j))
    exact hf.mono fun l hl ↦ by
      simpa only [Real.norm_eq_abs] using abs_upProd_le (hl.1 i) (hl.1 j) (hl.2 i j)
  have hp (i j : Fin m) : (∫ l, upProd (z i l) (z j l) ∂β.toMeasure) ≤ upProd (γ i) (γ j) :=
    integral_tangent_le_upProd (hg i) (hg j) ((h₀ i).trans (h₀ j).symm)
      (hf.mono fun l hl ↦ ⟨hl.1 i, hl.1 j, hl.2 i j⟩) (hab i j)
      (Eventually.of_forall fun p ↦ (measurable_Theta_lift (hm i) (hm j) p.1 p.2).aestronglyMeasurable)
      (hlim i j) (eventually_dbl_mem.mono fun p ht ↦ integral_Theta_le_hk_Theta β (hg i) (hg j)
        (hf.mono fun _ hl ↦ hl.1 i) (hf.mono fun _ hl ↦ hl.1 j) (hm i) (hm j)
        (hπ i) (hπ j) (he i) (he j) ht.1 ht.2)
  let c : Fin m → ℝ := fun i ↦ b i / dist (γ i 0) (γ i 1)
  have hc (i : Fin m) : 0 ≤ c i := div_nonneg (hb i) (hL i).le
  have hiw (i j : Fin m) : Integrable (fun l ↦ (c i * c j) * upProd (z i l) (z j l)) β.toMeasure :=
    (hi i j).const_mul _
  rw [weighted_cosine_sum_eq_upProd_sum hg h₀ hL]
  calc
    0 ≤ ∫ l, ∑ i, ∑ j, c i * c j * upProd (z i l) (z j l) ∂β.toMeasure :=
      integral_nonneg_of_ae (hG c hc)
    _ = ∑ i, ∑ j, c i * c j * (∫ l, upProd (z i l) (z j l) ∂β.toMeasure) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiw i j]
      simp only [integral_finsetSum _ fun j _ ↦ hiw _ j, integral_const_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hp i j) (mul_nonneg (hc i) (hc j))

end EVIPaper.Sec5
