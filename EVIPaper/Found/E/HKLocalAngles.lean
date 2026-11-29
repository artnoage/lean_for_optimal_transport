module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.CommonSourceGeodesics
public import EVIPaper.Found.E.HKAngleGram
public import EVIPaper.Found.E.Subdomain
public import EVIPaper.Found.G.ConeTangentChord
public import EVIPaper.Found.G.SingleActiveAngles
import Mathlib.Tactic

/-! codex. The finite Gram local angle condition for the HK metric over a
finite-dimensional real inner product space and its closed subdomains. -/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 PhysicalCone MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every finite measure on Euclidean space satisfies the finite Gram condition.
A common conditional law on the positive-source labels couples all paths even at
atoms. A separate creation label permits exactly one active path at the apex. -/
theorem gramLAC_hk (μ : HKMeasure E) (m : ℕ) : GramLAC m μ := by
  intro γ hg h₀ hL b hb
  obtain ⟨β, z, hm, hπ, he, hf⟩ := LogEntropyTransport.exists_complete_characteristic_lifts μ γ hg h₀
  apply cosine_gram_nonneg_of_hk_lifts β hg h₀ hL z hm hπ he
  · filter_upwards [hf] with l hl
    refine ⟨hl.1, ?_⟩
    rcases hl.2 with ⟨x, hx⟩ | ⟨_, hx, _⟩ <;> exact fun i j ↦ (hx i).trans (hx j).symm
  · intro i j
    filter_upwards [hf] with l hl
    rcases hl.2 with ⟨x, hx⟩ | ⟨k, hx, hk⟩
    · exact (tangent_gram_of_radius_pos (unitLift x) (by simp) hl.1 hx).1 i j
    · exact (single_active_angle_products (fun i ↦ z i l) hl.1
        (fun i j ↦ (hx i).trans (hx j).symm) k (fun i hi ↦ by rw [hk i hi 0, hk i hi 1, dist_self]) i j).1
  · intro c hc
    filter_upwards [hf] with l hl
    rcases hl.2 with ⟨x, hx⟩ | ⟨k, hx, hk⟩
    · exact (tangent_gram_of_radius_pos (unitLift x) (by simp) hl.1 hx).2 c
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hc i) (hc j)) (single_active_angle_products (fun i ↦ z i l) hl.1
          (fun i j ↦ (hx i).trans (hx j).symm) k (fun i hi ↦ by rw [hk i hi 0, hk i hi 1, dist_self]) i j).2
  · exact fun i ↦ (hb i).le

/-- The intrinsic HK space on a measurable complete subdomain inherits the Gram
inequality by zero extension. This includes every closed, possibly nonconvex, subset. -/
theorem gramLAC_hk_subdomain {S : Set E} [CompleteSpace S] (hS : MeasurableSet S)
    (μ : HKMeasure S) (m : ℕ) : GramLAC m μ := by
  have hiso : Isometry (HKMeasure.extend (s := S)) :=
    Isometry.of_dist_eq fun ν η ↦ hkDistance_extend hS ν η
  exact GramLAC.of_isometry hiso (gramLAC_hk μ.extend m)

/-- The three upper angles of arbitrary nonconstant intrinsic HK geodesics from
a finite measure sum to at most two pi. -/
theorem lac_hk_subdomain {S : Set E} [CompleteSpace S] (hS : MeasurableSet S)
    (μ : HKMeasure S) : LAC μ :=
  (gramLAC_hk_subdomain hS μ 3).lac

end EVIPaper.Sec5
