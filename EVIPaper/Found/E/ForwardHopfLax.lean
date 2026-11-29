module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCone
public import EVIPaper.Found.G.HopfLaxKernel
public import EVIPaper.Found.G.HopfLaxTime
public import Mathlib.Data.EReal.Inv
import Mathlib.Tactic

/-!
# The generalized Hopf–Lax formula on the physical cone

codex, 2026-11-21. Minimizing first along a ray gives the cutoff formula on the base.
The physical cone and its half-angle cost give exactly the same value. The infimum on the
cone also gives time monotonicity and the left limit at critical time.
-/

@[expose] public section

namespace EVIPaper

open Filter Set PhysicalCone
open scoped NNReal Topology

private theorem iInf_mul_real_nonneg {ι : Type*} [Nonempty ι] (v : ι → EReal)
    {d : ℝ} (hd : 0 ≤ d) : (⨅ i, v i * (d : EReal)) = (⨅ i, v i) * (d : EReal) := by
  obtain rfl | hp := hd.eq_or_lt
  · simp
  have he : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hp
  apply le_antisymm
  · rw [mul_comm (⨅ i, v i) (d : EReal), ← EReal.div_le_iff_le_mul he (EReal.coe_ne_top _)]
    apply le_iInf
    intro i
    apply (EReal.div_le_iff_le_mul he (EReal.coe_ne_top _)).mpr
    simpa only [mul_comm (d : EReal) (v i)] using
      (iInf_le (fun j ↦ v j * (d : EReal)) i)
  · exact le_iInf fun i ↦ mul_le_mul_of_nonneg_right (iInf_le v i) he.le

variable {X : Type*} [PseudoMetricSpace X]

/-- At unit radius the full physical cone action equals the explicit base operator for every
extended initial potential at every positive time. -/
theorem forwardHopfLax_eq_quadraticActionInf {t : ℝ} (ht : 0 < t) (u : X → EReal) (x : X) :
    forwardHopfLax t u x =
      quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, 1))) t := by
  rw [forwardHopfLax_of_pos ht]
  unfold quadraticActionInf
  rw [iInf_conePotentialLift_costSq_eq_iInf_ray]
  apply iInf_congr
  intro y
  rw [show ((1 : ℝ≥0) : ℝ) = 1 from rfl, iInf_hopfLaxRay_one_eq_kernel ht,
    max_coneCos_zero_eq_hopfLaxCos dist_nonneg]

/-- The full physical cone Hopf–Lax action of the lifted potential is two-homogeneous (4.9). -/
theorem forwardHopfLax_mul_sq_eq_coneAction {t : ℝ} (ht : 0 < t) (u : X → EReal)
    (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y) (x : X) (r : ℝ≥0) :
    forwardHopfLax t u x * (((r : ℝ) ^ 2 : ℝ) : EReal) =
      quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t := by
  let : Nonempty X := ⟨x⟩
  rw [forwardHopfLax_of_pos ht]
  unfold quadraticActionInf
  rw [iInf_conePotentialLift_costSq_eq_iInf_ray, ← iInf_mul_real_nonneg _ (sq_nonneg (r : ℝ))]
  apply iInf_congr
  intro y
  have h := (iInf_hopfLaxRay_eq_kernel_mul_sq (r := (r : ℝ)) ht r.coe_nonneg
    (Real.cos (min (dist x y) Real.pi)) (u y) (hu y)).symm
  simpa only [max_coneCos_zero_eq_hopfLaxCos (d := dist x y) dist_nonneg] using h

/-- The half-angle cone action yields exactly the same value, including at the apex. -/
theorem forwardHopfLax_mul_sq_eq_halfConeAction {t : ℝ} (ht : 0 < t) (u : X → EReal)
    (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y) (x : X) (r : ℝ≥0) :
    forwardHopfLax t u x * (((r : ℝ) ^ 2 : ℝ) : EReal) =
      quadraticActionInf (conePotentialLift u) (halfCostSq (ConeCoordinates.project (x, r))) t := by
  let : Nonempty X := ⟨x⟩
  rw [forwardHopfLax_of_pos ht]
  unfold quadraticActionInf
  rw [iInf_conePotentialLift_halfCostSq_eq_iInf_ray, ← iInf_mul_real_nonneg _ (sq_nonneg (r : ℝ))]
  apply iInf_congr
  intro y
  have h := (iInf_hopfLaxRay_eq_kernel_mul_sq (r := (r : ℝ)) ht r.coe_nonneg (hopfLaxCos (dist x y)) (u y) (hu y)).symm
  rw [max_eq_left (hopfLaxCos_nonneg (d := dist x y) dist_nonneg)] at h
  simpa only [hopfLaxCos] using h

theorem forwardHopfLax_antitoneOn (u : X → EReal) (x : X) :
    AntitoneOn (fun t ↦ forwardHopfLax t u x) (Ioi 0) := by
  intro s hs t ht hst
  change forwardHopfLax t u x ≤ forwardHopfLax s u x
  rw [forwardHopfLax_eq_quadraticActionInf ht, forwardHopfLax_eq_quadraticActionInf hs]
  exact quadraticActionInf_antitoneOn _ _ (costSq_nonneg _) hs ht hst

/-- The actual value is the left limit at each positive time (4.5), also at a critical time. -/
theorem forwardHopfLax_tendsto_left (u : X → EReal) (x : X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s ↦ forwardHopfLax s u x) (𝓝[<] t) (𝓝 (forwardHopfLax t u x)) := by
  rw [forwardHopfLax_eq_quadraticActionInf ht]
  apply (quadraticActionInf_tendsto_left _ _ (costSq_nonneg _) ht).congr'
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  filter_upwards [hpos] with s hs
  exact (forwardHopfLax_eq_quadraticActionInf hs u x).symm

end EVIPaper
