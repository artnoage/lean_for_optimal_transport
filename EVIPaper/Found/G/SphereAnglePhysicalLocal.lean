module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.SphereAngleGram
import Mathlib.Tactic

/-! codex. Gram inequalities are local in the ordinary base metric. A positive
closed ball suffices, with no diameter bound on the ambient space. Curves are
extended outside their unit parameter interval only to meet the total-function
API; the joint positive-filter angles are unchanged. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Sec2 Sec5 Set Metric Filter
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- Agreement on the whole unit interval preserves the exact joint-filter angle. -/
theorem upAngle_congrOn_unit {γ η γ' η' : ℝ → X}
    (hγ : EqOn γ γ' (Icc 0 1)) (hη : EqOn η η' (Icc 0 1)) :
    upAngle γ η = upAngle γ' η' := by
  have hu : upProd γ η = upProd γ' η' := by
    apply Filter.liminf_congr
    filter_upwards [eventually_dbl_mem] with p hp
    simp only [Theta, hγ zero_mem_unit, hη zero_mem_unit,
      hγ ⟨hp.1.1.le, hp.1.2⟩, hη ⟨hp.2.1.le, hp.2.2⟩]
  simp only [upAngle, hu, hγ zero_mem_unit, hγ one_mem_unit,
    hη zero_mem_unit, hη one_mem_unit]

/-- Positive-weight Gram m-LAC at the center of any positive-radius closed ball
implies Gram m-LAC in the ambient space, even if its diameter is unbounded. -/
theorem gramLAC_of_closedBall {m : ℕ} {x : X} {r : ℝ} (hr : 0 < r)
    (hGram : GramLAC m (⟨x, mem_closedBall_self hr.le⟩ : closedBall x r)) :
    GramLAC m x := by
  classical
  intro γ hγ h0 hL b hb
  let L : ℝ := ∑ i, dist (γ i 0) (γ i 1)
  have hL0 : 0 ≤ L := Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
  have hden : 0 < 1 + r + L := by positivity
  let ε : ℝ := r / (1 + r + L)
  have hε : 0 < ε := div_pos hr hden
  have hε₁ : ε ≤ 1 := (div_le_one hden).mpr (by linarith only [hL0])
  have hshort (i : Fin m) : ε * dist (γ i 0) (γ i 1) ≤ r := by
    have hi : dist (γ i 0) (γ i 1) ≤ L :=
      Finset.single_le_sum (f := fun k : Fin m ↦ dist (γ k 0) (γ k 1))
        (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi, hr]) hr.le
  have hmem (i : Fin m) (t : ℝ) (ht : t ∈ Icc 0 1) :
      γ i (ε * t) ∈ closedBall x r := by
    have het : ε * t ≤ ε := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hε.le
    have htε : ε * t ∈ Icc 0 1 :=
      ⟨mul_nonneg hε.le ht.1, het.trans hε₁⟩
    have hd := (hγ i).dist_zero_left htε
    apply mem_closedBall.mpr
    rw [dist_comm, ← h0 i, hd]
    exact (mul_le_mul_of_nonneg_right het dist_nonneg).trans (hshort i)
  let σ : Fin m → ℝ → closedBall x r := fun i t ↦
    if ht : t ∈ Icc 0 1 then ⟨γ i (ε * t), hmem i t ht⟩
    else ⟨x, mem_closedBall_self hr.le⟩
  have hcoe (i : Fin m) {t : ℝ} (ht : t ∈ Icc 0 1) :
      (σ i t : X) = γ i (ε * t) := by simp only [σ, dite_eq_left ht]
  have hσ (i : Fin m) : IsGeodesic (σ i) := by
    constructor
    intro s hs t ht
    simpa only [Subtype.dist_eq, hcoe i hs, hcoe i ht,
      hcoe i zero_mem_unit, hcoe i one_mem_unit] using
      (isGeodesic_shorten (hγ i) ⟨hε.le, hε₁⟩).dist_eq s hs t ht
  have hσ0 (i : Fin m) : σ i 0 = ⟨x, mem_closedBall_self hr.le⟩ := by
    apply Subtype.ext
    simpa only [hcoe i zero_mem_unit, mul_zero] using h0 i
  have hσL (i : Fin m) : 0 < dist (σ i 0) (σ i 1) := by
    simp only [Subtype.dist_eq, hcoe i zero_mem_unit, hcoe i one_mem_unit,
      mul_zero, mul_one]
    rw [(hγ i).dist_zero_left ⟨hε.le, hε₁⟩]
    exact mul_pos hε (hL i)
  have hcomp (i j : Fin m) :
      Real.cos (upAngle (σ i) (σ j)) ≤ Real.cos (upAngle (γ i) (γ j)) := by
    have he : upAngle (σ i) (σ j) =
        upAngle (fun t ↦ γ i (ε * t)) (fun t ↦ γ j (ε * t)) := by
      calc
        _ = upAngle (Subtype.val ∘ σ i) (Subtype.val ∘ σ j) :=
          (upAngle_comp_isometry isometry_subtype_coe (σ i) (σ j)).symm
        _ = _ := upAngle_congrOn_unit (fun _ ht ↦ hcoe i ht) (fun _ ht ↦ hcoe j ht)
    rw [he]
    exact cos_upAngle_shorten_le (hγ i) (hγ j) ((h0 i).trans (h0 j).symm)
      (hL i) (hL j) hε hε₁
  have hnon := hGram σ hσ hσ0 hσL b hb
  apply hnon.trans
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hcomp i j) (mul_nonneg (hb i).le (hb j).le)

end EVIPaper.SphereAngle
