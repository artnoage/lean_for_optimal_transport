module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxOptimality
public import EVIPaper.Found.G.LogCosContact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The minimizer of one Hopf–Lax step at a differentiability point

codex, 2026-11-21. Below the cap, every minimizing kernel has finite regular
source data and positive cutoff cosine. Its product identity gives a finite
logarithmic-cosine contact and determines the target in LMS23 (4.43).
-/

@[expose] public section

namespace EVIPaper

open Filter InnerProductSpace Real Set
open scoped Topology

/-- A finite output strictly below the cap forces each minimizing source into the
positive-denominator branch and the open interaction ball. -/
theorem forwardHopfLaxArgmin_regular_of_slack {X : Type*} [PseudoMetricSpace X]
    {σ : ℝ} (hσ : 0 < σ) {u : X → EReal} {x y : X} {b : ℝ}
    (hw : forwardHopfLax σ u x = (b : EReal)) (hA : 0 < 1 - 2 * σ * b)
    (hy : y ∈ forwardHopfLaxArgmin σ u x) :
    ∃ a : ℝ, u y = (a : EReal) ∧ 0 < 1 + 2 * σ * a ∧ dist x y < π / 2 ∧
      (1 - 2 * σ * b) * (1 + 2 * σ * a) = hopfLaxCos (dist x y) ^ 2 := by
  let k := hopfLaxCos (dist x y)
  have hk : hopfLaxKernel σ k (u y) = (b : EReal) :=
    ((mem_forwardHopfLaxArgmin_of_pos hσ).mp hy).trans hw
  have hcap : b < 1 / (2 * σ) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have htop : u y ≠ ⊤ := by
    intro h
    rw [h, hopfLaxKernel_top, EReal.coe_eq_coe_iff] at hk
    exact hcap.ne' hk
  have hbot : u y ≠ ⊥ := by
    intro h
    rw [h, hopfLaxKernel_bot] at hk
    exact EReal.coe_ne_bot _ hk.symm
  let a := (u y).toReal
  have ha : u y = (a : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [ha] at hk
  have hd : 0 < 1 + 2 * σ * a := by
    by_contra! h
    rcases h.lt_or_eq with hn | hz
    · rw [hopfLaxKernel_negative hn] at hk
      exact EReal.coe_ne_bot _ hk.symm
    · by_cases hzero : k = 0
      · rw [hzero, hopfLaxKernel_critical_zero hz, EReal.coe_eq_coe_iff] at hk
        exact hcap.ne' hk
      · have hpos : 0 < k := lt_of_le_of_ne (hopfLaxCos_nonneg dist_nonneg) (Ne.symm hzero)
        rw [hopfLaxKernel_critical_pos hz hpos] at hk
        exact EReal.coe_ne_bot _ hk.symm
  have he := (hopfLaxKernel_coe_eq_iff hσ hd b k).mp hk
  refine ⟨a, ha, hd, ?_, he⟩
  by_contra! hfar
  have hzero : k = 0 := hopfLaxCos_of_far hfar
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at he
  exact (mul_pos hA hd).ne' he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem hasDerivAt_slackLog {σ b : ℝ} (hA : 0 < 1 - 2 * σ * b) :
    HasDerivAt (fun r : ℝ ↦ log (1 - 2 * σ * r) / 2) (-σ / (1 - 2 * σ * b)) b := by
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - 2 * σ * r) (-(2 * σ)) b := by
    simpa [Pi.sub_def] using (((hasDerivAt_id b).const_mul (2 * σ)).const_sub 1)
  convert (hd.log hA.ne').div_const 2 using 1
  ring

/-- Every minimizer is determined by the gradient of the real-valued output when its
cap slack is positive. The sign corresponds to moving from the output to its source. -/
theorem forwardHopfLax_target_of_hasGradientAt {σ : ℝ} (hσ : 0 < σ)
    {u : E → EReal} {w : E → ℝ} (hw : ∀ z, forwardHopfLax σ u z = (w z : EReal))
    {x y p : E} (hp : HasGradientAt w p x) (hA : 0 < 1 - 2 * σ * w x)
    (hy : y ∈ forwardHopfLaxArgmin σ u x) :
    y = x + radialArctan ((-σ / (1 - 2 * σ * w x)) • p) := by
  obtain ⟨a, ha, hd, hs, he⟩ := forwardHopfLaxArgmin_regular_of_slack hσ (hw x) hA hy
  have hdist (z : E) : dist z y = ‖y - z‖ := by rw [dist_comm, dist_eq_norm]
  rw [hdist] at hs
  have cutoff (z : E) (hz : ‖y - z‖ < π / 2) :
      hopfLaxCos (dist z y) = cos ‖y - z‖ := by rw [hopfLaxCos, hdist, min_eq_left hz.le]
  have cos_pos (z : E) (hz : ‖y - z‖ < π / 2) : 0 < cos ‖y - z‖ :=
    cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (y - z), pi_pos], hz⟩
  let ψ (z : E) := ((log (1 - 2 * σ * w z) / 2 : ℝ) : EReal)
  have hψ : HasGradientAt (fun z ↦ (ψ z).toReal) ((-σ / (1 - 2 * σ * w x)) • p) x := by
    simp only [ψ, EReal.toReal_coe, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasDerivAt_slackLog hA).comp_hasFDerivAt x hp.hasFDerivAt
  have hbelow (z : E) (hz : ‖y - z‖ < π / 2) :
      ((-log (1 + 2 * σ * a) / 2 : ℝ) : EReal) ≤ ψ z + (shortLogCosCost 1 (y - z) : EReal) := by
    have hprod := (forwardHopfLax_product_of_coe hσ (hw z) ha hd).1
    rw [cutoff z hz] at hprod
    have hpos : 0 < 1 - 2 * σ * w z :=
      (mul_pos_iff_of_pos_right hd).mp ((sq_pos_of_pos (cos_pos z hz)).trans_le hprod)
    have hlog := log_le_log (sq_pos_of_pos (cos_pos z hz)) hprod
    rw [log_pow, log_mul hpos.ne' hd.ne'] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    dsimp only [ψ]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [shortLogCosCost, div_one]
    linarith only [hlog]
  have htouch : ψ x + (shortLogCosCost 1 (y - x) : EReal) =
      ((-log (1 + 2 * σ * a) / 2 : ℝ) : EReal) := by
    rw [cutoff x hs] at he
    have hlog := congrArg log he
    rw [log_mul hA.ne' hd.ne', log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    dsimp only [ψ]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp only [shortLogCosCost, div_one]
    linarith only [hlog]
  have hfin : ∀ᶠ z in 𝓝 x, ψ z ≠ ⊤ ∧ ψ z ≠ ⊥ :=
    .of_forall fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  simpa only [one_smul] using
    (gradient_and_eq_add_radialArctan_of_contact zero_lt_one hs hfin hψ hbelow htouch).2

/-- Identification for the actual real representative under a regular uniform lower bound
on the extended source potential. -/
theorem eq_add_radialArctan_of_mem_forwardHopfLaxArgmin {σ a : ℝ} (hσ : 0 < σ)
    (hden : 0 < 1 + 2 * σ * a) {u : E → EReal} (hu : ∀ y, (a : EReal) ≤ u y) {x y p : E}
    (hp : HasGradientAt (fun z ↦ (forwardHopfLax σ u z).toReal) p x)
    (hA : 0 < 1 - 2 * σ * (forwardHopfLax σ u x).toReal)
    (hy : y ∈ forwardHopfLaxArgmin σ u x) :
    y = x + radialArctan ((-σ / (1 - 2 * σ * (forwardHopfLax σ u x).toReal)) • p) := by
  apply forwardHopfLax_target_of_hasGradientAt hσ _ hp hA hy
  intro z
  have hl := (forwardHopfLax_sharp_bounds hσ u hu (fun _ ↦ le_top) z).1
  rw [hopfLaxKernel_one_regular hσ hden] at hl
  exact (EReal.coe_toReal ((forwardHopfLax_le_cap hσ u z).trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hl).ne').symm

end EVIPaper
