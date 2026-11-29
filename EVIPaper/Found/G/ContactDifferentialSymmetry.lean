module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.CyclicLinearSymmetry
public import EVIPaper.Found.M.ContactDensity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! codex. Finite supporting inequalities pass to the relative derivative after rescaling
all the vertices of a closed polygon at the same scales. -/

@[expose] public section

namespace EVIPaper

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem scaled_support_cycle_le_zero {S : Set E} {f : E → ℝ} {g : E → E} (x : E)
    (hsupport : ∀ z ∈ S, ∀ y ∈ S, ⟪g z, y - z⟫_ℝ ≤ f y - f z)
    (n : ℕ) (w : ℕ → E) (hclosed : w n = w 0) (hmem : ∀ i, w i ∈ S) (c : ℝ) :
    ∑ i ∈ Finset.range n, ⟪c • (g (w i) - g x),
        c • (w (i + 1) - x) - c • (w i - x)⟫_ℝ ≤ 0 := by
  let F (i : ℕ) := f (w i) - ⟪g x, w i⟫_ℝ
  calc
    _ ≤ ∑ i ∈ Finset.range n, c ^ 2 * (F (i + 1) - F i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub, show (w (i + 1) - x) - (w i - x) = w (i + 1) - w i by abel,
        real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      rw [inner_sub_left, inner_sub_right (g x)]
      dsimp only [F]
      linarith only [hsupport (w i) (hmem i) (w (i + 1)) (hmem (i + 1))]
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_range_sub F]; simp [F, hclosed]

/-- A relatively differentiable field supporting one scalar function has a cyclically
monotone derivative when each closed polygon can be approximated at common scales. -/
theorem cyclicallyMonotoneLinear_of_support_of_common_scales {S : Set E} {g : E → E} {f : E → ℝ}
    {A : E →L[ℝ] E} {x : E} (hder : HasFDerivWithinAt g A S x)
    (hsupport : ∀ z ∈ S, ∀ y ∈ S, ⟪g z, y - z⟫_ℝ ≤ f y - f z)
    (happrox : ∀ p : ℕ → E, ∃ (c : ℕ → ℝ) (z : ℕ → ℕ → E), (∀ k i, z k i ∈ S) ∧
      (∀ i, Tendsto (fun k ↦ z k i) atTop (𝓝 x)) ∧
      (∀ i, Tendsto (fun k ↦ c k • (z k i - x)) atTop (𝓝 (p i)))) :
    CyclicallyMonotoneLinear A := by
  intro n p hp
  obtain ⟨c, z, hmem, hlim, hscaled⟩ := happrox p
  let idx (i : ℕ) := if i = n then 0 else i
  have hid : idx n = idx 0 := by by_cases h : n = 0 <;> simp [idx, h]
  have hpidx (i : ℕ) : p (idx i) = p i := by
    by_cases h : i = n <;> simp [idx, h, hp]
  let w (k i : ℕ) := z k (idx i)
  have hdir (i : ℕ) : Tendsto (fun k ↦ c k • (w k i - x)) atTop (𝓝 (p i)) := by
    simpa only [w, hpidx] using hscaled (idx i)
  have hfield (i : ℕ) :
      Tendsto (fun k ↦ c k • (g (w k i) - g x)) atTop (𝓝 (A (p i))) := by
    have hzero : Tendsto (fun k ↦ w k i - x) atTop (𝓝 (0 : E)) := by
      simpa only [sub_self] using (hlim (idx i)).sub_const x
    have heq (k : ℕ) : x + (w k i - x) = w k i := by abel
    have hS : ∀ᶠ k in atTop, x + (w k i - x) ∈ S := by
      apply Eventually.of_forall
      intro k
      rw [heq]
      exact hmem k (idx i)
    simpa only [heq] using hder.lim hzero hS (hdir i)
  apply le_of_tendsto' (tendsto_finsetSum (Finset.range n)
    (fun i _ ↦ (hfield i).inner ((hdir (i + 1)).sub (hdir i))))
  intro k
  exact scaled_support_cycle_le_zero x hsupport n (w k) (congrArg (z k) hid)
    (fun i ↦ hmem k (idx i)) (c k)

/-- At a point of full Haar density, the relative derivative of a supporting field is
symmetric. The supporting inequalities are tested only on pairs of points of the set. -/
theorem FullDensityAt.isSymmetric_fderivWithin_of_support [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E} {A : E →L[ℝ] E}
    (hx : FullDensityAt μ S x) (hder : HasFDerivWithinAt g A S x)
    (hsupport : ∀ z ∈ S, ∀ y ∈ S, ⟪g z, y - z⟫_ℝ ≤ f y - f z) :
    A.toLinearMap.IsSymmetric := by
  apply CyclicallyMonotoneLinear.isSymmetric
  apply cyclicallyMonotoneLinear_of_support_of_common_scales hder hsupport
  intro p
  obtain ⟨r, z, _, _, hmem, hlim, hscaled⟩ := hx.exists_common_scale p
  exact ⟨fun k ↦ (r k)⁻¹, z, hmem, hlim, hscaled⟩

end EVIPaper
