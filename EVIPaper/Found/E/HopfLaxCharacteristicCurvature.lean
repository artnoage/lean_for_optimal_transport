module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicRho
public import EVIPaper.Found.E.HopfLaxContactSymmetry
public import EVIPaper.Found.E.HopfLaxJacobianAcceleration
public import EVIPaper.Found.E.HopfLaxRationalDifferentiability
public import EVIPaper.Found.G.SymmetricTraceCurvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! codex. The actual characteristic curves satisfy LMS23 (5.12) at all interior
times on a single full-measure starting set, using (5.13) at rational times. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- At a differentiable intermediate image, the normalized second derivatives
satisfy (5.13). This includes every rational intermediate time of a good trajectory. -/
theorem hopfLaxCharacteristic_curvature_at_image {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hy : hopfLaxCharacteristicMap s t u x ∈ hopfLaxDifferentiabilitySet μ t u v) :
    let y := hopfLaxCharacteristicMap s t u x
    let A := (hopfLaxContactDifferential t u v y).toLinearMap
    let d : ℝ := Module.finrank ℝ E
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
    let ρ := fun r ↦ hopfLaxCharacteristicRho s r u v x
    deriv (deriv γ) t / γ t = ‖hopfLaxContactGradient t u y‖ ^ 2 ∧
      deriv (deriv ρ) t / ρ t =
        ((LinearMap.trace ℝ E A) ^ 2 - d * LinearMap.trace ℝ E (A ^ 2)) / d ^ 2 +
        (1 - 4 / d) * ‖hopfLaxContactGradient t u y‖ ^ 2 ∧
      0 ≤ deriv (deriv γ) t / γ t ∧
      deriv (deriv ρ) t / ρ t ≤ (1 - 4 / d) * (deriv (deriv γ) t / γ t) ∧
      (Module.finrank ℝ E = 1 → deriv (deriv ρ) t / ρ t = -3 * (deriv (deriv γ) t / γ t)) := by
  intro y A d γ ρ
  let δ := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
  have hγ : ContDiffAt ℝ 2 γ t := (analyticAt_hopfLaxCharacteristic hs hs' ht ht' hu x).2.contDiffAt
  have hδ : ContDiffAt ℝ 2 δ t := (contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne').2.of_le (by simp)
  have hγt := hopfLaxCharacteristicGrowth_pos hs hs' ht ht' hu x
  have hδt := hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx
  obtain ⟨hg₁, hg₂⟩ := hasDerivAt_pair_hopfLaxCharacteristicGrowth hs hs' ht ht' hu huv hx.1.1
  obtain ⟨hd₁, hd₂⟩ := hasDerivAt_pair_hopfLaxCharacteristicJacobian hs hs' ht ht' hu huv hx hy
  have hnorm {a b c : ℝ} (hc : c ≠ 0) (h : a = b * c) : a / c = b := (div_eq_iff hc).mpr h
  have hg := hnorm hγt.ne' hg₂.deriv
  exact ⟨hg, characteristicCurvature_of_normalized_derivs hd hγ hδ hγt hδt
    (isSymmetric_hopfLaxContactDifferential ht ht' hu huv hy)
    (hnorm hγt.ne' hg₁.deriv) hg (hnorm hδt.ne' hd₁.deriv) (hnorm hδt.ne' hd₂.deriv)⟩

private theorem le_of_interior_rational_times {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1))
    (hq : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 1 → f q ≤ g q) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    f t ≤ g t := by
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hI := isOpen_Ioo.mem_nhds ht
  apply le_of_tendsto_of_tendsto
    (((hf t ht).continuousAt hI).tendsto.comp hu) (((hg t ht).continuousAt hI).tendsto.comp hu)
  filter_upwards [hu hI] with n hn using hq (u n) hn

private theorem continuousOn_normalized_secondDeriv {f : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f r) (hp : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    ContinuousOn (fun r ↦ deriv (deriv f) r / f r) (Ioo (0 : ℝ) 1) := by
  intro t ht
  have h := hf t ht
  have h₁ : ContDiffAt ℝ ∞ (deriv f) t := h.derivWithin (by simp)
  have h₂ : ContDiffAt ℝ ∞ (deriv (deriv f)) t := h₁.derivWithin (by simp)
  exact (h₂.continuousAt.div h.continuousAt (hp t ht).ne').continuousWithinAt

/-- On the full-measure rational-time domain, (5.12) holds simultaneously at all
interior times. In dimension one the trace defect vanishes, giving equality. -/
theorem hopfLaxCharacteristic_curvature {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet μ s u v)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let d : ℝ := Module.finrank ℝ E
    let γ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
    let ρ := fun r ↦ hopfLaxCharacteristicRho s r u v x
    0 ≤ deriv (deriv γ) t / γ t ∧
      deriv (deriv ρ) t / ρ t ≤ (1 - 4 / d) * (deriv (deriv γ) t / γ t) ∧
      (Module.finrank ℝ E = 1 → deriv (deriv ρ) t / ρ t = -3 * (deriv (deriv γ) t / γ t)) := by
  intro d γ ρ
  let G := fun r ↦ deriv (deriv γ) r / γ r
  let R := fun r ↦ deriv (deriv ρ) r / ρ r
  have hG : ContinuousOn G (Ioo 0 1) := continuousOn_normalized_secondDeriv
    (fun r hr ↦ (analyticAt_hopfLaxCharacteristic hs hs' hr.1 hr.2 hu x).2.contDiffAt)
    (fun r hr ↦ hopfLaxCharacteristicGrowth_pos hs hs' hr.1 hr.2 hu x)
  have hR : ContinuousOn R (Ioo 0 1) := continuousOn_normalized_secondDeriv
    (fun r hr ↦ contDiffAt_hopfLaxCharacteristicRho hs hs' hr.1 hr.2 hu huv hx.1)
    (fun r hr ↦ hopfLaxCharacteristicRho_pos hs hs' hr.1 hr.2 hu huv hx.1)
  have hq (q : ℚ) (hq : (q : ℝ) ∈ Ioo 0 1) :
      0 ≤ G q ∧ R q ≤ (1 - 4 / d) * G q ∧
        (Module.finrank ℝ E = 1 → R q = -3 * G q) :=
    (hopfLaxCharacteristic_curvature_at_image hs hs' hq.1 hq.2 hu huv hd hx.1
      (hx.2 q hq.1 hq.2)).2.2
  have htI : t ∈ Ioo 0 1 := ⟨ht, ht'⟩
  refine ⟨le_of_interior_rational_times (f := fun _ ↦ 0) continuousOn_const hG
    (fun q h ↦ (hq q h).1) htI, le_of_interior_rational_times hR (continuousOn_const.mul hG)
    (fun q h ↦ (hq q h).2.1) htI, ?_⟩
  intro hone
  have hc : ContinuousOn (fun r ↦ -3 * G r) (Ioo 0 1) := continuousOn_const.mul hG
  exact le_antisymm (le_of_interior_rational_times hR hc (fun q h ↦ ((hq q h).2.2 hone).le) htI)
    (le_of_interior_rational_times hc hR (fun q h ↦ ((hq q h).2.2 hone).ge) htI)

end EVIPaper
