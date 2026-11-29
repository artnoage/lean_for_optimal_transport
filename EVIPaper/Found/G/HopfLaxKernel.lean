module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Forward generalized Hopf–Lax kernel

codex, 2026-11-21. The angular cutoff is at π/2. The critical-time branch distinguishes
positive numerators from zero numerators when the denominator vanishes.
-/

@[expose] public section

namespace EVIPaper

/-- The cosine with its argument truncated at the angular cutoff. -/
noncomputable def hopfLaxCos (d : ℝ) : ℝ := Real.cos (min d (Real.pi / 2))

theorem hopfLaxCos_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ hopfLaxCos d := by
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by have := le_min hd Real.pi_div_two_pos.le; linarith [Real.pi_pos], min_le_right _ _⟩

theorem hopfLaxCos_le_one (d : ℝ) : hopfLaxCos d ≤ 1 := Real.cos_le_one _

theorem hopfLaxCos_pos {d : ℝ} (hd : 0 ≤ d) (h : d < Real.pi / 2) : 0 < hopfLaxCos d := by
  rw [hopfLaxCos, min_eq_left h.le]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩

@[simp] theorem hopfLaxCos_zero : hopfLaxCos 0 = 1 := by
  simp [hopfLaxCos, Real.pi_div_two_pos.le]

theorem hopfLaxCos_of_far {d : ℝ} (h : Real.pi / 2 ≤ d) : hopfLaxCos d = 0 := by
  rw [hopfLaxCos, min_eq_right h, Real.cos_pi_div_two]

theorem max_coneCos_zero_eq_hopfLaxCos {d : ℝ} (hd : 0 ≤ d) :
    max (Real.cos (min d Real.pi)) 0 = hopfLaxCos d := by
  by_cases h : d < Real.pi / 2
  · rw [min_eq_left (by linarith [Real.pi_pos] : d ≤ Real.pi), hopfLaxCos, min_eq_left h.le]
    exact max_eq_left (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩).le
  · rw [hopfLaxCos_of_far (le_of_not_gt h)]
    apply max_eq_right
    exact Real.cos_nonpos_of_pi_div_two_le_of_le
      (le_min (le_of_not_gt h) (by linarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by linarith [Real.pi_pos]))

/-- A single base candidate in the forward formula, for positive time and a nonnegative
cutoff cosine. Below the admissible denominator range the radial infimum is unbounded below.
At zero denominator the cost is finite when the numerator vanishes. -/
noncomputable def hopfLaxKernel (t k : ℝ) (a : EReal) : EReal :=
  if a = ⊤ then ((1 / (2 * t) : ℝ) : EReal)
  else if a = ⊥ ∨ 1 + 2 * t * a.toReal < 0 ∨ (1 + 2 * t * a.toReal = 0 ∧ 0 < k) then ⊥
  else (((1 / (2 * t)) * (1 - k ^ 2 / (1 + 2 * t * a.toReal)) : ℝ) : EReal)

@[simp] theorem hopfLaxKernel_top (t k : ℝ) :
    hopfLaxKernel t k ⊤ = ((1 / (2 * t) : ℝ) : EReal) := by simp [hopfLaxKernel]

@[simp] theorem hopfLaxKernel_bot (t k : ℝ) : hopfLaxKernel t k ⊥ = ⊥ := by simp [hopfLaxKernel]

theorem hopfLaxKernel_regular {t k v : ℝ} (h : 0 < 1 + 2 * t * v) :
    hopfLaxKernel t k (v : EReal) =
      (((1 / (2 * t)) * (1 - k ^ 2 / (1 + 2 * t * v)) : ℝ) : EReal) := by
  simp [hopfLaxKernel, h.not_gt, h.ne']

theorem hopfLaxKernel_critical_pos {t k v : ℝ} (h : 1 + 2 * t * v = 0) (hk : 0 < k) :
    hopfLaxKernel t k (v : EReal) = ⊥ := by simp [hopfLaxKernel, h, hk]

theorem hopfLaxKernel_critical_zero {t v : ℝ} (h : 1 + 2 * t * v = 0) :
    hopfLaxKernel t 0 (v : EReal) = ((1 / (2 * t) : ℝ) : EReal) := by
  simp [hopfLaxKernel, h]

theorem hopfLaxKernel_negative {t k v : ℝ} (h : 1 + 2 * t * v < 0) :
    hopfLaxKernel t k (v : EReal) = ⊥ := by simp [hopfLaxKernel, h]

theorem hopfLaxKernel_le_cap {t : ℝ} (ht : 0 < t) (k : ℝ) (a : EReal) :
    hopfLaxKernel t k a ≤ ((1 / (2 * t) : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe v =>
    rcases lt_trichotomy (1 + 2 * t * v) 0 with hn | hz | hp
    · simp [hopfLaxKernel_negative hn]
    · by_cases hk : 0 < k
      · simp [hopfLaxKernel_critical_pos hz hk]
      · simp [hopfLaxKernel, hz, hk]
    · rw [hopfLaxKernel_regular hp, EReal.coe_le_coe_iff]
      have h := div_nonneg (sq_nonneg k) hp.le
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * t)) h]

variable {X : Type*} [PseudoMetricSpace X]

/-- The forward operator in LMS23 (4.2), including its critical-time extension (4.4). -/
noncomputable def forwardHopfLax (t : ℝ) (u : X → EReal) (x : X) : EReal :=
  if t = 0 then u x else ⨅ y : X, hopfLaxKernel t (hopfLaxCos (dist x y)) (u y)

@[simp] theorem forwardHopfLax_zero (u : X → EReal) (x : X) : forwardHopfLax 0 u x = u x := by
  simp [forwardHopfLax]

theorem forwardHopfLax_of_pos {t : ℝ} (ht : 0 < t) (u : X → EReal) (x : X) :
    forwardHopfLax t u x = ⨅ y : X, hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) := by
  simp [forwardHopfLax, ht.ne']

theorem forwardHopfLax_le_kernel {t : ℝ} (ht : 0 < t) (u : X → EReal) (x y : X) :
    forwardHopfLax t u x ≤ hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) := by
  rw [forwardHopfLax_of_pos ht]
  exact iInf_le _ y

theorem forwardHopfLax_le_cap {t : ℝ} (ht : 0 < t) (u : X → EReal) (x : X) :
    forwardHopfLax t u x ≤ ((1 / (2 * t) : ℝ) : EReal) :=
  (forwardHopfLax_le_kernel ht u x x).trans (hopfLaxKernel_le_cap ht _ _)

/-- The finite-radius angular candidate equals the cap outside the open ball, including the
critical value of the initial potential at distance exactly π/2. -/
theorem hopfLaxKernel_of_far {t : ℝ} {a : EReal} {x y : X}
    (hfar : Real.pi / 2 ≤ dist x y) (ha : a ≠ ⊥) (hden : 0 ≤ 1 + 2 * t * a.toReal) :
    hopfLaxKernel t (hopfLaxCos (dist x y)) a = ((1 / (2 * t) : ℝ) : EReal) := by
  rw [hopfLaxCos_of_far hfar]
  by_cases htop : a = ⊤
  · simp [htop]
  · simp [hopfLaxKernel, htop, ha, hden.not_gt]

/-- Under the admissible denominator condition the infimum can be taken on the open ball. -/
theorem forwardHopfLax_eq_iInf_ball {t : ℝ} (ht : 0 < t) (u : X → EReal) (x : X)
    (hu : ∀ y, u y ≠ ⊥ ∧ 0 ≤ 1 + 2 * t * (u y).toReal) :
    forwardHopfLax t u x =
      ⨅ y : Metric.ball x (Real.pi / 2), hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) := by
  apply le_antisymm
  · exact le_iInf fun y ↦ forwardHopfLax_le_kernel ht u x y
  · rw [forwardHopfLax_of_pos ht]
    apply le_iInf
    intro y
    by_cases hy : dist x y < Real.pi / 2
    · let z : Metric.ball x (Real.pi / 2) :=
        ⟨y, by simpa only [Metric.mem_ball, dist_comm y x] using hy⟩
      exact iInf_le (fun w : Metric.ball x (Real.pi / 2) ↦
        hopfLaxKernel t (hopfLaxCos (dist x w)) (u w)) z
    · rw [hopfLaxKernel_of_far (le_of_not_gt hy) (hu y).1 (hu y).2]
      let center : Metric.ball x (Real.pi / 2) := ⟨x, Metric.mem_ball_self Real.pi_div_two_pos⟩
      exact (iInf_le _ center).trans (hopfLaxKernel_le_cap ht _ _)

end EVIPaper
