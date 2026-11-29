module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI
import EVIPaper.Found.G.Planar
import Mathlib.Tactic

/-! codex. Lipschitz approximation from below of a finite lower semicontinuous
energy on compact time intervals, including their endpoints. -/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology
open scoped NNReal

/-- The minima of `f y + n * dist x y` over a compact set give globally Lipschitz
minorants, increasing to `f` at each point of that set. -/
theorem exists_lipschitz_minorants_of_isCompact {A : Type*} [PseudoMetricSpace A]
    {K : Set A} (hK : IsCompact K) (hne : K.Nonempty) {f : A → ℝ}
    (hf : LowerSemicontinuousOn f K) :
    ∃ (m : ℝ) (η : ℕ → A → ℝ), (∀ n : ℕ, LipschitzWith (n : ℝ≥0) (η n)) ∧
      (∀ n r, m ≤ η n r) ∧ (∀ r, Monotone (fun n ↦ η n r)) ∧
      (∀ n r, r ∈ K → η n r ≤ f r) ∧ ∀ r ∈ K, Tendsto (fun n ↦ η n r) atTop (𝓝 (f r)) := by
  classical
  obtain ⟨a, _, ha⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK hf
  let F (n : ℕ) (x y : A) := f y + (n : ℝ) * dist x y
  have hmin (n : ℕ) (x : A) : ∃ y ∈ K, IsMinOn (F n x) K y := by
    have hc : Continuous (fun y : A ↦ (n : ℝ) * dist x y) := by fun_prop
    exact LowerSemicontinuousOn.exists_isMinOn hne hK (hf.add hc.continuousOn.lowerSemicontinuousOn)
  choose ρ hρ hopt using hmin
  let η (n : ℕ) (x : A) := F n x (ρ n x)
  have htest (n : ℕ) (x : A) {y : A} (hy : y ∈ K) : η n x ≤ F n x y :=
    isMinOn_iff.mp (hopt n x) y hy
  have hfloor (n : ℕ) (x : A) : f a ≤ η n x := by
    exact (isMinOn_iff.mp ha _ (hρ n x)).trans (le_add_of_nonneg_right (by positivity))
  have hminor (n : ℕ) (x : A) (hx : x ∈ K) : η n x ≤ f x := by
    simpa [F] using htest n x hx
  refine ⟨f a, η, ?_, hfloor, ?_, hminor, ?_⟩
  · intro n
    have hdiff (x z : A) : η n x ≤ η n z + (n : ℝ) * dist x z := by
      refine (htest n x (hρ n z)).trans ?_
      have htriangle := mul_le_mul_of_nonneg_left (dist_triangle x z (ρ n z))
        (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
      dsimp only [η, F]
      linarith only [htriangle]
    apply LipschitzWith.of_dist_le_mul
    intro x z
    change dist (η n x) (η n z) ≤ (n : ℝ) * dist x z
    rw [Real.dist_eq, abs_le]
    have hz := hdiff z x
    rw [dist_comm z x] at hz
    exact ⟨by linarith only [hz], by linarith only [hdiff x z]⟩
  · intro x i j hij
    refine (htest i x (hρ j x)).trans ?_
    exact add_le_add (le_refl (f (ρ j x)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) dist_nonneg)
  · intro x hx
    refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦
      Eventually.of_forall (fun n ↦ (hminor n x hx).trans_lt hb)⟩
    obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp (hf x hx b hb)
    obtain ⟨N, hN⟩ := exists_nat_ge ((b - f a + 1) / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    change b < f (ρ n x) + (n : ℝ) * dist x (ρ n x)
    by_cases h : dist (ρ n x) x < δ
    · have hlow : b < f (ρ n x) := hnear ⟨h, hρ n x⟩
      exact hlow.trans_le (le_add_of_nonneg_right (by positivity))
    · have hfar : δ ≤ dist x (ρ n x) := by simpa only [dist_comm] using le_of_not_gt h
      have hlarge := (div_le_iff₀ hδ).mp (hN.trans (Nat.cast_le.mpr hn))
      have hprod := mul_le_mul_of_nonneg_left hfar (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
      have hm := isMinOn_iff.mp ha _ (hρ n x)
      linarith only [hlarge, hprod, hm]

/-- Continuous minorants on the whole real line, converging at every point of the closed interval.
The values of `f` outside that interval are unrestricted. -/
theorem exists_continuous_minorants_Icc {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : LowerSemicontinuousOn f (Icc s t)) :
    ∃ (m : ℝ) (η : ℕ → ℝ → ℝ), (∀ n, Continuous (η n)) ∧ (∀ n r, m ≤ η n r) ∧
      (∀ r, Monotone (fun n ↦ η n r)) ∧ (∀ n r, r ∈ Icc s t → η n r ≤ f r) ∧
      ∀ r ∈ Icc s t, Tendsto (fun n ↦ η n r) atTop (𝓝 (f r)) := by
  obtain ⟨m, η, hLip, hm, hmono, hle, hlim⟩ :=
    exists_lipschitz_minorants_of_isCompact isCompact_Icc (nonempty_Icc.mpr hst) hf
  exact ⟨m, η, fun n ↦ (hLip n).continuous, hm, hmono, hle, hlim⟩

/-- Finite real energy along a Dini solution is lower semicontinuous on every interval
starting at positive time. -/
theorem IsEVISolutionDini.lowerSemicontinuousOn_energy_toReal {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {lam : ℝ} {u : ℝ → X} (hu : IsEVISolutionDini φ lam u)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {s t : ℝ} (hs : 0 < s) :
    LowerSemicontinuousOn (fun r ↦ (φ (u r)).toReal) (Icc s t) := by
  have hsub : Icc s t ⊆ Ioi 0 := fun _ hr ↦ hs.trans_le hr.1
  apply Sec3.lowerSemicontinuousOn_toReal (f := φ ∘ u)
  · exact (hlsc.lowerSemicontinuousOn (s := univ)).comp
      (hu.continuousOn.mono hsub) (mapsTo_univ _ _)
  · exact fun r hr ↦ ⟨ne_of_lt (hu.mem_dom r (hsub hr)), hbot (u r)⟩

end EVIPaper.Sec2
