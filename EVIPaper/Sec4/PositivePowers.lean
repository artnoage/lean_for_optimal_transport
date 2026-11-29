module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Mixture

/-! Zero-rate LMS criterion for positive powers and their finite mixtures.
Author: codex. See Theorem `tr:powers`, Step 1. -/

@[expose] public section

namespace EVIPaper.Sec4

open Set EVIPaper.Sec2
open scoped BigOperators

/-- The scalar LMS criterion for one power, including the linear endpoint. -/
theorem lmsCondition_positivePower {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    LMSCondition d 0 (fun u : ℝ ↦ u ^ p) := by
  let E1 : ℝ → ℝ := fun u ↦ p * u ^ (p - 1)
  let E2 : ℝ → ℝ := fun u ↦ p * (p - 1) * u ^ (p - 2)
  have h1 (u : ℝ) (hu : 0 < u) : HasDerivAt (fun c : ℝ ↦ c ^ p) (E1 u) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 (u : ℝ) (hu : 0 < u) : HasDerivAt E1 (E2 u) u := by
    have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul p
    simpa [E1, E2, show p - 1 - 1 = p - 2 by ring, mul_assoc] using h
  have hu1 (u : ℝ) (hu : 0 < u) : u * E1 u = p * u ^ p := by
    dsimp [E1]
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  have hR (u : ℝ) (hu : 0 < u) : Rq (fun c : ℝ ↦ c ^ p) E1 u = (p - 1) * u ^ p := by
    rw [Rq, hu1 u hu]
    ring
  have hA (u : ℝ) (hu : 0 < u) : Aq E2 u = p * (p - 1) * u ^ p := by
    have e : u ^ (p - 2) = u ^ p / u ^ 2 := by simpa using Real.rpow_sub_natCast hu.ne' p 2
    dsimp [Aq, E2]
    rw [e]
    field_simp
  have hQ (u : ℝ) (hu : 0 < u) : Qq d (fun c : ℝ ↦ c ^ p) E1 E2 u =
      (p - 1) * ((d : ℝ) * (p - 1) + 1) * u ^ p := by
    rw [Qq, hR u hu, hA u hu]
    ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hp0 : 0 ≤ p := by linarith
  refine ex_reduced_sufficient (by omega) h1 h2 ?_ ?_
  · intro u hu
    rw [hR u hu]
    exact mul_nonneg (sub_nonneg.mpr hd') (mul_nonneg hp' (Real.rpow_nonneg hu.le _))
  · intro u hu
    have hz := Real.rpow_nonneg hu.le p
    have he : u * (2 * E1 u - 0) = 2 * (p * u ^ p) := by linarith [hu1 u hu]
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ u hu]
      positivity
    · have hfactor : Fq d 0 (fun c : ℝ ↦ c ^ p) E1 E2 u =
          (p - 1) * (u ^ p) ^ 2 *
            ((d : ℝ) * (p - 1) * (2 * p - 1) + 2 * p + 4 * p * (p - 1)) := by
        rw [Fq, mul_assoc (Qq ..), he, hQ u hu, hA u hu, hR u hu]
        ring
      rw [hfactor]
      have : 0 ≤ 2 * p - 1 := by linarith
      positivity
    · rw [Tq, he, hA u hu]
      positivity

/-- The zero-rate auxiliary function is linear in the density. Consequently the scalar
criterion is closed under finite sums with nonnegative coefficients, including the empty sum. -/
theorem lmsCondition_finset_nonneg {ι : Type*} (s : Finset ι) {d : ℕ}
    {α : ι → ℝ} {E : ι → ℝ → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hE : ∀ i ∈ s, LMSCondition d 0 (E i)) :
    LMSCondition d 0 (fun u ↦ ∑ i ∈ s, α i * E i u) := by
  simpa using lmsCondition_finset_weighted s (Λ := fun _ ↦ (0 : ℝ)) hα hE

/-- The scalar input for the positive-power sublevel theorem in every positive dimension. -/
theorem lmsCondition_positivePower_sum {ι : Type*} (s : Finset ι) {d : ℕ} (hd : 1 ≤ d)
    {α p : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i) (hp : ∀ i ∈ s, 1 ≤ p i) :
    LMSCondition d 0 (fun u : ℝ ↦ ∑ i ∈ s, α i * u ^ p i) :=
  lmsCondition_finset_nonneg s hα (fun i hi ↦ lmsCondition_positivePower hd (hp i hi))

end EVIPaper.Sec4
