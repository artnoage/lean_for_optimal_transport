module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.ResolventRecovery
public import EVIPaper.Sec6.EVILimits

/-! codex. Attainment of the step functional from compactness of approximate minimisers.
The competitors and the real infimum are restricted to the finite-energy domain. -/

@[expose] public section

namespace EVIPaper.Sec6

open Sec2 Set Filter Topology

/-- A convergent subsequence of a minimizing sequence attains the minimum of the
extended step functional. The prescribed positive errors may depend on the initial energy. -/
theorem exists_mmStep_of_precompact_approx {Y : Type*} [MetricSpace Y] {φ : Y → EReal}
    {τ : ℝ} {x : Y} (hτ : 0 < τ) (hlsc : LowerSemicontinuous φ) (hx : x ∈ dom φ)
    (lower : ℝ) (hlower : ∀ y, (lower : EReal) ≤ φ y) {δ : ℕ → ℝ}
    (hδ : ∀ j, 0 < δ j) (hδlim : Tendsto δ atTop (𝓝 0))
    (hcompact : ∀ v : ℕ → Y, (∀ j, v j ∈ dom φ) →
      (∀ j, ∀ w ∈ dom φ, dist x (v j) ^ 2 / (2 * τ) + (φ (v j)).toReal ≤
        dist x w ^ 2 / (2 * τ) + (φ w).toReal + δ j) →
      ∃ z : Y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j ↦ v (ψ j)) atTop (𝓝 z)) :
    ∃ y, IsMMStep φ τ x y := by
  let J (y : Y) := dist x y ^ 2 / (2 * τ) + (φ y).toReal
  let m := sInf (J '' dom φ)
  have hbot : NeverBot φ := fun y ↦ (EReal.bot_lt_coe lower).trans_le (hlower y) |>.ne'
  have hfinite (y : Y) (hy : y ∈ dom φ) : mmFunctional φ τ x y = (J y : EReal) := by
    rw [mmFunctional, ← coe_toReal_of_mem_dom hbot hy, ← EReal.coe_add]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (add_comm _ _)
  have hbounded : BddBelow (J '' dom φ) := by
    refine ⟨lower, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (coe_le_toReal (hlower y) hy).trans (le_add_of_nonneg_left (by positivity))
  have hm (y : Y) (hy : y ∈ dom φ) : m ≤ J y := csInf_le hbounded ⟨y, hy, rfl⟩
  have hex (j : ℕ) : ∃ y ∈ dom φ, J y < m + δ j := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hJ⟩ := exists_lt_of_csInf_lt
      (show (J '' dom φ).Nonempty from ⟨_, x, hx, rfl⟩) (lt_add_of_pos_right m (hδ j))
    exact ⟨y, hy, hJ⟩
  choose v hv hJ using hex
  obtain ⟨z, ψ, hψ, hz⟩ := hcompact v hv fun j w hw ↦
    (hJ j).le.trans (add_le_add (hm w hw) (le_refl (δ j)))
  have hmin : mmFunctional φ τ x z ≤ (m : EReal) := by
    by_contra! h
    obtain ⟨b, hmb, hb⟩ := EReal.exists_between_coe_real h
    have hlim : Tendsto (fun j ↦ m + δ (ψ j)) atTop (𝓝 m) := by
      simpa only [Function.comp_apply, add_zero] using (hδlim.comp hψ.tendsto_atTop).const_add m
    have hlarge := hz.eventually ((Sec5.lowerSemicontinuous_mmFunctional hlsc τ x) z (b : EReal) hb)
    obtain ⟨j, hj, hsmall⟩ := (hlarge.and
      (hlim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hmb)))).exists
    rw [hfinite _ (hv _)] at hj
    exact (EReal.coe_lt_coe_iff.mp hj).not_ge ((hJ (ψ j)).trans hsmall).le
  refine ⟨z, fun w ↦ ?_⟩
  by_cases hw : w ∈ dom φ
  · rw [hfinite w hw]
    exact hmin.trans (EReal.coe_le_coe_iff.mpr (hm w hw))
  · have htop : φ w = ⊤ := not_lt_top_iff.mp hw
    have htopJ : mmFunctional φ τ x w = ⊤ := by rw [mmFunctional, htop, EReal.top_add_coe]
    exact htopJ ▸ le_top

end EVIPaper.Sec6
