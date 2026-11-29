module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.Energy

/-! codex. Extended-real observers and the initial time in the original LaM22 EVI.
The initial value is the assigned value of the total curve at time zero. -/

@[expose] public section

namespace EVIPaper.Sec2

open Filter Set Topology

/-- Positive real constants commute with the upper right Dini derivative, including
infinite values of that derivative. The formula also holds at multiplier zero. -/
theorem upperRightDini_const_mul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (t : ℝ) :
    upperRightDini (fun r ↦ c * f r) t = (c : EReal) * upperRightDini f t := by
  unfold upperRightDini
  rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c)]
  congr 1
  funext h
  rw [← EReal.coe_mul]
  congr 1
  ring

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ} {u : ℝ → X}

/-- All observers in LaM22 Definition 1.2, equation (1.3), with the half squared distance inside
the derivative and genuine extended-real subtraction on the right. -/
theorem IsEVISolutionDini.evi_all_observers (hu : IsEVISolutionDini φ lam u)
    (hbot : NeverBot φ) (w : X) {t : ℝ} (ht : 0 < t) :
    upperRightDini (fun r ↦ 1 / 2 * dist (u r) w ^ 2) t +
      ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) ≤ φ w - φ (u t) := by
  rw [upperRightDini_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  by_cases hw : w ∈ dom φ
  · simpa only [EReal.coe_sub, coe_toReal_of_mem_dom hbot hw,
      coe_toReal_of_mem_dom hbot (hu.mem_dom t ht)] using hu.evi w hw t ht
  · have htop : φ w = ⊤ := by
      by_contra h
      exact hw (lt_top_iff_ne_top.mpr h)
    rw [htop, ← coe_toReal_of_mem_dom hbot (hu.mem_dom t ht), EReal.top_sub_coe]
    exact le_top

/-- With the prescribed initial value, the one-sided starting condition gives
continuity on the closed positive half-line. -/
theorem IsEVISolutionDini.continuousOn_Ici (hu : IsEVISolutionDini φ lam u)
    (hu₀ : StartsAt u (u 0)) : ContinuousOn u (Ici (0 : ℝ)) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht
  · exact continuousWithinAt_Ioi_iff_Ici.mp hu₀
  · exact (hu.continuousOn.continuousAt (Ioi_mem_nhds ht)).continuousWithinAt

/-- For the assigned initial datum `u 0`, this is precisely the complete-trajectory
version of LaM22 Definition 1.2 using all extended-real observers. -/
theorem isEVISolutionDini_and_startsAt_iff_all_observers (hbot : NeverBot φ) :
    (IsEVISolutionDini φ lam u ∧ StartsAt u (u 0)) ↔
      ContinuousOn u (Ici (0 : ℝ)) ∧ (∀ t : ℝ, 0 < t → u t ∈ dom φ) ∧
        ∀ (w : X) (t : ℝ), 0 < t →
          upperRightDini (fun r ↦ 1 / 2 * dist (u r) w ^ 2) t +
            ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) ≤ φ w - φ (u t) := by
  constructor
  · rintro ⟨hu, hstart⟩
    exact ⟨hu.continuousOn_Ici hstart, hu.mem_dom, fun w _ ht ↦ hu.evi_all_observers hbot w ht⟩
  · rintro ⟨hc, hd, hEVI⟩
    refine ⟨⟨hd, hc.mono Ioi_subset_Ici_self, fun w hw t ht ↦ ?_⟩, ?_⟩
    · simpa only [upperRightDini_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), EReal.coe_sub,
        coe_toReal_of_mem_dom hbot hw, coe_toReal_of_mem_dom hbot (hd t ht)] using hEVI w t ht
    · exact continuousWithinAt_Ioi_iff_Ici.mpr (hc 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl))

end EVIPaper.Sec2
