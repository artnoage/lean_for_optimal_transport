module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalTopology

/-! Author: codex. Completeness of the physical cone, following antigravity's
paper blueprint (F1, 2026-11-18), checked independently before formalisation.
The positive limiting-radius branch uses a tail of positive cone points. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Filter Topology

variable {X : Type*} [MetricSpace X]

theorem lipschitzWith_radius : LipschitzWith 1 (radius : PhysicalCone X → ℝ) := by
  simpa only [dist_apex_right] using LipschitzWith.dist_left (apex : PhysicalCone X)

/-- Completeness requires only completeness of the base; empty bases are included. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (PhysicalCone X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_radius.uniformContinuous.comp_cauchySeq hu)
  have hr0 : 0 ≤ r := ge_of_tendsto' hr (fun n ↦ radius_nonneg (u n))
  rcases hr0.eq_or_lt with hrzero | hrpos
  · refine ⟨apex, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simpa only [dist_apex_right, Function.comp_def, ← hrzero] using hr
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (lt_mem_nhds (half_lt_self hrpos)))
    have htail (n : ℕ) : r / 2 < radius (u (n + N)) := hN (n + N) (Nat.le_add_left _ _)
    have hex (n : ℕ) : ∃ p : X × Set.Ioi (0 : ℝ), positive p = u (n + N) := by
      apply Set.mem_range.mp
      rw [range_positive]
      exact (half_pos hrpos).trans (htail n)
    choose p hp using hex
    have hpr (n : ℕ) : (p n).2.1 = radius (u (n + N)) := by
      rw [← hp n, radius_positive]
    have hpc : CauchySeq (fun n ↦ positive (p n)) := by
      simpa only [hp, Function.comp_def] using hu.comp_tendsto (tendsto_add_atTop_nat N)
    have hbase : CauchySeq (fun n ↦ (p n).1) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have hsin : 0 < Real.sin (min ε (Real.pi / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (lt_min hε (half_pos Real.pi_pos))
          ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hpc
        (r / 2 * Real.sin (min ε (Real.pi / 2))) (mul_pos (half_pos hrpos) hsin)
      refine ⟨K, fun m hm n hn ↦ base_dist_lt_of_dist_positive_lt (p m) (p n) hε ?_⟩
      exact (hK m hm n hn).trans_le (mul_le_mul_of_nonneg_right
        (by rw [hpr]; exact (htail n).le) hsin.le)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hbase
    have hrad : Tendsto (fun n ↦ ((p n).2 : ℝ)) atTop (𝓝 r) := by
      simpa only [hpr, Function.comp_def] using hr.comp (tendsto_add_atTop_nat N)
    have hpconv : Tendsto p atTop (𝓝 (x, (⟨r, hrpos⟩ : Set.Ioi (0 : ℝ)))) :=
      hx.prodMk_nhds (tendsto_subtype_rng.mpr hrad)
    refine ⟨positive (x, ⟨r, hrpos⟩), (tendsto_add_atTop_iff_nat N).mp ?_⟩
    simpa only [Function.comp_def, hp] using
      continuous_positive.continuousAt.tendsto.comp hpconv

end EVIPaper.PhysicalCone
