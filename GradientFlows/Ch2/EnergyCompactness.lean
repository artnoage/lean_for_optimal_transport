module

/- Written by codex. -/

public import GradientFlows.Ch2.DiscreteCompactness
public import GradientFlows.Ch2.Helly

/-!
# Pointwise compactness of the discrete energies

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Corollary 3.3.4, (3.3.9),
pp. 70–71.
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology

/-- On one subsequence the discrete energies have a finite, nonincreasing limit on the whole
half-line. This limit bounds the energy of the pointwise `σ`-limit of the interpolants. -/
theorem exists_subseq_energy_limit {X : Type*} [MetricSpace X] {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} (hp : 0 < p) (hls : SeqLSCOnBounded σ φ)
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    {u : ℝ → X} (hu : ∀ t, 0 ≤ t →
      Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t)))
    (u₀ : X) (S : ℝ) (hb : ∀ T : ℝ, 0 ≤ T → ∃ R c : ℝ, ∀ n, ∀ s ∈ Icc 0 T,
      dist ((P n).interp (U n) s) u₀ ≤ R ∧
      (c : EReal) ≤ φ ((P n).interp (U n) s) ∧ φ ((P n).interp (U n) s) ≤ S) :
    ∃ (j : ℕ → ℕ) (e : ℝ → ℝ), StrictMono j ∧ AntitoneOn e (Ici 0) ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ φ ((P (j n)).interp (U (j n)) t)) atTop (𝓝 (e t : EReal))) ∧
      ∀ t, 0 ≤ t → φ (u t) ≤ (e t : EReal) := by
  let E (n : ℕ) (t : Ici (0 : ℝ)) := φ ((P n).interp (U n) t)
  have hanti (n : ℕ) : Antitone (E n) := fun s t hst ↦
    (hU n).antitone_energy hp <| (P n).index_le_of_le_t
      ((show (s : ℝ) ≤ t from hst).trans ((P n).le_t_index t))
  obtain ⟨j, g, hj, hg, hlim⟩ := helly_selection E hanti
  have hfinite (t : Ici (0 : ℝ)) : ((g t).toReal : EReal) = g t := by
    obtain ⟨R, c, h⟩ := hb t t.2
    have hl : (c : EReal) ≤ g t := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim t)
      fun n ↦ (h (j n) t ⟨t.2, le_rfl⟩).2.1
    have hr : g t ≤ (S : EReal) := le_of_tendsto_of_tendsto' (hlim t) tendsto_const_nhds
      fun n ↦ (h (j n) t ⟨t.2, le_rfl⟩).2.2
    exact EReal.coe_toReal (hr.trans_lt (EReal.coe_lt_top S)).ne
      ((EReal.bot_lt_coe c).trans_le hl).ne'
  let e (t : ℝ) := if h : 0 ≤ t then (g ⟨t, h⟩).toReal else 0
  have he (t : ℝ) (ht : 0 ≤ t) : (e t : EReal) = g ⟨t, ht⟩ := by simp [e, ht, hfinite]
  refine ⟨j, e, hj, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    apply EReal.coe_le_coe_iff.mp
    rw [he s hs, he t ht]
    exact hg hst
  · intro t ht
    rw [he t ht]
    exact hlim ⟨t, ht⟩
  · intro t ht
    obtain ⟨R, c, h⟩ := hb t ht
    have hbound : SeqBounded (fun n ↦ (P (j n)).interp (U (j n)) t) := by
      refine ⟨R + R, fun n m ↦ (dist_triangle_right _ _ u₀).trans ?_⟩
      exact add_le_add (h (j n) t ⟨ht, le_rfl⟩).1 (h (j m) t ⟨ht, le_rfl⟩).1
    rw [he t ht, ← (hlim ⟨t, ht⟩).liminf_eq]
    exact hls hbound ((hu t ht).comp hj.tendsto_atTop)

end GradientFlows
