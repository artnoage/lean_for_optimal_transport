module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Function.Jacobian

/-! codex. A nonsingular relative derivative gives a countable Borel partition
with finite Lipschitz constants for the map and its inverse on each piece. -/

@[expose] public section

namespace EVIPaper

open Set
open scoped NNReal Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The whole nonsingular Borel domain is a disjoint union of Borel pieces on each
of which the map is bi-Lipschitz. The constants may depend on the piece. -/
theorem exists_biLipschitz_borel_partition {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {D : E → E →L[ℝ] E} (hf : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hdet : ∀ x ∈ s, (D x).det ≠ 0) :
    ∃ t : ℕ → Set E, Pairwise (Disjoint on t) ∧ (∀ n, MeasurableSet (t n)) ∧
      (⋃ n, t n) = s ∧ ∀ n, ∃ K L : ℝ≥0,
        LipschitzWith K ((t n).domRestrict f) ∧ AntilipschitzWith L ((t n).domRestrict f) := by
  classical
  rcases eq_empty_or_nonempty s with rfl | hnonempty
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _, fun _ ↦ MeasurableSet.empty, by simp,
      fun _ ↦ ⟨0, 0, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩⟩
  have tolerance (A : E →L[ℝ] E) : ∃ ε : ℝ≥0, 0 < ε ∧
      (A.det ≠ 0 → ∀ t : Set E, ApproximatesLinearOn f A t ε →
        ∃ L : ℝ≥0, AntilipschitzWith L (t.domRestrict f)) := by
    by_cases hA : A.det = 0
    · exact ⟨1, one_pos, fun h ↦ (h hA).elim⟩
    let e := A.toContinuousLinearEquivOfDetNeZero hA
    rcases e.subsingleton_or_nnnorm_symm_pos with h | h
    · let _ := h
      exact ⟨1, one_pos, fun _ _ _ ↦ ⟨1, AntilipschitzWith.of_subsingleton⟩⟩
    have hpos : 0 < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := inv_pos.mpr h
    refine ⟨_, half_pos hpos, fun _ t happrox ↦ ?_⟩
    have he : ApproximatesLinearOn f (e : E →L[ℝ] E) t (‖(e.symm : E →L[ℝ] E)‖₊⁻¹ / 2) := by
      convert! happrox
    exact ⟨_, he.antilipschitzWith (.inr (half_lt_self hpos))⟩
  choose ε hε hinv using tolerance
  obtain ⟨u, A, hdisj, hmeas, hcover, happrox, hreal⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s D hf ε fun L ↦ (hε L).ne'
  refine ⟨fun n ↦ s ∩ u n, fun _ _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right,
    fun n ↦ hs.inter (hmeas n), by rw [← inter_iUnion, inter_eq_left.mpr hcover], ?_⟩
  intro n
  obtain ⟨y, hy, hA⟩ := hreal hnonempty n
  obtain ⟨L, hL⟩ := hinv (A n) (hA ▸ hdet y hy) _ (happrox n)
  exact ⟨_, L, (happrox n).lipschitzWith, hL⟩

end EVIPaper
