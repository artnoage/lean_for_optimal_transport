module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The area formula on a nonsingular Borel set

codex, 2026-11-21. A map with invertible within-derivative on a Borel set has
countable fibres there. For a Borel weight on that set, the sum over each fibre
is measurable and satisfies the weighted area formula for any additive Haar
measure. This is the analytic statement used on the positive-Jacobian set in
antigravity’s R3.4(c).
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal NNReal Function

namespace EVIPaper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A map with nonsingular within-derivative everywhere on a Borel set is injective
on each piece of a countable disjoint Borel partition of that entire set. -/
theorem exists_injective_borel_partition {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {D : E → E →L[ℝ] E} (hf : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hdet : ∀ x ∈ s, (D x).det ≠ 0) :
    ∃ t : ℕ → Set E, Pairwise (Disjoint on t) ∧ (∀ n, MeasurableSet (t n)) ∧
      (⋃ n, t n) = s ∧ ∀ n, InjOn f (t n) := by
  classical
  have tolerance (A : E →L[ℝ] E) : ∃ ε : ℝ≥0, 0 < ε ∧
      (A.det ≠ 0 → ∀ t, ApproximatesLinearOn f A t ε → InjOn f t) := by
    by_cases hA : A.det = 0
    · exact ⟨1, one_pos, fun h ↦ (h hA).elim⟩
    let e := A.toContinuousLinearEquivOfDetNeZero hA
    rcases e.subsingleton_or_nnnorm_symm_pos with h | h
    · let _ := h
      exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
    have hpos : 0 < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := inv_pos.mpr h
    refine ⟨_, half_pos hpos, fun _ t happrox ↦ ?_⟩
    have he : ApproximatesLinearOn f (e : E →L[ℝ] E) t (‖(e.symm : E →L[ℝ] E)‖₊⁻¹ / 2) := by
      convert! happrox
    exact he.injOn (.inr (half_lt_self hpos))
  rcases eq_empty_or_nonempty s with rfl | hnon
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _,
      fun _ ↦ MeasurableSet.empty, by simp, fun _ ↦ injOn_empty f⟩
  choose r hr hinj using tolerance
  obtain ⟨u, A, hdisj, hmeas, hcover, happrox, hreal⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s D hf r fun L ↦ (hr L).ne'
  refine ⟨fun n ↦ s ∩ u n, fun _ _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right,
    fun n ↦ hs.inter (hmeas n), ?_, fun n ↦ ?_⟩
  · rw [← inter_iUnion, inter_eq_left.mpr hcover]
  · obtain ⟨y, hy, hA⟩ := hreal hnon n
    exact hinj (A n) (hA ▸ hdet y hy) _ (happrox n)

/-- Every fibre on the nonsingular set is countable, including fibres over exceptional targets. -/
theorem countable_nonsingular_fibre {s : Set E} (hs : MeasurableSet s)
    {f : E → E} {D : E → E →L[ℝ] E} (hf : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hdet : ∀ x ∈ s, (D x).det ≠ 0) (y : E) :
    (s ∩ f ⁻¹' {y}).Countable := by
  obtain ⟨t, _, _, ht, hinj⟩ := exists_injective_borel_partition hs hf hdet
  rw [← ht, iUnion_inter]
  apply countable_iUnion
  intro n
  apply Set.Subsingleton.countable
  rintro a ⟨ha, hay⟩ b ⟨hb, hby⟩
  exact hinj n ha hb (hay.trans hby.symm)

/-- The sum of the Borel weights in each fibre is Borel measurable. Its integral equals the
integral of the weight times the absolute Jacobian over the nonsingular set. -/
theorem weighted_nonsingular_area (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {s : Set E} (hs : MeasurableSet s) {f : E → E} {D : E → E →L[ℝ] E}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x) (hdet : ∀ x ∈ s, (D x).det ≠ 0)
    {h : E → ℝ≥0∞} (hh : Measurable (fun x : s ↦ h x)) :
    Measurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), h x) ∧
      (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), h x ∂μ) =
        ∫⁻ x in s, ENNReal.ofReal |(D x).det| * h x ∂μ := by
  classical
  obtain ⟨t, hdisj, hm, hunion, hinj⟩ := exists_injective_borel_partition hs hf hdet
  have hsub (n) : t n ⊆ s := hunion ▸ subset_iUnion t n
  have hDf (n) : ∀ x ∈ t n, HasFDerivWithinAt f (D x) (t n) x :=
    fun x hx ↦ (hf x (hsub n hx)).mono (hsub n)
  have emb (n) := measurableEmbedding_of_fderivWithin (hm n) (hDf n) (hinj n)
  let g (n : ℕ) := Function.extend ((t n).domRestrict f) (fun x : t n ↦ h x) (fun _ ↦ 0)
  have hgm (n) : Measurable (g n) :=
    (emb n).measurable_extend (hh.comp (measurable_inclusion (hsub n))) measurable_const
  have inside (n) (x : E) (hx : x ∈ t n) : g n (f x) = h x :=
    (emb n).injective.extend_apply _ _ (⟨x, hx⟩ : t n)
  have outside (n) (y : E) (hy : y ∉ f '' t n) : g n y = 0 :=
    Function.extend_apply' _ _ _ (fun ⟨x, hxy⟩ ↦ hy ⟨x, x.2, hxy⟩)
  have hpiece (n) (y : E) : (∑' x : ↥(t n ∩ f ⁻¹' {y}), h x) = g n y := by
    rcases eq_empty_or_nonempty (t n ∩ f ⁻¹' {y}) with he | ⟨x, hx, hxy⟩
    · have hy : y ∉ f '' t n := by
        rintro ⟨x, hx, rfl⟩
        exact Set.notMem_empty x (he ▸ (show x ∈ t n ∩ f ⁻¹' {f x} from ⟨hx, rfl⟩))
      rw [he, tsum_empty, outside n y hy]
    · change f x = y at hxy
      subst y
      let z : ↥(t n ∩ f ⁻¹' {f x}) := ⟨x, hx, rfl⟩
      rw [tsum_eq_single z, inside n x hx]
      intro w hw
      exact (hw (Subtype.ext (hinj n w.2.1 hx w.2.2))).elim
  have hsum (y : E) : (∑' x : ↥(s ∩ f ⁻¹' {y}), h x) = ∑' n, g n y := by
    rw [← hunion, iUnion_inter]
    refine (ENNReal.tsum_biUnion (t := fun n ↦ t n ∩ f ⁻¹' {y}) ?_).trans (tsum_congr fun n ↦ hpiece n y)
    intro n _ m _ hnm
    exact (hdisj hnm).mono inter_subset_left inter_subset_left
  simp_rw [hsum]
  refine ⟨Measurable.tsum hgm, ?_⟩
  rw [lintegral_tsum (fun n ↦ (hgm n).aemeasurable), ← hunion, lintegral_iUnion hm hdisj]
  apply tsum_congr
  intro n
  have himg := measurable_image_of_fderivWithin (hm n) (hDf n) (hinj n)
  have hrestrict : (f '' t n).indicator (g n) = g n := by
    funext y
    by_cases hy : y ∈ f '' t n
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, outside n y hy]
  calc
    (∫⁻ y, g n y ∂μ) = ∫⁻ y in f '' t n, g n y ∂μ := by
      rw [← lintegral_indicator himg, hrestrict]
    _ = ∫⁻ x in t n, ENNReal.ofReal |(D x).det| * g n (f x) ∂μ :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hm n) (hDf n) (hinj n) _
    _ = ∫⁻ x in t n, ENNReal.ofReal |(D x).det| * h x ∂μ :=
      setLIntegral_congr_fun (hm n) fun x hx ↦ by rw [inside n x hx]

end EVIPaper
