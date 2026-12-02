module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.APriori

/-!
# AGS (3.2.2): De Giorgi's function `G_τ` is Borel

* `GradientFlows.measurable_of_restrict_cover` — a function whose restrictions to the pieces of a
  countable measurable cover are measurable is measurable.
* `GradientFlows.measurable_deGiorgiG` — if minimisers exist for `τ ∈ (0, τs)` and every step of
  the partition is `< τs`, then `G_τ` is Borel. On `(t_n, t_{n+1}]` it is `d⁺_δ(U^n)/δ` with
  `δ = t - t_n`, and `δ ↦ d⁺_δ(U^n)` is monotone (Lemma 3.1.2, (3.1.7)).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- A function is measurable when its restrictions to the pieces of a countable measurable cover
are. -/
theorem measurable_of_restrict_cover {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Countable ι] {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i))
    (hcov : ∀ x, ∃ i, x ∈ S i) {f : α → β} (hf : ∀ i, Measurable ((S i).domRestrict f)) :
    Measurable f := by
  intro B hB
  have : f ⁻¹' B = ⋃ i, Subtype.val '' ((S i).domRestrict f ⁻¹' B) := by
    ext x
    constructor
    · intro hx; obtain ⟨i, hi⟩ := hcov x; exact mem_iUnion.2 ⟨i, ⟨x, hi⟩, hx, rfl⟩
    · intro hx; obtain ⟨i, ⟨y, hy⟩, hyB, rfl⟩ := mem_iUnion.1 hx; exact hyB
  rw [this]
  exact MeasurableSet.iUnion fun i => (hS i).subtype_image (hf i hB)

/-- **AGS (3.2.2)**: `G_τ` is a Borel function when minimisers exist for `τ ∈ (0, τs)` and every
step is `< τs`. -/
theorem measurable_deGiorgiG {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us)
    (hJ : ∀ u, ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {P : Partition}
    (hstep : ∀ n, P.step n < τs) (U : ℕ → X) : Measurable (deGiorgiG φ p P U) := by
  let S : ℕ → Set ℝ := fun i => Nat.casesOn i (Iic 0) fun n => Ioc (P.t n) (P.t (n + 1))
  refine measurable_of_restrict_cover (S := S) (fun i => ?_) (fun t => ?_) (fun i => ?_)
  · cases i with
    | zero => exact measurableSet_Iic
    | succ n => exact measurableSet_Ioc
  · rcases Nat.eq_zero_or_pos (P.index t) with h | h
    · exact ⟨0, show t ∈ Iic 0 from P.index_eq_zero_iff.1 h⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      refine ⟨n + 1, ?_⟩
      have := (P.index_eq_iff h).1 rfl
      rw [hn] at this
      exact show t ∈ Ioc (P.t n) (P.t (n + 1)) by simpa using this
  · cases i with
    | zero =>
      have : (S 0).domRestrict (deGiorgiG φ p P U) = fun _ => 0 := by
        funext ⟨t, ht⟩
        show deGiorgiG φ p P U t = 0
        simp [deGiorgiG, P.index_eq_zero_iff.2 (show t ≤ 0 from ht)]
      rw [this]; exact measurable_const
    | succ n =>
      have hrest : (S (n + 1)).domRestrict (deGiorgiG φ p P U) = fun t : S (n + 1) =>
          dPlus φ p ((t : ℝ) - P.t n) (U n) * ((t : ℝ) - P.t n)⁻¹ := by
        funext ⟨t, ht⟩
        show deGiorgiG φ p P U t = _
        rw [deGiorgiG_of_mem_Ioc φ p P U (show t ∈ Ioc (P.t n) (P.t (n + 1)) from ht),
          div_eq_mul_inv]
      rw [hrest]
      refine Measurable.mul ?_ ((measurable_subtype_coe.sub_const _).inv)
      -- the monotone part
      have hmono : Monotone fun t : S (n + 1) => dPlus φ p ((t : ℝ) - P.t n) (U n) := by
        rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ h12
        have hmem : ∀ t ∈ S (n + 1), t - P.t n ∈ Ioo 0 τs := fun t ht => by
          have ht' : t ∈ Ioc (P.t n) (P.t (n + 1)) := ht
          rw [P.t_succ] at ht'
          exact ⟨by linarith [ht'.1], by linarith [ht'.2, hstep n]⟩
        exact dPlus_monotoneOn hnb hD hp hus (hJ (U n)) (hmem t₁ h₁) (hmem t₂ h₂)
          (by simpa using h12)
      exact hmono.measurable

end GradientFlows
