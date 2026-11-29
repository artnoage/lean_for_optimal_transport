module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.NoUphillPlan
public import EVIPaper.Found.E.WeakDuality

/-! codex. Changes of representative and pullback to transport–growth pairs in Lemma 5.4. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Both positive-radius endpoints of an admissible plan inherit reference-almost-everywhere
equality of representatives when its homogeneous marginals are absolutely continuous. -/
theorem AdmissiblePlan.noUphill_congr_ae {μ ν : HKMeasure X}
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    {m : Measure X} (hμ : μ.toFiniteMeasure.toMeasure ≪ m) (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (o : X) {f g : X → ℝ} (hgf : g =ᵐ[m] f)
    (hf : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      f (baseWithDefault o z.2) ≤ f (baseWithDefault o z.1)) :
    ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      g (baseWithDefault o z.2) ≤ g (baseWithDefault o z.1) := by
  obtain ⟨N, hN, hNm, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgf)
  have h₀ : homogeneousMarginalAt 0 P (Nᶜ)ᶜ = 0 := by rw [compl_compl, hP.1]; exact hμ hnull
  have h₁ : homogeneousMarginalAt 1 P (Nᶜ)ᶜ = 0 := by rw [compl_compl, hP.2]; exact hν hnull
  have heq (z : PhysicalCone X) (hr : 0 < radius z)
      (hz : ∀ p : X × Ioi (0 : ℝ), z = positive p → p.1 ∈ Nᶜ) :
      g (baseWithDefault o z) = f (baseWithDefault o z) := by
    rcases z with ⟨u | p⟩
    · exact ((lt_irrefl 0) hr).elim
    · exact not_not.mp fun h ↦ hz p rfl (hN h)
  filter_upwards [hf, ae_positive_mem_of_homogeneousMarginalAt hNm.compl 0 P h₀,
    ae_positive_mem_of_homogeneousMarginalAt hNm.compl 1 P h₁] with z hz hx hy hr₀ hr₁
  rw [heq z.1 hr₀ hx, heq z.2 hr₁ hy]
  exact hz hr₀ hr₁

namespace LogEntropyTransport

open ConeCoordinates

/-- On a transport–growth graph, the positive-radius inequality yields the printed
source-almost-everywhere inequality on the set where the growth factor is positive. -/
theorem ae_noUphill_of_halfConeGraph (μ : FiniteMeasure X) {T : X → X} {q : X → ℝ≥0}
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure) (o : X) {g : X → ℝ}
    (hgraph : ∀ᵐ z ∂(halfConeGraph μ T q).toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      g (baseWithDefault o z.2) ≤ g (baseWithDefault o z.1)) :
    ∀ᵐ x ∂μ.toMeasure, 0 < q x → g (T x) ≤ g x := by
  have hmap : AEMeasurable (fun x ↦ (unitLift x, project (T x, q x))) μ.toMeasure :=
    measurable_unitLift.aemeasurable.prodMk (measurable_project.comp_aemeasurable (hT.prodMk hq))
  have hpull := ae_of_ae_map (p := fun z ↦ 0 < radius z.1 → 0 < radius z.2 →
    g (baseWithDefault o z.2) ≤ g (baseWithDefault o z.1)) hmap hgraph
  filter_upwards [hpull] with x hx hpos
  have hr : 0 < (q x : ℝ) := hpos
  have htarget : 0 < radius (project (T x, q x)) := by
    simpa only [project, radius_scale (q x).coe_nonneg, radius_unitLift, mul_one] using hr
  have hxy := hx (by simp) htarget
  change g (baseWithDefault o (scale (q x) (positive (T x, ⟨1, zero_lt_one⟩)))) ≤ g x at hxy
  rw [scale_positive hr] at hxy
  exact hxy

end LogEntropyTransport
end EVIPaper
