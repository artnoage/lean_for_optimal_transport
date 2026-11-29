/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETSelectedSplit

/-! codex. Boundary cases for the prescribed split of an ordinary LET plan. -/

namespace LETSelectedSplitChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal

private theorem allocation_of_fst_eq {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) (hm : (γ : Measure (X × X)).fst = (μ : Measure X)) (F : Set X) :
    selectedSource μ γ F = restrictedSource γ F := by
  have hac : (γ : Measure (X × X)).fst ≪ (μ : Measure X) := hm ▸ Measure.AbsolutelyContinuous.rfl
  have hd : (γ : Measure (X × X)).fst.rnDeriv μ =ᵐ[selectedSource μ γ F] 1 := by
    rw [hm]
    exact (withDensity_absolutelyContinuous (μ : Measure X) (selectedDensity μ γ F)).ae_le
      (Measure.rnDeriv_self _)
  have he := selectedSource_withDensity_marginal μ γ F hac
  rwa [withDensity_congr_ae hd, withDensity_one] at he

/-- Two transport atoms start at the same point. Selecting one target assigns one
of the two source units to each piece. Only the off-diagonal piece pays transport. -/
theorem overlapping_source_atom :
    let p := pointMass (0 : ℝ)
    let q := pointMass (1 : ℝ)
    let a := pointMass ((0 : ℝ), (0 : ℝ))
    let b := pointMass ((0 : ℝ), (1 : ℝ))
    let γ := a + b
    let F : Set ℝ := {1}
    selectedSource (p + p) γ F = (p : Measure ℝ) ∧
      remainingSource (p + p) γ F = p ∧
      objective (p + p) (p + q) γ = objective p p a + objective p q b ∧
      objective p p a = 0 ∧ objective p q b = cost ((0 : ℝ), (1 : ℝ)) := by
  classical
  intro p q a b γ F
  have hF : MeasurableSet F := measurableSet_singleton _
  have hfst : (γ : Measure (ℝ × ℝ)).fst = ((p + p : FiniteMeasure ℝ) : Measure ℝ) := by
    change (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((0 : ℝ), (1 : ℝ))).fst = _
    rw [Measure.fst_add]
    exact congrArg₂ (· + ·) (Measure.map_dirac' measurable_fst _) (Measure.map_dirac' measurable_fst _)
  have hac : (γ : Measure (ℝ × ℝ)).fst ≪ ((p + p : FiniteMeasure ℝ) : Measure ℝ) :=
    hfst ▸ Measure.AbsolutelyContinuous.rfl
  have hcut : γ.restrict (Prod.snd ⁻¹' F) = b := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac (0, 1)).restrict (Prod.snd ⁻¹' F) =
      Measure.dirac (0, 1)
    rw [Measure.restrict_add, restrict_dirac' (measurable_snd hF), restrict_dirac' (measurable_snd hF)]
    simp [F]
  have hkeep : γ.restrict (Prod.snd ⁻¹' Fᶜ) = a := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac (0, 1)).restrict (Prod.snd ⁻¹' Fᶜ) =
      Measure.dirac (0, 0)
    rw [Measure.restrict_add, restrict_dirac' (measurable_snd hF.compl),
      restrict_dirac' (measurable_snd hF.compl)]
    simp [F]
  have hsel : selectedSource (p + p) γ F = (p : Measure ℝ) := by
    rw [allocation_of_fst_eq _ _ hfst]
    change (γ.restrict (Prod.snd ⁻¹' F) : Measure (ℝ × ℝ)).fst = _
    rw [hcut]
    exact Measure.map_dirac' measurable_fst _
  have hs : selectedFiniteSource (p + p) γ F hac = p := FiniteMeasure.toMeasure_injective hsel
  have hr := remaining_add_selected (p + p) γ F hac
  rw [hs] at hr
  have hr' : remainingSource (p + p) γ F = p :=
    FiniteMeasure.toMeasure_injective ((Measure.add_left_inj (p : Measure ℝ) _ _).mp
      (congrArg (fun m : FiniteMeasure ℝ ↦ (m : Measure ℝ)) hr))
  have hν₁ : (p + q).restrict Fᶜ = p := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac (0 : ℝ) + Measure.dirac 1).restrict Fᶜ = Measure.dirac 0
    simp [F, Measure.restrict_add, restrict_dirac]
  have hν₂ : (p + q).restrict F = q := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac (0 : ℝ) + Measure.dirac 1).restrict F = Measure.dirac 1
    rw [Measure.restrict_add, restrict_dirac' hF, restrict_dirac' hF]
    simp [F]
  have hJ := objective_split_selected (p + p) (p + q) γ hF hac
  rw [hs, hr', hν₁, hν₂, hcut, hkeep] at hJ
  have atom (x y : ℝ) : objective (pointMass x) (pointMass y) (pointMass (x,y)) = cost (x,y) := by
    have hf : (Measure.dirac (x,y)).fst = Measure.dirac x := Measure.map_dirac' measurable_fst _
    have ht : (Measure.dirac (x,y)).snd = Measure.dirac y := Measure.map_dirac' measurable_snd _
    simp [objective, pointMass, hf, ht]
  exact ⟨hsel, hr', hJ, (atom 0 0).trans (by simp [cost, Real.pi_pos]), atom 0 1⟩

/-- Even when F is the entire base, unused source stays in the remaining piece.
The two costs are destruction of the full source and creation of the full target. -/
theorem unused_source {X : Type*} [MeasurableSpace X] [Dist X] (μ ν : FiniteMeasure X) :
    selectedSource μ 0 univ = 0 ∧ remainingSource μ 0 univ = μ ∧
      objective μ 0 0 = (μ : Measure X) univ ∧ objective 0 ν 0 = (ν : Measure X) univ := by
  have hzero : selectedSource μ 0 (univ : Set X) = 0 := by
    apply Measure.absolutelyContinuous_zero_iff.mp
    simpa [restrictedSource] using selectedSource_ac_restrictedSource μ 0 univ (by simp)
  refine ⟨hzero, FiniteMeasure.toMeasure_injective ?_, ?_, ?_⟩
  · change (μ : Measure X) - selectedSource μ 0 univ = _
    rw [hzero, Measure.sub_zero]
  · simp [objective_zero]
  · simp [objective_zero]

/-- A singular target marginal gives infinite cost on the selected piece alone. -/
theorem singular_selected_piece :
    let p := pointMass (0 : ℝ)
    let γ := pointMass ((0 : ℝ), (0 : ℝ))
    objective p 0 γ = ⊤ ∧ objective (remainingSource p γ univ) 0 0 = 0 ∧
      ∃ h : (γ : Measure (ℝ × ℝ)).fst ≪ (p : Measure ℝ),
        objective (selectedFiniteSource p γ univ h) 0 γ = ⊤ := by
  intro p γ
  have hf : (γ : Measure (ℝ × ℝ)).fst = (p : Measure ℝ) := Measure.map_dirac' measurable_fst _
  have hsel : selectedSource p γ univ = (p : Measure ℝ) := by
    rw [allocation_of_fst_eq p γ hf]
    simpa [restrictedSource] using hf
  have hn : γ ≠ 0 := by
    intro h
    have ht := congrArg (fun m : FiniteMeasure (ℝ × ℝ) ↦ (m : Measure (ℝ × ℝ)) univ) h
    simp [γ, pointMass] at ht
  have hr : remainingSource p γ univ = 0 := by
    apply FiniteMeasure.toMeasure_injective
    change (p : Measure ℝ) - selectedSource p γ univ = 0
    rw [hsel, Measure.sub_self]
  refine ⟨objective_eq_top_of_zero_endpoint (Or.inr rfl) hn, ?_, hf ▸ Measure.AbsolutelyContinuous.rfl,
    objective_eq_top_of_zero_endpoint (Or.inr rfl) hn⟩
  simp [hr, objective_zero]

/-- With a zero source, the zero plan independently minimizes on both sides.
The conditional HK theorem recovers the unconditional squared-distance split here. -/
theorem zero_source_hk (ν : FiniteMeasure ℝ) {F : Set ℝ} (hF : MeasurableSet F) :
    (∀ π, objective 0 (ν.restrict Fᶜ) 0 ≤ objective 0 (ν.restrict Fᶜ) π) ∧
    (∀ π, objective 0 (ν.restrict F) 0 ≤ objective 0 (ν.restrict F) π) ∧
    hkDistance ⟨0⟩ ⟨ν⟩ ^ 2 =
      hkDistance ⟨0⟩ ⟨ν.restrict Fᶜ⟩ ^ 2 + hkDistance ⟨0⟩ ⟨ν.restrict F⟩ ^ 2 := by
  have h : (↑(0 : FiniteMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).fst ≪ (0 : Measure ℝ) := by simp
  have hs : selectedFiniteSource 0 0 F h = 0 := by
    apply FiniteMeasure.toMeasure_injective
    exact le_antisymm (selectedSource_le 0 0 F h) bot_le
  have hr := remaining_add_selected 0 0 F h
  rw [hs, add_zero] at hr
  have hγ (s : Set (ℝ × ℝ)) : (0 : FiniteMeasure (ℝ × ℝ)).restrict s = 0 :=
    FiniteMeasure.toMeasure_injective (Measure.restrict_zero s)
  have hm := (minimizes_iff_eq_zero_of_zero_endpoint (μ := 0) (ν := ν) (Or.inl rfl) 0).mpr rfl
  have hparts := minimizes_split_selected hF hm
  dsimp only at hparts
  rw [hs, hr, hγ, hγ] at hparts
  refine ⟨hparts.1, hparts.2, ?_⟩
  have value (v : FiniteMeasure ℝ) :
      objective 0 v 0 = ENNReal.ofReal (hkDistance ⟨0⟩ ⟨v⟩ ^ 2) := by
    rw [objective_zero, hkDistance_zero_left_sq]
    simp [measure_ne_top]
  have he := hkDistance_sq_split_of_objective_bounds 0 ν 0 hF h
  dsimp only at he
  rw [hs, hr, hγ, hγ] at he
  exact he (value _) (value _).ge (value _).ge

#print axioms overlapping_source_atom
#print axioms unused_source
#print axioms singular_selected_piece
#print axioms zero_source_hk

end LETSelectedSplitChecks
