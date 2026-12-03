module

/- Written by codex. -/

public import GradientFlows.Ch5.Disintegration
public import GradientFlows.Ch5.Plans
public import EVIPaper.Found.M.FiniteGluing
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Countably many prescribed two-dimensional marginals

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Lemma 5.3.4,
p. 124, (5.3.8). Each new coordinate can depend on any specified earlier coordinate.
The adjacent and common-source constructions correspond to the most recent and first
coordinates, respectively.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory ProbabilityTheory Preorder Function TopologicalSpace
open scoped ProbabilityTheory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

private theorem map_eval_zero_trajMeasure (μ : Measure (X 0))
    (κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure μ κ).map (eval 0) = μ := by
  let e : ((i : Finset.Iic 0) → X i) ≃ᵐ X 0 := MeasurableEquiv.piUnique _
  have he : (Kernel.trajMeasure μ κ).map (frestrictLe 0) = μ.map e.symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id,
      Measure.deterministic_comp_eq_map, Measure.map_id]
  change (Kernel.trajMeasure μ κ).map (e ∘ frestrictLe 0) = μ
  rw [← Measure.map_map e.measurable (measurable_frestrictLe _), he, e.map_map_symm]

/-- Ionescu–Tulcea gluing over any sequence of earlier coordinates. For the edge from
`b n ≤ n` to `n + 1`, the prescribed pair law is `μ (b n) ⊗ₘ κ n`. -/
theorem exists_gluing_of_kernels (b : ℕ → ℕ) (hb : ∀ n, b n ≤ n)
    (μ : (n : ℕ) → ProbabilityMeasure (X n)) (κ : (n : ℕ) → Kernel (X (b n)) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (hμ : ∀ n, ((μ (b n) : Measure _) ⊗ₘ κ n).snd = μ (n + 1)) :
    ∃ ρ : ProbabilityMeasure ((n : ℕ) → X n),
      (∀ n, ρ.toMeasure.map (eval n) = μ n) ∧
      ∀ n, ρ.toMeasure.map (fun x ↦ (x (b n), x (n + 1))) = (μ (b n) : Measure _) ⊗ₘ κ n := by
  let i (n : ℕ) : Finset.Iic n := ⟨b n, Finset.mem_Iic.mpr (hb n)⟩
  let K (n : ℕ) : Kernel ((j : Finset.Iic n) → X j) (X (n + 1)) :=
    (κ n).comap (fun x ↦ x (i n)) (measurable_pi_apply (i n))
  have (n : ℕ) : IsMarkovKernel (K n) := inferInstanceAs (IsMarkovKernel ((κ n).comap _ _))
  let ρ := Kernel.trajMeasure (μ 0) K
  have hpair (n : ℕ) : ρ.map (fun x ↦ (x (b n), x (n + 1))) = ρ.map (eval (b n)) ⊗ₘ κ n := by
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := (μ 0 : Measure _)) (κ := K) (a := n)
    calc
      _ = (ρ.map (fun x ↦ (frestrictLe n x, x (n + 1)))).map (Prod.map (eval (i n)) id) :=
        (Measure.map_map ((measurable_pi_apply _).prodMap measurable_id)
          ((measurable_frestrictLe n).prodMk (measurable_pi_apply _))).symm
      _ = ((ρ.map (frestrictLe n)) ⊗ₘ K n).map (Prod.map (eval (i n)) id) := congrArg _ h.symm
      _ = ((ρ.map (frestrictLe n)).map (eval (i n))) ⊗ₘ κ n :=
        EVIPaper.FiniteMeasureOps.map_compProd_comap _ _ (measurable_pi_apply _)
      _ = _ := by rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe n)]; rfl
  have hm (n : ℕ) : ρ.map (eval n) = μ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact map_eval_zero_trajMeasure _ _
      | succ n =>
        have h := congrArg Measure.snd (hpair n)
        rw [ih (b n) (Nat.lt_succ_of_le (hb n)), hμ n] at h
        simpa only [Measure.snd, Function.comp_def, Function.eval, Measure.map_map measurable_snd
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _))] using h
  exact ⟨⟨ρ, inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))⟩, hm,
    fun n ↦ (hpair n).trans (by rw [hm])⟩

/-- The diagonal two-coordinate projection is forced by its one-coordinate marginal. -/
theorem map_diagonal_eval (ρ : Measure ((n : ℕ) → X n)) (n : ℕ) :
    ρ.map (fun x ↦ (x n, x n)) = (ρ.map (eval n)).map (fun y ↦ (y, y)) :=
  (Measure.map_map (show Measurable (fun y : X n ↦ (y, y)) by fun_prop)
    (measurable_pi_apply n)).symm

/-- The prescribed pairs can be given as plans, with kernels witnessing their disintegrations. -/
theorem exists_gluing_of_pair_disintegrations (b : ℕ → ℕ) (hb : ∀ n, b n ≤ n)
    (μ : (n : ℕ) → ProbabilityMeasure (X n))
    (γ : (n : ℕ) → ProbabilityMeasure (X (b n) × X (n + 1)))
    (hsnd : ∀ n, (γ n).toMeasure.snd = μ (n + 1))
    (hdis : ∀ n, ∃ κ : Kernel (X (b n)) (X (n + 1)), IsMarkovKernel κ ∧
      (μ (b n) : Measure _) ⊗ₘ κ = γ n) :
    ∃ ρ : ProbabilityMeasure ((n : ℕ) → X n), (∀ n, ρ.toMeasure.map (eval n) = μ n) ∧
      ∀ n, ρ.toMeasure.map (fun x ↦ (x (b n), x (n + 1))) = γ n := by
  choose κ hκ hpair using hdis
  obtain ⟨ρ, hcoord, hedge⟩ := exists_gluing_of_kernels b hb μ κ
    (fun n ↦ by rw [hpair n, hsnd n])
  exact ⟨ρ, hcoord, fun n ↦ (hedge n).trans (hpair n)⟩

section Tight

variable [∀ n, MetricSpace (X n)] [∀ n, SeparableSpace (X n)] [∀ n, BorelSpace (X n)]

/-- Prescribed pair plans glue over any earlier coordinates, provided every new
one-dimensional marginal is tight. -/
theorem exists_gluing_of_tight (b : ℕ → ℕ) (hb : ∀ n, b n ≤ n)
    (μ : (n : ℕ) → ProbabilityMeasure (X n))
    (γ : (n : ℕ) → ProbabilityMeasure (X (b n) × X (n + 1)))
    (hγ : ∀ n, γ n ∈ transportPlans (μ (b n)) (μ (n + 1)))
    (ht : ∀ n, IsTightMeasureSet {(μ (n + 1)).toMeasure}) :
    ∃ ρ ∈ multiplePlans μ, ∀ n, ρ.toMeasure.map (fun x ↦ (x (b n), x (n + 1))) = γ n := by
  obtain ⟨ρ, hρ, hedge⟩ := exists_gluing_of_pair_disintegrations b hb μ γ (fun n ↦ (hγ n).2) (by
    intro n
    obtain ⟨κ, hκ, h⟩ := exists_disintegration_prod (γ n).toMeasure (by rw [(hγ n).2]; exact ht n)
    exact ⟨κ, hκ, (hγ n).1 ▸ h⟩)
  exact ⟨ρ, fun n ↦ Subtype.ext (hρ n), hedge⟩

/-- AGS Lemma 5.3.4, (5.3.8). The two joints realize, respectively, all adjacent pairs
and all pairs between the first and a subsequent coordinate. -/
theorem exists_countable_gluings_of_tight (μ : (n : ℕ) → ProbabilityMeasure (X n))
    (α : (n : ℕ) → ProbabilityMeasure (X n × X (n + 1)))
    (β : (n : ℕ) → ProbabilityMeasure (X 0 × X (n + 1)))
    (hα : ∀ n, α n ∈ transportPlans (μ n) (μ (n + 1)))
    (hβ : ∀ n, β n ∈ transportPlans (μ 0) (μ (n + 1)))
    (ht : ∀ n, IsTightMeasureSet {(μ (n + 1)).toMeasure}) :
    ∃ ρ σ : ProbabilityMeasure ((n : ℕ) → X n), ρ ∈ multiplePlans μ ∧ σ ∈ multiplePlans μ ∧
      (∀ n, ρ.toMeasure.map (fun x ↦ (x n, x (n + 1))) = α n) ∧
      ∀ n, σ.toMeasure.map (fun x ↦ (x 0, x (n + 1))) = β n := by
  obtain ⟨ρ, hρ, ha⟩ := exists_gluing_of_tight (X := X) id (fun _ ↦ le_rfl) μ α hα ht
  obtain ⟨σ, hσ, hb⟩ := exists_gluing_of_tight (X := X) (fun _ ↦ 0) Nat.zero_le μ β hβ ht
  exact ⟨ρ, σ, hρ, hσ, ha, hb⟩

end Tight

end GradientFlows
