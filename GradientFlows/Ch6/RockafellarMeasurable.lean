module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Rockafellar

/-!
# Borel measurability of Rockafellar's potential

Step 1 of the sufficiency part of AGS Theorem 6.1.4 (p. 138) asserts that the Rockafellar
potential is Borel, writing it as a triple limit of upper semicontinuous functions. We prove it
differently. Let `c` be lower semicontinuous and real valued, and let `Γ = ⋃ L_m` with `L_m`
compact, increasing, and `c|L_m` continuous. Then

  `ϕ(x) = inf_{m, k} inf {V(x, q) : q ∈ C_{m,k}}`,  `C_{m,k} = {q ∈ L_m^{k+1} : q₀ = z₀}`,

where `C_{m,k}` is compact and `V(x, q) = c(x, y_k) + ∑ c(x_{i+1}, y_i) − ∑ c(x_i, y_i)` is the sum of a
jointly lower semicontinuous function and a function continuous on `C_{m,k}`. An infimum over a
compact set of such a function is lower semicontinuous (tube lemma,
`lowerSemicontinuous_iInf_add`), so each inner infimum is lower semicontinuous, and `ϕ` is Borel.

## Main theorems
* `GradientFlows.lowerSemicontinuous_iInf_add`.
* `GradientFlows.measurable_rockafellarPotential`.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal

namespace GradientFlows

/-- **Infima over compact sets.** If `F` is lower semicontinuous on `A × Q` and `G` is continuous
on the compact `C ⊆ Q`, then `x ↦ inf_{q ∈ C} F(x, q) + G(q)` is lower semicontinuous. -/
theorem lowerSemicontinuous_iInf_add {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q]
    {C : Set Q} (hC : IsCompact C) {F : A × Q → ℝ} (hF : LowerSemicontinuous F) {G : Q → ℝ}
    (hG : ContinuousOn G C) :
    LowerSemicontinuous fun x ↦ ⨅ q ∈ C, ((F (x, q) + G q : ℝ) : EReal) := by
  intro x t ht
  obtain ⟨r, htr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 ht
  have hq : ∀ q ∈ C, r < F (x, q) + G q := fun q hq ↦
    EReal.coe_lt_coe_iff.1 (hr.trans_le (iInf₂_le q hq))
  have hP : ∀ q ∈ C, ∀ᶠ p : A × Q in 𝓝 (x, q), p.2 ∈ C → r < F (p.1, p.2) + G p.2 := by
    intro q hqC
    set δ := (F (x, q) + G q - r) / 2 with hδ
    have hδ0 : 0 < δ := by have := hq q hqC; rw [hδ]; linarith
    have h1 : ∀ᶠ p in 𝓝 (x, q), F (x, q) - δ < F p := hF (x, q) _ (by linarith)
    have h2 : ∀ᶠ q' in 𝓝 q, q' ∈ C → G q - δ < G q' :=
      eventually_nhdsWithin_iff.1 ((hG q hqC).eventually (lt_mem_nhds (by linarith)))
    have h2' : ∀ᶠ p : A × Q in 𝓝 (x, q), p.2 ∈ C → G q - δ < G p.2 :=
      (continuous_snd.tendsto (x, q)).eventually h2
    filter_upwards [h1, h2'] with p hp1 hp2 hpC
    have := hp2 hpC
    rw [hδ] at hp1 this
    linarith
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun x' q ↦ q ∈ C → r < F (x', q) + G q) hP] with x' hx'
  exact htr.trans_le (le_iInf₂ fun q hqC ↦ EReal.coe_le_coe_iff.2 (hx' q hqC hqC).le)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `toReal ∘ c` is lower semicontinuous for a lower semicontinuous real-valued `c`. -/
theorem lowerSemicontinuous_toReal {Z : Type*} [TopologicalSpace Z] {c : Z → ℝ≥0∞}
    (hc : LowerSemicontinuous c) (hfin : ∀ z, c z ≠ ⊤) :
    LowerSemicontinuous fun z ↦ (c z).toReal := by
  intro z t ht
  rcases lt_or_ge t 0 with h0 | h0
  · exact Eventually.of_forall fun z' ↦ h0.trans_le ENNReal.toReal_nonneg
  · have : ENNReal.ofReal t < c z := (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin z)).2 ht
    filter_upwards [hc z _ this] with z' hz'
    exact (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin z')).1 hz'

/-- **Rockafellar's potential is Borel** (Theorem 6.1.4, Step 1). -/
theorem measurable_rockafellarPotential [T2Space X] [T2Space Y] [MeasurableSpace X]
    [OpensMeasurableSpace X] {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (hfin : ∀ z, c z ≠ ⊤) {L : ℕ → Set (X × Y)} (hLmono : Monotone L)
    (hLc : ∀ m, IsCompact (L m)) (hLcont : ∀ m, ContinuousOn (fun z ↦ (c z).toReal) (L m))
    (z₀ : X × Y) : Measurable (rockafellarPotential c (⋃ m, L m) z₀) := by
  set c' : X × Y → ℝ := fun z ↦ (c z).toReal with hc'
  have hc'l : LowerSemicontinuous c' := lowerSemicontinuous_toReal hc hfin
  set C : ℕ → (k : ℕ) → Set (Fin (k + 1) → X × Y) :=
    fun m k ↦ (Set.pi univ fun _ ↦ L m) ∩ {q | q 0 = z₀} with hCdef
  have hCc : ∀ m k, IsCompact (C m k) := fun m k ↦
    (isCompact_univ_pi fun _ ↦ hLc m).inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  -- the decomposition `V = A + B`
  set A : (k : ℕ) → X × (Fin (k + 1) → X × Y) → ℝ := fun k p ↦
    c' (p.1, (p.2 (Fin.last k)).2) + ∑ i : Fin k, c' ((p.2 i.succ).1, (p.2 i.castSucc).2) with hA
  set B : (k : ℕ) → (Fin (k + 1) → X × Y) → ℝ := fun k q ↦
    -c' (q (Fin.last k)) - ∑ i : Fin k, c' (q i.castSucc) with hB
  have hAB : ∀ k x (q : Fin (k + 1) → X × Y), chainVal c' x q = A k (x, q) + B k q := by
    intro k x q
    simp only [chainVal, chainTail, hA, hB, Finset.sum_sub_distrib]
    ring
  have hAl : ∀ k, LowerSemicontinuous (A k) := fun k ↦ by
    refine LowerSemicontinuous.add (hc'l.comp (continuous_fst.prodMk
      ((continuous_apply _).comp continuous_snd).snd)) ?_
    exact lowerSemicontinuous_sum fun i _ ↦ hc'l.comp
      (((continuous_apply _).comp continuous_snd).fst.prodMk ((continuous_apply _).comp continuous_snd).snd)
  have hBc : ∀ m k, ContinuousOn (B k) (C m k) := fun m k ↦ by
    have hpt : ∀ j, ContinuousOn (fun q : Fin (k + 1) → X × Y ↦ c' (q j)) (C m k) := fun j ↦
      (hLcont m).comp (continuous_apply j).continuousOn fun q hq ↦ hq.1 j (mem_univ j)
    exact ((hpt _).neg).sub (continuousOn_finsetSum _ fun i _ ↦ hpt _)
  -- the infimum over all chains equals the double infimum over the compact pieces
  have heq : rockafellarPotential c (⋃ m, L m) z₀ = fun x ↦
      ⨅ (m : ℕ) (k : ℕ), ⨅ q ∈ C m k, ((A k (x, q) + B k q : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun m ↦ le_iInf fun k ↦ le_iInf₂ fun q hq ↦ ?_)
      (le_iInf fun k ↦ le_iInf fun q ↦ le_iInf fun hq ↦ ?_)
    · rw [← hAB]
      exact rockafellarPotential_le (fun i ↦ mem_iUnion.2 ⟨m, hq.1 i (mem_univ i)⟩) hq.2
    · choose mi hmi using fun i ↦ mem_iUnion.1 (hq.1 i)
      set m := Finset.univ.sup mi
      refine (iInf_le _ m).trans ((iInf_le _ k).trans ((iInf₂_le q ⟨fun i _ ↦
        hLmono (Finset.le_sup (Finset.mem_univ i)) (hmi i), hq.2⟩).trans_eq ?_))
      rw [hAB]
  rw [heq]
  refine Measurable.iInf fun m ↦ Measurable.iInf fun k ↦ ?_
  exact (lowerSemicontinuous_iInf_add (hCc m k) (hAl k) (hBc m k)).measurable

end GradientFlows
