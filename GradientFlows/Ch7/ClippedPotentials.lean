module

public import GradientFlows.Ch6.Potentials
import Mathlib.Tactic

/-!
# Optimality with continuous finite costs and arbitrary marginals

Symmetrically truncating a Rockafellar potential and its transform yields integrable dual tests
even when the individual marginals have no finite moments. This gives the marginal generality
needed for AGS, *Gradient Flows*, second edition (2008), Proposition 7.1.3, p. 153. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GradientFlows

private theorem continuous_csub_const {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ≥0∞}
    (hf : Continuous f) (hfin : ∀ z, f z ≠ ⊤) (a : EReal) :
    Continuous (fun z ↦ csub (f z) a) := by
  simp only [csub_of_ne_top (hfin _), ← EReal.coe_ennreal_toReal (hfin _)]
  induction a using EReal.rec with
  | bot => simpa only [EReal.coe_sub_bot] using (continuous_const : Continuous (fun _ : Z ↦ (⊤ : EReal)))
  | top => simpa only [EReal.sub_top] using (continuous_const : Continuous (fun _ : Z ↦ (⊥ : EReal)))
  | coe a =>
    simp only [← EReal.coe_sub]
    exact continuous_coe_real_ereal.comp
      ((ENNReal.continuousOn_toReal.comp_continuous hf hfin).sub continuous_const)

/-- The c-transform is upper semicontinuous for every finite continuous cost. -/
theorem upperSemicontinuous_cTransform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : Continuous c) (hfin : ∀ z, c z ≠ ⊤) (u : X → EReal) :
    UpperSemicontinuous (cTransform c u) :=
  upperSemicontinuous_iInf fun x ↦
    (continuous_csub_const (hc.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hfin (x, y)) (u x)).upperSemicontinuous

private noncomputable def clipped (n : ℕ) (u : EReal) : ℝ :=
  if u = ⊥ then -(n : ℝ) else if u = ⊤ then n else max (-n : ℝ) (min n u.toReal)

private theorem measurable_clipped (n : ℕ) : Measurable (clipped n) := by
  unfold clipped
  exact measurable_const.ite (measurableSet_singleton _) (measurable_const.ite
    (measurableSet_singleton _) (measurable_const.max (measurable_const.min measurable_id.ereal_toReal)))

private theorem clipped_bounds (n : ℕ) (u : EReal) : -(n : ℝ) ≤ clipped n u ∧ clipped n u ≤ n := by
  unfold clipped
  split_ifs <;> constructor <;> grind [Nat.cast_nonneg]

private theorem integrable_clipped {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {u : A → EReal} (hu : Measurable u) (n : ℕ) : Integrable (fun x ↦ clipped n (u x)) μ := by
  refine Integrable.of_bound ((measurable_clipped n).comp hu).aestronglyMeasurable n ?_
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, abs_le] using clipped_bounds n (u x)

private theorem clipped_coe (n : ℕ) (a : ℝ) :
    clipped n a = max (-n : ℝ) (min n a) := by simp [clipped]

private theorem clipped_add_le {a b : EReal} {r : ℝ} (hr : 0 ≤ r) (h : a + b ≤ r) (n : ℕ) :
    clipped n a + clipped n b ≤ r := by
  have h₁ := clipped_bounds n a
  have h₂ := clipped_bounds n b
  induction a using EReal.rec with
  | bot =>
    rw [show clipped n ⊥ = -(n : ℝ) by simp [clipped]]
    linarith [h₂.2]
  | top =>
    induction b using EReal.rec with
    | bot => simp [clipped, hr]
    | coe b => simp at h
    | top => simp at h
  | coe a =>
    induction b using EReal.rec with
    | bot =>
      rw [show clipped n ⊥ = -(n : ℝ) by simp [clipped]]
      linarith [h₁.2]
    | top => simp at h
    | coe b =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
      rw [clipped_coe, clipped_coe]
      grind [Nat.cast_nonneg]

private theorem clipped_add_nonneg {a b : ℝ} (h : 0 ≤ a + b) (n : ℕ) :
    0 ≤ clipped n a + clipped n b := by rw [clipped_coe, clipped_coe]; grind [Nat.cast_nonneg]

private theorem eventually_clipped_coe (a : ℝ) : ∀ᶠ n : ℕ in atTop, clipped n a = a := by
  obtain ⟨N, hN⟩ := exists_nat_ge |a|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := abs_le.1 (hN.trans (Nat.cast_le.2 hn))
  rw [clipped_coe, min_eq_right h.2, max_eq_right h.1]

/-- Every plan concentrated on a c-monotone set is optimal for a continuous finite cost.
The marginals may have infinite moments. -/
theorem mem_optimalPlans_of_cMonotone_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [SecondCountableTopologyEither X Y]
    {c : X × Y → ℝ≥0∞} (hc : Continuous c) (hfin : ∀ z, c z ≠ ⊤)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)}
    (hγ : γ ∈ transportPlans μ ν) {Γ : Set (X × Y)}
    (hfull : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ Γ) (hΓ : CMonotone c Γ) :
    γ ∈ optimalPlans c μ ν := by
  obtain ⟨z₀, hz₀⟩ := hfull.exists
  obtain ⟨u, huc, _, hut, _, hub, hue⟩ := exists_rockafellar_potential hfin hΓ hz₀
  let v := cTransform c u
  have hu : Measurable u := by
    obtain ⟨w, hw⟩ := huc
    rw [hw]
    exact (upperSemicontinuous_iInf fun y ↦
      (continuous_csub_const (hc.comp (continuous_id.prodMk continuous_const))
        (fun x ↦ hfin (x, y)) (w y)).upperSemicontinuous).measurable
  have hv : Measurable v := (upperSemicontinuous_cTransform hc hfin u).measurable
  have hrep (z : X × Y) (hz : z ∈ Γ) :
      ∃ a b : ℝ, u z.1 = a ∧ v z.2 = b ∧ a + b = (c z).toReal := by
    have H := hue z hz
    rw [← EReal.coe_ennreal_toReal (hfin z)] at H
    obtain ⟨hb, ht, he⟩ := EReal.finite_of_add_eq (hub z hz) (hut _) H
    exact ⟨_, _, (EReal.coe_toReal (hut _) (hub z hz)).symm,
      (EReal.coe_toReal ht hb).symm, by linarith [he]⟩
  let F (n : ℕ) (z : X × Y) := clipped n (u z.1) + clipped n (v z.2)
  have hm (n : ℕ) : Measurable (F n) :=
    ((measurable_clipped n).comp (hu.comp measurable_fst)).add
      ((measurable_clipped n).comp (hv.comp measurable_snd))
  have hlim : ∀ᵐ z ∂(γ : Measure (X × Y)),
      Tendsto (fun n ↦ ENNReal.ofReal (F n z)) atTop (𝓝 (c z)) := by
    filter_upwards [hfull] with z hz
    obtain ⟨a, b, ha, hb, he⟩ := hrep z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_clipped_coe a, eventually_clipped_coe b] with n h₁ h₂
    simp only [F, ha, hb, h₁, h₂, he, ENNReal.ofReal_toReal (hfin z)]
  have hbound (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂(γ : Measure (X × Y)))
      ≤ kantorovichCost c μ ν := by
    have huI := integrable_clipped (μ : Measure X) hu n
    have hvI := integrable_clipped (ν : Measure Y) hv n
    have hI : Integrable (F n) (γ : Measure (X × Y)) :=
      ((hγ.1 ▸ huI).comp_measurable measurable_fst).add
        ((hγ.2 ▸ hvI).comp_measurable measurable_snd)
    have h0 : 0 ≤ᵐ[(γ : Measure (X × Y))] F n := by
      filter_upwards [hfull] with z hz
      obtain ⟨a, b, ha, hb, he⟩ := hrep z hz
      simpa only [F, ha, hb, Pi.zero_apply] using
        clipped_add_nonneg (he.symm ▸ (c z).toReal_nonneg) n
    rw [← ofReal_integral_eq_lintegral_ofReal hI h0,
      integral_fst_add_snd_of_integrable hγ huI hvI]
    apply ofReal_integral_add_integral_le_kantorovichCost huI hvI
    intro x y
    rw [← EReal.coe_ennreal_toReal (hfin _), EReal.coe_le_coe_iff]
    apply clipped_add_le ENNReal.toReal_nonneg
    rw [EReal.coe_ennreal_toReal (hfin _)]
    exact add_cTransform_le c u x y
  refine ⟨hγ, le_antisymm ?_ (kantorovichCost_le_planCost hγ)⟩
  calc planCost c γ = ∫⁻ z, atTop.liminf (fun n ↦ ENNReal.ofReal (F n z))
        ∂(γ : Measure (X × Y)) := lintegral_congr_ae (hlim.mono fun _ h ↦ h.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le fun n ↦ (hm n).ennreal_ofReal
    _ ≤ kantorovichCost c μ ν := by
      simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hbound)

end GradientFlows
