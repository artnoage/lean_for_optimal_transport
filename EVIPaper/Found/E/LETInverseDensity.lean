module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETFarTarget
public import EVIPaper.Found.E.LETWeightedPlan

/-! codex. An ordinary marginal recovers the active part of its endpoint
by inverse-density weighting. The rest of the endpoint contributes its mass to entropy. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Points where the marginal density has a finite positive real value. -/
def activeSet (m μ : Measure X) : Set X := {x | (m.rnDeriv μ x).toReal ≠ 0}

theorem measurableSet_activeSet (m μ : Measure X) : MeasurableSet (activeSet m μ) :=
  ((Measure.measurable_rnDeriv m μ).ennreal_toReal (measurableSet_singleton 0)).compl

/-- Squared radius above an ordinary marginal. The fallback value is one.
For finite measures with `m ≪ μ` the marginal gives the fallback set mass zero. -/
noncomputable def inverseWeight (m μ : Measure X) (x : X) : ℝ :=
  if (m.rnDeriv μ x).toReal = 0 then 1 else (m.rnDeriv μ x).toReal⁻¹

theorem inverseWeight_pos (m μ : Measure X) (x : X) : 0 < inverseWeight m μ x := by
  unfold inverseWeight
  split_ifs with h
  · exact zero_lt_one
  · exact inv_pos.mpr (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h))

theorem measurable_inverseWeight (m μ : Measure X) : Measurable (inverseWeight m μ) :=
  Measurable.ite ((Measure.measurable_rnDeriv m μ).ennreal_toReal (measurableSet_singleton 0))
    measurable_const (Measure.measurable_rnDeriv m μ).ennreal_toReal.inv

variable {m μ : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure μ]

theorem withDensity_inverseWeight (h : m ≪ μ) :
    m.withDensity (fun x ↦ ENNReal.ofReal (inverseWeight m μ x)) = μ.restrict (activeSet m μ) := by
  let d := m.rnDeriv μ
  let u := fun x ↦ ENNReal.ofReal (inverseWeight m μ x)
  have hm : μ.withDensity d = m := Measure.withDensity_rnDeriv_eq m μ h
  calc
    m.withDensity u = (μ.withDensity d).withDensity u := congrArg (·.withDensity u) hm.symm
    _ = μ.withDensity (d * u) := (withDensity_mul μ (Measure.measurable_rnDeriv m μ)
      (measurable_inverseWeight m μ).ennreal_ofReal).symm
    _ = μ.withDensity ((activeSet m μ).indicator 1) := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top m μ] with x hx
      by_cases hz : d x = 0
      · have hx' : x ∉ activeSet m μ := by
          change ¬ (d x).toReal ≠ 0
          simp [hz]
        simp [Pi.mul_apply, hz, hx']
      · have hp : 0 < (d x).toReal := ENNReal.toReal_pos hz hx.ne
        have hx' : x ∈ activeSet m μ := hp.ne'
        rw [indicator_of_mem hx', Pi.one_apply, Pi.mul_apply]
        change d x * ENNReal.ofReal (if (d x).toReal = 0 then 1 else (d x).toReal⁻¹) = 1
        rw [ite_eq_right hp.ne', ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal hx.ne,
          ENNReal.mul_inv_cancel hz hx.ne]
    _ = μ.restrict (activeSet m μ) := withDensity_indicator_one (measurableSet_activeSet m μ)

theorem measure_compl_activeSet (h : m ≪ μ) : m (activeSet m μ)ᶜ = 0 := by
  have hac := withDensity_absolutelyContinuous'
    (μ := m) (measurable_inverseWeight m μ).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (inverseWeight_pos m μ x)).ne')
  rw [withDensity_inverseWeight h] at hac
  exact hac (by simp [Measure.restrict_apply (measurableSet_activeSet m μ).compl])

/-- Decompose the entropy into the contribution integrated against the marginal
and the mass of the endpoint left unrepresented by it, also for infinite entropy. -/
theorem klDiv_eq_inverseWeight_add_residual (h : m ≪ μ) :
    klDiv m μ = (∫⁻ x, weightedEntropy (inverseWeight m μ x) 1 ∂m) + μ (activeSet m μ)ᶜ := by
  have he := klDiv_eq_restrict_compl_add m μ (measurableSet_activeSet m μ).compl
    (measure_compl_activeSet h)
  rw [compl_compl, ← withDensity_inverseWeight h] at he
  have hu : IsFiniteMeasure (m.withDensity (fun x ↦ ENNReal.ofReal (inverseWeight m μ x))) := by
    rw [withDensity_inverseWeight h]
    infer_instance
  have hone : m.withDensity (fun _ : X ↦ ENNReal.ofReal (1 : ℝ)) = m := by simp
  have hfinite : IsFiniteMeasure (m.withDensity (fun _ : X ↦ ENNReal.ofReal (1 : ℝ))) := by
    rw [hone]
    infer_instance
  have hw := klDiv_withDensity_weights m (measurable_inverseWeight m μ)
    (measurable_const (a := (1 : ℝ))) (fun x ↦ (inverseWeight_pos m μ x).le)
    (fun _ ↦ zero_le_one) (fun x hx ↦ ((inverseWeight_pos m μ x).ne' hx).elim)
  rw [hone] at hw
  rw [he, hw]

end EVIPaper.LogEntropyTransport
