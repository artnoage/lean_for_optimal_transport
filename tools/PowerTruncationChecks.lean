/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec8.PowerEnergy

/-! codex. Concrete tests at the half-tail threshold, at zero tail, and with a
singular input. The domain test includes a zero-weight highest-index term. -/
namespace PowerTruncationChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec8 MeasureTheory Set Filter
open scoped ENNReal

private noncomputable def twoAtoms : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

private instance : IsProbabilityMeasure twoAtoms := ⟨by
  simp [twoAtoms, Measure.add_apply, Measure.smul_apply]
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private noncomputable def ν : SHKMeasure ℝ := ⟨⟨twoAtoms, inferInstance⟩⟩
private theorem weights (_ : Unit) : (0 : ℝ) ≤ 1 := zero_le_one
private theorem powers (_ : Unit) : (1 : ℝ) ≤ 2 := by norm_num
private theorem active : ∃ _ : Unit, (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 := ⟨(), by norm_num, by norm_num⟩

private noncomputable def energy (m : Measure ℝ) [SigmaFinite m] :=
  powerRelaxedEnergy m (α := fun _ : Unit ↦ (1 : ℝ)) (p := fun _ ↦ (2 : ℝ))
    (by norm_num) (by norm_num)

private theorem tail : (ν.toProbabilityMeasure : Measure ℝ) ({0} : Set ℝ)ᶜ = 2⁻¹ := by
  change twoAtoms _ = _
  simp [twoAtoms, Measure.add_apply, Measure.smul_apply]

private theorem ht : (ν.toProbabilityMeasure : Measure ℝ) ({0} : Set ℝ)ᶜ < 1 := by
  rw [tail]; norm_num

private noncomputable def kept := ν.normalizedRestrict (measurableSet_singleton 0) ht

private theorem self_finite : ν.toHKMeasure ∈ dom (energy twoAtoms) := by
  apply (powerRelaxedEnergy_mem_dom_iff_memLp twoAtoms weights
    powers (P := 2) (by norm_num) (fun _ ↦ le_rfl)
    ⟨(), by norm_num, rfl⟩ ν.toHKMeasure).mpr
  refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
  have hd : measureDensity ν.toHKMeasure twoAtoms =ᵐ[twoAtoms] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Measure.rnDeriv_self twoAtoms] with x hx
    change (twoAtoms.rnDeriv twoAtoms x).toReal = 1
    simp [hx]
  exact (memLp_congr_ae hd).mpr (memLp_const 1)


/-- A full half of a finite-energy probability can be discarded at the printed endpoint. -/
example : kept.toHKMeasure ∈ dom (energy twoAtoms) ∧
    (energy twoAtoms kept.toHKMeasure).toReal ≤ 4 * (energy twoAtoms ν.toHKMeasure).toReal := by
  have hh : ((ν.toProbabilityMeasure : Measure ℝ) ({0} : Set ℝ)ᶜ).toReal ≤ 1 / 2 := by
    rw [tail]; norm_num
  have h := sub_eq_cut_measure twoAtoms weights
    powers active
    (P := 2) (fun _ ↦ le_rfl) ν (measurableSet_singleton 0) hh self_finite
  refine ⟨h.1, ?_⟩
  have hu := h.2.1.trans (h.2.2.1.trans h.2.2.2.1)
  norm_num [energy, kept] at hu ⊢
  exact hu

/-- Without absolute continuity the energy is infinite, even though the density
still has finite quadratic norm on the reference atom. -/
example : energy (Measure.dirac (0 : ℝ)) ν.toHKMeasure = ⊤ := by
  by_contra hn
  have hdom : ν.toHKMeasure ∈ dom (energy (Measure.dirac (0 : ℝ))) := lt_top_iff_ne_top.mpr hn
  have hac := ((powerRelaxedEnergy_mem_dom_iff_memLp (Measure.dirac (0 : ℝ))
    weights
    powers (P := 2) (by norm_num) (fun _ ↦ le_rfl)
    ⟨(), by norm_num, rfl⟩ ν.toHKMeasure).mp hdom).1
  have hnull := hac (s := ({0} : Set ℝ)ᶜ) (by simp)
  change (ν.toProbabilityMeasure : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 at hnull
  rw [tail] at hnull
  norm_num at hnull

/-- Conditioning the two-atom law on its first atom doubles its own quadratic energy. -/
example : energy twoAtoms kept.toHKMeasure = (2 : EReal) := by
  have h := powerEnergy_normalizedRestrict_eq_integral twoAtoms weights powers active ν
    Measure.AbsolutelyContinuous.rfl (measurableSet_singleton 0) ht
  change powerRelaxedEnergy twoAtoms weights powers kept.toHKMeasure = _
  unfold kept
  rw [h.2.2]
  have hm : twoAtoms {0} = 2⁻¹ := by simp [twoAtoms, Measure.add_apply, Measure.smul_apply]
  change (↑(∫⁻ x in ({0} : Set ℝ), ENNReal.ofReal (powerE (fun _ : Unit ↦ 1) (fun _ ↦ 2)
    (measureDensity ν.toHKMeasure twoAtoms x / (twoAtoms {0}).toReal)) ∂twoAtoms) : EReal) = 2
  have hD : ∀ᵐ x ∂twoAtoms.restrict {0}, measureDensity ν.toHKMeasure twoAtoms x = 1 := by
    apply ae_restrict_of_ae
    filter_upwards [Measure.rnDeriv_self twoAtoms] with x hx
    change (twoAtoms.rnDeriv twoAtoms x).toReal = 1
    simp [hx]
  have he : (∫⁻ x in ({0} : Set ℝ), ENNReal.ofReal (powerE (fun _ : Unit ↦ 1) (fun _ ↦ 2)
      (measureDensity ν.toHKMeasure twoAtoms x / (twoAtoms {0}).toReal)) ∂twoAtoms) =
      ∫⁻ _ in ({0} : Set ℝ), (4 : ℝ≥0∞) ∂twoAtoms := by
    apply lintegral_congr_ae
    filter_upwards [hD] with x hx
    norm_num [hx, hm, powerE]
  have hmul : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)).mp
    norm_num [ENNReal.toReal_mul]
  rw [he, lintegral_const, Measure.restrict_apply_univ, hm, hmul]
  exact ENNReal.toEReal_ofNat 2

/-- The all-mass restriction has factor one even when the initial energy is infinite. -/
example (m : Measure ℝ) [SigmaFinite m] :
    energy m (ν.normalizedRestrict MeasurableSet.univ (by simp)).toHKMeasure ≤ energy m ν.toHKMeasure := by
  simpa [energy] using powerEnergy_normalizedRestrict_le m
    weights
    powers active
    (P := 2) (fun _ ↦ le_rfl) ν MeasurableSet.univ (by simp)

/-- A vanishing coefficient can share the largest exponent with an active one. -/
example {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) :
    μ ∈ dom (powerRelaxedEnergy m (α := fun i : Bool ↦ if i then (0 : ℝ) else 1)
      (p := fun _ ↦ (3 : ℝ) / 2) (by intro i; cases i <;> norm_num) (by norm_num)) ↔
      (μ.toFiniteMeasure : Measure X) ≪ m ∧ MemLp (measureDensity μ m) (ENNReal.ofReal (3 / 2)) m := by
  apply powerRelaxedEnergy_mem_dom_iff_memLp m _ _ (by norm_num) (fun _ ↦ le_rfl)
  exact ⟨false, by norm_num, rfl⟩

end PowerTruncationChecks
