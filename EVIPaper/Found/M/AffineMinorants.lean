module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Lower semicontinuity of a nonnegative convex integral with a fixed finite reference measure.
Proofs by claude. Integrated by codex. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction BigOperators

namespace EVIPaper.LSC

section Scalar

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The largest of finitely many reals. -/
noncomputable def vmax (v : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v

theorem le_vmax (v : ι → ℝ) (j : ι) : v j ≤ vmax v :=
  Finset.le_sup' v (Finset.mem_univ j)

theorem vmax_le {v : ι → ℝ} {c : ℝ} (h : ∀ j, v j ≤ c) : vmax v ≤ c :=
  Finset.sup'_le _ _ fun j _ ↦ h j

theorem exists_eq_vmax (v : ι → ℝ) : ∃ j, v j = vmax v := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨j, hj.symm⟩

/-- Unnormalised soft weight: positive only for indices within `η` of the maximum. -/
noncomputable def softU (η : ℝ) (v : ι → ℝ) (j : ι) : ℝ := max (v j - vmax v + η) 0

theorem softU_nonneg (η : ℝ) (v : ι → ℝ) (j : ι) : 0 ≤ softU η v j := le_max_right _ _

theorem softU_le {η : ℝ} (hη : 0 ≤ η) (v : ι → ℝ) (j : ι) : softU η v j ≤ η :=
  max_le (by linarith [le_vmax v j]) hη

theorem le_sum_softU {η : ℝ} (v : ι → ℝ) : η ≤ ∑ j, softU η v j := by
  obtain ⟨j, hj⟩ := exists_eq_vmax v
  calc η = v j - vmax v + η := by rw [hj]; ring
    _ ≤ softU η v j := le_max_left _ _
    _ ≤ ∑ i, softU η v i :=
      Finset.single_le_sum (fun i _ ↦ softU_nonneg η v i) (Finset.mem_univ j)

theorem softU_mul_ge (η : ℝ) (v : ι → ℝ) (j : ι) :
    softU η v j * (vmax v - η) ≤ softU η v j * v j := by
  rcases le_total (v j - vmax v + η) 0 with h | h
  · simp [softU, max_eq_right h]
  · exact mul_le_mul_of_nonneg_left (by linarith) (softU_nonneg η v j)

/-- Normalised soft weights. -/
noncomputable def softW (η : ℝ) (v : ι → ℝ) (j : ι) : ℝ := softU η v j / ∑ i, softU η v i

theorem softW_nonneg {η : ℝ} (hη : 0 < η) (v : ι → ℝ) (j : ι) : 0 ≤ softW η v j :=
  div_nonneg (softU_nonneg η v j) (hη.le.trans (le_sum_softU v))

theorem sum_softW {η : ℝ} (hη : 0 < η) (v : ι → ℝ) : ∑ j, softW η v j = 1 := by
  have hZ : 0 < ∑ i, softU η v i := hη.trans_le (le_sum_softU v)
  simp only [softW, ← Finset.sum_div]
  exact div_self hZ.ne'

theorem softW_le_one {η : ℝ} (hη : 0 < η) (v : ι → ℝ) (j : ι) : softW η v j ≤ 1 := by
  rw [← sum_softW hη v]
  exact Finset.single_le_sum (fun i _ ↦ softW_nonneg hη v i) (Finset.mem_univ j)

theorem vmax_sub_le_sum_softW {η : ℝ} (hη : 0 < η) (v : ι → ℝ) :
    vmax v - η ≤ ∑ j, softW η v j * v j := by
  have hZ : 0 < ∑ i, softU η v i := hη.trans_le (le_sum_softU v)
  have h : (∑ i, softU η v i) * (vmax v - η) ≤ ∑ j, softU η v j * v j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ softU_mul_ge η v j
  have h2 : ∑ j, softW η v j * v j = (∑ j, softU η v j * v j) / ∑ i, softU η v i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [softW]; ring
  rw [h2, le_div_iff₀ hZ]
  linarith

/-- Any convex combination is at most the maximum. -/
theorem sum_mul_le_vmax {w v : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) :
    ∑ j, w j * v j ≤ vmax v := by
  calc ∑ j, w j * v j ≤ ∑ j, w j * vmax v :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_vmax v j) (hw j)
    _ = vmax v := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Stability of the soft selection: weights computed from `g` applied to `v`. -/
theorem vmax_sub_le_sum_softW_of_close {η : ℝ} (hη : 0 < η) (v g : ι → ℝ) :
    vmax v - η - 2 * ∑ j, |v j - g j| ≤ ∑ j, softW η g j * v j := by
  set D := ∑ j, |v j - g j| with hD
  have hDj (j : ι) : |v j - g j| ≤ D :=
    Finset.single_le_sum (f := fun j ↦ |v j - g j|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h1 : vmax v ≤ vmax g + D :=
    vmax_le fun j ↦ by linarith [le_vmax g j, le_abs_self (v j - g j), hDj j]
  have h2 : ∑ j, softW η g j * g j - D ≤ ∑ j, softW η g j * v j := by
    have : ∑ j, softW η g j * g j - ∑ j, softW η g j * v j ≤ D := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hw0 := softW_nonneg hη g j
      have hw1 := softW_le_one hη g j
      have habs : g j - v j ≤ |v j - g j| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [abs_nonneg (v j - g j)]
    linarith
  linarith [vmax_sub_le_sum_softW hη g]

end Scalar

section Weights

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_vmax {g : ι → X → ℝ} (hg : ∀ j, Continuous (g j)) :
    Continuous fun x ↦ vmax fun i ↦ g i x := by
  unfold vmax
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hg i

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_softW {η : ℝ} (hη : 0 < η) {g : ι → X → ℝ} (hg : ∀ j, Continuous (g j))
    (j : ι) : Continuous fun x ↦ softW η (fun i ↦ g i x) j := by
  have hU : ∀ i, Continuous fun x ↦ softU η (fun k ↦ g k x) i := fun i ↦
    (((hg i).sub (continuous_vmax hg)).add continuous_const).max continuous_const
  unfold softW
  exact (hU j).div (continuous_finsetSum _ fun i _ ↦ hU i)
    fun x ↦ (hη.trans_le (le_sum_softU _)).ne'

/-- Bounded continuous soft weights built from bounded continuous functions. -/
noncomputable def contW (η : ℝ) (hη : 0 < η) (g : ι → X →ᵇ ℝ) (j : ι) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ softW η (fun i ↦ g i x) j)
    (continuous_softW hη (fun i ↦ (g i).continuous) j) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (softW_nonneg hη _ j)]
      exact softW_le_one hη _ j

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem contW_apply (η : ℝ) (hη : 0 < η) (g : ι → X →ᵇ ℝ) (j : ι) (x : X) :
    contW η hη g j x = softW η (fun i ↦ g i x) j := rfl

theorem abs_vmax_le (v : ι → ℝ) : |vmax v| ≤ ∑ j, |v j| := by
  obtain ⟨j, hj⟩ := exists_eq_vmax v
  rw [← hj]
  exact Finset.single_le_sum (f := fun j ↦ |v j|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem measurable_vmax {ℓ : ι → X → ℝ} (hm : ∀ j, Measurable (ℓ j)) :
    Measurable fun x ↦ vmax fun j ↦ ℓ j x := by
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (f := ℓ) fun j _ ↦ hm j
  have he : (fun x ↦ vmax fun j ↦ ℓ j x) = Finset.univ.sup' Finset.univ_nonempty ℓ := by
    funext x
    simp only [vmax, Finset.sup'_apply]
  rw [he]
  exact h

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem integrable_vmax {σ : Measure X} {ℓ : ι → X → ℝ} (hm : ∀ j, Measurable (ℓ j))
    (hℓ : ∀ j, Integrable (ℓ j) σ) : Integrable (fun x ↦ vmax fun j ↦ ℓ j x) σ := by
  refine Integrable.mono' (g := fun x ↦ ∑ j, |ℓ j x|)
    (integrable_finsetSum Finset.univ fun j _ ↦ (hℓ j).abs)
    (measurable_vmax hm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_vmax_le _

/-- Continuous convex weights nearly selecting the largest of finitely many integrable
functions, in the integrated sense. -/
theorem exists_weights [NormalSpace X] [BorelSpace X] (σ : Measure X) [IsFiniteMeasure σ] [σ.WeaklyRegular]
    (ℓ : ι → X → ℝ) (hm : ∀ j, Measurable (ℓ j)) (hℓ : ∀ j, Integrable (ℓ j) σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → X →ᵇ ℝ, (∀ j x, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      ∫ x, vmax (fun j ↦ ℓ j x) ∂σ - ε ≤ ∫ x, ∑ j, w j x * ℓ j x ∂σ := by
  have hmpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hS : 0 ≤ σ.real univ := measureReal_nonneg
  have hη : 0 < ε / (2 * (σ.real univ + 1)) := by positivity
  have hδ : 0 < ε / (4 * Fintype.card ι) := by positivity
  choose g hg hgi using fun j ↦ (hℓ j).exists_boundedContinuous_integral_sub_le hδ
  refine ⟨contW _ hη g, fun j x ↦ softW_nonneg hη _ j, fun x ↦ sum_softW hη _, ?_⟩
  have hdiff : ∀ j, Integrable (fun x ↦ |ℓ j x - g j x|) σ := fun j ↦ ((hℓ j).sub (hgi j)).abs
  have hdj : ∀ j, ∫ x, |ℓ j x - g j x| ∂σ ≤ ε / (4 * Fintype.card ι) := fun j ↦ by
    simpa only [Real.norm_eq_abs] using hg j
  have hrhs : Integrable (fun x ↦ ∑ j, contW _ hη g j x * ℓ j x) σ :=
    integrable_finsetSum _ fun j _ ↦ (hℓ j).bdd_mul (c := 1)
      (contW _ hη g j).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [contW_apply, Real.norm_eq_abs, abs_of_nonneg (softW_nonneg hη _ j)]
        exact softW_le_one hη _ j)
  have hsum : Integrable (fun x ↦ ∑ j, |ℓ j x - g j x|) σ :=
    integrable_finsetSum _ fun j _ ↦ hdiff j
  have hv := integrable_vmax hm hℓ
  have hlhs : Integrable (fun x ↦ vmax (fun j ↦ ℓ j x) - ε / (2 * (σ.real univ + 1)) -
      2 * ∑ j, |ℓ j x - g j x|) σ :=
    (hv.sub (integrable_const _)).sub (hsum.const_mul 2)
  have h := integral_mono hlhs hrhs fun x ↦
    vmax_sub_le_sum_softW_of_close hη (fun j ↦ ℓ j x) (fun j ↦ g j x)
  rw [integral_sub (f := fun x ↦ vmax (fun j ↦ ℓ j x) - ε / (2 * (σ.real univ + 1)))
      (g := fun x ↦ 2 * ∑ j, |ℓ j x - g j x|) (hv.sub (integrable_const _)) (hsum.const_mul 2),
    integral_sub (f := fun x ↦ vmax (fun j ↦ ℓ j x))
      (g := fun _ ↦ ε / (2 * (σ.real univ + 1))) hv (integrable_const _),
    integral_const, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hdiff j, smul_eq_mul] at h
  have h1 : ∑ j, ∫ x, |ℓ j x - g j x| ∂σ ≤ Fintype.card ι * (ε / (4 * Fintype.card ι)) := by
    calc ∑ j, ∫ x, |ℓ j x - g j x| ∂σ ≤ ∑ _j : ι, ε / (4 * Fintype.card ι) :=
          Finset.sum_le_sum fun j _ ↦ hdj j
      _ = Fintype.card ι * (ε / (4 * Fintype.card ι)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card ι : ℝ) * (ε / (4 * Fintype.card ι)) = ε / 4 := by
    field_simp
  have h3 : σ.real univ * (ε / (2 * (σ.real univ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Weights

section Decomp

variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The real Radon–Nikodym density of `μ` with respect to `ν`. -/
noncomputable def dens (x : X) : ℝ := (μ.rnDeriv ν x).toReal

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem measurable_dens : Measurable (dens μ ν) := (Measure.measurable_rnDeriv μ ν).ennreal_toReal

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem dens_nonneg (x : X) : 0 ≤ dens μ ν x := ENNReal.toReal_nonneg

omit [IsFiniteMeasure ν] in
theorem integrable_dens : Integrable (dens μ ν) ν := Measure.integrable_toReal_rnDeriv

/-- A measurable set carrying `ν` and null for the singular part of `μ`. -/
def carrier : Set X := (Measure.mutuallySingular_singularPart μ ν).nullSet

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem measurableSet_carrier : MeasurableSet (carrier μ ν) :=
  Measure.MutuallySingular.measurableSet_nullSet _

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ae_mem_carrier : ∀ᵐ x ∂ν, x ∈ carrier μ ν :=
  mem_ae_iff.mpr (Measure.mutuallySingular_singularPart μ ν).measure_compl_nullSet

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ae_notMem_carrier : ∀ᵐ x ∂(μ.singularPart ν), x ∉ carrier μ ν :=
  mem_ae_iff.mpr (by
    have h := (Measure.mutuallySingular_singularPart μ ν).measure_nullSet
    have e : {x | x ∉ carrier μ ν}ᶜ = carrier μ ν := by ext x; simp
    rw [e]; exact h)

/-- The affine integrand `p·ρ + q` on the carrier of `ν` and `p` off it. -/
noncomputable def lin (p q : ℝ) (x : X) : ℝ :=
  (carrier μ ν).indicator (fun x ↦ p * dens μ ν x + q) x + (carrier μ ν)ᶜ.indicator (fun _ ↦ p) x

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem measurable_lin (p q : ℝ) : Measurable (lin μ ν p q) :=
  ((((measurable_dens μ ν).const_mul p).add_const q).indicator (measurableSet_carrier μ ν)).add
    (measurable_const.indicator (measurableSet_carrier μ ν).compl)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem lin_of_mem {x : X} (hx : x ∈ carrier μ ν) (p q : ℝ) :
    lin μ ν p q x = p * dens μ ν x + q := by
  simp [lin, hx]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem lin_of_notMem {x : X} (hx : x ∉ carrier μ ν) (p q : ℝ) : lin μ ν p q x = p := by
  simp [lin, hx]

theorem integrable_of_bdd {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (τ : Measure X) [IsFiniteMeasure τ] : Integrable f τ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)

/-- Integration against `μ` through its Lebesgue decomposition with respect to `ν`. -/
theorem integral_eq_singular_add {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ.singularPart ν) + ∫ x, f x * dens μ ν x ∂ν := by
  conv_lhs => rw [Measure.haveLebesgueDecomposition_add μ ν]
  rw [integral_add_measure (integrable_of_bdd hf hC _) (integrable_of_bdd hf hC _),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
      (Measure.rnDeriv_lt_top μ ν)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [dens, mul_comm])

omit [IsFiniteMeasure ν] in
theorem integrable_mul_dens {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ f x * dens μ ν x) ν :=
  (integrable_dens μ ν).bdd_mul (c := C) hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integrable_mul_lin {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (p q : ℝ) : Integrable (fun x ↦ f x * lin μ ν p q x) (μ.singularPart ν + ν) := by
  refine integrable_add_measure.mpr ⟨?_, ?_⟩
  · refine (integrable_of_bdd (hf.mul_const p) (C := C * |p|) (fun x ↦ ?_) _).congr ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg p)
    · filter_upwards [ae_notMem_carrier μ ν] with x hx
      rw [lin_of_notMem μ ν hx]
  · refine (((integrable_mul_dens μ ν hf hC).const_mul p).add
      ((integrable_of_bdd hf hC ν).const_mul q)).congr ?_
    filter_upwards [ae_mem_carrier μ ν] with x hx
    rw [lin_of_mem μ ν hx]
    simp only [Pi.add_apply]
    ring

/-- The pairing of a bounded test function with the affine integrand. -/
theorem integral_mul_lin {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (p q : ℝ) :
    ∫ x, f x * lin μ ν p q x ∂(μ.singularPart ν + ν) = p * ∫ x, f x ∂μ + q * ∫ x, f x ∂ν := by
  have hi := integrable_add_measure.mp (integrable_mul_lin μ ν hf hC p q)
  rw [integral_add_measure hi.1 hi.2, integral_eq_singular_add μ ν hf hC]
  have h1 : ∫ x, f x * lin μ ν p q x ∂(μ.singularPart ν) = p * ∫ x, f x ∂(μ.singularPart ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_notMem_carrier μ ν] with x hx
    rw [lin_of_notMem μ ν hx, mul_comm]
  have h2 : ∫ x, f x * lin μ ν p q x ∂ν =
      p * ∫ x, f x * dens μ ν x ∂ν + q * ∫ x, f x ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_mul_dens μ ν hf hC).const_mul p)
        ((integrable_of_bdd hf hC ν).const_mul q)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_carrier μ ν] with x hx
    rw [lin_of_mem μ ν hx]
    ring
  rw [h1, h2]
  ring

end Decomp

section Dual

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν] (p q : ℕ → ℝ)

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem integrable_lin (μ : Measure X) [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable (lin μ ν a b) (μ.singularPart ν + ν) := by
  simpa only [one_mul] using integrable_mul_lin μ ν (f := fun _ ↦ (1 : ℝ)) measurable_const
    (C := 1) (fun _ ↦ by simp) a b

/-- The value obtained from the first `n + 1` affine minorants. -/
noncomputable def trunc (n : ℕ) (μ : Measure X) : ℝ :=
  ∫ x, vmax (fun j : Fin (n + 1) ↦ p j * dens μ ν x + q j) ∂ν +
    vmax (fun j : Fin (n + 1) ↦ p j) * (μ.singularPart ν).real univ

/-- The dual pairing attached to continuous weights. -/
noncomputable def pairing (n : ℕ) (w : Fin (n + 1) → X →ᵇ ℝ) (μ : Measure X) : ℝ :=
  ∑ j : Fin (n + 1), (p j * ∫ x, w j x ∂μ + q j * ∫ x, w j x ∂ν)

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem integral_vmax_lin (n : ℕ) (μ : Measure X) [IsFiniteMeasure μ] :
    ∫ x, vmax (fun j : Fin (n + 1) ↦ lin μ ν (p j) (q j) x) ∂(μ.singularPart ν + ν) =
      trunc ν p q n μ := by
  have hi := integrable_add_measure.mp (integrable_vmax
    (fun j : Fin (n + 1) ↦ measurable_lin μ ν (p j) (q j))
    (fun j : Fin (n + 1) ↦ integrable_lin ν μ (p j) (q j)))
  rw [integral_add_measure hi.1 hi.2, trunc, add_comm]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_mem_carrier μ ν] with x hx
    simp only [lin_of_mem μ ν hx]
  · have : ∫ x, vmax (fun j : Fin (n + 1) ↦ lin μ ν (p j) (q j) x) ∂(μ.singularPart ν) =
        ∫ _x, vmax (fun j : Fin (n + 1) ↦ p j) ∂(μ.singularPart ν) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_notMem_carrier μ ν] with x hx
      simp only [lin_of_notMem μ ν hx]
    rw [this, integral_const, smul_eq_mul, mul_comm]

theorem pairing_eq_integral (n : ℕ) (w : Fin (n + 1) → X →ᵇ ℝ) (μ : Measure X)
    [IsFiniteMeasure μ] :
    pairing ν p q n w μ =
      ∫ x, ∑ j : Fin (n + 1), w j x * lin μ ν (p j) (q j) x ∂(μ.singularPart ν + ν) := by
  have hb (j : Fin (n + 1)) (x : X) : |w j x| ≤ ‖w j‖ := by
    rw [← Real.norm_eq_abs]; exact (w j).norm_coe_le_norm x
  rw [integral_finsetSum _ fun j _ ↦
    integrable_mul_lin μ ν (w j).continuous.measurable (hb j) (p j) (q j)]
  exact Finset.sum_congr rfl fun j _ ↦
    (integral_mul_lin μ ν (w j).continuous.measurable (hb j) (p j) (q j)).symm

/-- Every dual pairing with convex weights is bounded by the truncated value. -/
theorem pairing_le_trunc (n : ℕ) (w : Fin (n + 1) → X →ᵇ ℝ) (hw : ∀ j x, 0 ≤ w j x)
    (hsum : ∀ x, ∑ j, w j x = 1) (μ : Measure X) [IsFiniteMeasure μ] :
    pairing ν p q n w μ ≤ trunc ν p q n μ := by
  have hb (j : Fin (n + 1)) (x : X) : |w j x| ≤ ‖w j‖ := by
    rw [← Real.norm_eq_abs]; exact (w j).norm_coe_le_norm x
  rw [pairing_eq_integral, ← integral_vmax_lin]
  refine integral_mono (integrable_finsetSum _ fun j _ ↦
    integrable_mul_lin μ ν (w j).continuous.measurable (hb j) (p j) (q j))
    (integrable_vmax (fun j : Fin (n + 1) ↦ measurable_lin μ ν (p j) (q j))
      (fun j : Fin (n + 1) ↦ integrable_lin ν μ (p j) (q j))) fun x ↦ ?_
  exact sum_mul_le_vmax (fun j ↦ hw j x) (hsum x)

/-- The truncated value is approached by dual pairings. -/
theorem exists_pairing_ge (n : ℕ) (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin (n + 1) → X →ᵇ ℝ, (∀ j x, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      trunc ν p q n μ - ε ≤ pairing ν p q n w μ := by
  obtain ⟨w, hw, hsum, h⟩ := exists_weights (μ.singularPart ν + ν)
    (fun j : Fin (n + 1) ↦ lin μ ν (p j) (q j))
    (fun j ↦ measurable_lin μ ν (p j) (q j)) (fun j ↦ integrable_lin ν μ (p j) (q j)) hε
  refine ⟨w, hw, hsum, ?_⟩
  rw [pairing_eq_integral, ← integral_vmax_lin]
  exact h

omit [IsFiniteMeasure ν] in
theorem continuous_pairing (n : ℕ) (w : Fin (n + 1) → X →ᵇ ℝ) :
    Continuous fun μ : FiniteMeasure X ↦ pairing ν p q n w (μ : Measure X) := by
  unfold pairing
  exact continuous_finsetSum _ fun j _ ↦
    ((FiniteMeasure.continuous_integral_boundedContinuousFunction (w j)).const_mul (p j)).add
      continuous_const

end Dual

section Supremum

theorem vmax_fin_mono (v : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    vmax (fun j : Fin (n + 1) ↦ v j) ≤ vmax (fun j : Fin (m + 1) ↦ v j) :=
  vmax_le fun j ↦ le_vmax (fun k : Fin (m + 1) ↦ v k) ⟨j, by omega⟩

theorem iSup_ofReal_vmax (v : ℕ → ℝ) :
    ⨆ n, ENNReal.ofReal (vmax fun j : Fin (n + 1) ↦ v j) = ⨆ i, ENNReal.ofReal (v i) := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    obtain ⟨j, hj⟩ := exists_eq_vmax (fun j : Fin (n + 1) ↦ v j)
    rw [← hj]
    exact le_iSup (fun i ↦ ENNReal.ofReal (v i)) j
  · refine iSup_le fun i ↦ le_trans ?_ (le_iSup _ i)
    exact ENNReal.ofReal_le_ofReal (le_vmax (fun j : Fin (i + 1) ↦ v j) (Fin.last i))

theorem iSup_ofReal_of_isLUB {v : ℕ → ℝ} {g : ℝ} (h : IsLUB (range v) g) :
    ⨆ i, ENNReal.ofReal (v i) = ENNReal.ofReal g := by
  have hb : BddAbove (range v) := ⟨g, h.1⟩
  rw [← h.ciSup_eq]
  exact (Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) hb).symm

end Supremum

section Main

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
variable (G : ℝ → ℝ) (ν : Measure X) [IsFiniteMeasure ν] (p q : ℕ → ℝ)

/-- A sequence of affine minorants of `G` on `[0, ∞)`, starting with the zero function,
whose pointwise supremum is `G`. -/
structure Minorants : Prop where
  p_zero : p 0 = 0
  q_zero : q 0 = 0
  lub : ∀ c, 0 ≤ c → IsLUB (range fun i ↦ p i * c + q i) (G c)

/-- The recession slope read off from the minorants. -/
noncomputable def slopeHat : ℝ≥0∞ := ⨆ i, ENNReal.ofReal (p i)

/-- The extended functional `∫ G(dμ/dν) dν + G'_∞ μ^s(X)`. -/
noncomputable def Fhat (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (G (dens μ ν x)) ∂ν + slopeHat p * (μ.singularPart ν) univ

variable {G p q}

theorem vmax_fin_nonneg {v : ℕ → ℝ} (h0 : v 0 = 0) (n : ℕ) :
    0 ≤ vmax (fun j : Fin (n + 1) ↦ v j) := by
  have := le_vmax (fun j : Fin (n + 1) ↦ v j) 0
  simpa [h0] using this

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem ofReal_trunc (h : Minorants G p q) (n : ℕ) (μ : Measure X) [IsFiniteMeasure μ] :
    ENNReal.ofReal (trunc ν p q n μ) =
      ∫⁻ x, ENNReal.ofReal (vmax fun j : Fin (n + 1) ↦ p j * dens μ ν x + q j) ∂ν +
        ENNReal.ofReal (vmax fun j : Fin (n + 1) ↦ p j) * (μ.singularPart ν) univ := by
  have hnn (x : X) : 0 ≤ vmax (fun j : Fin (n + 1) ↦ p j * dens μ ν x + q j) :=
    vmax_fin_nonneg (v := fun i ↦ p i * dens μ ν x + q i) (by simp [h.p_zero, h.q_zero]) n
  have hint : Integrable (fun x ↦ vmax fun j : Fin (n + 1) ↦ p j * dens μ ν x + q j) ν :=
    integrable_vmax (fun j ↦ ((measurable_dens μ ν).const_mul (p j)).add_const (q j))
      (fun j ↦ ((integrable_dens μ ν).const_mul (p j)).add (integrable_const (q j)))
  rw [trunc, ENNReal.ofReal_add (integral_nonneg hnn)
    (mul_nonneg (vmax_fin_nonneg h.p_zero n) measureReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.ofReal_mul (vmax_fin_nonneg h.p_zero n), ofReal_measureReal]

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem Fhat_eq_iSup_trunc (h : Minorants G p q) (μ : Measure X) [IsFiniteMeasure μ] :
    Fhat G ν p μ = ⨆ n, ENNReal.ofReal (trunc ν p q n μ) := by
  simp_rw [ofReal_trunc ν h]
  have hm1 : Monotone fun n : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (vmax fun j : Fin (n + 1) ↦ p j * dens μ ν x + q j) ∂ν :=
    fun n m hnm ↦ lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (vmax_fin_mono (fun i ↦ p i * dens μ ν x + q i) hnm)
  have hm2 : Monotone fun n : ℕ ↦
      ENNReal.ofReal (vmax fun j : Fin (n + 1) ↦ p j) * (μ.singularPart ν) univ :=
    fun n m hnm ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (vmax_fin_mono p hnm)) _
  rw [← ENNReal.iSup_add_iSup_of_monotone hm1 hm2, ← ENNReal.iSup_mul, ← lintegral_iSup]
  · unfold Fhat slopeHat
    congr 1
    · refine lintegral_congr fun x ↦ ?_
      rw [iSup_ofReal_vmax (fun i ↦ p i * dens μ ν x + q i)]
      exact (iSup_ofReal_of_isLUB (h.lub _ (dens_nonneg μ ν x))).symm
    · rw [iSup_ofReal_vmax p]
  · exact fun n ↦ ENNReal.measurable_ofReal.comp (measurable_vmax fun j ↦
      ((measurable_dens μ ν).const_mul (p j)).add_const (q j))
  · exact fun n m hnm x ↦ ENNReal.ofReal_le_ofReal
      (vmax_fin_mono (fun i ↦ p i * dens μ ν x + q i) hnm)

/-- Admissible continuous weights. -/
def Weights (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  {w : Fin (n + 1) → X →ᵇ ℝ // (∀ j x, 0 ≤ w j x) ∧ ∀ x, ∑ j, w j x = 1}

theorem ofReal_trunc_eq_iSup (n : ℕ) (μ : Measure X) [IsFiniteMeasure μ] :
    ENNReal.ofReal (trunc ν p q n μ) =
      ⨆ w : Weights X n, ENNReal.ofReal (pairing ν p q n w.1 μ) := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨w, hw, hsum, hle⟩ := exists_pairing_ge ν p q n μ (ε := ε) (by exact_mod_cast hε)
    calc ENNReal.ofReal (trunc ν p q n μ)
        ≤ ENNReal.ofReal (pairing ν p q n w μ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (pairing ν p q n w μ) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ (⨆ w : Weights X n, ENNReal.ofReal (pairing ν p q n w.1 μ)) + ε := by
          gcongr
          · exact le_iSup (fun w : Weights X n ↦ ENNReal.ofReal (pairing ν p q n w.1 μ))
              ⟨w, hw, hsum⟩
          · simp
  · exact iSup_le fun w ↦ ENNReal.ofReal_le_ofReal
      (pairing_le_trunc ν p q n w.1 w.2.1 w.2.2 μ)

/-- Dual representation of the extended functional. -/
theorem Fhat_eq_iSup_pairing (h : Minorants G p q) (μ : Measure X) [IsFiniteMeasure μ] :
    Fhat G ν p μ = ⨆ n, ⨆ w : Weights X n, ENNReal.ofReal (pairing ν p q n w.1 μ) := by
  rw [Fhat_eq_iSup_trunc ν h μ]
  exact iSup_congr fun n ↦ ofReal_trunc_eq_iSup ν n μ

/-- **Narrow lower semicontinuity** of `μ ↦ ∫ G(dμ/dν) dν + G'_∞ μ^s(X)` on finite measures,
for a fixed finite reference measure. -/
theorem lowerSemicontinuous_Fhat (h : Minorants G p q) :
    LowerSemicontinuous fun μ : FiniteMeasure X ↦ Fhat G ν p (μ : Measure X) := by
  have e : (fun μ : FiniteMeasure X ↦ Fhat G ν p (μ : Measure X)) = fun μ : FiniteMeasure X ↦
      ⨆ n, ⨆ w : Weights X n, ENNReal.ofReal (pairing ν p q n w.1 (μ : Measure X)) :=
    funext fun μ ↦ Fhat_eq_iSup_pairing ν h (μ : Measure X)
  rw [e]
  exact lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun w ↦
    (ENNReal.continuous_ofReal.comp (continuous_pairing ν p q n w.1)).lowerSemicontinuous

end Main

/-- Prepend a zero entry to a sequence. -/
def shiftSeq (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => v k

/-- A nonnegative convex continuous function on `[0, ∞)` has a sequence of affine minorants,
starting with zero, whose supremum is the function. -/
theorem exists_minorants {G : ℝ → ℝ} (hcv : ConvexOn ℝ (Ici 0) G)
    (hc : ContinuousOn G (Ici 0)) (hnn : ∀ c, 0 ≤ c → 0 ≤ G c) :
    ∃ p q : ℕ → ℝ, Minorants G p q := by
  obtain ⟨l, c, h1, h2⟩ := hcv.real_sSup_of_nat_affine_eq isClosed_Ici hc.lowerSemicontinuousOn
  have hl (i : ℕ) (x : ℝ) : l i x = l i 1 * x := by
    have := (l i).map_smul x 1
    simpa [mul_comm] using this
  have hle (i : ℕ) (x : ℝ) (hx : 0 ≤ x) : l i 1 * x + c i ≤ G x := by
    have := h1 i ⟨x, hx⟩
    rw [← hl]
    simpa using this
  have hlub (x : ℝ) (hx : 0 ≤ x) : IsLUB (range fun i ↦ l i 1 * x + c i) (G x) := by
    have hb : BddAbove (range fun i ↦ l i 1 * x + c i) :=
      ⟨G x, by rintro _ ⟨i, rfl⟩; exact hle i x hx⟩
    have h3 := congrFun h2 ⟨x, hx⟩
    rw [iSup_apply] at h3
    have h4 : ⨆ i, (l i 1 * x + c i) = G x := by
      simp_rw [← hl]
      simpa using h3
    rw [← h4]
    exact isLUB_ciSup hb
  refine ⟨shiftSeq fun k ↦ l k 1, shiftSeq c, rfl, rfl, fun x hx ↦ ?_⟩
  have hr : (range fun i : ℕ ↦ shiftSeq (fun k ↦ l k 1) i * x + shiftSeq c i) =
      insert 0 (range fun i ↦ l i 1 * x + c i) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | zero => left; simp [shiftSeq]
      | succ k => right; exact ⟨k, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, by simp [shiftSeq]⟩
      · exact ⟨k + 1, rfl⟩
  rw [hr]
  have := (hlub x hx).insert 0
  rwa [sup_of_le_right (hnn x hx)] at this

variable {G : ℝ → ℝ} {p q : ℕ → ℝ}

theorem Minorants.le (h : Minorants G p q) (i : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    p i * c + q i ≤ G c := (h.lub c hc).1 ⟨i, rfl⟩

theorem Minorants.nonneg (h : Minorants G p q) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ G c := by
  have := h.le 0 hc
  simpa [h.p_zero, h.q_zero] using this

theorem coe_slopeHat (p : ℕ → ℝ) :
    ((slopeHat p : ℝ≥0∞) : EReal) = ⨆ i, max ((p i : ℝ) : EReal) 0 := by
  unfold slopeHat
  rw [Monotone.map_ciSup_of_continuousAt continuous_coe_ennreal_ereal.continuousAt
    (fun _ _ hab ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab) (OrderTop.bddAbove _)]
  simp_rw [EReal.coe_ennreal_ofReal]
  refine iSup_congr fun i ↦ ?_
  rcases le_total (p i) 0 with hi | hi
  · rw [max_eq_right hi, max_eq_right (EReal.coe_nonpos.mpr hi)]; rfl
  · rw [max_eq_left hi, max_eq_left (EReal.coe_nonneg.mpr hi)]

end EVIPaper.LSC
