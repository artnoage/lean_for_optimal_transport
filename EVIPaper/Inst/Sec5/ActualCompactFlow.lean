module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec5.CompactMeasureMinimisers
public import EVIPaper.Sec5.FiniteEnergyError
import Mathlib.Tactic

/-! codex. The invariant sets, compact flow and weak-to-strong implication for the
actual HK and SHK energies on a compact Euclidean subdomain. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set Sec2

/-- Existence, uniqueness and contraction in the integral EVI convention of Section 2, together with
the regular-initial-data estimate of Theorem 5.16. -/
def HasCompactRegularFlow {X : Type*} [MetricSpace X] (φ : X → EReal) (lam : ℝ)
    (A : ℕ → Set X) : Prop :=
  ∃ F : ℝ → X → X, IsEVIFlow φ lam univ F ∧
    (∀ (x : X) (u : ℝ → X), IsEVISolution φ lam u → StartsAt u x →
      ∀ t : ℝ, 0 < t → u t = F t x) ∧
    (∀ (x y : X) (t : ℝ), 0 ≤ t →
      dist (F t x) (F t y) ≤ Real.exp (-lam * t) * dist x y) ∧
    ∀ x₀ ∈ ⋃ j, A j, ∀ T : ℝ, 0 < T →
      ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ U : ℕ → X, U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U →
          ∀ w : ℝ → X, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
            ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (F t x₀) ≤ C * Real.sqrt τ

private theorem compactRegularFlow_of_abstract {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → EReal} {A : ℕ → Set X} {κ : ℕ → ℝ} {lam : ℝ}
    (hb : NeverBot φ) (hl : LowerSemicontinuous φ) (hw : WeaklyGeodesicallyConvex φ lam)
    (hA : AbstractHyp φ A κ) (hd : closure (dom φ) = univ) : HasCompactRegularFlow φ lam A := by
  obtain ⟨F, hF, huniq, hreg⟩ := cp_abstract' hb hl hw hA
  rw [hd] at hF huniq
  exact ⟨F, hF, fun x ↦ huniq x (mem_univ x),
    fun x y t ht ↦ evi_flow_contraction hF (mem_univ x) (mem_univ y) ht, hreg⟩

private theorem strong_of_compactRegularFlow {X : Type*} [MetricSpace X] {φ : X → EReal}
    {A : ℕ → Set X} {lam : ℝ} (hb : NeverBot φ) (hl : LowerSemicontinuous φ)
    (hd : closure (dom φ) = univ) (h : HasCompactRegularFlow φ lam A) :
    StronglyGeodesicallyConvex φ lam := by
  obtain ⟨F, hF, _⟩ := h
  exact cp_strong_univ' hb hl (hd ▸ hF) hd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {S : Set V} [CompactSpace S]
  (m : Measure S) [IsFiniteMeasure m] [m.IsOpenPosMeasure] {E : ℝ → ℝ}

/-- Full Lemma 5.23 on the printed finite-slope sets for HK. -/
theorem cp_invariance_hk_abstract (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure S ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let dens := fun j ↦ {z : HKMeasure S | recoveryDensityClass m j z}
    WeaklyGeodesicallyConvex φ lam → ∃ κ : ℕ → ℝ, AbstractHyp φ (regularSet φ dens) κ := by
  intro φ dens hw
  obtain ⟨κ, hκ⟩ := cp_semiconc_hk_indexed m
  obtain ⟨hm, h₂, h₃⟩ := cp_invariance_hk m hE hw
  have hdom : ∀ j, dens j ⊆ dom φ := by
    intro j z hz
    exact recoveryDensityClass_energy_lt_top m hE hz
  exact ⟨κ, hm, cp_invariance_subset_dom hdom, fun _ _ hz ↦ cp_invariance_slope_fin hz,
    fun j ↦ ((hκ j).2 φ).toDerivGeomHyp, h₂, h₃⟩

/-- The actual HK flow in Theorem 5.24(i) and the regular-data approximation estimate. -/
theorem cp_main_hk_flow (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure S ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let dens := fun j ↦ {z : HKMeasure S | recoveryDensityClass m j z}
    WeaklyGeodesicallyConvex φ lam → HasCompactRegularFlow φ lam (regularSet φ dens) := by
  intro φ dens hw
  obtain ⟨κ, hA⟩ := cp_invariance_hk_abstract m hE hw
  exact compactRegularFlow_of_abstract (fun z ↦ relaxedEnergy_ne_bot E hE m z _)
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE) hw hA
    (cp_recovery_hk_domain_closure m hE)

/-- Corollary 5.25 for the actual HK energy on the whole compact measure space. -/
theorem cp_weakstrong_hk (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure S ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    WeaklyGeodesicallyConvex φ lam → StronglyGeodesicallyConvex φ lam := by
  intro φ hw
  exact strong_of_compactRegularFlow (φ := φ) (fun z ↦ relaxedEnergy_ne_bot E hE m z _)
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE) (cp_recovery_hk_domain_closure m hE)
    (cp_main_hk_flow m hE hw)

/-- Full Lemma 5.23 on the printed finite-slope sets for SHK. -/
theorem cp_invariance_shk_abstract (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure S ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure S | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ lam → ∃ κ : ℕ → ℝ, AbstractHyp φ (regularSet φ dens) κ := by
  intro φ dens hw
  obtain ⟨κ, hκ⟩ := cp_semiconc_shk_indexed m
  obtain ⟨hm, h₂, h₃⟩ := cp_invariance_shk m hE hw
  have hdom : ∀ j, dens j ⊆ dom φ := by
    intro j z hz
    exact recoveryDensityClass_energy_lt_top m hE (μ := z.toHKMeasure) hz
  exact ⟨κ, hm, cp_invariance_subset_dom hdom, fun _ _ hz ↦ cp_invariance_slope_fin hz,
    fun j ↦ ((hκ j).2 φ).toDerivGeomHyp, h₂, h₃⟩

/-- The actual SHK flow in Theorem 5.24(i) and the regular-data approximation estimate. -/
theorem cp_main_shk_flow (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure S ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure S | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ lam → HasCompactRegularFlow φ lam (regularSet φ dens) := by
  intro φ dens hw
  obtain ⟨κ, hA⟩ := cp_invariance_shk_abstract m hE hw
  exact compactRegularFlow_of_abstract (fun z ↦ relaxedEnergy_ne_bot E hE m z.toHKMeasure _)
    (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE) hw hA
    (cp_recovery_shk_domain_closure m hE)

/-- Corollary 5.25 for the actual SHK energy on the whole compact measure space. -/
theorem cp_weakstrong_shk (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure S ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    WeaklyGeodesicallyConvex φ lam → StronglyGeodesicallyConvex φ lam := by
  intro φ hw
  exact strong_of_compactRegularFlow (φ := φ) (fun z ↦ relaxedEnergy_ne_bot E hE m z.toHKMeasure _)
    (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE) (cp_recovery_shk_domain_closure m hE)
    (cp_main_shk_flow m hE hw)

end EVIPaper.Sec5

namespace EVIPaper.Sec5

open MeasureTheory Sec2 Set

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [CompactSpace X]
  (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ}

/-- For HK, one positive cutoff works simultaneously for all finite-energy
initial points. Every such scheme has an interpolant by weak convexity. -/
theorem cp_scheme_hk_interpolant (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    WeaklyGeodesicallyConvex φ lam → ∃ τe : ℝ, 0 < τe ∧
      ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom φ, ∃ U : ℕ → HKMeasure X,
        U 0 = x ∧ IsMMScheme φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  intro φ hw
  obtain ⟨a, b, ha, hb, hab⟩ := hE.exists_nonpos_affine_minorant
  have hA : 0 ≤ -a := neg_nonneg.mpr ha
  have hden : 0 < 2 * (-a) + 1 := by positivity
  refine ⟨1 / (2 * (-a) + 1), one_div_pos.mpr hden, ?_⟩
  intro τ hτ hle x hx
  have hs : 2 * (-a) * τ < 1 := by
    have h := (le_div_iff₀ hden).mp hle
    nlinarith only [h, hτ]
  have hbound : ∀ c : ℝ, 0 ≤ c → -(-a) * c - (-b) ≤ E c := by
    simpa only [neg_neg, sub_neg_eq_add] using hab
  obtain ⟨U, h₀, hU⟩ := cp_scheme_hk m hE hA (neg_nonneg.mpr hb) hbound hτ hs x hx
  exact ⟨U, h₀, hU, hU.exists_geodesicInterpolant hτ hw⟩

/-- For SHK the scheme and a geodesic interpolant exist for every positive step. -/
theorem cp_scheme_shk_interpolant (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    WeaklyGeodesicallyConvex φ lam → ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom φ,
      ∃ U : ℕ → SHKMeasure X, U 0 = x ∧ IsMMScheme φ τ U ∧
        ∃ u, IsGeodesicInterpolant τ U u := by
  intro φ hw τ hτ x hx
  obtain ⟨U, h₀, hU⟩ := cp_scheme_shk m hE hτ x hx
  exact ⟨U, h₀, hU, hU.exists_geodesicInterpolant hτ hw⟩

section CompactEuclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (reference : Measure K) [IsFiniteMeasure reference] [reference.IsOpenPosMeasure]

/-- Theorem 5.24 for actual HK measures. One positive step cutoff works for every
finite-energy initial measure, and the quantitative bounds hold for all choices. -/
theorem cp_main_hk_finite_energy (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure K ↦ relaxedEnergy E hE reference z
      (energyNegative_ne_top_of_finite_reference hE reference z)
    WeaklyGeodesicallyConvex φ lam →
      (∃ F : ℝ → HKMeasure K → HKMeasure K, FiniteEnergyMMFlow φ lam F) ∧
        ∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ x ∈ dom φ,
          ∃ U : ℕ → HKMeasure K, U 0 = x ∧ IsMMScheme φ τ U ∧
            ∃ u, IsGeodesicInterpolant τ U u := by
  intro φ hw
  obtain ⟨F, hF, _⟩ := cp_main_hk_flow reference hE hw
  exact ⟨⟨F, finiteEnergyMMFlow_of_flow (φ := φ) (fun z ↦ relaxedEnergy_ne_bot E hE reference z _)
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference hE) hw hF⟩,
    cp_scheme_hk_interpolant reference hE hw⟩

/-- Theorem 5.24 for actual SHK probabilities. Infinite schemes and their
interpolants exist for every positive step. All exact choices have the same limit. -/
theorem cp_main_shk_finite_energy (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure K ↦ relaxedEnergy E hE reference z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference z.toHKMeasure)
    WeaklyGeodesicallyConvex φ lam →
      (∃ F : ℝ → SHKMeasure K → SHKMeasure K, FiniteEnergyMMFlow φ lam F) ∧
        ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ dom φ, ∃ U : ℕ → SHKMeasure K,
          U 0 = x ∧ IsMMScheme φ τ U ∧ ∃ u, IsGeodesicInterpolant τ U u := by
  intro φ hw
  obtain ⟨F, hF, _⟩ := cp_main_shk_flow reference hE hw
  exact ⟨⟨F, finiteEnergyMMFlow_of_flow (φ := φ)
    (fun z ↦ relaxedEnergy_ne_bot E hE reference z.toHKMeasure _)
    (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite reference hE) hw hF⟩,
    cp_scheme_shk_interpolant reference hE hw⟩

end CompactEuclidean

end EVIPaper.Sec5
