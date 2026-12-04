module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec5.CompactMeasureMinimisers
public import EVIPaper.Sec5.FiniteEnergyError
public import EVIPaper.Sec5.SublevelDecay
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
public import EVIPaper.Found.M.ConvexSupport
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

namespace EVIPaper.Sec5

open MeasureTheory Set Sec2 Sec3 Sec4
open scoped ENNReal

/-- The value of the negative power at the normalised reference and its sharp lower bound
for every probability, including singular probabilities. codex. -/
theorem negPowerEnergy_uniform_minimum {X : Type*} [MeasurableSpace X] [Nonempty X]
    (m : Measure X) [IsFiniteMeasure m] (hm : 0 < m.real univ)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    let μ : FiniteMeasure X := ⟨m, inferInstance⟩
    let w : SHKMeasure X := ⟨μ.normalize⟩
    negPowerEnergy m q w.toHKMeasure = -(m.real univ ^ (1 - q)) ∧
      ∀ ν : SHKMeasure X, -(m.real univ ^ (1 - q)) ≤ negPowerEnergy m q ν.toHKMeasure := by
  intro μ w
  have hmass : (μ.mass : ℝ) = m.real univ := rfl
  have hμ : μ ≠ 0 := (FiniteMeasure.mass_nonzero_iff _).1 (by
    intro h; rw [← hmass, h] at hm; simp at hm)
  have href : negPowerEnergy m q ⟨μ⟩ = -m.real univ := by
    have hρ : (fun x ↦ measureDensity ⟨μ⟩ m x ^ q) =ᵐ[m] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Measure.rnDeriv_self (μ := m)] with x hx
      change (m.rnDeriv m x).toReal ^ q = 1
      simp [hx]
    simp [negPowerEnergy, integral_congr_ae hρ]
  constructor
  · change negPowerEnergy m q ⟨μ.normalize.toFiniteMeasure⟩ = _
    rw [negPowerEnergy_normalize m q μ hμ, href, hmass, mul_neg, neg_inj,
      ← Real.rpow_add_one hm.ne']
    congr 1; ring
  · intro ν
    have h := negPowerEnergy_holder_lower m hq hq' ν.toHKMeasure
    have hone : ν.toHKMeasure.toFiniteMeasure.toMeasure.real univ = 1 := by
      change (ν.toProbabilityMeasure : Measure X).real univ = 1
      simp [Measure.real]
    simpa [hone] using h

/-- **Corollary `cp:negpowers-decay` on actual probability measures.** The equilibrium
is normalised restricted Haar measure and `M = |K|^(1-q)`. The compact EVI flow exists
under the printed hypotheses. Every such flow obeys both bounds for every initial
probability, without a lower bound on the diameter. codex. -/
theorem cp_negpowers_decay {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hi : (interior K).Nonempty) {q : ℝ}
    (hr : QRange (Module.finrank ℝ V) q) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : Nonempty K := (hi.mono interior_subset).to_subtype
    let ref := m.comap (Subtype.val : K → V)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let w : SHKMeasure K := ⟨FiniteMeasure.normalize (⟨ref, inferInstance⟩ : FiniteMeasure K)⟩
    let E := fun ν : SHKMeasure K ↦ negPowerEnergy ref q ν.toHKMeasure
    let M := m.real K ^ (1 - q)
    E w = -M ∧ (∀ ν, E w ≤ E ν ∧ (E ν = E w → ν = w)) ∧
      (∃ S, IsEVIFlow (fun ν ↦ (E ν : EReal)) 0 univ S) ∧
      ∀ S, IsEVIFlow (fun ν ↦ (E ν : EReal)) 0 univ S → ∀ ν,
        (∀ t, 0 < t → E (S t ν) - E w ≤ Real.pi ^ 2 / (8 * t)) ∧
        ∀ c, 0 < c → c < M →
          let T := Real.pi ^ 2 / (8 * (M - c))
          let lam := 2 * q * c
          (∀ t, T ≤ t → E (S t ν) ≤ -c) ∧
          (∀ t, T ≤ t → dist (S t ν) w ≤ Real.pi / 2 * Real.exp (-lam * (t - T))) ∧
          ∀ t, T < t → E (S t ν) - E w ≤ lam * Real.pi ^ 2 /
            (8 * (Real.exp (lam * (t - T)) - 1)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  let : ref.IsOpenPosMeasure := isOpenPosMeasure_comap_convex m hK.measurableSet hconv hi
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hconv
  intro _ w E M
  have hvol : ref.real univ = m.real K := by
    simp [Measure.real, ref, (MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
  have hpos : 0 < ref.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ref univ_nonempty) (measure_ne_top _ _)
  have hM : 0 < M := Real.rpow_pos_of_pos (hvol ▸ hpos) _
  obtain ⟨hq, hq'⟩ : 0 < q ∧ q < 1 := by rcases hr with ⟨_, hl, hh⟩ | ⟨_, rfl⟩ <;> constructor <;> linarith
  obtain ⟨hw, hmin⟩ := negPowerEnergy_uniform_minimum ref hpos hq hq'
  rw [hvol] at hw hmin
  change E w = -M at hw
  have hmin' (ν) : E w ≤ E ν := hw.trans_le (hmin ν)
  have hlevel {c : ℝ} (hc : 0 < c) :
      IsLamConvexBetween (fun ν ↦ (E ν : EReal)) (2 * q * c) {ν | E ν ≤ -c} :=
    fun _ hg ha hb ↦ (tr_negpowers_sublevel_on_measures m hK.isClosed hr hc hg ha hb).2.1
  have hE := isEnergyDensity_neg_rpow hq hq'.le
  let ψ := fun ν : SHKMeasure K ↦ relaxedEnergy (negPow q) hE ref ν.toHKMeasure
    (energyNegative_ne_top_of_finite_reference hE ref ν.toHKMeasure)
  have he : (fun ν ↦ (E ν : EReal)) = ψ :=
    funext fun ν ↦ negPowerEnergy_eq_relaxedEnergy ref hq hq' ν.toHKMeasure
  have hlsc : LowerSemicontinuous (fun ν ↦ (E ν : EReal)) := by
    rw [he]; exact LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  refine ⟨hw, fun ν ↦ ⟨hmin' ν, ?_⟩, ?_, ?_⟩
  · exact eq_of_min_on_convex_sublevel (by positivity : 0 < 2 * q * (M / 2))
      (hlevel (by positivity)) (by rw [hw]; linarith) hmin'
  · have hweak : WeaklyGeodesicallyConvex (fun ν ↦ (E ν : EReal)) 0 :=
      prelim_rem_convexity_i_strong_weak (tr_negpowers_shk_on_measures m hK.isClosed hr)
    rw [he] at hweak ⊢
    obtain ⟨S, hS, _⟩ := cp_main_shk_flow ref hE hweak
    exact ⟨S, hS⟩
  · intro S hS ν
    have hd := SHKMeasure.sphere (X := K) |>.dist_le_pi_div_two
    constructor
    · intro t ht
      convert zeroEVI_energy_gap hlsc hS hd ν w ht using 1
      ring
    · intro c hc hcM T lam
      have h := decay_after_sublevel_entry hlsc hS (by positivity) hd w hw hmin' hcM
        (by positivity : 0 < 2 * q * c) (hlevel hc) ν
      have hT : (Real.pi / 2) ^ 2 / (2 * (M - c)) = T := by
        dsimp [T]; field_simp [sub_ne_zero.mpr hcM.ne']; ring
      dsimp only at h
      rw [hT] at h
      refine ⟨h.1, h.2.1, fun t ht ↦ (h.2.2 t ht).trans_eq ?_⟩
      change lam * (Real.pi / 2) ^ 2 / (2 * (Real.exp (lam * (t - T)) - 1)) = _
      rw [mul_comm 2, mul_comm 8, ← div_div, ← div_div]
      ring

end EVIPaper.Sec5
