module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec3.RigidityMidpointChord
import all EVIPaper.Sec3.RigidityMidpointChord
import Mathlib.Tactic

/-! codex. The angular chord and mass identities for A1's shrinking-ball reservoir test. -/

@[expose] public section

namespace EVIPaper.Sec3.RigidityDilution

open EVIPaper.Sec2 MeasureTheory Set Real

/-- Every effective-domain pair admits a geodesic satisfying the endpoint inequality
`prelim:eq-convex` at all times in the unit interval. -/
def HasEndpointGeodesics {Y : Type*} [PseudoMetricSpace Y] (Φ : Y → EReal) (lam : ℝ) : Prop :=
  ∀ p ∈ dom Φ, ∀ q ∈ dom Φ, ∃ σ : ℝ → Y, IsGeodesicBetween σ p q ∧ EndpointInequality Φ lam σ

/-- Weak geodesic convexity supplies the endpoint condition used by the reservoir test. -/
theorem hasEndpointGeodesics_of_weak {Y : Type*} [PseudoMetricSpace Y] {Φ : Y → EReal} {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex Φ lam) : HasEndpointGeodesics Φ lam := by
  intro p hp q hq
  obtain ⟨σ, hσ, hF⟩ := hw p hp q hq
  exact ⟨σ, hσ, hF.endpointInequality⟩

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The common HK midpoint of positive endpoints projects to the SHK geodesic at the
arctangent time. The mass identity and a finite chord comparison follow for any extended-real
functional satisfying the endpoint inequality along one spherical geodesic. -/
theorem endpoint_chord_at_common_midpoint (Φ : SHKMeasure X → EReal) (lam : ℝ)
    (hw : HasEndpointGeodesics Φ lam) {μ₀ μ₁ μm : FiniteMeasure X}
    (h₀ : μ₀ ≠ 0) (h₁ : μ₁ ≠ 0) (hd : μ₀.normalize ≠ μ₁.normalize)
    (hmid : ∀ γ : ℝ → HKMeasure X, IsGeodesicBetween γ ⟨μ₀⟩ ⟨μ₁⟩ → γ (1 / 2) = ⟨μm⟩)
    {a₀ a₁ am : ℝ} (he₀ : Φ ⟨μ₀.normalize⟩ = (a₀ : EReal))
    (he₁ : Φ ⟨μ₁.normalize⟩ = (a₁ : EReal)) (hem : Φ ⟨μm.normalize⟩ = (am : EReal)) :
    let δ := dist (⟨μ₀.normalize⟩ : SHKMeasure X) ⟨μ₁.normalize⟩
    let t := midpointTime (√(μ₀.mass : ℝ)) (√(μ₁.mass : ℝ)) δ
    t ∈ Icc (0 : ℝ) 1 ∧
      (μ₀.mass : ℝ) / 2 + (μ₁.mass : ℝ) / 2 - (μm.mass : ℝ) =
        hkDistance (⟨μ₀⟩ : HKMeasure X) ⟨μ₁⟩ ^ 2 / 4 ∧
      am ≤ (1 - t) * a₀ + t * a₁ - lam / 2 * t * (1 - t) * δ ^ 2 := by
  let p := dir μ₀
  let q := dir μ₁
  let δ := dist p q
  let a := √(μ₀.mass : ℝ)
  let b := √(μ₁.mass : ℝ)
  let t := midpointTime a b δ
  have ha : 0 < a := sqrt_pos.mpr (NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (μ₀.mass_nonzero_iff.mpr h₀)))
  have hb : 0 < b := sqrt_pos.mpr (NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (μ₁.mass_nonzero_iff.mpr h₁)))
  have hδ : 0 < δ := dist_pos.mpr (fun he ↦ hd (congrArg SHKMeasure.toProbabilityMeasure he))
  have hmax := SHKMeasure.sphere.dist_le_pi_div_two p q
  have hp : p ∈ dom Φ := by
    change Φ ⟨μ₀.normalize⟩ < ⊤
    rw [he₀]
    exact EReal.coe_lt_top _
  have hq : q ∈ dom Φ := by
    change Φ ⟨μ₁.normalize⟩ < ⊤
    rw [he₁]
    exact EReal.coe_lt_top _
  obtain ⟨σ, hσ, hF⟩ := hw p hp q hq
  let z := seg (polar 0 a) (polar δ b) (1 / 2)
  obtain ⟨hz, hθ, ht⟩ := midpoint_coordinates ha hb hδ hmax
  have hγ := isGeodesicBetween_lift SHKMeasure.metricCone hσ hδ (shk_angle_lt_pi p q) ha hb
  rw [show SHKMeasure.metricCone.scale a p = (⟨μ₀⟩ : HKMeasure X) from scaled_dir μ₀,
    show SHKMeasure.metricCone.scale b q = (⟨μ₁⟩ : HKMeasure X) from scaled_dir μ₁] at hγ
  let γ (s : ℝ) := sectorMap SHKMeasure.metricCone σ (seg (polar 0 a) (polar δ b) s)
  change IsGeodesicBetween γ (⟨μ₀⟩ : HKMeasure X) ⟨μ₁⟩ at hγ
  have hpoint := hmid γ hγ
  have hmass := prelim_eq_mass_measures hγ.1 (t := 1 / 2) (by constructor <;> norm_num)
  rw [hpoint, hγ.2.1, hγ.2.2] at hmass
  change (μm.mass : ℝ) = (1 - 1 / 2) * (μ₀.mass : ℝ) + 1 / 2 * (μ₁.mass : ℝ) -
    1 / 2 * (1 - 1 / 2) * hkDistance (⟨μ₀⟩ : HKMeasure X) ⟨μ₁⟩ ^ 2 at hmass
  refine ⟨ht, by linarith only [hmass], ?_⟩
  change SHKMeasure.metricCone.scale ‖z‖ (σ (z.arg / dist (σ 0) (σ 1))) = ⟨μm⟩ at hpoint
  rw [hσ.dist_endpoints, show z.arg / dist p q = t from hθ] at hpoint
  have hn := dir_of_scaled (σ t) hz
  rw [hpoint] at hn
  have he := hF (hσ.2.1 ▸ hp) (hσ.2.2 ▸ hq) t ht
  rw [← hn, hσ.2.1, hσ.2.2] at he
  change Φ ⟨μm.normalize⟩ ≤ (((1 - t) * (Φ p).toReal + t * (Φ q).toReal -
    lam / 2 * t * (1 - t) * δ ^ 2 : ℝ) : EReal) at he
  change Φ p = (a₀ : EReal) at he₀
  change Φ q = (a₁ : EReal) at he₁
  rwa [hem, he₀, he₁, EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at he

/-- Two distinct finite measures assigning the same positive mass to a set cannot
have the same normalized probability. -/
theorem normalize_ne_of_common_positive_mass {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ ν : FiniteMeasure X} (hne : μ ≠ ν) {U : Set X} (hU : μ U = ν U) (hpos : μ U ≠ 0) :
    μ.normalize ≠ ν.normalize := by
  intro he
  have hp : μ.normalize U ≠ 0 := by
    intro h
    exact hpos (by rw [μ.self_eq_mass_mul_normalize U, h, mul_zero])
  have hM : μ.mass = ν.mass := by
    rw [μ.self_eq_mass_mul_normalize U, ν.self_eq_mass_mul_normalize U, ← he] at hU
    exact mul_right_cancel₀ hp hU
  apply hne
  calc
    μ = μ.mass • μ.normalize.toFiniteMeasure := μ.self_eq_mass_smul_normalize
    _ = ν.mass • ν.normalize.toFiniteMeasure := by rw [hM, he]
    _ = ν := ν.self_eq_mass_smul_normalize.symm

/-- The geometric and chord identities of A1's reservoir asymptotics. A common unit
reservoir and a positive squared HK cost force a positive spherical angle even when the
endpoint masses differ. All statements use the actual normalized probabilities. -/
theorem reservoir_midpoint_chord (Φ : SHKMeasure X → EReal) (lam : ℝ)
    (hw : HasEndpointGeodesics Φ lam) (η : ProbabilityMeasure X) (μ₀ μ₁ μm : FiniteMeasure X)
    (U : Set X) (hη : η U = 1) (h₀U : μ₀ U = 0) (h₁U : μ₁ U = 0)
    {K : ℝ} (hK : 0 < K)
    (hcost : hkDistance (⟨η.toFiniteMeasure + μ₀⟩ : HKMeasure X) ⟨η.toFiniteMeasure + μ₁⟩ ^ 2 = K)
    (hmid : ∀ γ : ℝ → HKMeasure X,
      IsGeodesicBetween γ ⟨η.toFiniteMeasure + μ₀⟩ ⟨η.toFiniteMeasure + μ₁⟩ →
        γ (1 / 2) = ⟨η.toFiniteMeasure + μm⟩)
    {a₀ a₁ am : ℝ}
    (he₀ : Φ ⟨(η.toFiniteMeasure + μ₀).normalize⟩ = (a₀ : EReal))
    (he₁ : Φ ⟨(η.toFiniteMeasure + μ₁).normalize⟩ = (a₁ : EReal))
    (hem : Φ ⟨(η.toFiniteMeasure + μm).normalize⟩ = (am : EReal)) :
    let δ := dist (⟨(η.toFiniteMeasure + μ₀).normalize⟩ : SHKMeasure X)
      ⟨(η.toFiniteMeasure + μ₁).normalize⟩
    let M₀ := 1 + (μ₀.mass : ℝ)
    let M₁ := 1 + (μ₁.mass : ℝ)
    let t := midpointTime (√M₀) (√M₁) δ
    0 < δ ∧ δ ≤ π / 2 ∧ M₀ + M₁ - 2 * √M₀ * √M₁ * cos δ = K ∧
      (μ₀.mass : ℝ) / 2 + (μ₁.mass : ℝ) / 2 - (μm.mass : ℝ) = K / 4 ∧
        t ∈ Icc (0 : ℝ) 1 ∧ am ≤ (1 - t) * a₀ + t * a₁ - lam / 2 * t * (1 - t) * δ ^ 2 := by
  let Γ (μ : FiniteMeasure X) := η.toFiniteMeasure + μ
  have hm (μ : FiniteMeasure X) : ((Γ μ).mass : ℝ) = 1 + (μ.mass : ℝ) := by
    simp only [Γ, FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply,
      ProbabilityMeasure.toFiniteMeasure_apply, ProbabilityMeasure.coeFn_univ,
      NNReal.coe_add, NNReal.coe_one]
  have hne (μ : FiniteMeasure X) : Γ μ ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    exact_mod_cast ne_of_gt (show 0 < ((Γ μ).mass : ℝ) by rw [hm]; positivity)
  have hone (μ : FiniteMeasure X) (hμ : μ U = 0) : Γ μ U = 1 := by
    simp only [Γ, FiniteMeasure.coeFn_add, Pi.add_apply, ProbabilityMeasure.toFiniteMeasure_apply,
      hη, hμ, add_zero]
  have hd : (Γ μ₀).normalize ≠ (Γ μ₁).normalize := by
    apply normalize_ne_of_common_positive_mass (U := U) ?_
      ((hone μ₀ h₀U).trans (hone μ₁ h₁U).symm) (by rw [hone μ₀ h₀U]; exact one_ne_zero)
    intro he
    change hkDistance (⟨Γ μ₀⟩ : HKMeasure X) ⟨Γ μ₁⟩ ^ 2 = K at hcost
    rw [he, ← HKMeasure.dist_eq_hkDistance, dist_self, zero_pow (by decide : 2 ≠ 0)] at hcost
    exact hK.ne hcost
  obtain ⟨ht, hmass, hchord⟩ :=
    endpoint_chord_at_common_midpoint Φ lam hw (hne μ₀) (hne μ₁) hd hmid he₀ he₁ hem
  have hcone := (normalized_cone_distance (Γ μ₀) (Γ μ₁)).trans hcost
  rw [hm, hm] at hcone ht hchord
  rw [hm, hm, hm, hcost] at hmass
  exact ⟨dist_pos.mpr (fun he ↦ hd (congrArg SHKMeasure.toProbabilityMeasure he)),
    SHKMeasure.sphere.dist_le_pi_div_two _ _, hcone, by linarith only [hmass], ht, hchord⟩

end EVIPaper.Sec3.RigidityDilution
