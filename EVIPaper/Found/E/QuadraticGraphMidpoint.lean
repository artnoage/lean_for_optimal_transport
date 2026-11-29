module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.CalibratedGraphMidpoint
public import EVIPaper.Found.G.QuadraticTestMap
public import EVIPaper.Found.M.CalibratedGraphDensity
import Mathlib.Tactic

/-! codex. The cone midpoint of a quadratic test ray in Appendix B, Proposition B.5(4)
has base `transport M α (1/2) x y` and squared growth `growthSq M α (1/2) (y-x)`. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Real Set MeasureTheory
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem radialArctan_interpolation (p : ℝ) (hp : 0 < p) (y u : E) :
    let q := arctan (p * ‖u‖) / arctan ‖u‖
    y - radialArctan (p • u) = (1 - q) • y + q • (y - radialArctan u) := by
  dsimp only
  by_cases hu : u = 0
  · simp [hu]
  have hn := (norm_pos_iff.mpr hu).ne'
  have ha := (arctan_pos.mpr (norm_pos_iff.mpr hu)).ne'
  rw [smul_sub, ← add_sub_assoc, ← add_smul, sub_add_cancel, one_smul]
  congr 1
  rw [radialArctan, norm_smul, Real.norm_eq_abs, abs_of_pos hp, smul_smul, radialArctan, smul_smul]
  congr 1
  field_simp [hp.ne', hn, ha]

/-- The endpoint angle and the normalized affine and radial coordinates from
the cone midpoint lemma agree with the explicit time-one-half quadratic data. -/
theorem midpoint_coordinates (M : E →L[ℝ] E) (α : ℝ) (x y : E) :
    let v := y - x
    let θ := dist (transport M α 0 x y) y
    let a := √(growthSq M α 0 v)
    let q := arctan (a * sin θ / (a * cos θ + 1)) / θ
    θ < π / 2 ∧
      transport M α (1 / 2) x y = (1 - q) • y + q • transport M α 0 x y ∧
      growthSq M α (1 / 2) v = (a ^ 2 + 1 + 2 * a * cos θ) / 4 := by
  let v := y - x
  let u := M v
  let c := scale M α v
  let p := fraction M α (1 / 2) v
  let a := √(growthSq M α 0 v)
  have hc : 0 < c := scale_pos M α v
  have hd : dist (transport M α 0 x y) y = arctan ‖u‖ := by
    rw [transport_start, dist_eq_norm, show y - radialArctan (M (y - x)) - y =
      -radialArctan u by dsimp only [u, v]; abel, norm_neg, norm_radialArctan]
  have ha : a = c * √(1 + ‖u‖ ^ 2) := by
    dsimp only [a]
    rw [growthSq_start, sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
  have hr : 0 < √(1 + ‖u‖ ^ 2) := by positivity
  have hcos : a * cos (arctan ‖u‖) = c := by
    rw [ha, cos_arctan]
    field_simp
  have hsin : a * sin (arctan ‖u‖) = c * ‖u‖ := by
    rw [ha, sin_arctan]
    field_simp
  have hp : p = c / (c + 1) := by
    change ((1 - 1 / 2) * c) / ((1 - 1 / 2) * c + 1 / 2) = c / (c + 1)
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    ring
  have hppos : 0 < p := hp ▸ div_pos hc (by positivity)
  have htan : a * sin (arctan ‖u‖) / (a * cos (arctan ‖u‖) + 1) = p * ‖u‖ := by
    rw [hsin, hcos, hp]
    ring
  have hs : a ^ 2 = c ^ 2 * (1 + ‖u‖ ^ 2) := by
    rw [ha, mul_pow, sq_sqrt (by positivity)]
  dsimp only
  change dist (transport M α 0 x y) y < π / 2 ∧ _
  rw [hd]
  refine ⟨arctan_lt_pi_div_two _, ?_, ?_⟩
  · change y - radialArctan (p • u) =
      (1 - arctan (a * sin (arctan ‖u‖) / (a * cos (arctan ‖u‖) + 1)) / arctan ‖u‖) • y + _
    rw [htan, transport_start]
    exact radialArctan_interpolation p hppos y u
  · change ((1 - 1 / 2) * c + 1 / 2) ^ 2 + ((1 - 1 / 2) * c) ^ 2 * ‖u‖ ^ 2 =
      (a ^ 2 + 1 + 2 * a * cos (arctan ‖u‖)) / 4
    rw [hs, mul_assoc 2, hcos]
    ring


variable {Ω : Set E} [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology Ω] [CompleteSpace Ω]

/-- Every prescribed HK metric midpoint of a quadratic test graph is the explicit
time-one-half weighted pushforward plus the stationary reservoir. The chosen subtype
representatives need only agree with the ambient transports on the moving carrier. -/
theorem hk_midpoint_eq (M : E →L[ℝ] E) (α : ℝ) (x : E) (o : Ω)
    {V K : Set Ω} {T F : Ω → Ω} {w : Ω → ℝ≥0}
    (hK : MeasurableSet K) (hsep : Disjoint V K) (mF : Measurable F)
    (hT : ∀ y ∈ K, (T y : E) = transport M α 0 x y)
    (hF : ∀ y ∈ K, (F y : E) = transport M α (1 / 2) x y)
    (hw : ∀ y ∈ K, (w y : ℝ) = √(growthSq M α 0 ((y : E) - x)))
    {μ m ν : HKMeasure Ω} {η β : Measure Ω}
    (hν : ν.toFiniteMeasure.toMeasure = η + β)
    (hη : ∀ᵐ y ∂η, y ∈ V) (hβ : ∀ᵐ y ∂β, y ∈ K)
    (hgraph : ∀ γ, AdmissiblePlan μ ν γ → conePlanCost γ = hkCostInf μ ν →
      ∀ᵐ z ∂γ.toMeasure, CalibratedGraphPair o V K T w z)
    (h₀ : hkDistance μ m = hkDistance μ ν / 2)
    (h₁ : hkDistance m ν = hkDistance μ ν / 2) :
    m.toFiniteMeasure.toMeasure = η + (β.withDensity
      (fun y ↦ ENNReal.ofReal (growthSq M α (1 / 2) ((y : E) - x)))).map F := by
  have mW : Measurable (fun y : Ω ↦ growthSq M α (1 / 2) ((y : E) - x)) :=
    ((continuous_growthSq M α (1 / 2)).comp (continuous_subtype_val.sub continuous_const)).measurable
  apply hk_midpoint_eq_calibratedGraph o hK hsep mF mW _ _ hν hη hβ hgraph h₀ h₁
  · intro y hy
    change dist (T y : E) (y : E) < π / 2
    rw [hT y hy]
    exact (midpoint_coordinates M α x y).1
  · intro y hy
    dsimp only
    simp only [Subtype.dist_eq, hT y hy, hF y hy, hw y hy]
    exact (midpoint_coordinates M α x y).2


/-- Proposition B.5(4) in terms of the actual finite quadratic test measure.
The local input has constant density `c` on `K`. Its multiplier `ε` can vanish, and the
stationary measure can vanish independently. No global invariance of Ω is needed. -/
theorem hk_midpoint_eq_weightedImageOn (M : E →L[ℝ] E) (α : ℝ) (x : E) (o : Ω)
    (σ : Measure E) (η μ ν : FiniteMeasure Ω) (ε : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    {K : Set E} {V : Set Ω} {T : Ω → Ω} {w : Ω → ℝ≥0}
    (hΩ : MeasurableSet Ω) (hK : MeasurableSet K) (hKΩ : K ⊆ Ω)
    (hsep : Disjoint V (Subtype.val ⁻¹' K))
    (hT : ∀ y : Ω, (y : E) ∈ K → (T y : E) = transport M α 0 x y)
    (hw : ∀ y : Ω, (y : E) ∈ K → (w y : ℝ) = √(growthSq M α 0 ((y : E) - x)))
    (hMap : MapsTo (transport M α (1 / 2) x) K Ω)
    (hI : IntegrableOn (fun y ↦ c * growthSq M α (1 / 2) (y - x)) K σ)
    (hμ : μ.toMeasure = ENNReal.ofReal c •
      (σ.comap (Subtype.val : Ω → E)).restrict (Subtype.val ⁻¹' K))
    (hη : ∀ᵐ y ∂η.toMeasure, y ∈ V)
    (hgraph : ∀ γ, AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ γ →
      conePlanCost γ = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ →
      ∀ᵐ z ∂γ.toMeasure, CalibratedGraphPair o V (Subtype.val ⁻¹' K) T w z)
    {m : HKMeasure Ω}
    (h₀ : hkDistance ⟨η + ε • ν⟩ m = hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ / 2)
    (h₁ : hkDistance m ⟨η + ε • μ⟩ = hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ / 2) :
    m = ⟨η + ε • (CalibratedGraph.weightedImageOn σ Ω K (transport M α (1 / 2) x)
      (fun y ↦ c * growthSq M α (1 / 2) (y - x)) hI).toFiniteMeasure⟩ := by
  let F := CalibratedGraph.subtypeMap Ω K (transport M α (1 / 2) x) hMap
  have mT := (contDiff_transport M α (s := 1 / 2)
    (by constructor <;> norm_num) x).continuous.measurable
  have mF : Measurable F := CalibratedGraph.measurable_subtypeMap hMap hK mT
  have hF (y : Ω) (hy : (y : E) ∈ K) : (F y : E) = transport M α (1 / 2) x y :=
    CalibratedGraph.subtypeMap_coe_of_mem hMap hy
  have mK : MeasurableSet ((Subtype.val : Ω → E) ⁻¹' K) := measurable_subtype_coe hK
  have hβ : ∀ᵐ (y : Ω) ∂(ε : ℝ≥0∞) • μ.toMeasure, (y : E) ∈ K := by
    rw [hμ]
    exact Measure.ae_smul_measure (Measure.ae_smul_measure (ae_restrict_mem mK) _) _
  have hm := hk_midpoint_eq M α x o mK hsep mF hT hF hw
    (η := η.toMeasure) (β := (ε : ℝ≥0∞) • μ.toMeasure) rfl hη hβ hgraph h₀ h₁
  let W (y : E) := growthSq M α (1 / 2) (y - x)
  have himg : (μ.toMeasure.withDensity (fun y ↦ ENNReal.ofReal (W y))).map F =
      (CalibratedGraph.weightedImage σ K (transport M α (1 / 2) x) (fun y ↦ c * W y)).comap
        (Subtype.val : Ω → E) := by
    rw [hμ]
    exact (CalibratedGraph.weightedImage_mul_comap_eq_subtype_map σ hΩ hK hKΩ
      mT.aemeasurable F mF hF hc W).symm
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change m.toFiniteMeasure.toMeasure = η.toMeasure + (ε : ℝ≥0∞) •
    (CalibratedGraph.weightedImage σ K (transport M α (1 / 2) x) (fun y ↦ c * W y)).comap
      (Subtype.val : Ω → E)
  change m.toFiniteMeasure.toMeasure = η.toMeasure +
    (((ε : ℝ≥0∞) • μ.toMeasure).withDensity (fun y ↦ ENNReal.ofReal (W y))).map F at hm
  rw [hm, withDensity_smul_measure, Measure.map_smul _ mF.aemeasurable, himg]

end EVIPaper.QuadraticTest
