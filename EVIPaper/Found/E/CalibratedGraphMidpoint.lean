module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.CalibratedGraphOptimality
public import EVIPaper.Found.E.OptimalMidpointTriple
public import EVIPaper.Found.G.EuclideanConeMidpoint
public import EVIPaper.Found.M.HomogeneousRestriction
import Mathlib.Tactic

/-! codex. Midpoints of calibrated transport graphs in Appendix B, Proposition B.5(4).
All positive local pairs use the endpoint radius as the common radial parameter. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone
open scoped ENNReal NNReal

namespace CalibratedGraph

variable {X : Type*}

/-- Extend an ambient graph on its carrier as a total map on the physical
subdomain, fixing every point outside the carrier. -/
noncomputable def subtypeMap (Ω K : Set X) (S : X → X) (hS : MapsTo S K Ω) (x : Ω) : Ω :=
  by
    classical
    refine ⟨K.piecewise S id x, ?_⟩
    by_cases hx : (x : X) ∈ K
    · simpa only [piecewise_eq_of_mem _ _ _ hx] using hS hx
    · simpa only [piecewise_eq_of_notMem _ _ _ hx, id_eq] using x.property

theorem subtypeMap_coe_of_mem {Ω K : Set X} {S : X → X} (hS : MapsTo S K Ω)
    {x : Ω} (hx : (x : X) ∈ K) : (subtypeMap Ω K S hS x : X) = S x :=
  by
    classical
    exact Set.piecewise_eq_of_mem _ _ _ hx

theorem measurable_subtypeMap [MeasurableSpace X] {Ω K : Set X} {S : X → X}
    (hS : MapsTo S K Ω) (hK : MeasurableSet K) (mS : Measurable S) :
    Measurable (subtypeMap Ω K S hS) := by
  classical
  exact ((mS.piecewise hK measurable_id).comp (measurable_subtype_coe (p := (· ∈ Ω)))).subtype_mk

end CalibratedGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

/-- The base and squared radius of the midpoint of an acute cone chord with
endpoint radii `a * r₁` and `r₁`. The same angular fraction works at zero distance. -/
theorem PhysicalCone.midpoint_of_radius_ratio {x₀ x₁ : Ω} {r₀ r₁ a : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hratio : r₀ = a * r₁)
    (hd : dist x₀ x₁ < Real.pi / 2) {pm : PhysicalCone Ω}
    (hmid : 2 * (dist (positive (x₀, ⟨r₀, hr₀⟩)) pm ^ 2 +
      dist pm (positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) =
      dist (positive (x₀, ⟨r₀, hr₀⟩)) (positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) :
    let θ := dist x₀ x₁
    let q := Real.arctan (a * Real.sin θ / (a * Real.cos θ + 1)) / θ
    ∃ (xm : Ω) (r : ℝ) (hr : 0 < r), pm = positive (xm, ⟨r, hr⟩) ∧
      (xm : E) = (1 - q) • (x₁ : E) + q • (x₀ : E) ∧
      r ^ 2 = r₁ ^ 2 * ((a ^ 2 + 1 + 2 * a * Real.cos θ) / 4) := by
  dsimp only
  obtain ⟨xm, r, hr, he, hs, _, _, hz, hp⟩ := cone_midpoint_unique_subtype hr₀ hr₁ hd hmid
  refine ⟨xm, r, hr, he, ?_, ?_⟩
  · rcases eq_or_lt_of_le (dist_nonneg (x := x₀) (y := x₁)) with h | h
    · simp [h.symm, hz h.symm]
    · have hcancel :
          r₀ * Real.sin (dist x₀ x₁) / (r₀ * Real.cos (dist x₀ x₁) + r₁) =
          a * Real.sin (dist x₀ x₁) / (a * Real.cos (dist x₀ x₁) + 1) := by
        rw [hratio, show a * r₁ * Real.sin (dist x₀ x₁) =
          r₁ * (a * Real.sin (dist x₀ x₁)) by ring,
          show a * r₁ * Real.cos (dist x₀ x₁) + r₁ =
          r₁ * (a * Real.cos (dist x₀ x₁) + 1) by ring, mul_div_mul_left _ _ hr₁.ne']
      simpa only [hcancel] using hp h
  · rw [hs, hratio]
    ring

private theorem cone_eq_positive_of_radius_pos {X : Type*} (o : X) {p : PhysicalCone X}
    (hp : 0 < radius p) : p = positive (baseWithDefault o p, ⟨radius p, hp⟩) := by
  rcases p with ⟨_ | q⟩
  · exact False.elim (lt_irrefl 0 hp)
  · rfl

private theorem cone_midpoint_diagonal {X : Type*} [MetricSpace X] {p m : PhysicalCone X}
    (hm : 2 * (dist p m ^ 2 + dist m p ^ 2) = dist p p ^ 2) : m = p := by
  rw [dist_comm p m, dist_self] at hm
  exact dist_eq_zero.mp (by nlinarith only [hm, sq_nonneg (dist m p)])


private theorem liftTest_midpoint_calibratedGraph (o : Ω) {V K : Set Ω}
    {T F : Ω → Ω} {w : Ω → ℝ≥0} {W : Ω → ℝ}
    (hsep : Disjoint V K) (hd : ∀ y ∈ K, dist (T y) y < Real.pi / 2)
    (hcoords : ∀ y ∈ K, let θ := dist (T y) y
      let a : ℝ := w y
      let q := Real.arctan (a * Real.sin θ / (a * Real.cos θ + 1)) / θ
      (F y : E) = (1 - q) • (y : E) + q • (T y : E) ∧
        W y = (a ^ 2 + 1 + 2 * a * Real.cos θ) / 4)
    {p m z : PhysicalCone Ω} (hc : CalibratedGraphPair o V K T w (p, z))
    (hm : 2 * (dist p m ^ 2 + dist m z ^ 2) = dist p z ^ 2)
    (f g : Ω → ℝ≥0∞) (g₀ : ∀ y ∉ K, g y = f y)
    (g₁ : ∀ y ∈ K, g y = ENNReal.ofReal (W y) * f (F y)) :
    liftTest f m = liftTest g z := by
  rcases hc with ⟨hp, hz⟩ | ⟨hr, he, hv⟩ | ⟨ha, hb, hk, hx, hw⟩
  · have hpa := (radius_eq_zero_iff p).mp hp
    have hza := (radius_eq_zero_iff z).mp hz
    rw [hpa, hza] at hm
    rw [cone_midpoint_diagonal hm, hza, liftTest_apex, liftTest_apex]
  · change p = z at he
    subst p
    rw [cone_midpoint_diagonal hm]
    let y := baseWithDefault o z
    have hn : y ∉ K := Set.disjoint_left.mp hsep hv
    have hpos := cone_eq_positive_of_radius_pos o hr
    change z = positive (y, ⟨radius z, hr⟩) at hpos
    conv_lhs => rw [hpos, liftTest_positive]
    conv_rhs => rw [hpos, liftTest_positive]
    rw [g₀ y hn]
  · let y := baseWithDefault o z
    have hp : p = positive (T y, ⟨radius p, ha⟩) := by
      simpa only [hx] using cone_eq_positive_of_radius_pos o ha
    have hz : z = positive (y, ⟨radius z, hb⟩) := cone_eq_positive_of_radius_pos o hb
    have hmid : 2 * (dist (positive (T y, ⟨radius p, ha⟩)) m ^ 2 +
        dist m (positive (y, ⟨radius z, hb⟩)) ^ 2) =
        dist (positive (T y, ⟨radius p, ha⟩)) (positive (y, ⟨radius z, hb⟩)) ^ 2 := by
      simpa only [← hp, ← hz] using hm
    obtain ⟨x, r, hr, he, hbase, hrad⟩ :=
      midpoint_of_radius_ratio ha hb hw (hd y hk) hmid
    obtain ⟨hf, hW⟩ := hcoords y hk
    have hxf : x = F y := Subtype.ext (hbase.trans hf.symm)
    have hrs : r ^ 2 = radius z ^ 2 * W y := hrad.trans (by rw [hW])
    rw [he, liftTest_positive, hxf]
    conv_rhs => rw [hz, liftTest_positive]
    rw [g₁ y hk, hrs, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology Ω] [CompleteSpace Ω]

/-- Every HK metric midpoint has the local weighted pushforward as its moving
marginal and retains the stationary reservoir. The formula applies to zero measures
and to arbitrary closed Euclidean subdomains with the induced metric. -/
theorem hk_midpoint_eq_calibratedGraph (o : Ω) {V K : Set Ω}
    {T F : Ω → Ω} {w : Ω → ℝ≥0} {W : Ω → ℝ}
    (hK : MeasurableSet K) (hsep : Disjoint V K) (mF : Measurable F) (mW : Measurable W)
    (hd : ∀ y ∈ K, dist (T y) y < Real.pi / 2)
    (hcoords : ∀ y ∈ K, let θ := dist (T y) y
      let a : ℝ := w y
      let q := Real.arctan (a * Real.sin θ / (a * Real.cos θ + 1)) / θ
      (F y : E) = (1 - q) • (y : E) + q • (T y : E) ∧
        W y = (a ^ 2 + 1 + 2 * a * Real.cos θ) / 4)
    {μ m ν : HKMeasure Ω} {η β : Measure Ω}
    (hν : ν.toFiniteMeasure.toMeasure = η + β)
    (hη : ∀ᵐ y ∂η, y ∈ V) (hβ : ∀ᵐ y ∂β, y ∈ K)
    (hgraph : ∀ α, AdmissiblePlan μ ν α → conePlanCost α = hkCostInf μ ν →
      ∀ᵐ z ∂α.toMeasure, CalibratedGraphPair o V K T w z)
    (h₀ : hkDistance μ m = hkDistance μ ν / 2)
    (h₁ : hkDistance m ν = hkDistance μ ν / 2) :
    m.toFiniteMeasure.toMeasure = η + (β.withDensity (fun y ↦ ENNReal.ofReal (W y))).map F := by
  classical
  obtain ⟨γ, _, had, houter, _, _, hcost, hmid⟩ := exists_optimal_midpoint_coneTriple h₀ h₁
  let P := (PhysicalCone Ω × PhysicalCone Ω) × PhysicalCone Ω
  have mouter : Measurable (fun z : P ↦ (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have mad : Measurable (fun z : P ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hclassified := ae_of_ae_map mouter.aemeasurable (hgraph _ houter hcost)
  apply Measure.ext_of_lintegral
  intro f hf
  let g := K.piecewise (fun y ↦ ENNReal.ofReal (W y) * f (F y)) f
  have mg : Measurable g := (mW.ennreal_ofReal.mul (hf.comp mF)).piecewise hK hf
  have g₀ (y : Ω) (hy : y ∉ K) : g y = f y := Set.piecewise_eq_of_notMem _ _ _ hy
  have g₁ (y : Ω) (hy : y ∈ K) : g y = ENNReal.ofReal (W y) * f (F y) :=
    Set.piecewise_eq_of_mem _ _ _ hy
  have htests : ∀ᵐ z ∂γ.toMeasure, liftTest f z.1.2 = liftTest g z.2 := by
    filter_upwards [hclassified, hmid] with z hc hm
    exact liftTest_midpoint_calibratedGraph o hsep hd hcoords hc hm f g g₀ g₁
  have hleft : (∫⁻ y, f y ∂m.toFiniteMeasure.toMeasure) =
      ∫⁻ z, liftTest f z.1.2 ∂γ.toMeasure := by
    rw [← had.1, lintegral_homogeneousMarginalAt 0 _ hf]
    change (∫⁻ p : PhysicalCone Ω × PhysicalCone Ω, liftTest f p.1
      ∂(γ.toMeasure.map (fun z ↦ (z.1.2, z.2)))) = _
    exact lintegral_map ((measurable_liftTest hf).comp measurable_fst) mad
  have hright : (∫⁻ y, g y ∂ν.toFiniteMeasure.toMeasure) =
      ∫⁻ z, liftTest g z.2 ∂γ.toMeasure := by
    rw [← had.2, lintegral_homogeneousMarginalAt 1 _ mg]
    change (∫⁻ p : PhysicalCone Ω × PhysicalCone Ω, liftTest g p.2
      ∂(γ.toMeasure.map (fun z ↦ (z.1.2, z.2)))) = _
    exact lintegral_map ((measurable_liftTest mg).comp measurable_snd) mad
  rw [hleft, lintegral_congr_ae htests, ← hright, hν, lintegral_add_measure,
    lintegral_add_measure, lintegral_map hf mF,
    lintegral_withDensity_eq_lintegral_mul _ mW.ennreal_ofReal (show Measurable (fun y ↦ f (F y)) from hf.comp mF)]
  exact congrArg₂ (· + ·)
    (lintegral_congr_ae (hη.mono fun y hy ↦ g₀ y (Set.disjoint_left.mp hsep hy)))
    (lintegral_congr_ae (hβ.mono fun y hy ↦ g₁ y hy))

end EVIPaper
