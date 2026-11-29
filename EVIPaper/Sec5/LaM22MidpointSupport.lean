module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.LaM22BlockOptimality
public import EVIPaper.Found.E.HopfLaxCharacteristicConfinement
public import EVIPaper.Found.E.HopfLaxCharacteristicObserverGeometry
public import EVIPaper.Found.E.HKGeodesicExistence
import Mathlib.Tactic

/-! codex. The midpoint confinement in F1 §131.2(1), Step 6.
After extension to Euclidean space, every prescribed HK metric midpoint is the label
measure of a deterministic characteristic plan. The endpoint radii and angular
distances of the physical cone chord locate almost every label in the background or
contracted ball. -/

@[expose] public section

open EVIPaper MeasureTheory Set Metric PhysicalCone LogEntropyTransport
open scoped NNReal ENNReal

namespace LaM22MidpointSupport

/-- The direction from the target endpoint to the chord midpoint gives its angular
distance. This formula includes coincident base points. -/
private theorem midpoint_target_angle {a b θ d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi / 2) (hd : 0 ≤ d) (hdθ : d ≤ θ)
    (he : d = θ / 2 - (centeredChord a b θ (1 / 2)).arg) :
    d = Real.arctan (a * Real.sin θ / (b + a * Real.cos θ)) := by
  let w := centeredChord a b θ (1 / 2)
  have hre : 0 < w.re := centeredChord_re_pos ha hb hθ (by linarith [Real.pi_pos]) (by
    constructor <;> norm_num)
  have hw : 0 < ‖w‖ := hre.trans_le (Complex.re_le_norm _)
  have hhalf : θ / 2 + θ / 2 = θ := by ring
  have si : 2 * ‖w‖ * Real.sin d = a * Real.sin θ := by
    calc
      _ = 2 * (Real.sin (θ / 2) * w.re - Real.cos (θ / 2) * w.im) := by
        rw [he, Real.sin_sub, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
        ring
      _ = a * Real.sin θ := by
        rw [← hhalf, Real.sin_add]
        change 2 * (Real.sin _ * (centeredChord a b θ (1 / 2)).re -
          Real.cos _ * (centeredChord a b θ (1 / 2)).im) = _
        rw [centeredChord_re, centeredChord_im, hhalf]
        ring
  have co : 2 * ‖w‖ * Real.cos d = b + a * Real.cos θ := by
    calc
      _ = 2 * (Real.cos (θ / 2) * w.re + Real.sin (θ / 2) * w.im) := by
        rw [he, Real.cos_sub, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
        ring
      _ = b + a * Real.cos θ := by
        rw [← hhalf, Real.cos_add]
        change 2 * (Real.cos _ * (centeredChord a b θ (1 / 2)).re +
          Real.sin _ * (centeredChord a b θ (1 / 2)).im) = _
        rw [centeredChord_re, centeredChord_im, hhalf]
        linear_combination b * Real.sin_sq_add_cos_sq (θ / 2)
  rw [← si, ← co, mul_div_mul_left _ _ (mul_pos zero_lt_two hw).ne',
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith [Real.pi_pos]) (hdθ.trans_lt hθπ)]

/-- A radius ratio at least `κ` and angle at most `R < π/2` bound the distance from
the base of the midpoint of any physical-cone geodesic to its target base. -/
theorem cone_midpoint_dist_target_le {X : Type*} [MetricSpace X] (o : X)
    {γ : ℝ → PhysicalCone X} (hγ : Sec2.IsGeodesic γ)
    {κ R : ℝ} (hκ : 0 < κ) (hR : R < Real.pi / 2)
    (ha : 0 < radius (γ 0)) (hb : 0 < radius (γ 1))
    (hratio : κ * radius (γ 0) ≤ radius (γ 1))
    (hθR : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) ≤ R) :
    dist (baseWithDefault o (γ (1 / 2))) (baseWithDefault o (γ 1)) ≤
      Real.arctan (Real.sin R / (Real.cos R + κ)) := by
  let x t := baseWithDefault o (γ t)
  let θ := dist (x 0) (x 1)
  let a := radius (γ 0)
  let b := radius (γ 1)
  have hθ : 0 ≤ θ := dist_nonneg
  have hθπ : θ < Real.pi / 2 := hθR.trans_lt hR
  have hR₀ : 0 ≤ R := hθ.trans hθR
  obtain ⟨_, _, hl, hr⟩ := geodesic_centeredChord_distances o hγ ha hb
    (lt_trans hθπ (by linarith [Real.pi_pos]))
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  change dist (x 0) (x (1 / 2)) = (centeredChord a b θ (1 / 2)).arg + θ / 2 at hl
  change dist (x (1 / 2)) (x 1) = θ - ((centeredChord a b θ (1 / 2)).arg + θ / 2) at hr
  have hangle := midpoint_target_angle (a := a) (b := b) ha hb hθ hθπ
    (dist_nonneg (x := x (1 / 2)) (y := x 1))
    (by linarith only [hl, hr, dist_nonneg (x := x 0) (y := x (1 / 2))])
    (by linarith only [hr])
  change dist (x (1 / 2)) (x 1) ≤ _
  rw [hangle]
  apply Real.arctan_mono
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ (show R ≤ Real.pi by
    linarith [Real.pi_pos]) hθR
  have hcosR : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR⟩
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ θ)
    hR.le hθR
  have hsinR := Real.sin_nonneg_of_nonneg_of_le_pi hR₀ (by linarith [Real.pi_pos])
  have hd : a * (Real.cos R + κ) ≤ b + a * Real.cos θ := by
    nlinarith only [hratio, mul_le_mul_of_nonneg_left hcos ha.le]
  apply (div_le_div_iff₀ (add_pos hb (mul_pos ha (hcosR.trans_le hcos))) (add_pos hcosR hκ)).mpr
  calc
    _ ≤ a * Real.sin R * (Real.cos R + κ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsin ha.le) (add_pos hcosR hκ).le
    _ = Real.sin R * (a * (Real.cos R + κ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd hsinR

open LaM22BlockOptimality LaM22EndpointGeometry

private theorem cone_midpoint_mem_of_classification {V : Type*} [MetricSpace V]
    (o c : V) (B : Set V) {q D r k : ℝ} (h : RadiusConditions D q r)
    {γ : ℝ → PhysicalCone V} (hγ : Sec2.IsGeodesic γ) (x : V)
    (hmid : γ (1 / 2) = unitLift x)
    (hp : EndpointPair o B (closedBall c r) (closedBall c (r ^ 2)) k
      (q * Real.cos (r + r ^ 2) ^ 2) (γ 0, γ 1)) :
    x ∈ B ∪ closedBall c (midpointRadius q r) := by
  have heval : baseWithDefault o (γ (1 / 2)) = x := by rw [hmid]; rfl
  rcases hp with hzero | ⟨ha, hb, hB, he, _⟩ | ⟨ha, hb, hc₀, hc₁, hratio⟩
  · have hz₀ := (radius_eq_zero_iff (γ 0)).mp hzero.1
    have hz₁ := (radius_eq_zero_iff (γ 1)).mp hzero.2
    have he := hγ.dist_zero_left (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    rw [hz₀, hz₁, hmid, dist_self, mul_zero] at he
    have hr := congrArg radius (dist_eq_zero.mp he)
    simp at hr
  · left
    have hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) = 0 := by
      rw [he, dist_self]
    obtain ⟨_, _, e₀, e₁⟩ := geodesic_centeredChord_distances o hγ ha hb
      (by rw [hθ]; exact Real.pi_pos) (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simp only [heval, hθ] at e₀ e₁
    have heq : baseWithDefault o (γ 0) = x := dist_eq_zero.mp (by
      linarith only [e₀, e₁, dist_nonneg (x := x) (y := baseWithDefault o (γ 1)),
        dist_nonneg (x := baseWithDefault o (γ 0)) (y := x)])
    exact heq ▸ hB
  · right
    have hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) ≤ r + r ^ 2 :=
      (dist_triangle_right _ _ c).trans (add_le_add hc₀ hc₁)
    have hd := cone_midpoint_dist_target_le o hγ (zero_lt_one.trans h.growth) h.near_angle
      ha hb hratio hθ
    rw [heval] at hd
    exact (dist_triangle x (baseWithDefault o (γ 1)) c).trans (add_le_add hd hc₁)

/-- In a geodesic space each metric midpoint, including a zero-length one, can be
prescribed as the midpoint of a constant-speed geodesic. -/
private theorem exists_geodesic_through_midpoint {X : Type*} [PseudoMetricSpace X]
    [Sec2.GeodesicSpace X] {a b z : X}
    (haz : dist a z = dist a b / 2) (hzb : dist z b = dist a b / 2) :
    ∃ γ : ℝ → X, Sec2.IsGeodesicBetween γ a b ∧ γ (1 / 2) = z := by
  obtain ⟨f, hf, hf₀, hf₁⟩ := Sec2.GeodesicSpace.exists_geodesic a z
  obtain ⟨g, hg, hg₀, hg₁⟩ := Sec2.GeodesicSpace.exists_geodesic z b
  let γ (s : ℝ) := if s ≤ 1 / 2 then f (2 * s) else g (2 * s - 1)
  have h₀ : γ 0 = a := by norm_num [γ, hf₀]
  have h₁ : γ 1 = b := by norm_num [γ, hg₁]
  have hmid : γ (1 / 2) = z := by norm_num [γ, hf₁]
  have left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : s ≤ 1 / 2) :
      2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
  have right {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : 1 / 2 ≤ s) :
      2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
  have upper {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (γ s) (γ t) ≤ (t - s) * dist a b := by
    by_cases ht' : t ≤ 1 / 2
    · have hs' := hst.trans ht'
      simp only [γ, ite_eq_left hs', ite_eq_left ht', hf.dist_eq _ (left hs hs') _ (left ht ht'),
        hf₀, hf₁, haz, abs_of_nonneg (by linarith : 0 ≤ 2 * t - 2 * s)]
      linarith
    by_cases hs' : s ≤ 1 / 2
    · have ef := hf.dist_one_right (left hs hs')
      have eg := hg.dist_zero_left (right ht (le_of_not_ge ht'))
      rw [hf₀, hf₁, haz] at ef
      rw [hg₀, hg₁, hzb] at eg
      simp only [γ, ite_eq_left hs', ite_eq_right ht']
      exact (dist_triangle (f (2 * s)) z (g (2 * t - 1))).trans_eq (by rw [ef, eg]; ring)
    · simp only [γ, ite_eq_right hs', ite_eq_right ht', hg.dist_eq _ (right hs (le_of_not_ge hs'))
        _ (right ht (le_of_not_ge ht')), hg₀, hg₁, hzb,
        abs_of_nonneg (by linarith : 0 ≤ 2 * t - 1 - (2 * s - 1))]
      linarith
  refine ⟨γ, ⟨Sec2.IsGeodesic.of_dist_le ?_, h₀, h₁⟩, hmid⟩
  intro s hs t ht
  rw [h₀, h₁]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact upper hs ht hst
  · rw [abs_sub_comm, dist_comm (γ s), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact upper ht hs hts

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The optimal endpoint plan of the deterministic characteristic representation may
be tested at the label time against the actual midpoint measure. -/
private theorem geodesic_midpoint_supported {γ : ℝ → HKMeasure V} (hγ : Sec2.IsGeodesic γ)
    (o c : V) (B : Set V) {D q r k : ℝ} (h : RadiusConditions D q r)
    (hopt : ∀ α, AdmissiblePlan (γ 0) (γ 1) α → conePlanCost α = hkCostInf (γ 0) (γ 1) →
      ∀ᵐ p ∂α.toMeasure, EndpointPair o B (closedBall c r) (closedBall c (r ^ 2)) k
        (q * Real.cos (r + r ^ 2) ^ 2) p) :
    (γ (1 / 2)).toFiniteMeasure.toMeasure (B ∪ closedBall c (midpointRadius q r))ᶜ = 0 := by
  let s := (1 / 2 : ℝ)
  have hs : 0 < s := by norm_num [s]
  have hs' : s < 1 := by norm_num [s]
  obtain ⟨f, g, hfg, _, _⟩ := exists_tightOptimalDualPair (γ 0).toFiniteMeasure
    (γ 1).toFiniteMeasure zero_lt_one
  let u := fun y ↦ dualSourcePotential 1 (f y)
  let P t := hopfLaxCharacteristicConePoint s t u
  let α := hopfLaxCharacteristicPlan (γ s) s 0 1 u
  have hu (y : V) : ((-1 / 2 : ℝ) : EReal) ≤ u y := half_floor_le_dualSourcePotential_one _
  have hmap := (measurable_hopfLaxCharacteristicConePoint hs hs' hu 0).prodMk
    (measurable_hopfLaxCharacteristicConePoint hs hs' hu 1)
  obtain ⟨ha, hc⟩ := hfg.characteristicPlan_optimal hγ hs hs' Sec2.zero_mem_unit Sec2.one_mem_unit
  have hp := hopt α ha (hc.trans (hkDistance_sq _ _))
  have hlabels : ∀ᵐ y ∂(γ s).toFiniteMeasure.toMeasure, EndpointPair o B
      (closedBall c r) (closedBall c (r ^ 2)) k (q * Real.cos (r + r ^ 2) ^ 2) (P 0 y, P 1 y) :=
    ae_of_ae_map hmap.aemeasurable (by
      simpa only [α, hopfLaxCharacteristicPlan, FiniteMeasure.toMeasure_map] using hp)
  change ∀ᵐ y ∂(γ s).toFiniteMeasure.toMeasure, y ∈ B ∪ closedBall c (midpointRadius q r)
  filter_upwards [hlabels, hfg.ae_characteristicConePoint_isGeodesic hγ hs hs'] with y hy hpath
  exact cone_midpoint_mem_of_classification o c B h hpath.1 y
    (hopfLaxCharacteristicConePoint_self s u y) hy

private theorem endpointPair_inclusion {X : Type*} {K : Set X} (o : K) (B A T : Set X)
    (k κ : ℝ) (p : PhysicalCone K × PhysicalCone K)
    (hp : EndpointPair o (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' T) k κ p) :
    EndpointPair (o : X) B A T k κ (ConePair.subtypeInclusion p) := by
  have hr (z : PhysicalCone K) : radius (subtypeInclusion z) = radius z := by
    rcases z with ⟨_ | _⟩ <;> rfl
  have hb (z : PhysicalCone K) : baseWithDefault (o : X) (subtypeInclusion z) =
      ((baseWithDefault o z : K) : X) := by rcases z with ⟨_ | _⟩ <;> rfl
  simpa only [EndpointPair, ConePair.subtypeInclusion, Prod.map_fst, Prod.map_snd, hr, hb,
    Subtype.coe_inj, mem_preimage] using hp

variable {K : Set V} [CompleteSpace K]

/-- A metric midpoint on a closed Euclidean subdomain is carried by the background
and contracted ball whenever its optimal endpoint plans have the block classification.
The subdomain need not be convex. -/
theorem hk_midpoint_supported (hK : IsClosed K) (o : K) (c : V) (B : Set V)
    {D q r k : ℝ} (h : RadiusConditions D q r) (μ ν z : HKMeasure K)
    (hl : dist μ z = dist μ ν / 2) (hr : dist z ν = dist μ ν / 2)
    (hopt : ∀ α, AdmissiblePlan μ ν α → conePlanCost α = hkCostInf μ ν →
      ∀ᵐ p ∂α.toMeasure, EndpointPair o (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' closedBall c r)
        (Subtype.val ⁻¹' closedBall c (r ^ 2)) k (q * Real.cos (r + r ^ 2) ^ 2) p) :
    z.toFiniteMeasure.toMeasure (Subtype.val ⁻¹' (B ∪ closedBall c (midpointRadius q r)))ᶜ = 0 := by
  let : Sec2.GeodesicSpace (HKMeasure V) := hk_geodesicSpace_of_measurable_short_segments
    (fun p : (V × V) × ℝ ↦ Sec3.seg p.1.1 p.1.2 p.2)
    (by unfold Sec3.seg; fun_prop) (fun a b _ ↦
      ⟨Sec3.isGeodesic_seg a b, Sec3.seg_zero a b, Sec3.seg_one a b⟩)
  have he := HKMeasure.isometry_extend (s := K) hK.measurableSet
  obtain ⟨γ, hγ, hm⟩ := exists_geodesic_through_midpoint (a := μ.extend) (b := ν.extend)
    (z := z.extend) (by simpa only [he.dist_eq] using hl) (by simpa only [he.dist_eq] using hr)
  have hsup := geodesic_midpoint_supported hγ.1 (o : V) c B (k := k) h (by
    rw [hγ.2.1, hγ.2.2]
    intro β hβ hβc
    let α := β.comap (ConePair.subtypeInclusion (s := K))
    have hmap : α.map ConePair.subtypeInclusion = β :=
      hβ.map_comap_subtypeInclusion hK.measurableSet
    have ha : AdmissiblePlan μ ν α :=
      (admissiblePlan_extend_iff hK.measurableSet μ ν α).mp (hmap ▸ hβ)
    have hc : conePlanCost α = hkCostInf μ ν := calc
      _ = conePlanCost (α.map ConePair.subtypeInclusion) :=
        (conePlanCost_map_subtypeInclusion hK.measurableSet α).symm
      _ = hkCostInf μ.extend ν.extend := hmap ▸ hβc
      _ = hkCostInf μ ν := hkCostInf_extend hK.measurableSet μ ν
    rw [← hmap, FiniteMeasure.toMeasure_map,
      (ConePair.measurableEmbedding_subtypeInclusion hK.measurableSet).ae_map_iff]
    exact (hopt α ha hc).mono fun p hp ↦ endpointPair_inclusion o B _ _ _ _ p hp)
  rw [hm] at hsup
  exact Measure.preimage_null_of_map_null measurable_subtype_coe.aemeasurable hsup

end LaM22MidpointSupport
